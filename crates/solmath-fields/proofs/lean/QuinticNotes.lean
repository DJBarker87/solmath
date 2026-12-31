import Poseidon
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring

/-! NOTES FOR THE QUINTIC/DECIC WORKER (not in check.sh; not yet compiled in this crate).
A first compile on the build host was stopped after 11 minutes at about 10 GB RSS without finishing; the
likely culprit is the literal `p` (here `2147483647`, an `abbrev`) in `prime_p` (`rfl : p = mersenne 31`,
then `norm_num` on the Lucas-Lehmer test) or in the 62 `decide` squaring steps; in Aspis `p` is the
definition `2^31 - 1`. Isolate each declaration before reuse. The Aspis proofs to adapt are
`proofs/v2/nkwallet/join/QuinticArithNK.lean` (from_m31, add, sub, mul_m31, mul, zero test, try_inv via
Frobenius tables FROB1/FROB2, m31_inv) and `proofs/v2/nkrefine/Pin9VerifierArith.lean` (red1 bounds,
Decic.mul/mul_add, Prepared, pack_base4, frob_apply refinements). `quintic.rs` and `decic.rs` were checked
byte-identical (cmp) to `crates/aspis-core/src/field/{quintic,decic}.rs` of the PIN-9 Aspis tree;
`quintic.rs` matches the SHA-256 in `proofs/v2/pin9/pin9-sources.sha256` (decic.rs is not listed there).
The `?` operator on `Option` in decic.rs/quintic.rs is emitted by Aeneas as two external functions;
`core.option.Option.Insts.CoreOpsTry_traitTry.branch` and `...FromResidualOptionNever.from_residual` can be
defined (not assumed) exactly as `core` defines them, in `SolmathFields/FunsExternal.lean`. -/

/-! # The quintic and decic extensions of `M = ZMod (2^31 - 1)`

`F = M[X] / (X^5 - X - 6)` and `G = F[Y] / (Y^2 + 1)`. Both polynomials are irreducible, so `F` and
`G` are fields with `p^5` and `p^10` elements. Copied, with the namespace changed, from the Aspis
proof library (`proofs/v2/lean/Sound/{Field,QuinticStep,Powers,Quintic}.lean`), where the same
`quintic.rs` and `decic.rs` are proved. The irreducibility certificate checks 62 squarings of `X`
in `F` with `decide`. -/

set_option autoImplicit false
set_option maxRecDepth 4096

open Polynomial
namespace SolmathFields.Ext
open SolmathFields.Correct (p)



-- The Lucas–Lehmer test at exponent 31 uses 29 modular steps.
theorem prime_p : Nat.Prime p := by
  rw [show p = mersenne 31 from rfl]
  apply lucas_lehmer_sufficiency 31 (by decide)
  norm_num

instance : Fact p.Prime := ⟨prime_p⟩
abbrev M := ZMod p
noncomputable def quintic : M[X] := X^5 - X - C 6
abbrev F := AdjoinRoot quintic

theorem quotient_card {K : Type} [Field K] {f : K[X]} (hf : f ≠ 0) :
    Nat.card (AdjoinRoot f) = Nat.card K ^ f.natDegree := by
  letI := Module.Finite.of_basis (AdjoinRoot.powerBasis hf).basis
  rw [Module.natCard_eq_pow_finrank (K := K), (AdjoinRoot.powerBasis hf).finrank,
    AdjoinRoot.powerBasis_dim]

theorem degree_f : quintic.natDegree = 5 := by
  rw [quintic, natDegree_sub_C, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X, natDegree_X_pow]
  decide

theorem card_f : Nat.card F = p^5 := by
  have hn : quintic ≠ 0 := fun h => by simpa [h] using degree_f
  rw [quotient_card hn, degree_f, Nat.card_eq_fintype_card, ZMod.card]

noncomputable def quadratic (K : Type) [Field K] : K[X] := X^2 - C (-1)

theorem quadratic_irred {K : Type} [Field K] (h : Nat.card K = p^5) :
    Irreducible (quadratic K) := by
  have hp : p ≡ 3 [MOD 4] := by decide
  have hm : Nat.card K % 4 = 3 := by
    rw [h]
    exact (hp.pow 5).trans (by decide : 3^5 ≡ 3 [MOD 4])
  haveI : Finite K := Nat.finite_of_card_ne_zero (by omega)
  letI := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at hm
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro y hy
  exact FiniteField.isSquare_neg_one_iff.mp ⟨y, by rw [← sq, hy]⟩ hm

abbrev G [Fact (Irreducible quintic)] := AdjoinRoot (quadratic F)

/-- The two gcd tests for this hypothesis are in CA §1.1 and ca_bound.py. -/
theorem tower (h : Irreducible quintic) :
    letI : Fact (Irreducible quintic) := ⟨h⟩
    Irreducible (quadratic F) ∧ Nat.card G = p^10 := by
  letI : Fact (Irreducible quintic) := ⟨h⟩
  have hg := quadratic_irred card_f
  refine ⟨hg, ?_⟩
  rw [quotient_card hg.ne_zero, card_f, quadratic, natDegree_sub_C, natDegree_X_pow,
    ← pow_mul]

theorem quadratic_eq (K : Type) [Field K] : quadratic K = X^2 + 1 := by
  simp [quadratic]


namespace Certificate
section Step

/-- Coefficients in increasing order. Products have degree at most eight,
so one substitution of X⁵ = X + 6 suffices. -/
structure Vec where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq

def mul (u v : Vec) : Vec :=
  let s := u.b*v.e + u.c*v.d + u.d*v.c + u.e*v.b
  let t := u.c*v.e + u.d*v.d + u.e*v.c
  let r := u.d*v.e + u.e*v.d
  let q := u.e*v.e
  ⟨(u.a*v.a + 6*s) % p,
   (u.a*v.b + u.b*v.a + s + 6*t) % p,
   (u.a*v.c + u.b*v.b + u.c*v.a + t + 6*r) % p,
   (u.a*v.d + u.b*v.c + u.c*v.b + u.d*v.a + r + 6*q) % p,
   (u.a*v.e + u.b*v.d + u.c*v.c + u.d*v.b + u.e*v.a + q) % p⟩

variable {K : Type} [Field K] (x : K)

def val (v : Vec) : K := v.a + v.b*x + v.c*x^2 + v.d*x^3 + v.e*x^4

def inc (v : Vec) : Vec := {v with a := v.a + 1}

theorem increase (v : Vec) : val x (inc v) = val x v + 1 := by
  simp only [val, inc, Nat.cast_add, Nat.cast_one]
  ring

def indet : Vec := ⟨0,1,0,0,0⟩

theorem start : x^(2^(0:ℕ) : ℕ) = val x indet := by simp [val, indet]

variable [CharP K p] (hx : x^5 = x+6)
include hx

theorem product (u v : Vec) : val x (mul u v) = val x u * val x v := by
  simp only [mul, val, ← CharP.cast_eq_mod K p, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  symm
  calc
    _ = (u.a:K)*v.a + ((u.a:K)*v.b + (u.b:K)*v.a)*x +
        ((u.a:K)*v.c + (u.b:K)*v.b + (u.c:K)*v.a)*x^2 +
        ((u.a:K)*v.d + (u.b:K)*v.c + (u.c:K)*v.b + (u.d:K)*v.a)*x^3 +
        ((u.a:K)*v.e + (u.b:K)*v.d + (u.c:K)*v.c + (u.d:K)*v.b + (u.e:K)*v.a)*x^4 +
        x^5 * (((u.b:K)*v.e + (u.c:K)*v.d + (u.d:K)*v.c + (u.e:K)*v.b) +
          ((u.c:K)*v.e + (u.d:K)*v.d + (u.e:K)*v.c)*x +
          ((u.d:K)*v.e + (u.e:K)*v.d)*x^2 + (u.e:K)*v.e*x^3) := by ring
    _ = _ := by rw [hx]; ring

theorem square {n : ℕ} {u : Vec} (v : Vec) (prev : x^(2^n : ℕ) = val x u)
    (cell : mul u u = v) : x^(2^(n+1) : ℕ) = val x v := by
  rw [pow_succ, pow_mul, prev, sq, ← cell, product x hx]

theorem separate {u v : Vec} (a c : Vec)
    (left : x^(2^62 : ℕ) = val x u) (right : x^(2^32 : ℕ) = val x v)
    (lo : mul a v = c) (hi : mul a u = inc c) :
    x^(2^62 : ℕ) ≠ x^(2^32 : ℕ) := by
  intro eq
  have e : val x (inc c) = val x c := by
    rw [← hi, product x hx, ← left, eq, right, ← lo, product x hx]
  rw [increase] at e
  exact one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))


end Step

theorem powers {K : Type} [Field K] [CharP K p] (x : K) (hx : x^5 = x+6) :
    x^(2^62 : ℕ) ≠ x^(2^32 : ℕ) := by
  have h0 := start x
  have h1 := square x hx ⟨0, 0, 1, 0, 0⟩ h0 (by decide)
  have h2 := square x hx ⟨0, 0, 0, 0, 1⟩ h1 (by decide)
  have h3 := square x hx ⟨0, 0, 0, 6, 1⟩ h2 (by decide)
  have h4 := square x hx ⟨0, 216, 108, 18, 1⟩ h3 (by decide)
  have h5 := square x hx ⟨25920, 7560, 47412, 46698, 19441⟩ h4 (by decide)
  have h6 := square x hx ⟨1086793421, 1341721589, 253568908, 778669341, 44778131⟩ h5 (by decide)
  have h7 := square x hx ⟨1847675577, 414018861, 1147570392, 479845564, 1597538627⟩ h6 (by decide)
  have h8 := square x hx ⟨181813996, 1297326116, 2062239826, 148696452, 334701830⟩ h7 (by decide)
  have h9 := square x hx ⟨1139625706, 1440392939, 1698283243, 868193774, 1426094058⟩ h8 (by decide)
  have h10 := square x hx ⟨1543042259, 1660526762, 614873208, 1021809958, 1410174392⟩ h9 (by decide)
  have h11 := square x hx ⟨1687621767, 1551519130, 1225770975, 532419091, 1993304367⟩ h10 (by decide)
  have h12 := square x hx ⟨1885092831, 865871436, 886704937, 46978856, 211109537⟩ h11 (by decide)
  have h13 := square x hx ⟨469008949, 69609913, 1042223014, 1179870664, 1026987590⟩ h12 (by decide)
  have h14 := square x hx ⟨1790715818, 311963307, 618678984, 968147559, 2093727182⟩ h13 (by decide)
  have h15 := square x hx ⟨1651972671, 1038807354, 1848030804, 838667043, 1327217820⟩ h14 (by decide)
  have h16 := square x hx ⟨1935617890, 666941093, 1149745863, 397322665, 587577914⟩ h15 (by decide)
  have h17 := square x hx ⟨589967619, 802098985, 672561328, 484880770, 2109015189⟩ h16 (by decide)
  have h18 := square x hx ⟨381179345, 139242601, 1349059541, 367191906, 1785272857⟩ h17 (by decide)
  have h19 := square x hx ⟨506189394, 538453912, 2146536816, 1625069349, 1336521345⟩ h18 (by decide)
  have h20 := square x hx ⟨1194649621, 1862780511, 1052156133, 1666347275, 1356032791⟩ h19 (by decide)
  have h21 := square x hx ⟨1197726661, 989818077, 82489614, 813953998, 842625272⟩ h20 (by decide)
  have h22 := square x hx ⟨2035326751, 1403993776, 1981544284, 1869894856, 443014056⟩ h21 (by decide)
  have h23 := square x hx ⟨2118444851, 365675962, 86273937, 1871419373, 1942135978⟩ h22 (by decide)
  have h24 := square x hx ⟨1229275350, 259506500, 397120612, 1086012424, 1607586949⟩ h23 (by decide)
  have h25 := square x hx ⟨938356536, 1977896595, 1040866540, 1491733173, 919960810⟩ h24 (by decide)
  have h26 := square x hx ⟨490434662, 358749407, 1238119699, 1281046750, 2144947775⟩ h25 (by decide)
  have h27 := square x hx ⟨1665867237, 614677251, 1053512261, 366972185, 1352372726⟩ h26 (by decide)
  have h28 := square x hx ⟨1220691918, 1179304016, 2073633855, 1871361550, 835111557⟩ h27 (by decide)
  have h29 := square x hx ⟨1358145315, 1398533080, 412984112, 405388748, 1105566469⟩ h28 (by decide)
  have h30 := square x hx ⟨1184821840, 139113174, 1893621854, 980561702, 161895819⟩ h29 (by decide)
  have h31 := square x hx ⟨1479562402, 1051477782, 821439466, 1434984012, 274035591⟩ h30 (by decide)
  have h32 := square x hx ⟨1234839538, 1992581654, 1753685157, 802879846, 352792069⟩ h31 (by decide)
  have h33 := square x hx ⟨637217790, 1930058562, 13137481, 318982408, 1744154310⟩ h32 (by decide)
  have h34 := square x hx ⟨1847519935, 1014543147, 390587670, 1200843512, 1611876522⟩ h33 (by decide)
  have h35 := square x hx ⟨236724339, 619022238, 385561899, 771768657, 1600917959⟩ h34 (by decide)
  have h36 := square x hx ⟨2094329188, 1419484168, 905507436, 309009170, 1988256841⟩ h35 (by decide)
  have h37 := square x hx ⟨266510618, 58629382, 1971052034, 1680917744, 1009376983⟩ h36 (by decide)
  have h38 := square x hx ⟨1472438120, 1651317454, 1791186081, 738126039, 2051928174⟩ h37 (by decide)
  have h39 := square x hx ⟨1514197614, 1121980429, 1991080110, 1831280745, 649424379⟩ h38 (by decide)
  have h40 := square x hx ⟨573693500, 1662104359, 1190702646, 2022722971, 1379948007⟩ h39 (by decide)
  have h41 := square x hx ⟨1907753196, 601989922, 421142171, 1206150148, 1894727116⟩ h40 (by decide)
  have h42 := square x hx ⟨798752265, 1984604759, 1600118570, 532661542, 1387772456⟩ h41 (by decide)
  have h43 := square x hx ⟨1324170729, 74533728, 955408594, 575152812, 468284625⟩ h42 (by decide)
  have h44 := square x hx ⟨1295461084, 1892314383, 607814297, 1286931740, 1937669348⟩ h43 (by decide)
  have h45 := square x hx ⟨696321494, 1422194704, 1963838849, 966144014, 174669974⟩ h44 (by decide)
  have h46 := square x hx ⟨608929334, 2007844105, 980467693, 1055223704, 223278578⟩ h45 (by decide)
  have h47 := square x hx ⟨2004339800, 1776759678, 1815850177, 1665051897, 210586418⟩ h46 (by decide)
  have h48 := square x hx ⟨570581093, 1916078411, 293703100, 1584717182, 1821284002⟩ h47 (by decide)
  have h49 := square x hx ⟨1799417200, 723713102, 1588934521, 359722910, 2101101327⟩ h48 (by decide)
  have h50 := square x hx ⟨371539486, 62294768, 1860889769, 846847542, 2106849632⟩ h49 (by decide)
  have h51 := square x hx ⟨821474070, 2087258735, 808408750, 1520086321, 1320058646⟩ h50 (by decide)
  have h52 := square x hx ⟨348508942, 1832425131, 28827569, 1091936934, 82480646⟩ h51 (by decide)
  have h53 := square x hx ⟨802900304, 21135233, 539979397, 1725690121, 239788291⟩ h52 (by decide)
  have h54 := square x hx ⟨21243391, 368362142, 1122918390, 1502617885, 1076601672⟩ h53 (by decide)
  have h55 := square x hx ⟨632661391, 1705851469, 1708955509, 1698888524, 849495717⟩ h54 (by decide)
  have h56 := square x hx ⟨1471061027, 888956169, 159726875, 962643274, 1231133856⟩ h55 (by decide)
  have h57 := square x hx ⟨20866781, 1929480937, 830419632, 182480862, 298193257⟩ h56 (by decide)
  have h58 := square x hx ⟨2092121249, 1573235675, 578472011, 1153171214, 526169250⟩ h57 (by decide)
  have h59 := square x hx ⟨176867370, 1248797266, 787419509, 317541636, 480345568⟩ h58 (by decide)
  have h60 := square x hx ⟨70551965, 593827865, 561230049, 498851570, 448826780⟩ h59 (by decide)
  have h61 := square x hx ⟨1488400440, 2041756819, 577967769, 2024208286, 1573654735⟩ h60 (by decide)
  have h62 := square x hx ⟨6904711, 143867748, 1735085756, 2059304456, 1083810662⟩ h61 (by decide)
  exact separate x hx ⟨912288033, 1247353118, 84641672, 69890101, 236138597⟩
    ⟨116483170, 1555761786, 1491185694, 2129981534, 59203408⟩
    h62 h32 (by decide) (by decide)


end Certificate
open Certificate

private theorem exponent_identity : (2:ℕ)^62 + 1 = 2^32 + p^2 := by
  have h : (2:ℕ)^31 = p + 1 := by norm_num
  rw [show 62 = 31*2 by decide, show 32 = 31+1 by decide, pow_mul, pow_succ 2 31, h]
  ring

private theorem no_small_root {K : Type} [Field K] [CharP K p]
    (x : K) (hx : x^5 = x+6) (size : Nat.card K = p ∨ Nat.card K = p^2) : False := by
  have hn : Nat.card K ≠ 0 := by
    rcases size with h|h
    · exact h ▸ prime_p.ne_zero
    · rw [h]; exact pow_ne_zero _ prime_p.ne_zero
  letI : Finite K := Nat.finite_of_card_ne_zero hn
  letI := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at size
  have he : x^(p^2 : ℕ) = x := by
    rcases size with h|h
    · rw [← h]; exact FiniteField.pow_card_pow 2 x
    · rw [← h]; exact FiniteField.pow_card x
  apply Certificate.powers x hx
  by_cases hz : x = 0
  · rw [hz, zero_pow (by positivity), zero_pow (by positivity)]
  apply mul_right_cancel₀ hz
  rw [← pow_succ, exponent_identity, pow_add, he]

theorem quintic_irreducible : Irreducible quintic := by
  have hn : quintic ≠ 0 := fun h => by simpa [h] using degree_f
  have hu : ¬ IsUnit quintic := fun h => by
    have e := natDegree_eq_zero_of_isUnit h
    rw [degree_f] at e
    contradiction
  apply (Polynomial.irreducible_iff_lt_natDegree_lt hn hu).mpr
  intro q mq size dvd
  rw [Finset.mem_Ioc, degree_f] at size
  have nu : ¬ IsUnit q := fun h => size.1.ne' (natDegree_eq_zero_of_isUnit h)
  obtain ⟨r,hr,dr⟩ := WfDvdMonoid.exists_irreducible_factor nu mq.ne_zero
  have lr := natDegree_le_of_dvd dr mq.ne_zero
  have pr := hr.natDegree_pos
  have small : r.natDegree = 1 ∨ r.natDegree = 2 := by omega
  letI : Fact (Irreducible r) := ⟨hr⟩
  letI : CharP (AdjoinRoot r) p :=
    charP_of_injective_algebraMap (algebraMap M (AdjoinRoot r)).injective p
  have root : aeval (AdjoinRoot.root r) quintic = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact dr.trans dvd
  simp only [quintic, map_sub, map_pow, aeval_X, map_ofNat] at root
  apply no_small_root (AdjoinRoot.root r) (by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp root))
  rw [quotient_card hr.ne_zero, Nat.card_eq_fintype_card, ZMod.card]
  rcases small with h|h
  · exact Or.inl (by rw [h, pow_one])
  · exact Or.inr (by rw [h])

instance quinticFact : Fact (Irreducible quintic) := ⟨quintic_irreducible⟩

theorem field_tower : Irreducible (quadratic F) ∧ Nat.card G = p^10 :=
  tower quintic_irreducible


#print axioms prime_p
#print axioms quintic_irreducible
#print axioms field_tower

end SolmathFields.Ext
