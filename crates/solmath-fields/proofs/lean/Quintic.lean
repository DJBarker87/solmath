import Common
import Inv
import Bytes
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination

/-! # Correctness of `solmath_fields::quintic` over `F5 = M31[X] / (X^5 - X - 6)`

Proves that `X^5 - X - 6` is irreducible over `F = ZMod (2^31 - 1)` (so `F5` is a field
of cardinality `p^5`) and that the translated Rust operations in `src/quintic.rs` compute
the corresponding field operations on canonical representatives.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace SolmathFields.Correct
open Aeneas Aeneas.Std Aeneas.Std.Result Polynomial

/-! ## Field tower: `F5 = F[X] / (X^5 - X - 6)` -/

/-- Defining polynomial of the degree-5 extension over `M31`. -/
noncomputable def quinticPoly : F[X] := X ^ 5 - X - C 6

/-- The degree-5 extension `F5 = F[X] / (X^5 - X - 6)`. -/
abbrev F5 := AdjoinRoot quinticPoly

theorem quotient_card {K : Type} [Field K] {f : K[X]} (hf : f ≠ 0) :
    Nat.card (AdjoinRoot f) = Nat.card K ^ f.natDegree := by
  let _ := Module.Finite.of_basis (AdjoinRoot.powerBasis hf).basis
  rw [Module.natCard_eq_pow_finrank (K := K), (AdjoinRoot.powerBasis hf).finrank,
    AdjoinRoot.powerBasis_dim]

theorem degree_f5 : quinticPoly.natDegree = 5 := by
  rw [quinticPoly, natDegree_sub_C, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X, natDegree_X_pow]
  decide

theorem card_f5 : Nat.card F5 = p ^ 5 := by
  have hn : quinticPoly ≠ 0 := fun h => by simpa [h] using degree_f5
  have cardM (n : ℕ) [NeZero n] : Nat.card (ZMod n) = n :=
    Nat.card_eq_fintype_card.trans (ZMod.card n)
  exact (quotient_card hn).trans (congrArg₂ (fun a b : ℕ => a ^ b) (cardM p) degree_f5)

/-! ### Irreducibility certificate for `X^5 - X - 6` -/

private structure Vec5 where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq

private def vec5Mul (u v : Vec5) : Vec5 :=
  let s := u.b * v.e + u.c * v.d + u.d * v.c + u.e * v.b
  let t := u.c * v.e + u.d * v.d + u.e * v.c
  let r := u.d * v.e + u.e * v.d
  let q := u.e * v.e
  ⟨(u.a * v.a + 6 * s) % p,
   (u.a * v.b + u.b * v.a + s + 6 * t) % p,
   (u.a * v.c + u.b * v.b + u.c * v.a + t + 6 * r) % p,
   (u.a * v.d + u.b * v.c + u.c * v.b + u.d * v.a + r + 6 * q) % p,
   (u.a * v.e + u.b * v.d + u.c * v.c + u.d * v.b + u.e * v.a + q) % p⟩

private def vec5Val {K : Type} [Field K] (x : K) (v : Vec5) : K :=
  v.a + v.b * x + v.c * x ^ 2 + v.d * x ^ 3 + v.e * x ^ 4

private def vec5Inc (v : Vec5) : Vec5 := { v with a := v.a + 1 }

private theorem vec5_increase {K : Type} [Field K] (x : K) (v : Vec5) :
    vec5Val x (vec5Inc v) = vec5Val x v + 1 := by
  simp only [vec5Val, vec5Inc, Nat.cast_add, Nat.cast_one]
  ring

private def vec5Indet : Vec5 := ⟨0, 1, 0, 0, 0⟩

private theorem vec5_start {K : Type} [Field K] (x : K) :
    x ^ (2 ^ (0 : ℕ) : ℕ) = vec5Val x vec5Indet := by
  simp [vec5Val, vec5Indet]

private theorem vec5_product {K : Type} [Field K] [CharP K p] (x : K) (hx : x ^ 5 = x + 6)
    (u v : Vec5) : vec5Val x (vec5Mul u v) = vec5Val x u * vec5Val x v := by
  simp only [vec5Mul, vec5Val, ← CharP.cast_eq_mod K p, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  symm
  calc
    _ = (u.a : K) * v.a + ((u.a : K) * v.b + (u.b : K) * v.a) * x +
        ((u.a : K) * v.c + (u.b : K) * v.b + (u.c : K) * v.a) * x ^ 2 +
        ((u.a : K) * v.d + (u.b : K) * v.c + (u.c : K) * v.b + (u.d : K) * v.a) * x ^ 3 +
        ((u.a : K) * v.e + (u.b : K) * v.d + (u.c : K) * v.c + (u.d : K) * v.b + (u.e : K) * v.a) * x ^ 4 +
        x ^ 5 * (((u.b : K) * v.e + (u.c : K) * v.d + (u.d : K) * v.c + (u.e : K) * v.b) +
          ((u.c : K) * v.e + (u.d : K) * v.d + (u.e : K) * v.c) * x +
          ((u.d : K) * v.e + (u.e : K) * v.d) * x ^ 2 + (u.e : K) * v.e * x ^ 3) := by ring
    _ = _ := by rw [hx]; ring

private theorem vec5_square {K : Type} [Field K] [CharP K p] (x : K) (hx : x ^ 5 = x + 6)
    {n : ℕ} {u : Vec5} (v : Vec5) (prev : x ^ (2 ^ n : ℕ) = vec5Val x u)
    (cell : vec5Mul u u = v) : x ^ (2 ^ (n + 1) : ℕ) = vec5Val x v := by
  rw [pow_succ, pow_mul, prev, sq, ← cell, vec5_product x hx]

private theorem vec5_separate {K : Type} [Field K] [CharP K p] (x : K) (hx : x ^ 5 = x + 6)
    {u v : Vec5} (a c : Vec5)
    (left : x ^ (2 ^ 62 : ℕ) = vec5Val x u) (right : x ^ (2 ^ 32 : ℕ) = vec5Val x v)
    (lo : vec5Mul a v = c) (hi : vec5Mul a u = vec5Inc c) :
    x ^ (2 ^ 62 : ℕ) ≠ x ^ (2 ^ 32 : ℕ) := by
  intro eq
  have e : vec5Val x (vec5Inc c) = vec5Val x c := by
    rw [← hi, vec5_product x hx, ← left, eq, right, ← lo, vec5_product x hx]
  rw [vec5_increase] at e
  exact one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))

private theorem rootPowers {K : Type} [Field K] [CharP K p] (x : K) (hx : x ^ 5 = x + 6) :
    x ^ (2 ^ 31 : ℕ) = vec5Val x ⟨1479562402, 1051477782, 821439466, 1434984012, 274035591⟩ ∧
    x ^ (2 ^ 32 : ℕ) = vec5Val x ⟨1234839538, 1992581654, 1753685157, 802879846, 352792069⟩ ∧
    x ^ (2 ^ 62 : ℕ) = vec5Val x ⟨6904711, 143867748, 1735085756, 2059304456, 1083810662⟩ := by
  have h0 := vec5_start x
  have h1 := vec5_square x hx ⟨0, 0, 1, 0, 0⟩ h0 (by decide)
  have h2 := vec5_square x hx ⟨0, 0, 0, 0, 1⟩ h1 (by decide)
  have h3 := vec5_square x hx ⟨0, 0, 0, 6, 1⟩ h2 (by decide)
  have h4 := vec5_square x hx ⟨0, 216, 108, 18, 1⟩ h3 (by decide)
  have h5 := vec5_square x hx ⟨25920, 7560, 47412, 46698, 19441⟩ h4 (by decide)
  have h6 := vec5_square x hx ⟨1086793421, 1341721589, 253568908, 778669341, 44778131⟩ h5 (by decide)
  have h7 := vec5_square x hx ⟨1847675577, 414018861, 1147570392, 479845564, 1597538627⟩ h6 (by decide)
  have h8 := vec5_square x hx ⟨181813996, 1297326116, 2062239826, 148696452, 334701830⟩ h7 (by decide)
  have h9 := vec5_square x hx ⟨1139625706, 1440392939, 1698283243, 868193774, 1426094058⟩ h8 (by decide)
  have h10 := vec5_square x hx ⟨1543042259, 1660526762, 614873208, 1021809958, 1410174392⟩ h9 (by decide)
  have h11 := vec5_square x hx ⟨1687621767, 1551519130, 1225770975, 532419091, 1993304367⟩ h10 (by decide)
  have h12 := vec5_square x hx ⟨1885092831, 865871436, 886704937, 46978856, 211109537⟩ h11 (by decide)
  have h13 := vec5_square x hx ⟨469008949, 69609913, 1042223014, 1179870664, 1026987590⟩ h12 (by decide)
  have h14 := vec5_square x hx ⟨1790715818, 311963307, 618678984, 968147559, 2093727182⟩ h13 (by decide)
  have h15 := vec5_square x hx ⟨1651972671, 1038807354, 1848030804, 838667043, 1327217820⟩ h14 (by decide)
  have h16 := vec5_square x hx ⟨1935617890, 666941093, 1149745863, 397322665, 587577914⟩ h15 (by decide)
  have h17 := vec5_square x hx ⟨589967619, 802098985, 672561328, 484880770, 2109015189⟩ h16 (by decide)
  have h18 := vec5_square x hx ⟨381179345, 139242601, 1349059541, 367191906, 1785272857⟩ h17 (by decide)
  have h19 := vec5_square x hx ⟨506189394, 538453912, 2146536816, 1625069349, 1336521345⟩ h18 (by decide)
  have h20 := vec5_square x hx ⟨1194649621, 1862780511, 1052156133, 1666347275, 1356032791⟩ h19 (by decide)
  have h21 := vec5_square x hx ⟨1197726661, 989818077, 82489614, 813953998, 842625272⟩ h20 (by decide)
  have h22 := vec5_square x hx ⟨2035326751, 1403993776, 1981544284, 1869894856, 443014056⟩ h21 (by decide)
  have h23 := vec5_square x hx ⟨2118444851, 365675962, 86273937, 1871419373, 1942135978⟩ h22 (by decide)
  have h24 := vec5_square x hx ⟨1229275350, 259506500, 397120612, 1086012424, 1607586949⟩ h23 (by decide)
  have h25 := vec5_square x hx ⟨938356536, 1977896595, 1040866540, 1491733173, 919960810⟩ h24 (by decide)
  have h26 := vec5_square x hx ⟨490434662, 358749407, 1238119699, 1281046750, 2144947775⟩ h25 (by decide)
  have h27 := vec5_square x hx ⟨1665867237, 614677251, 1053512261, 366972185, 1352372726⟩ h26 (by decide)
  have h28 := vec5_square x hx ⟨1220691918, 1179304016, 2073633855, 1871361550, 835111557⟩ h27 (by decide)
  have h29 := vec5_square x hx ⟨1358145315, 1398533080, 412984112, 405388748, 1105566469⟩ h28 (by decide)
  have h30 := vec5_square x hx ⟨1184821840, 139113174, 1893621854, 980561702, 161895819⟩ h29 (by decide)
  have h31 := vec5_square x hx ⟨1479562402, 1051477782, 821439466, 1434984012, 274035591⟩ h30 (by decide)
  have h32 := vec5_square x hx ⟨1234839538, 1992581654, 1753685157, 802879846, 352792069⟩ h31 (by decide)
  have h33 := vec5_square x hx ⟨637217790, 1930058562, 13137481, 318982408, 1744154310⟩ h32 (by decide)
  have h34 := vec5_square x hx ⟨1847519935, 1014543147, 390587670, 1200843512, 1611876522⟩ h33 (by decide)
  have h35 := vec5_square x hx ⟨236724339, 619022238, 385561899, 771768657, 1600917959⟩ h34 (by decide)
  have h36 := vec5_square x hx ⟨2094329188, 1419484168, 905507436, 309009170, 1988256841⟩ h35 (by decide)
  have h37 := vec5_square x hx ⟨266510618, 58629382, 1971052034, 1680917744, 1009376983⟩ h36 (by decide)
  have h38 := vec5_square x hx ⟨1472438120, 1651317454, 1791186081, 738126039, 2051928174⟩ h37 (by decide)
  have h39 := vec5_square x hx ⟨1514197614, 1121980429, 1991080110, 1831280745, 649424379⟩ h38 (by decide)
  have h40 := vec5_square x hx ⟨573693500, 1662104359, 1190702646, 2022722971, 1379948007⟩ h39 (by decide)
  have h41 := vec5_square x hx ⟨1907753196, 601989922, 421142171, 1206150148, 1894727116⟩ h40 (by decide)
  have h42 := vec5_square x hx ⟨798752265, 1984604759, 1600118570, 532661542, 1387772456⟩ h41 (by decide)
  have h43 := vec5_square x hx ⟨1324170729, 74533728, 955408594, 575152812, 468284625⟩ h42 (by decide)
  have h44 := vec5_square x hx ⟨1295461084, 1892314383, 607814297, 1286931740, 1937669348⟩ h43 (by decide)
  have h45 := vec5_square x hx ⟨696321494, 1422194704, 1963838849, 966144014, 174669974⟩ h44 (by decide)
  have h46 := vec5_square x hx ⟨608929334, 2007844105, 980467693, 1055223704, 223278578⟩ h45 (by decide)
  have h47 := vec5_square x hx ⟨2004339800, 1776759678, 1815850177, 1665051897, 210586418⟩ h46 (by decide)
  have h48 := vec5_square x hx ⟨570581093, 1916078411, 293703100, 1584717182, 1821284002⟩ h47 (by decide)
  have h49 := vec5_square x hx ⟨1799417200, 723713102, 1588934521, 359722910, 2101101327⟩ h48 (by decide)
  have h50 := vec5_square x hx ⟨371539486, 62294768, 1860889769, 846847542, 2106849632⟩ h49 (by decide)
  have h51 := vec5_square x hx ⟨821474070, 2087258735, 808408750, 1520086321, 1320058646⟩ h50 (by decide)
  have h52 := vec5_square x hx ⟨348508942, 1832425131, 28827569, 1091936934, 82480646⟩ h51 (by decide)
  have h53 := vec5_square x hx ⟨802900304, 21135233, 539979397, 1725690121, 239788291⟩ h52 (by decide)
  have h54 := vec5_square x hx ⟨21243391, 368362142, 1122918390, 1502617885, 1076601672⟩ h53 (by decide)
  have h55 := vec5_square x hx ⟨632661391, 1705851469, 1708955509, 1698888524, 849495717⟩ h54 (by decide)
  have h56 := vec5_square x hx ⟨1471061027, 888956169, 159726875, 962643274, 1231133856⟩ h55 (by decide)
  have h57 := vec5_square x hx ⟨20866781, 1929480937, 830419632, 182480862, 298193257⟩ h56 (by decide)
  have h58 := vec5_square x hx ⟨2092121249, 1573235675, 578472011, 1153171214, 526169250⟩ h57 (by decide)
  have h59 := vec5_square x hx ⟨176867370, 1248797266, 787419509, 317541636, 480345568⟩ h58 (by decide)
  have h60 := vec5_square x hx ⟨70551965, 593827865, 561230049, 498851570, 448826780⟩ h59 (by decide)
  have h61 := vec5_square x hx ⟨1488400440, 2041756819, 577967769, 2024208286, 1573654735⟩ h60 (by decide)
  have h62 := vec5_square x hx ⟨6904711, 143867748, 1735085756, 2059304456, 1083810662⟩ h61 (by decide)
  exact ⟨h31, h32, h62⟩

private theorem exponent_identity : (2 : ℕ) ^ 62 + 1 = 2 ^ 32 + p ^ 2 := by
  have h : (2 : ℕ) ^ 31 = p + 1 := rfl
  rw [show 62 = 31 * 2 by decide, show 32 = 31 + 1 by decide, pow_mul, pow_succ 2 31, h]
  ring

private theorem no_small_root {K : Type} [Field K] [CharP K p]
    (x : K) (hx : x ^ 5 = x + 6) (size : Nat.card K = p ∨ Nat.card K = p ^ 2) : False := by
  have hn : Nat.card K ≠ 0 := by
    rcases size with h | h
    · exact h ▸ prime_p.ne_zero
    · rw [h]; exact pow_ne_zero _ prime_p.ne_zero
  let _ : Finite K := Nat.finite_of_card_ne_zero hn
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at size
  have he : x ^ (p ^ 2 : ℕ) = x := by
    rcases size with h | h
    · rw [← h]; exact FiniteField.pow_card_pow 2 x
    · rw [← h]; exact FiniteField.pow_card x
  obtain ⟨_, h32, h62⟩ := rootPowers x hx
  have hne := vec5_separate x hx
    ⟨912288033, 1247353118, 84641672, 69890101, 236138597⟩
    ⟨116483170, 1555761786, 1491185694, 2129981534, 59203408⟩
    h62 h32 (by decide) (by decide)
  apply hne
  by_cases hz : x = 0
  · rw [hz, zero_pow (by positivity), zero_pow (by positivity)]
  apply mul_right_cancel₀ hz
  rw [← pow_succ, exponent_identity, pow_add, he]

/-- `X^5 - X - 6` is irreducible over `M31`. -/
theorem quintic_irreducible : Irreducible quinticPoly := by
  have hn : quinticPoly ≠ 0 := fun h => by simpa [h] using degree_f5
  have hu : ¬ IsUnit quinticPoly := fun h => by
    have e := natDegree_eq_zero_of_isUnit h
    rw [degree_f5] at e
    contradiction
  apply (Polynomial.irreducible_iff_lt_natDegree_lt hn hu).mpr
  intro q mq size dvd
  rw [Finset.mem_Ioc, degree_f5] at size
  have nu : ¬ IsUnit q := fun h => size.1.ne' (natDegree_eq_zero_of_isUnit h)
  obtain ⟨r, hr, dr⟩ := WfDvdMonoid.exists_irreducible_factor nu mq.ne_zero
  have lr := natDegree_le_of_dvd dr mq.ne_zero
  have pr := hr.natDegree_pos
  have small : r.natDegree = 1 ∨ r.natDegree = 2 := by omega
  let _ : Fact (Irreducible r) := ⟨hr⟩
  let _ : CharP (AdjoinRoot r) p :=
    charP_of_injective_algebraMap (algebraMap F (AdjoinRoot r)).injective p
  have root : aeval (AdjoinRoot.root r) quinticPoly = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact dr.trans dvd
  simp only [quinticPoly, map_sub, map_pow, aeval_X, map_ofNat] at root
  apply no_small_root (AdjoinRoot.root r) (by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp root))
  rw [quotient_card hr.ne_zero, Nat.card_eq_fintype_card, ZMod.card]
  rcases small with h | h
  · exact Or.inl (by rw [h, pow_one])
  · exact Or.inr (by rw [h])

instance instFactIrredQuintic : Fact (Irreducible quinticPoly) := ⟨quintic_irreducible⟩

instance instCharPF5 : CharP F5 p :=
  charP_of_injective_algebraMap (algebraMap F F5).injective p

/-- `xF5`, the class of `X` in `F5 = F[X] / (X^5 - X - 6)`. -/
noncomputable def xF5 : F5 := AdjoinRoot.root quinticPoly

theorem root5 : xF5 ^ 5 = xF5 + 6 := by
  have h : aeval xF5 quinticPoly = 0 := by
    unfold xF5; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  have e : ∀ t : F5, aeval t quinticPoly = t ^ 5 - t - 6 := by
    intro t; simp only [quinticPoly, map_sub, map_pow, aeval_X, map_ofNat]
  rw [e] at h
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp h)

/-! ## Representation of `Quintic` and basis -/

/-- Build a 5-element array literal. -/
def five {α : Type} (a b c d e : α) : Array α 5#usize :=
  Array.make 5#usize [a, b, c, d, e]

/-- Limb `i` of a 5-element array. -/
def q5Limb {α : Type} [Inhabited α] (x : Array α 5#usize) (i : ℕ) : α :=
  x.val[i]?.getD default

theorem expand_five {α : Type} [Inhabited α] (x : Array α 5#usize) :
    five (q5Limb x 0) (q5Limb x 1) (q5Limb x 2) (q5Limb x 3) (q5Limb x 4) = x := by
  apply Aeneas.Std.Array.ext
  have h : x.val.length = 5 := x.property
  simp only [five, Array.make_val, q5Limb]
  generalize x.val = l at h ⊢
  match l with
  | [a, b, c, d, e] => rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at h

theorem q5_idx0 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 0#usize = Result.ok (q5Limb x 0) := by
  rw [← expand_five x]; rfl

theorem q5_idx1 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 1#usize = Result.ok (q5Limb x 1) := by
  rw [← expand_five x]; rfl

theorem q5_idx2 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 2#usize = Result.ok (q5Limb x 2) := by
  rw [← expand_five x]; rfl

theorem q5_idx3 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 3#usize = Result.ok (q5Limb x 3) := by
  rw [← expand_five x]; rfl

theorem q5_idx4 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 4#usize = Result.ok (q5Limb x 4) := by
  rw [← expand_five x]; rfl

theorem q5_read_at {α : Type} [Inhabited α] (x : Array α 5#usize) (i : Usize) (h : i.val < 5) :
    Array.index_usize x i = Result.ok (q5Limb x i.val) := by
  have hi : i.val < x.val.length := by rw [x.property]; exact h
  simp [Array.index_usize, q5Limb, List.getElem?_eq_getElem hi]

theorem q5_write_at {α : Type} (x : Array α 5#usize) (i : Usize) (a : α) (h : i.val < 5) :
    Array.update x i a = Result.ok (Aeneas.Std.Array.set x i a) := by
  have hi : i.val < x.val.length := by rw [x.property]; exact h
  simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hi]

theorem q5_write_all (a b c d e : U32) :
    Aeneas.Std.Array.set (Aeneas.Std.Array.set (Aeneas.Std.Array.set
      (Aeneas.Std.Array.set (Aeneas.Std.Array.set (Array.repeat 5#usize 0#u32)
        0#usize a) 1#usize b) 2#usize c) 3#usize d) 4#usize e =
      five a b c d e := by
  apply Aeneas.Std.Array.ext
  simp only [Aeneas.Std.Array.set_val_eq, Array.repeat_val, UScalar.ofNatCore_val_eq,
    five, Array.make_val]
  rfl

/-- Canonical limb predicate for `M31` / `U32`. -/
def CanonM31 (x : U32) : Prop := x.val < p

/-- Value of a `U32` limb in `F = ZMod p`. -/
def absM31 (x : U32) : F := x.val

/-- All five limbs of a `Quintic` are canonical (`< p`). -/
def Canon5 (x : quintic.Quintic) : Prop :=
  CanonM31 (q5Limb x 0) ∧ CanonM31 (q5Limb x 1) ∧ CanonM31 (q5Limb x 2) ∧
  CanonM31 (q5Limb x 3) ∧ CanonM31 (q5Limb x 4)

theorem canon5_forall (x : quintic.Quintic) :
    Canon5 x ↔ ∀ i < 5, (q5Limb x i).val < p := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩ i hi
    interval_cases i <;> assumption
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩

/-- Polynomial evaluation on the power basis `1, X, X^2, X^3, X^4`. -/
noncomputable def eval5 (a b c d e : F) : F5 :=
  let j := algebraMap F F5
  j a + j b * xF5 + j c * xF5 ^ 2 + j d * xF5 ^ 3 + j e * xF5 ^ 4

/-- Value of a `Quintic` in `F5 = F[X] / (X^5 - X - 6)`. -/
noncomputable def absF5 (x : quintic.Quintic) : F5 :=
  eval5 (absM31 (q5Limb x 0)) (absM31 (q5Limb x 1)) (absM31 (q5Limb x 2))
    (absM31 (q5Limb x 3)) (absM31 (q5Limb x 4))

theorem abs_five (a b c d e : U32) :
    absF5 (five a b c d e) = eval5 (absM31 a) (absM31 b) (absM31 c) (absM31 d) (absM31 e) := rfl

theorem eval5_add (a b c d e f g h i j : F) :
    eval5 (a + f) (b + g) (c + h) (d + i) (e + j) = eval5 a b c d e + eval5 f g h i j := by
  simp only [eval5, map_add]; ring

theorem eval5_sub (a b c d e f g h i j : F) :
    eval5 (a - f) (b - g) (c - h) (d - i) (e - j) = eval5 a b c d e - eval5 f g h i j := by
  simp only [eval5, map_sub]; ring

theorem eval5_neg (a b c d e : F) :
    eval5 (-a) (-b) (-c) (-d) (-e) = -eval5 a b c d e := by
  simp only [eval5, map_neg]; ring

theorem eval5_mul (a b c d e f g h i j : F) :
    let s := b * j + c * i + d * h + e * g
    let t := c * j + d * i + e * h
    let u := d * j + e * i
    let v := e * j
    eval5 (a * f + 6 * s) (a * g + b * f + s + 6 * t) (a * h + b * g + c * f + t + 6 * u)
      (a * i + b * h + c * g + d * f + u + 6 * v) (a * j + b * i + c * h + d * g + e * f + v) =
      eval5 a b c d e * eval5 f g h i j := by
  simp only [eval5, map_add, map_mul, map_ofNat]
  generalize hx : xF5 = x
  have eq := root5
  rw [hx] at eq
  let l := algebraMap F F5
  linear_combination -(l b * l j + l c * l i + l d * l h + l e * l g +
    (l c * l j + l d * l i + l e * l h) * x +
    (l d * l j + l e * l i) * x ^ 2 + l e * l j * x ^ 3) * eq

/-- Coordinate equivalence `F5 ≃ (Fin 5 → F)` via the power basis. -/
noncomputable def quinticBasis : F5 ≃ (Fin 5 → F) :=
  let b := AdjoinRoot.powerBasis quintic_irreducible.ne_zero
  let hd : b.dim = 5 := (AdjoinRoot.powerBasis_dim quintic_irreducible.ne_zero).trans degree_f5
  b.basis.equivFun.toEquiv.trans (Equiv.arrowCongr (finCongr hd) (Equiv.refl F))

theorem basis5 (x : Fin 5 → F) :
    quinticBasis.symm x = eval5 (x 0) (x 1) (x 2) (x 3) (x 4) := by
  let b := AdjoinRoot.powerBasis quintic_irreducible.ne_zero
  have hd : b.dim = 5 := (AdjoinRoot.powerBasis_dim quintic_irreducible.ne_zero).trans degree_f5
  change b.basis.equivFun.symm (fun i => x (finCongr hd i)) = _
  rw [Module.Basis.equivFun_symm_apply, ← (finCongr hd).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  have hterm : ∀ i : Fin 5,
      x i • b.basis ((finCongr hd).symm i) = algebraMap F F5 (x i) * xF5 ^ i.val := by
    intro i
    rw [PowerBasis.basis_eq_pow, Algebra.smul_def]
    rfl
  simp_rw [hterm]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one,
    Nat.reduceAdd, pow_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  unfold eval5
  simp only [← add_assoc]
  rfl

theorem quintic_coords (x : quintic.Quintic) :
    quinticBasis (absF5 x) = fun i => absM31 (q5Limb x i.val) := by
  apply quinticBasis.symm.injective
  rw [Equiv.symm_apply_apply, basis5]
  rfl

theorem constant_coord (a b c d e : F) :
    quinticBasis (eval5 a b c d e) 0 = a := by
  let v : Fin 5 → F := ![a, b, c, d, e]
  have h : quinticBasis.symm v = eval5 a b c d e := basis5 v
  rw [← h, Equiv.apply_symm_apply]
  rfl

theorem base_coord (a : F) : quinticBasis (algebraMap F F5 a) 0 = a := by
  have h := constant_coord a 0 0 0 0
  simpa only [eval5, map_zero, zero_mul, add_zero] using h

/-! ## Machine arithmetic and reduction helpers -/

theorem bind_lift {α β : Type} (x : α) (f : α → Result β) :
    Aeneas.Std.bind (Aeneas.Std.lift x) f = f x := by
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]

theorem cn_add64 (a b : U64) : core.num.U64.wrapping_add a b = U64.wrapping_add a b := rfl
theorem cn_sub64 (a b : U64) : core.num.U64.wrapping_sub a b = U64.wrapping_sub a b := rfl
theorem cn_mul64 (a b : U64) : core.num.U64.wrapping_mul a b = U64.wrapping_mul a b := rfl
theorem cn_add_usize (a b : Usize) : core.num.Usize.wrapping_add a b = Usize.wrapping_add a b := rfl

theorem quintic_p32_val : quintic.P_U32.val = p := by
  unfold quintic.P_U32; rfl

theorem quintic_p64_val : quintic.P_U64.val = p := by
  unfold quintic.P_U64; rfl

theorem quintic_p64_eq : quintic.P_U64 = pU := by
  unfold quintic.P_U64; rfl

theorem u32_add_no_wrap (x y : U32) (h : x.val + y.val < 4294967296) :
    (U32.wrapping_add x y).val = x.val + y.val := by
  rw [U32.wrapping_add_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt h

theorem u32_sub_no_wrap (x y : U32) (h : y.val ≤ x.val) :
    (U32.wrapping_sub x y).val = x.val - y.val := by
  rw [U32.wrapping_sub_val_eq, UScalar.size_def]
  change (x.val + (4294967296 - y.val)) % 4294967296 = x.val - y.val
  have hx := u32_lt x; have hy := u32_lt y
  rw [show x.val + (4294967296 - y.val) = (x.val - y.val) + 4294967296 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem next_val (i n : Usize) (h : i < n) :
    (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  rw [Usize.wrapping_add_val_eq, UScalar.size_def, UScalar.ofNatCore_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.hBounds)

/-- Pure single Mersenne fold `(x & P) + (x >> 31)` (kept for auxiliary residue proofs). -/
def mersenneFold (n : ℕ) : ℕ := n % 2147483648 + n / 2147483648

theorem mersenneFold_residue (n : ℕ) : (mersenneFold n : F) = (n : F) := by
  have he := Nat.mod_add_div n 2147483648
  have hc := congrArg (fun k : ℕ => (k : F)) he
  have hb : ((2147483648 : ℕ) : F) = 1 := by
    change ((p + 1 : ℕ) : ZMod p) = 1
    rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
  simpa only [mersenneFold, Nat.cast_add, Nat.cast_mul, hb, one_mul] using hc

theorem mersenneFold_u64_bound (n : ℕ) (hn : n < 18446744073709551616) :
    mersenneFold n ≤ 10737418238 := by
  have hr := Nat.mod_lt n (by decide : 0 < 2147483648)
  unfold mersenneFold; omega

def fold64 (x : U64) : U64 := umod x quintic.P_U64

theorem rem_p_eq (x : U64) : (x % quintic.P_U64 : Result U64) = Result.ok (fold64 x) :=
  rem_eq x quintic.P_U64 (by rw [quintic_p64_val]; decide)

theorem fold_eq (x : U64) : quintic.fold_m31 x = Result.ok (fold64 x) := by
  unfold quintic.fold_m31; exact rem_p_eq x

theorem fold_val (x : U64) : (fold64 x).val = x.val % p := by
  unfold fold64; rw [umod_val, quintic_p64_val]

theorem fold_lt_p (x : U64) : (fold64 x).val < p := by
  rw [fold_val]; exact Nat.mod_lt _ (by decide)

theorem fold_residue (x : U64) : ((fold64 x).val : F) = (x.val : F) := by
  rw [fold_val, cast_mod]

/-- **`fold_m31`** preserves residue modulo `p` and maps any `u64` into `[0, p - 1] ⊆ [0, 10737418238]`. -/
theorem fold_m31_correct (x : U64) :
    ∃ y : U64, quintic.fold_m31 x = Result.ok y ∧ y.val ≤ 10737418238 ∧ (y.val : F) = x.val := by
  refine ⟨fold64 x, fold_eq x, ?_, fold_residue x⟩
  have h := fold_lt_p x; unfold p at h; omega

/-- **`fold_m31`** reduces any `u64` to its canonical residue strictly below `p`. -/
theorem fold_m31_canonical (x : U64) :
    ∃ y : U64, quintic.fold_m31 x = Result.ok y ∧ y.val < p ∧ (y.val : F) = x.val :=
  ⟨fold64 x, fold_eq x, fold_lt_p x, fold_residue x⟩

/-- **`red1`** reduces any `u64` to its canonical residue modulo `p`. -/
theorem red1_correct (x : U64) :
    ∃ z : U32, quintic.red1 x = Result.ok z ∧ CanonM31 z ∧ absM31 z = (x.val : F) := by
  unfold quintic.red1
  rw [quintic_p64_eq]
  obtain ⟨r, hr, hv⟩ := modp x
  have hb : r.val < p := by rw [hv]; exact Nat.mod_lt _ (by decide)
  rw [hr, bind_ok]
  refine ⟨UScalar.cast .U32 r, rfl, ?_, ?_⟩
  · unfold CanonM31; rw [cast32 (lt_trans hb (by decide))]; exact hb
  · unfold absM31; rw [cast32 (lt_trans hb (by decide)), hv, cast_mod]

/-- **`red_u64`** reduces any `u64` to its canonical residue modulo `p`. -/
theorem red_u64_correct (x : U64) :
    ∃ z : U32, quintic.red_u64 x = Result.ok z ∧ CanonM31 z ∧ absM31 z = (x.val : F) := by
  unfold quintic.red_u64
  rw [quintic_p64_eq]
  obtain ⟨r, hr, hv⟩ := modp x
  have hb : r.val < p := by rw [hv]; exact Nat.mod_lt _ (by decide)
  rw [hr, bind_ok]
  refine ⟨UScalar.cast .U32 r, rfl, ?_, ?_⟩
  · unfold CanonM31; rw [cast32 (lt_trans hb (by decide))]; exact hb
  · unfold absM31; rw [cast32 (lt_trans hb (by decide)), hv, cast_mod]

/-! ### Bounded-residue accumulator predicate (`Fits5`) -/

def Fits5 (v : U64) (n : ℕ) (a : F) : Prop := v.val ≤ n ∧ (v.val : F) = a

abbrev cap5 : ℕ := 137438953408
abbrev lazyCap : ℕ := 18446744054382198786

abbrev wide5 (a b : U32) : U64 :=
  U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)

theorem canonical_limb_product_bound (a b : ℕ) (ha : a < p) (hb : b < p) :
    a * b ≤ 4611686009837453316 :=
  Nat.mul_le_mul (show a ≤ 2147483646 by unfold p at ha; omega)
    (show b ≤ 2147483646 by unfold p at hb; omega)

theorem u32_wide_product_no_wrap (x y : U32) : (wide5 x y).val = x.val * y.val := by
  have hx := u32_lt x; have hy := u32_lt y
  have hmul : x.val * y.val < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.mul_le_mul (show x.val ≤ 2 ^ 32 - 1 by omega) (show y.val ≤ 2 ^ 32 - 1 by omega)) (by decide)
  rw [wide5, mul64s (by rw [cast64, cast64]; exact hmul), cast64, cast64]

theorem product_fit {a b : U32} (ha : CanonM31 a) (hb : CanonM31 b) :
    Fits5 (wide5 a b) 4611686009837453316 (absM31 a * absM31 b) := by
  rw [Fits5, u32_wide_product_no_wrap, Nat.cast_mul]
  exact ⟨canonical_limb_product_bound _ _ ha hb, rfl⟩

theorem sum_fit {x y : U64} {n m : ℕ} {a b : F} (hx : Fits5 x n a) (hy : Fits5 y m b)
    (h : n + m < 18446744073709551616) :
    Fits5 (U64.wrapping_add x y) (n + m) (a + b) := by
  have hb := Nat.add_le_add hx.1 hy.1
  rw [Fits5, add64s (lt_of_le_of_lt hb h), Nat.cast_add, hx.2, hy.2]
  exact ⟨hb, rfl⟩

theorem self_add_fit {x : U64} {n : ℕ} {a : F} (hx : Fits5 x n a)
    (h : n + n < 18446744073709551616) :
    Fits5 (U64.wrapping_add x x) (n + n) (2 * a) := by
  have hs := sum_fit hx hx h
  rwa [two_mul]

theorem fold_fit_p {x : U64} {n : ℕ} {a : F} (hx : Fits5 x n a) :
    Fits5 (fold64 x) 2147483646 a := by
  have hlt := fold_lt_p x
  rw [Fits5, fold_residue, hx.2]
  exact ⟨by unfold p at hlt; omega, rfl⟩

theorem fold_fit {x : U64} {n : ℕ} {a : F} (hx : Fits5 x n a) :
    Fits5 (fold64 x) 10737418238 a :=
  ⟨le_trans (fold_fit_p hx).1 (by decide), (fold_fit_p hx).2⟩

theorem six_fit_p {x : U64} {a : F} (hx : Fits5 x 2147483646 a) :
    Fits5 (U64.wrapping_mul 6#u64 x) 12884901876 (6 * a) := by
  have h := hx.1
  have e : (6#u64).val = 6 := rfl
  rw [Fits5, mul64s (by rw [e]; omega), e, Nat.cast_mul, hx.2, Nat.cast_ofNat]
  exact ⟨by omega, rfl⟩

theorem six_fit {x : U64} {a : F} (hx : Fits5 x 10737418238 a) :
    Fits5 (U64.wrapping_mul 6#u64 x) 64424509428 (6 * a) := by
  have h := hx.1
  have e : (6#u64).val = 6 := rfl
  rw [Fits5, mul64s (by rw [e]; omega), e, Nat.cast_mul, hx.2, Nat.cast_ofNat]
  exact ⟨by omega, rfl⟩

theorem twice_fit {x : U64} {a : F} {n : ℕ} (hx : Fits5 x n a)
    (bound : 2 * n < 18446744073709551616) :
    Fits5 (U64.wrapping_mul 2#u64 x) (2 * n) (2 * a) := by
  have h := hx.1
  have e : (2#u64).val = 2 := rfl
  rw [Fits5, mul64s (by rw [e]; omega), e, Nat.cast_mul, hx.2, Nat.cast_ofNat]
  exact ⟨by omega, rfl⟩

theorem limb_fit {x : U32} (h : CanonM31 x) :
    Fits5 (UScalar.cast .U64 x) 2147483646 (absM31 x) := by
  rw [Fits5, cast64]
  exact ⟨by unfold CanonM31 p at h; omega, rfl⟩

theorem widen5 {x : U64} {a : F} {n : ℕ} (hx : Fits5 x n a) (h : n ≤ cap5) :
    Fits5 x cap5 a := ⟨le_trans hx.1 h, hx.2⟩

theorem widen_lazy {x : U64} {a : F} {n : ℕ} (hx : Fits5 x n a) (h : n ≤ lazyCap) :
    Fits5 x lazyCap a := ⟨le_trans hx.1 h, hx.2⟩

theorem reduce_fit {x : U64} {a : F} {n : ℕ} (hx : Fits5 x n a) :
    ∃ z, quintic.red1 x = Result.ok z ∧ CanonM31 z ∧ absM31 z = a := by
  obtain ⟨z, e, c, r⟩ := red1_correct x
  exact ⟨z, e, c, r.trans hx.2⟩

/-- Raw 5-limb delayed-reduction product bound (`≤ 64 * p`). -/
def Raw5 (x : Array U64 5#usize) (a : F5) : Prop :=
  ∃ b c d e f : F, Fits5 (q5Limb x 0) cap5 b ∧ Fits5 (q5Limb x 1) cap5 c ∧
    Fits5 (q5Limb x 2) cap5 d ∧ Fits5 (q5Limb x 3) cap5 e ∧ Fits5 (q5Limb x 4) cap5 f ∧
    eval5 b c d e f = a

/-- Lazy 5-limb product bound (`≤ 4*(p-1)^2 + 7*(p-1)`). -/
def Lazy5 (x : Array U64 5#usize) (a : F5) : Prop :=
  ∃ b c d e f : F, Fits5 (q5Limb x 0) lazyCap b ∧ Fits5 (q5Limb x 1) lazyCap c ∧
    Fits5 (q5Limb x 2) lazyCap d ∧ Fits5 (q5Limb x 3) lazyCap e ∧ Fits5 (q5Limb x 4) lazyCap f ∧
    eval5 b c d e f = a

/-! ## Constants and constructors -/

theorem quintic_zero_correct : Canon5 quintic.Quintic.ZERO ∧ absF5 quintic.Quintic.ZERO = 0 := by
  rw [quintic.Quintic.ZERO]
  refine ⟨by unfold Canon5 CanonM31 q5Limb; decide, ?_⟩
  change eval5 (absM31 0#u32) (absM31 0#u32) (absM31 0#u32) (absM31 0#u32) (absM31 0#u32) = 0
  simp [eval5, absM31]

theorem quintic_one_correct : Canon5 quintic.Quintic.ONE ∧ absF5 quintic.Quintic.ONE = 1 := by
  rw [quintic.Quintic.ONE]
  refine ⟨by unfold Canon5 CanonM31 q5Limb; decide, ?_⟩
  change eval5 (absM31 1#u32) (absM31 0#u32) (absM31 0#u32) (absM31 0#u32) (absM31 0#u32) = 1
  simp [eval5, absM31]

theorem quintic_x_correct : Canon5 quintic.Quintic.X ∧ absF5 quintic.Quintic.X = xF5 := by
  rw [quintic.Quintic.X]
  refine ⟨by unfold Canon5 CanonM31 q5Limb; decide, ?_⟩
  change eval5 (absM31 0#u32) (absM31 1#u32) (absM31 0#u32) (absM31 0#u32) (absM31 0#u32) = xF5
  simp [eval5, absM31]

theorem quintic_from_m31_correct (v : m31.M31) :
    ∃ r, quintic.Quintic.from_m31 v = Result.ok r ∧
      absF5 r = algebraMap F F5 (absM31 v) ∧ (CanonM31 v → Canon5 r) := by
  refine ⟨five v 0#u32 0#u32 0#u32 0#u32, rfl, ?_, ?_⟩
  · rw [abs_five]
    simp [eval5, absM31]
  · intro hv
    have hz : CanonM31 0#u32 := by unfold CanonM31; decide
    exact ⟨hv, hz, hz, hz, hz⟩

theorem quintic_to_limbs_correct (x : quintic.Quintic) :
    quintic.Quintic.to_limbs x = Result.ok x := rfl

instance instDecidableCanon5 (limbs : Array U32 5#usize) : Decidable (Canon5 limbs) := by
  unfold Canon5 CanonM31; infer_instance

theorem quintic_from_limbs_correct (limbs : Array U32 5#usize) :
    quintic.Quintic.from_limbs limbs =
      Result.ok (if Canon5 limbs then some limbs else none) := by
  unfold quintic.Quintic.from_limbs
  simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, bind_ok]
  have hlt (u : U32) : (u < quintic.P_U32) ↔ CanonM31 u := by
    change u.val < quintic.P_U32.val ↔ u.val < p
    rw [quintic_p32_val]
  unfold Canon5
  by_cases h0 : q5Limb limbs 0 < quintic.P_U32
  · simp only [h0, ↓reduceIte]
    by_cases h1 : q5Limb limbs 1 < quintic.P_U32
    · simp only [h1, ↓reduceIte]
      by_cases h2 : q5Limb limbs 2 < quintic.P_U32
      · simp only [h2, ↓reduceIte]
        by_cases h3 : q5Limb limbs 3 < quintic.P_U32
        · simp only [h3, ↓reduceIte]
          by_cases h4 : q5Limb limbs 4 < quintic.P_U32
          · simp only [h4, ↓reduceIte, (hlt _).mp h0, (hlt _).mp h1, (hlt _).mp h2,
              (hlt _).mp h3, (hlt _).mp h4, and_self]
          · have nh4 : ¬ CanonM31 (q5Limb limbs 4) := fun h => h4 ((hlt _).mpr h)
            simp only [h4, ↓reduceIte, nh4, and_false]
        · have nh3 : ¬ CanonM31 (q5Limb limbs 3) := fun h => h3 ((hlt _).mpr h)
          simp only [h3, ↓reduceIte, nh3, false_and, and_false]
      · have nh2 : ¬ CanonM31 (q5Limb limbs 2) := fun h => h2 ((hlt _).mpr h)
        simp only [h2, ↓reduceIte, nh2, false_and, and_false]
    · have nh1 : ¬ CanonM31 (q5Limb limbs 1) := fun h => h1 ((hlt _).mpr h)
      simp only [h1, ↓reduceIte, nh1, false_and, and_false]
  · have nh0 : ¬ CanonM31 (q5Limb limbs 0) := fun h => h0 ((hlt _).mpr h)
    simp only [h0, ↓reduceIte, nh0, false_and]

/-! ## Coordinatewise linear operations: `add`, `sub`, `neg`, `double`, `add_m31`, `mul_m31` -/

private def plusM31 (a b : U32) : U32 :=
  UScalar.cast .U32
    (fold64 (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 a) (UScalar.cast .U64 b)) quintic.P_U64))

private def minusM31 (a b : U32) : U32 :=
  UScalar.cast .U32
    (fold64 (U64.wrapping_sub
      (U64.wrapping_add (U64.wrapping_shl (UScalar.cast .U64 a) 31#u32) quintic.P_U64)
      (UScalar.cast .U64 b)))

private def negM31 (a : U32) : U32 :=
  UScalar.cast .U32 (fold64 (U64.wrapping_sub quintic.P_U64 (UScalar.cast .U64 a)))

private theorem shl31_u32_val (a : U32) (ha : CanonM31 a) :
    (U64.wrapping_shl (UScalar.cast .U64 a) 31#u32).val = a.val * 2 ^ 31 := by
  have ha' : a.val < p := ha
  have hbv : (U64.wrapping_shl (UScalar.cast .U64 a) 31#u32).val =
      ((UScalar.cast .U64 a).val * 2 ^ 31) % 2 ^ 64 := by
    change ((UScalar.cast .U64 a).bv <<< (31 % 64)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rfl
  rw [hbv, cast64]
  exact Nat.mod_eq_of_lt (by unfold p at ha'; omega)

private theorem plusM31_ok (a b : U32) (ha : CanonM31 a) (hb : CanonM31 b) :
    CanonM31 (plusM31 a b) ∧ absM31 (plusM31 a b) = absM31 a + absM31 b := by
  unfold CanonM31 at *
  unfold plusM31 absM31
  set s := U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 a) (UScalar.cast .U64 b)) quintic.P_U64
  have hs : s.val = a.val + b.val + p := by
    have h1 : (U64.wrapping_add (UScalar.cast .U64 a) (UScalar.cast .U64 b)).val = a.val + b.val := by
      rw [add64s (by rw [cast64, cast64]; unfold p at *; omega), cast64, cast64]
    rw [add64s (by rw [h1, quintic_p64_val]; unfold p at *; omega), h1, quintic_p64_val]
  have hf := fold_lt_p s
  have hc : (UScalar.cast .U32 (fold64 s)).val = (fold64 s).val := cast32 (lt_trans hf (by decide))
  refine ⟨by rw [hc]; exact hf, ?_⟩
  rw [hc, fold_residue, hs, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero]

private theorem minusM31_ok (a b : U32) (ha : CanonM31 a) (hb : CanonM31 b) :
    CanonM31 (minusM31 a b) ∧ absM31 (minusM31 a b) = absM31 a - absM31 b := by
  have ha' : a.val < p := ha
  have hb' : b.val < p := hb
  unfold minusM31 absM31
  set sh := U64.wrapping_shl (UScalar.cast .U64 a) 31#u32
  have hsh : sh.val = a.val * 2 ^ 31 := shl31_u32_val a ha
  have hadd : (U64.wrapping_add sh quintic.P_U64).val = a.val * 2 ^ 31 + p := by
    rw [add64s (by rw [hsh, quintic_p64_val]; unfold p at *; omega), hsh, quintic_p64_val]
  set d := U64.wrapping_sub (U64.wrapping_add sh quintic.P_U64) (UScalar.cast .U64 b)
  have hle : b.val ≤ a.val * 2 ^ 31 + p := by omega
  have hd : d.val = a.val * 2 ^ 31 + p - b.val := by
    rw [sub64s (by rw [hadd, cast64]; exact hle), hadd, cast64]
  have hf := fold_lt_p d
  have hc : (UScalar.cast .U32 (fold64 d)).val = (fold64 d).val := cast32 (lt_trans hf (by decide))
  have h231 : ((2 ^ 31 : ℕ) : F) = 1 := by
    change ((p + 1 : ℕ) : ZMod p) = 1
    rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
  refine ⟨by unfold CanonM31; rw [hc]; exact hf, ?_⟩
  rw [hc, fold_residue, hd, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, h231, mul_one,
    ZMod.natCast_self, add_zero]

private theorem negM31_ok (a : U32) (ha : CanonM31 a) :
    CanonM31 (negM31 a) ∧ absM31 (negM31 a) = -absM31 a := by
  have ha' : a.val < p := ha
  unfold negM31 absM31
  set d := U64.wrapping_sub quintic.P_U64 (UScalar.cast .U64 a)
  have hd : d.val = p - a.val := by
    rw [sub64s (by rw [quintic_p64_val, cast64]; omega), quintic_p64_val, cast64]
  have hf := fold_lt_p d
  have hc : (UScalar.cast .U32 (fold64 d)).val = (fold64 d).val := cast32 (lt_trans hf (by decide))
  refine ⟨by unfold CanonM31; rw [hc]; exact hf, ?_⟩
  rw [hc, fold_residue, hd, Nat.cast_sub ha'.le, ZMod.natCast_self, zero_sub]

private theorem add_step (x y z : quintic.Quintic) (i j : Usize) (h : i.val < 5)
    (e : j.val = i.val + 1) :
    quintic.Quintic.add_loop x y z i = quintic.Quintic.add_loop x y
      (Aeneas.Std.Array.set z i (plusM31 (q5Limb x i.val) (q5Limb y i.val))) j := by
  have lt : i < 5#usize := h
  have eq : Usize.wrapping_add i 1#usize = j :=
    UScalar.val_eq_imp _ _ ((next_val i 5#usize lt).trans e.symm)
  unfold quintic.Quintic.add_loop
  rw [loop]
  simp only [quintic.Quintic.add_loop.body, lt, ↓reduceIte, q5_read_at _ _ h, bind_ok,
    bind_lift, cn_add64, cn_add_usize, rem_p_eq, q5_write_at _ _ _ h, eq, plusM31]

private theorem add_done (x y z : quintic.Quintic) :
    quintic.Quintic.add_loop x y z 5#usize = Result.ok z := by
  unfold quintic.Quintic.add_loop
  rw [loop]
  have h : ¬ (5#usize < 5#usize) := lt_irrefl _
  simp only [quintic.Quintic.add_loop.body, h, ↓reduceIte, bind_ok]

private theorem add_five (x y : quintic.Quintic) :
    quintic.Quintic.add x y = Result.ok (five
      (plusM31 (q5Limb x 0) (q5Limb y 0))
      (plusM31 (q5Limb x 1) (q5Limb y 1))
      (plusM31 (q5Limb x 2) (q5Limb y 2))
      (plusM31 (q5Limb x 3) (q5Limb y 3))
      (plusM31 (q5Limb x 4) (q5Limb y 4))) := by
  unfold quintic.Quintic.add
  dsimp only
  simp only [add_step _ _ _ 0#usize 1#usize (by simp) (by simp),
      add_step _ _ _ 1#usize 2#usize (by simp) (by simp),
      add_step _ _ _ 2#usize 3#usize (by simp) (by simp),
      add_step _ _ _ 3#usize 4#usize (by simp) (by simp),
      add_step _ _ _ 4#usize 5#usize (by simp) (by simp)]
  rw [add_done, bind_ok, q5_write_all]
  simp only [UScalar.ofNatCore_val_eq]

/-- **`Quintic::add`** computes addition in `F5 = F[X] / (X^5 - X - 6)`. -/
theorem quintic_add_correct (x y : quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ z, quintic.Quintic.add x y = Result.ok z ∧ Canon5 z ∧ absF5 z = absF5 x + absF5 y := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  obtain ⟨c0, e0⟩ := plusM31_ok _ _ x0 y0
  obtain ⟨c1, e1⟩ := plusM31_ok _ _ x1 y1
  obtain ⟨c2, e2⟩ := plusM31_ok _ _ x2 y2
  obtain ⟨c3, e3⟩ := plusM31_ok _ _ x3 y3
  obtain ⟨c4, e4⟩ := plusM31_ok _ _ x4 y4
  refine ⟨_, add_five x y, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  rw [abs_five, e0, e1, e2, e3, e4, eval5_add]
  rfl

private theorem sub_step (x y z : quintic.Quintic) (i j : Usize) (h : i.val < 5)
    (e : j.val = i.val + 1) :
    quintic.Quintic.sub_loop x y z i = quintic.Quintic.sub_loop x y
      (Aeneas.Std.Array.set z i (minusM31 (q5Limb x i.val) (q5Limb y i.val))) j := by
  have lt : i < 5#usize := h
  have eq : Usize.wrapping_add i 1#usize = j :=
    UScalar.val_eq_imp _ _ ((next_val i 5#usize lt).trans e.symm)
  unfold quintic.Quintic.sub_loop
  rw [loop]
  simp only [quintic.Quintic.sub_loop.body, lt, ↓reduceIte, q5_read_at _ _ h, bind_ok,
    bind_lift, cn_add64, cn_sub64, cn_add_usize, rem_p_eq, q5_write_at _ _ _ h, eq, minusM31]

private theorem sub_done (x y z : quintic.Quintic) :
    quintic.Quintic.sub_loop x y z 5#usize = Result.ok z := by
  unfold quintic.Quintic.sub_loop
  rw [loop]
  have h : ¬ (5#usize < 5#usize) := lt_irrefl _
  simp only [quintic.Quintic.sub_loop.body, h, ↓reduceIte, bind_ok]

private theorem sub_five (x y : quintic.Quintic) :
    quintic.Quintic.sub x y = Result.ok (five
      (minusM31 (q5Limb x 0) (q5Limb y 0))
      (minusM31 (q5Limb x 1) (q5Limb y 1))
      (minusM31 (q5Limb x 2) (q5Limb y 2))
      (minusM31 (q5Limb x 3) (q5Limb y 3))
      (minusM31 (q5Limb x 4) (q5Limb y 4))) := by
  unfold quintic.Quintic.sub
  dsimp only
  simp only [sub_step _ _ _ 0#usize 1#usize (by simp) (by simp),
      sub_step _ _ _ 1#usize 2#usize (by simp) (by simp),
      sub_step _ _ _ 2#usize 3#usize (by simp) (by simp),
      sub_step _ _ _ 3#usize 4#usize (by simp) (by simp),
      sub_step _ _ _ 4#usize 5#usize (by simp) (by simp)]
  rw [sub_done, bind_ok, q5_write_all]
  simp only [UScalar.ofNatCore_val_eq]

/-- **`Quintic::sub`** computes subtraction in `F5 = F[X] / (X^5 - X - 6)`. -/
theorem quintic_sub_correct (x y : quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ z, quintic.Quintic.sub x y = Result.ok z ∧ Canon5 z ∧ absF5 z = absF5 x - absF5 y := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  obtain ⟨c0, e0⟩ := minusM31_ok _ _ x0 y0
  obtain ⟨c1, e1⟩ := minusM31_ok _ _ x1 y1
  obtain ⟨c2, e2⟩ := minusM31_ok _ _ x2 y2
  obtain ⟨c3, e3⟩ := minusM31_ok _ _ x3 y3
  obtain ⟨c4, e4⟩ := minusM31_ok _ _ x4 y4
  refine ⟨_, sub_five x y, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  rw [abs_five, e0, e1, e2, e3, e4, eval5_sub]
  rfl

private theorem neg_step (x z : quintic.Quintic) (i j : Usize) (h : i.val < 5)
    (e : j.val = i.val + 1) :
    quintic.Quintic.neg_loop x z i = quintic.Quintic.neg_loop x
      (Aeneas.Std.Array.set z i (negM31 (q5Limb x i.val))) j := by
  have lt : i < 5#usize := h
  have eq : Usize.wrapping_add i 1#usize = j :=
    UScalar.val_eq_imp _ _ ((next_val i 5#usize lt).trans e.symm)
  unfold quintic.Quintic.neg_loop
  rw [loop]
  simp only [quintic.Quintic.neg_loop.body, lt, ↓reduceIte, q5_read_at _ _ h, bind_ok,
    bind_lift, cn_sub64, cn_add_usize, rem_p_eq, q5_write_at _ _ _ h, eq, negM31]

private theorem neg_done (x z : quintic.Quintic) :
    quintic.Quintic.neg_loop x z 5#usize = Result.ok z := by
  unfold quintic.Quintic.neg_loop
  rw [loop]
  have h : ¬ (5#usize < 5#usize) := lt_irrefl _
  simp only [quintic.Quintic.neg_loop.body, h, ↓reduceIte, bind_ok]

private theorem neg_five (x : quintic.Quintic) :
    quintic.Quintic.neg x = Result.ok (five
      (negM31 (q5Limb x 0))
      (negM31 (q5Limb x 1))
      (negM31 (q5Limb x 2))
      (negM31 (q5Limb x 3))
      (negM31 (q5Limb x 4))) := by
  unfold quintic.Quintic.neg
  dsimp only
  simp only [neg_step _ _ 0#usize 1#usize (by simp) (by simp),
      neg_step _ _ 1#usize 2#usize (by simp) (by simp),
      neg_step _ _ 2#usize 3#usize (by simp) (by simp),
      neg_step _ _ 3#usize 4#usize (by simp) (by simp),
      neg_step _ _ 4#usize 5#usize (by simp) (by simp)]
  rw [neg_done, bind_ok, q5_write_all]
  simp only [UScalar.ofNatCore_val_eq]

/-- **`Quintic::neg`** computes negation in `F5 = F[X] / (X^5 - X - 6)`. -/
theorem quintic_neg_correct (x : quintic.Quintic) (hx : Canon5 x) :
    ∃ z, quintic.Quintic.neg x = Result.ok z ∧ Canon5 z ∧ absF5 z = -absF5 x := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨c0, e0⟩ := negM31_ok _ x0
  obtain ⟨c1, e1⟩ := negM31_ok _ x1
  obtain ⟨c2, e2⟩ := negM31_ok _ x2
  obtain ⟨c3, e3⟩ := negM31_ok _ x3
  obtain ⟨c4, e4⟩ := negM31_ok _ x4
  refine ⟨_, neg_five x, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  rw [abs_five, e0, e1, e2, e3, e4, eval5_neg]
  rfl

/-- **`Quintic::double`** computes `2 * x` in `F5`. -/
theorem quintic_double_correct (x : quintic.Quintic) (hx : Canon5 x) :
    ∃ z, quintic.Quintic.double x = Result.ok z ∧ Canon5 z ∧ absF5 z = absF5 x + absF5 x :=
  quintic_add_correct x x hx hx

/-- **`Quintic::add_m31`** adds a base-field scalar to the constant term in `F5`. -/
theorem quintic_add_m31_correct (x : quintic.Quintic) (c : U32) (hx : Canon5 x) (hc : CanonM31 c) :
    ∃ z, quintic.Quintic.add_m31 x c = Result.ok z ∧ Canon5 z ∧
      absF5 z = absF5 x + algebraMap F F5 (absM31 c) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨c0, e0⟩ := plusM31_ok (q5Limb x 0) c x0 hc
  refine ⟨five (plusM31 (q5Limb x 0) c) (q5Limb x 1) (q5Limb x 2) (q5Limb x 3) (q5Limb x 4),
    ?_, ⟨c0, x1, x2, x3, x4⟩, ?_⟩
  · unfold quintic.Quintic.add_m31 plusM31
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, bind_ok, bind_lift,
      cn_add64, rem_p_eq, five]
  · rw [abs_five, e0]
    simp only [absF5, eval5, map_add]
    ring

/-- **`Quintic::mul_m31`** scales an element of `F5` by an element of `M31`. -/
theorem quintic_mul_m31_correct (x : quintic.Quintic) (y : m31.M31)
    (hx : Canon5 x) (hy : CanonM31 y) :
    ∃ z, quintic.Quintic.mul_m31 x y = Result.ok z ∧ Canon5 z ∧
      absF5 z = absF5 x * algebraMap F F5 (absM31 y) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨z0, e0, c0, r0⟩ := reduce_fit (product_fit x0 hy)
  obtain ⟨z1, e1, c1, r1⟩ := reduce_fit (product_fit x1 hy)
  obtain ⟨z2, e2, c2, r2⟩ := reduce_fit (product_fit x2 hy)
  obtain ⟨z3, e3, c3, r3⟩ := reduce_fit (product_fit x3 hy)
  obtain ⟨z4, e4, c4, r4⟩ := reduce_fit (product_fit x4 hy)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · simp only [wide5] at e0 e1 e2 e3 e4
    simp only [quintic.Quintic.mul_m31, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      bind_ok, bind_lift, cn_mul64, e0, e1, e2, e3, e4, five]
  · rw [abs_five, r0, r1, r2, r3, r4]
    simp only [absF5, eval5, map_mul]
    ring

/-! ## Multiplication, squaring, powers, and `Prepared` -/

theorem raw5_intro {a b c d e : F} {u v w x y : U64} {z : F5}
    (hu : Fits5 u cap5 a) (hv : Fits5 v cap5 b) (hw : Fits5 w cap5 c)
    (hx : Fits5 x cap5 d) (hy : Fits5 y cap5 e) (eq : eval5 a b c d e = z) :
    Raw5 (five u v w x y) z :=
  ⟨a, b, c, d, e, hu, hv, hw, hx, hy, eq⟩

theorem lazy5_intro {a b c d e : F} {u v w x y : U64} {z : F5}
    (hu : Fits5 u lazyCap a) (hv : Fits5 v lazyCap b) (hw : Fits5 w lazyCap c)
    (hx : Fits5 x lazyCap d) (hy : Fits5 y lazyCap e) (eq : eval5 a b c d e = z) :
    Lazy5 (five u v w x y) z :=
  ⟨a, b, c, d, e, hu, hv, hw, hx, hy, eq⟩

/-- **`Quintic::mul_raw`** computes an unreduced 5-limb product modulo `X^5 - X - 6` with each limb `≤ 64 * p`. -/
theorem quintic_mul_raw_correct (x y : quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ z, quintic.Quintic.mul_raw x y = Result.ok z ∧ Raw5 z (absF5 x * absF5 y) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  have c0 := fold_fit (product_fit x0 y0)
  have c1 := fold_fit (sum_fit (product_fit x0 y1) (product_fit x1 y0) (by decide))
  have c2 := fold_fit (sum_fit (sum_fit (product_fit x0 y2) (product_fit x1 y1) (by decide))
    (product_fit x2 y0) (by decide))
  have c3 := fold_fit (sum_fit (sum_fit (sum_fit (product_fit x0 y3) (product_fit x1 y2) (by decide))
    (product_fit x2 y1) (by decide)) (product_fit x3 y0) (by decide))
  have c4 := fold_fit (sum_fit (fold_fit (sum_fit (sum_fit (sum_fit (product_fit x0 y4)
    (product_fit x1 y3) (by decide)) (product_fit x2 y2) (by decide))
    (product_fit x3 y1) (by decide))) (product_fit x4 y0) (by decide))
  have c5 := fold_fit (sum_fit (sum_fit (sum_fit (product_fit x1 y4) (product_fit x2 y3) (by decide))
    (product_fit x3 y2) (by decide)) (product_fit x4 y1) (by decide))
  have c6 := fold_fit (sum_fit (sum_fit (product_fit x2 y4) (product_fit x3 y3) (by decide))
    (product_fit x4 y2) (by decide))
  have c7 := fold_fit (sum_fit (product_fit x3 y4) (product_fit x4 y3) (by decide))
  have c8 := fold_fit (product_fit x4 y4)
  have r0 := widen5 (sum_fit c0 (six_fit c5) (by decide)) (by decide)
  have r1 := widen5 (sum_fit (sum_fit c1 c5 (by decide)) (six_fit c6) (by decide)) (by decide)
  have r2 := widen5 (sum_fit (sum_fit c2 c6 (by decide)) (six_fit c7) (by decide)) (by decide)
  have r3 := widen5 (sum_fit (sum_fit c3 c7 (by decide)) (six_fit c8) (by decide)) (by decide)
  have r4 := widen5 (sum_fit c4 c8 (by decide)) (by decide)
  have h := raw5_intro r0 r1 r2 r3 r4 (eval5_mul _ _ _ _ _ _ _ _ _ _)
  refine ⟨_, ?_, h⟩
  simp only [quintic.Quintic.mul_raw, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
    bind_ok, bind_lift, cn_add64, cn_mul64, fold_eq, wide5, five]

/-- **`Quintic::mul_lazy`** computes an unreduced 5-limb product modulo `X^5 - X - 6` with each limb `≤ lazyCap`. -/
theorem quintic_mul_lazy_correct (x y : quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ z, quintic.Quintic.mul_lazy x y = Result.ok z ∧ Lazy5 z (absF5 x * absF5 y) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  have c5 := fold_fit_p (sum_fit (sum_fit (sum_fit (product_fit x1 y4) (product_fit x2 y3) (by decide))
    (product_fit x3 y2) (by decide)) (product_fit x4 y1) (by decide))
  have c6 := fold_fit_p (sum_fit (sum_fit (product_fit x2 y4) (product_fit x3 y3) (by decide))
    (product_fit x4 y2) (by decide))
  have c7 := fold_fit_p (sum_fit (product_fit x3 y4) (product_fit x4 y3) (by decide))
  have c8 := fold_fit_p (product_fit x4 y4)
  have r0 := widen_lazy (sum_fit (product_fit x0 y0) (six_fit_p c5) (by decide)) (by decide)
  have r1 := widen_lazy (sum_fit (sum_fit (sum_fit (product_fit x0 y1) (product_fit x1 y0) (by decide))
    c5 (by decide)) (six_fit_p c6) (by decide)) (by decide)
  have r2 := widen_lazy (sum_fit (sum_fit (sum_fit (sum_fit (product_fit x0 y2) (product_fit x1 y1) (by decide))
    (product_fit x2 y0) (by decide)) c6 (by decide)) (six_fit_p c7) (by decide)) (by decide)
  have r3 := widen_lazy (sum_fit (sum_fit (sum_fit (sum_fit (sum_fit (product_fit x0 y3) (product_fit x1 y2) (by decide))
    (product_fit x2 y1) (by decide)) (product_fit x3 y0) (by decide)) c7 (by decide)) (six_fit_p c8) (by decide)) (by decide)
  have c4a := fold_fit_p (sum_fit (sum_fit (sum_fit (product_fit x0 y4) (product_fit x1 y3) (by decide))
    (product_fit x2 y2) (by decide)) (product_fit x3 y1) (by decide))
  have r4 := widen_lazy (sum_fit (sum_fit c4a (product_fit x4 y0) (by decide)) c8 (by decide)) (by decide)
  have h := lazy5_intro r0 r1 r2 r3 r4 (eval5_mul _ _ _ _ _ _ _ _ _ _)
  refine ⟨_, ?_, h⟩
  simp only [quintic.Quintic.mul_lazy, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
    bind_ok, bind_lift, cn_add64, cn_mul64, rem_p_eq, wide5, five]

/-- **`Quintic::mul`** computes multiplication in `F5 = F[X] / (X^5 - X - 6)`. -/
theorem quintic_mul_correct (x y : quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ z, quintic.Quintic.mul x y = Result.ok z ∧ Canon5 z ∧ absF5 z = absF5 x * absF5 y := by
  obtain ⟨r, er, a, b, c, d, e, h0, h1, h2, h3, h4, eq⟩ := quintic_mul_lazy_correct x y hx hy
  obtain ⟨z0, e0, c0, r0⟩ := reduce_fit h0
  obtain ⟨z1, e1, c1, r1⟩ := reduce_fit h1
  obtain ⟨z2, e2, c2, r2⟩ := reduce_fit h2
  obtain ⟨z3, e3, c3, r3⟩ := reduce_fit h3
  obtain ⟨z4, e4, c4, r4⟩ := reduce_fit h4
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · simp only [quintic.Quintic.mul, er, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      e0, e1, e2, e3, e4, bind_ok, five]
  · rw [abs_five, r0, r1, r2, r3, r4, eq]

/-- **`Quintic::mul_add`** computes `x * y + w` in `F5`. -/
theorem quintic_mul_add_correct (x y w : quintic.Quintic)
    (hx : Canon5 x) (hy : Canon5 y) (hw : Canon5 w) :
    ∃ z, quintic.Quintic.mul_add x y w = Result.ok z ∧ Canon5 z ∧
      absF5 z = absF5 x * absF5 y + absF5 w := by
  obtain ⟨r, er, a, b, c, d, e, h0, h1, h2, h3, h4, eq⟩ := quintic_mul_lazy_correct x y hx hy
  obtain ⟨a0, a1, a2, a3, a4⟩ := hw
  obtain ⟨z0, e0, c0, r0⟩ := reduce_fit (sum_fit h0 (limb_fit a0) (by decide))
  obtain ⟨z1, e1, c1, r1⟩ := reduce_fit (sum_fit h1 (limb_fit a1) (by decide))
  obtain ⟨z2, e2, c2, r2⟩ := reduce_fit (sum_fit h2 (limb_fit a2) (by decide))
  obtain ⟨z3, e3, c3, r3⟩ := reduce_fit (sum_fit h3 (limb_fit a3) (by decide))
  obtain ⟨z4, e4, c4, r4⟩ := reduce_fit (sum_fit h4 (limb_fit a4) (by decide))
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · simp only [quintic.Quintic.mul_add, er, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      e0, e1, e2, e3, e4, bind_ok, bind_lift, cn_add64, five]
  · rw [abs_five, r0, r1, r2, r3, r4, eval5_add, eq]
    rfl

/-- **`Quintic::mul_double`** computes `2 * (x * y)` in `F5`. -/
theorem quintic_mul_double_correct (x y : quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ z, quintic.Quintic.mul_double x y = Result.ok z ∧ Canon5 z ∧
      absF5 z = 2 * (absF5 x * absF5 y) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  have c5 := fold_fit_p (sum_fit (sum_fit (sum_fit (product_fit x1 y4) (product_fit x2 y3) (by decide))
    (product_fit x3 y2) (by decide)) (product_fit x4 y1) (by decide))
  have c6 := fold_fit_p (sum_fit (sum_fit (product_fit x2 y4) (product_fit x3 y3) (by decide))
    (product_fit x4 y2) (by decide))
  have c7 := fold_fit_p (sum_fit (product_fit x3 y4) (product_fit x4 y3) (by decide))
  have c8 := fold_fit_p (product_fit x4 y4)
  have s0 := sum_fit (product_fit x0 y0) (six_fit_p c5) (by decide)
  have s1 := sum_fit (sum_fit (sum_fit (product_fit x0 y1) (product_fit x1 y0) (by decide))
    c5 (by decide)) (six_fit_p c6) (by decide)
  have c2a := fold_fit_p (sum_fit (sum_fit (product_fit x0 y2) (product_fit x1 y1) (by decide))
    (product_fit x2 y0) (by decide))
  have s2 := sum_fit (sum_fit c2a c6 (by decide)) (six_fit_p c7) (by decide)
  have c3a := fold_fit_p (sum_fit (sum_fit (sum_fit (product_fit x0 y3) (product_fit x1 y2) (by decide))
    (product_fit x2 y1) (by decide)) (product_fit x3 y0) (by decide))
  have s3 := sum_fit (sum_fit c3a c7 (by decide)) (six_fit_p c8) (by decide)
  have c4a := fold_fit_p (sum_fit (sum_fit (sum_fit (product_fit x0 y4) (product_fit x1 y3) (by decide))
    (product_fit x2 y2) (by decide)) (product_fit x3 y1) (by decide))
  have s4 := sum_fit (sum_fit c4a (product_fit x4 y0) (by decide)) c8 (by decide)
  obtain ⟨z0, e0, k0, r0⟩ := reduce_fit (self_add_fit s0 (by decide))
  obtain ⟨z1, e1, k1, r1⟩ := reduce_fit (self_add_fit s1 (by decide))
  obtain ⟨z2, e2, k2, r2⟩ := reduce_fit (self_add_fit s2 (by decide))
  obtain ⟨z3, e3, k3, r3⟩ := reduce_fit (self_add_fit s3 (by decide))
  obtain ⟨z4, e4, k4, r4⟩ := reduce_fit (self_add_fit s4 (by decide))
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨k0, k1, k2, k3, k4⟩, ?_⟩
  · simp only [wide5] at e0 e1 e2 e3 e4
    simp only [quintic.Quintic.mul_double, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      bind_ok, bind_lift, cn_add64, cn_mul64, rem_p_eq, e0, e1, e2, e3, e4, five]
  · rw [abs_five, r0, r1, r2, r3, r4]
    have h2 : ∀ a b c d e : F, eval5 (2 * a) (2 * b) (2 * c) (2 * d) (2 * e) = 2 * eval5 a b c d e := by
      intro a b c d e; simp only [eval5, map_mul, map_ofNat]; ring
    rw [h2, eval5_mul]; rfl

theorem eval5_square (a b c d e : F) :
    let s := 2 * (b * e + c * d)
    let t := 2 * (c * e) + d * d
    let u := 2 * (d * e)
    let v := e * e
    eval5 (a * a + 6 * s) (2 * (a * b) + s + 6 * t) (2 * (a * c) + b * b + t + 6 * u)
      (2 * (a * d + b * c) + u + 6 * v) (2 * (a * e + b * d) + c * c + v) = eval5 a b c d e ^ 2 := by
  rw [sq, ← eval5_mul]
  congr 1 <;> ring

/-- **`Quintic::square`** computes `x^2` in `F5 = F[X] / (X^5 - X - 6)`. -/
theorem quintic_square_correct (x : quintic.Quintic) (hx : Canon5 x) :
    ∃ z, quintic.Quintic.square x = Result.ok z ∧ Canon5 z ∧ absF5 z = absF5 x ^ 2 := by
  obtain ⟨a, b, c, d, e⟩ := hx
  have c5 := fold_fit_p (self_add_fit (sum_fit (product_fit b e) (product_fit c d) (by decide)) (by decide))
  have c6 := fold_fit_p (sum_fit (self_add_fit (product_fit c e) (by decide)) (product_fit d d) (by decide))
  have c7 := fold_fit_p (self_add_fit (product_fit d e) (by decide))
  have c8 := fold_fit_p (product_fit e e)
  have c4a := fold_fit_p (self_add_fit (sum_fit (product_fit a e) (product_fit b d) (by decide)) (by decide))
  obtain ⟨u, eu, hu, ru⟩ := reduce_fit (sum_fit (product_fit a a) (six_fit_p c5) (by decide))
  obtain ⟨v, ev, hv, rv⟩ := reduce_fit (sum_fit (sum_fit (self_add_fit (product_fit a b) (by decide))
    c5 (by decide)) (six_fit_p c6) (by decide))
  obtain ⟨w, ew, hw, rw'⟩ := reduce_fit (sum_fit (sum_fit (sum_fit (self_add_fit (product_fit a c) (by decide))
    (product_fit b b) (by decide)) c6 (by decide)) (six_fit_p c7) (by decide))
  obtain ⟨y, ey, hy, ry⟩ := reduce_fit (sum_fit (sum_fit (self_add_fit (sum_fit (product_fit a d)
    (product_fit b c) (by decide)) (by decide)) c7 (by decide)) (six_fit_p c8) (by decide))
  obtain ⟨z, ez, hz, rz⟩ := reduce_fit (sum_fit (sum_fit c4a (product_fit c c) (by decide)) c8 (by decide))
  refine ⟨five u v w y z, ?_, ⟨hu, hv, hw, hy, hz⟩, ?_⟩
  · simp only [wide5] at eu ev ew ey ez
    simp only [quintic.Quintic.square, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      bind_ok, bind_lift, cn_add64, cn_mul64, rem_p_eq, eu, ev, ew, ey, ez, five]
  · rw [abs_five, ru, rv, rw', ry, rz]
    exact eval5_square _ _ _ _ _

/-- **`Quintic::pow5`** computes `x^5` in `F5`. -/
theorem quintic_pow5_correct (x : quintic.Quintic) (hx : Canon5 x) :
    ∃ z, quintic.Quintic.pow5 x = Result.ok z ∧ Canon5 z ∧ absF5 z = absF5 x ^ 5 := by
  obtain ⟨s, es, cs, rs⟩ := quintic_square_correct x hx
  obtain ⟨q, eq, cq, rq⟩ := quintic_square_correct s cs
  obtain ⟨z, ez, cz, rz⟩ := quintic_mul_correct q x cq hx
  refine ⟨z, ?_, cz, ?_⟩
  · simp only [quintic.Quintic.pow5, es, eq, ez, bind_ok]
  · rw [rz, rq, rs]; ring

private theorem pow_loop_correct :
    ∀ (n : ℕ) (exp : U64) (base acc : quintic.Quintic),
      exp.val = n → Canon5 base → Canon5 acc →
      ∃ z, quintic.Quintic.pow_loop exp base acc = Result.ok z ∧ Canon5 z ∧
        absF5 z = absF5 acc * absF5 base ^ exp.val := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro exp base acc hn hbase hacc
    by_cases h0 : exp.val = 0
    · have hng : ¬ exp > 0#u64 := by change ¬ (0 < exp.val); omega
      refine ⟨acc, ?_, hacc, by rw [h0, pow_zero, mul_one]⟩
      unfold quintic.Quintic.pow_loop
      rw [loop]
      simp only [quintic.Quintic.pow_loop.body, hng, ↓reduceIte, bind_ok]
    · have hgt : exp > 0#u64 := by change 0 < exp.val; omega
      have hand : (exp &&& 1#u64).val = exp.val % 2 := by
        rw [UScalar.val_and]
        change exp.val &&& (2 ^ 1 - 1) = exp.val % 2 ^ 1
        exact Nat.and_two_pow_sub_one_eq_mod exp.val 1
      have hshr : (U64.wrapping_shr exp 1#u32).val = exp.val / 2 := by
        change (exp.bv.ushiftRight (1 % 64)).toNat = _
        rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
      have hlt : (U64.wrapping_shr exp 1#u32).val < n := by rw [hshr, hn]; omega
      have hacc1 : ∃ acc1,
          (if (exp &&& 1#u64) = 1#u64 then quintic.Quintic.mul acc base else Result.ok acc) = Result.ok acc1 ∧
          Canon5 acc1 ∧ absF5 acc1 = absF5 acc * absF5 base ^ (exp.val % 2) := by
        by_cases hbit : (exp &&& 1#u64) = 1#u64
        · have hm : exp.val % 2 = 1 := by rw [← hand, hbit]; rfl
          obtain ⟨acc1, ea1, ca1, ra1⟩ := quintic_mul_correct acc base hacc hbase
          exact ⟨acc1, by simp only [hbit, ↓reduceIte, ea1], ca1, by rw [ra1, hm, pow_one]⟩
        · have hm : exp.val % 2 = 0 := by
            by_contra hne
            have h1 : (exp &&& 1#u64).val = 1 := by omega
            exact hbit (UScalar.val_eq_imp _ _ h1)
          exact ⟨acc, by simp only [hbit, ↓reduceIte], hacc, by rw [hm, pow_zero, mul_one]⟩
      obtain ⟨acc1, eacc1, cacc1, racc1⟩ := hacc1
      by_cases h1 : U64.wrapping_shr exp 1#u32 > 0#u64
      · obtain ⟨base1, eb1, cb1, rb1⟩ := quintic_square_correct base hbase
        obtain ⟨z, ez, cz, rz⟩ := ih (U64.wrapping_shr exp 1#u32).val hlt (U64.wrapping_shr exp 1#u32) base1 acc1 rfl cb1 cacc1
        refine ⟨z, ?_, cz, ?_⟩
        · unfold quintic.Quintic.pow_loop at ez ⊢
          rw [loop]
          simpa only [quintic.Quintic.pow_loop.body, hgt, ↓reduceIte, bind_lift, eacc1,
            bind_ok, h1, eb1] using ez
        · rw [rz, racc1, rb1, hshr, ← pow_mul, mul_assoc, ← pow_add,
            show exp.val % 2 + 2 * (exp.val / 2) = exp.val by omega]
      · have he1 : (U64.wrapping_shr exp 1#u32).val = 0 := by
          have : ¬ (0 < (U64.wrapping_shr exp 1#u32).val) := h1
          omega
        have hexp1 : exp.val = 1 := by rw [hshr] at he1; omega
        obtain ⟨z, ez, cz, rz⟩ := ih 0 (by omega) (U64.wrapping_shr exp 1#u32) base acc1 he1 hbase cacc1
        refine ⟨z, ?_, cz, ?_⟩
        · unfold quintic.Quintic.pow_loop at ez ⊢
          rw [loop]
          simpa only [quintic.Quintic.pow_loop.body, hgt, ↓reduceIte, bind_lift, eacc1,
            bind_ok, h1] using ez
        · rw [rz, racc1, he1, pow_zero, mul_one, hexp1]

/-- **`Quintic::pow`** computes `x ^ exp` in `F5 = F[X] / (X^5 - X - 6)`. -/
theorem quintic_pow_correct (x : quintic.Quintic) (exp : U64) (hx : Canon5 x) :
    ∃ z, quintic.Quintic.pow x exp = Result.ok z ∧ Canon5 z ∧ absF5 z = absF5 x ^ exp.val := by
  obtain ⟨z, ez, cz, rz⟩ := pow_loop_correct exp.val exp x quintic.Quintic.ONE rfl hx quintic_one_correct.1
  refine ⟨z, ez, cz, ?_⟩
  rw [rz, quintic_one_correct.2, one_mul]

/-! ### `Prepared` precomputed multiplier -/

/-- Invariant satisfied by a `Prepared` multiplier produced by `Prepared::new`. -/
def PreparedValid (b : quintic.Prepared) : Prop :=
  Canon5 b.value ∧
  CanonM31 b.m1 ∧ CanonM31 b.m2 ∧ CanonM31 b.m3 ∧ CanonM31 b.m4 ∧
  CanonM31 b.s0 ∧ CanonM31 b.s1 ∧ CanonM31 b.s2 ∧ CanonM31 b.s3 ∧
  absM31 b.m1 = 6 * absM31 (q5Limb b.value 1) ∧ absM31 b.m2 = 6 * absM31 (q5Limb b.value 2) ∧
  absM31 b.m3 = 6 * absM31 (q5Limb b.value 3) ∧ absM31 b.m4 = 6 * absM31 (q5Limb b.value 4) ∧
  absM31 b.s0 = absM31 (q5Limb b.value 0) + absM31 (q5Limb b.value 4) ∧
  absM31 b.s1 = absM31 (q5Limb b.value 1) + absM31 b.m2 ∧
  absM31 b.s2 = absM31 (q5Limb b.value 2) + absM31 b.m3 ∧
  absM31 b.s3 = absM31 (q5Limb b.value 3) + absM31 b.m4

private theorem six_limb {x : U32} (h : CanonM31 x) :
    ∃ z, quintic.red1 (U64.wrapping_mul 6#u64 (UScalar.cast .U64 x)) = Result.ok z ∧
      CanonM31 z ∧ absM31 z = 6 * absM31 x := by
  have t := limb_fit h
  exact reduce_fit (six_fit ⟨le_trans t.1 (by decide), t.2⟩)

/-- **`Prepared::new`** precomputes canonical multiplication-matrix entries for `y` in `F5`. -/
theorem prepared_new_correct (y : quintic.Quintic) (hy : Canon5 y) :
    ∃ b, quintic.Prepared.new y = Result.ok b ∧ b.value = y ∧ PreparedValid b := by
  obtain ⟨a, c, d, e, f⟩ := hy
  obtain ⟨m1, h1, c1, r1⟩ := six_limb c
  obtain ⟨m2, h2, c2, r2⟩ := six_limb d
  obtain ⟨m3, h3, c3, r3⟩ := six_limb e
  obtain ⟨m4, h4, c4, r4⟩ := six_limb f
  obtain ⟨s0, g0, k0, t0⟩ := reduce_fit (sum_fit (limb_fit a) (limb_fit f) (by decide))
  obtain ⟨s1, g1, k1, t1⟩ := reduce_fit (sum_fit (limb_fit c) (limb_fit c2) (by decide))
  obtain ⟨s2, g2, k2, t2⟩ := reduce_fit (sum_fit (limb_fit d) (limb_fit c3) (by decide))
  obtain ⟨s3, g3, k3, t3⟩ := reduce_fit (sum_fit (limb_fit e) (limb_fit c4) (by decide))
  refine ⟨⟨y, m1, m2, m3, m4, s0, s1, s2, s3⟩, ?_, rfl, ⟨a, c, d, e, f⟩,
    c1, c2, c3, c4, k0, k1, k2, k3, r1, r2, r3, r4, t0, t1, t2, t3⟩
  simp only [quintic.Prepared.new, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
    bind_ok, bind_lift, cn_add64, cn_mul64, h1, h2, h3, h4, g0, g1, g2, g3]

/-- **`Prepared::value`** returns the underlying `Quintic` multiplier. -/
theorem prepared_value_correct (b : quintic.Prepared) :
    quintic.Prepared.impl.value b = Result.ok b.value := rfl

private abbrev dotCap5 : ℕ := 9223372021822390278

private def dotRaw (x : quintic.Quintic) (a b c d e : U32) : U64 :=
  U64.wrapping_add
    (U64.wrapping_add
      (fold64 (U64.wrapping_add (U64.wrapping_add (wide5 (q5Limb x 0) a)
        (wide5 (q5Limb x 1) b)) (wide5 (q5Limb x 2) c)))
      (wide5 (q5Limb x 3) d))
    (wide5 (q5Limb x 4) e)

private def dotValue (x : quintic.Quintic) (a b c d e : F) : F :=
  absM31 (q5Limb x 0) * a + absM31 (q5Limb x 1) * b + absM31 (q5Limb x 2) * c +
    absM31 (q5Limb x 3) * d + absM31 (q5Limb x 4) * e

private theorem dot_fit {x : quintic.Quintic} (hx : Canon5 x) {a b c d e : U32}
    (ha : CanonM31 a) (hb : CanonM31 b) (hc : CanonM31 c) (hd : CanonM31 d) (he : CanonM31 e) :
    Fits5 (dotRaw x a b c d e) dotCap5
      (dotValue x (absM31 a) (absM31 b) (absM31 c) (absM31 d) (absM31 e)) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  have left := fold_fit_p (sum_fit (sum_fit (product_fit x0 ha) (product_fit x1 hb)
    (by decide)) (product_fit x2 hc) (by decide))
  exact sum_fit (sum_fit left (product_fit x3 hd) (by decide)) (product_fit x4 he) (by decide)

private theorem prepared_dot_product (x : quintic.Quintic) (a b c d e : F) :
    eval5 (dotValue x a (6 * e) (6 * d) (6 * c) (6 * b))
      (dotValue x b (a + e) (d + 6 * e) (c + 6 * d) (b + 6 * c))
      (dotValue x c b (a + e) (d + 6 * e) (c + 6 * d))
      (dotValue x d c b (a + e) (d + 6 * e))
      (dotValue x e d c b (a + e)) =
        absF5 x * eval5 a b c d e := by
  rw [absF5, ← eval5_mul]
  unfold dotValue
  congr 1 <;> ring

/-- **`Prepared::mul`** computes `x * b.value` in `F5`. -/
theorem prepared_mul_correct (b : quintic.Prepared) (x : quintic.Quintic)
    (h : PreparedValid b) (hx : Canon5 x) :
    ∃ z, quintic.Prepared.mul b x = Result.ok z ∧ Canon5 z ∧ absF5 z = absF5 x * absF5 b.value := by
  obtain ⟨⟨a0, a1, a2, a3, a4⟩, m1, m2, m3, m4, s0, s1, s2, s3, r1, r2, r3, r4, t0, t1, t2, t3⟩ := h
  obtain ⟨z0, e0, c0, u0⟩ := reduce_fit (dot_fit hx a0 m4 m3 m2 m1)
  obtain ⟨z1, e1, c1, u1⟩ := reduce_fit (dot_fit hx a1 s0 s3 s2 s1)
  obtain ⟨z2, e2, c2, u2⟩ := reduce_fit (dot_fit hx a2 a1 s0 s3 s2)
  obtain ⟨z3, e3, c3, u3⟩ := reduce_fit (dot_fit hx a3 a2 a1 s0 s3)
  obtain ⟨z4, e4, c4, u4⟩ := reduce_fit (dot_fit hx a4 a3 a2 a1 s0)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold dotRaw wide5 at e0 e1 e2 e3 e4
    simp only [quintic.Prepared.mul, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      bind_ok, bind_lift, cn_add64, cn_mul64, rem_p_eq, e0, e1, e2, e3, e4, five]
  · rw [abs_five, u0, u1, u2, u3, u4, t0, t1, t2, t3, r1, r2, r3, r4, prepared_dot_product]
    rfl

/-- **`Prepared::mul_add`** computes `x * b.value + w` in `F5`. -/
theorem prepared_mul_add_correct (b : quintic.Prepared) (x w : quintic.Quintic)
    (h : PreparedValid b) (hx : Canon5 x) (hw : Canon5 w) :
    ∃ z, quintic.Prepared.mul_add b x w = Result.ok z ∧ Canon5 z ∧
      absF5 z = absF5 x * absF5 b.value + absF5 w := by
  obtain ⟨⟨a0, a1, a2, a3, a4⟩, m1, m2, m3, m4, s0, s1, s2, s3, r1, r2, r3, r4, t0, t1, t2, t3⟩ := h
  obtain ⟨w0, w1, w2, w3, w4⟩ := hw
  obtain ⟨z0, e0, c0, u0⟩ := reduce_fit (sum_fit (dot_fit hx a0 m4 m3 m2 m1) (limb_fit w0) (by decide))
  obtain ⟨z1, e1, c1, u1⟩ := reduce_fit (sum_fit (dot_fit hx a1 s0 s3 s2 s1) (limb_fit w1) (by decide))
  obtain ⟨z2, e2, c2, u2⟩ := reduce_fit (sum_fit (dot_fit hx a2 a1 s0 s3 s2) (limb_fit w2) (by decide))
  obtain ⟨z3, e3, c3, u3⟩ := reduce_fit (sum_fit (dot_fit hx a3 a2 a1 s0 s3) (limb_fit w3) (by decide))
  obtain ⟨z4, e4, c4, u4⟩ := reduce_fit (sum_fit (dot_fit hx a4 a3 a2 a1 s0) (limb_fit w4) (by decide))
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold dotRaw wide5 at e0 e1 e2 e3 e4
    simp only [quintic.Prepared.mul_add, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      bind_ok, bind_lift, cn_add64, cn_mul64, rem_p_eq, e0, e1, e2, e3, e4, five]
  · rw [abs_five, u0, u1, u2, u3, u4, eval5_add, t0, t1, t2, t3, r1, r2, r3, r4, prepared_dot_product]
    rfl

/-! ## Inversion: `m31_inv_chain`, Frobenius maps, `inv_f`, and `Quintic::try_inv` -/

private theorem m31_mul_fast_correct (x y : m31.M31) (hx : CanonM31 x) (hy : CanonM31 y) :
    ∃ z, quintic.m31_mul_fast x y = Result.ok z ∧ CanonM31 z ∧ absM31 z = absM31 x * absM31 y := by
  obtain ⟨z, e, c, r⟩ := reduce_fit (product_fit hx hy)
  refine ⟨z, ?_, c, r⟩
  simp only [wide5] at e
  simp only [quintic.m31_mul_fast, bind_lift, e, bind_ok]

private theorem m31_sqn_loop_correct (x : m31.M31) (n i : Usize) (hx : CanonM31 x) :
    ∃ z, quintic.m31_sqn_loop x n i = Result.ok z ∧ CanonM31 z ∧
      absM31 z = absM31 x ^ (2 ^ (n.val - i.val)) := by
  generalize he : n.val - i.val = k
  induction k generalizing x i with
  | zero =>
    have hg : ¬ i < n := Nat.not_lt.mpr (by omega)
    refine ⟨x, ?_, hx, by rw [pow_zero, pow_one]⟩
    unfold quintic.m31_sqn_loop
    rw [loop]
    simp only [quintic.m31_sqn_loop.body, hg, ↓reduceIte, bind_ok]
  | succ k ih =>
    have hg : i < n := by change i.val < n.val; omega
    obtain ⟨y, ey, cy, ry⟩ := m31_mul_fast_correct x x hx hx
    obtain ⟨z, ez, cz, rz⟩ := ih y (Usize.wrapping_add i 1#usize) cy
      (by rw [next_val i n hg]; omega)
    refine ⟨z, ?_, cz, ?_⟩
    · unfold quintic.m31_sqn_loop at ez ⊢
      rw [loop]
      simpa only [quintic.m31_sqn_loop.body, hg, ↓reduceIte, ey, bind_ok, bind_lift] using ez
    · rw [rz, ry, ← pow_two, ← pow_mul, pow_succ' 2 k]

private def PowerM31 (a : F) (x : m31.M31) (n : ℕ) : Prop := CanonM31 x ∧ absM31 x = a ^ n

private theorem power_mul {a : F} {x y : m31.M31} {m n : ℕ}
    (hx : PowerM31 a x m) (hy : PowerM31 a y n) :
    ∃ z, quintic.m31_mul_fast x y = Result.ok z ∧ PowerM31 a z (m + n) := by
  obtain ⟨z, e, c, r⟩ := m31_mul_fast_correct x y hx.1 hy.1
  exact ⟨z, e, c, by rw [r, hx.2, hy.2, pow_add]⟩

private theorem power_sqn {a : F} {x : m31.M31} {m : ℕ} (hx : PowerM31 a x m) (n : Usize) :
    ∃ z, quintic.m31_sqn x n = Result.ok z ∧ PowerM31 a z (m * 2 ^ n.val) := by
  obtain ⟨z, e, c, r⟩ := m31_sqn_loop_correct x n 0#usize hx.1
  exact ⟨z, e, c, by rw [r, hx.2, pow_mul]; rfl⟩

private theorem inv_exp_m31 (a : F) : a ^ (p - 2) = a⁻¹ := by
  by_cases hz : a = 0
  · rw [hz, inv_zero, zero_pow (by decide : p - 2 ≠ 0)]
  apply mul_right_cancel₀ hz
  rw [inv_mul_cancel₀ hz, ← pow_succ, show p - 2 + 1 = p - 1 by decide]
  exact ZMod.pow_card_sub_one_eq_one hz

/-- **`m31_inv_chain`** computes `x⁻¹` in `M31` (`0⁻¹ = 0`) via the 38-mul sequential addition chain. -/
theorem m31_inv_chain_correct (x : m31.M31) (hx : CanonM31 x) :
    ∃ z, quintic.m31_inv_chain x = Result.ok z ∧ CanonM31 z ∧ absM31 z = (absM31 x)⁻¹ := by
  have a : PowerM31 (absM31 x) x 1 := ⟨hx, (pow_one _).symm⟩
  obtain ⟨_, e₁, b⟩ := power_mul a a
  obtain ⟨_, e₂, c⟩ := power_mul b a
  obtain ⟨_, e₃, d⟩ := power_mul c c
  obtain ⟨_, e₄, f⟩ := power_mul d a
  obtain ⟨_, e₅, g⟩ := power_sqn f 3#usize
  obtain ⟨_, e₆, h⟩ := power_mul g f
  obtain ⟨_, e₇, i⟩ := power_mul h h
  obtain ⟨_, e₈, j⟩ := power_mul i a
  obtain ⟨_, e₉, k⟩ := power_sqn j 7#usize
  obtain ⟨_, e₁₀, l⟩ := power_mul k j
  obtain ⟨_, e₁₁, m⟩ := power_sqn l 14#usize
  obtain ⟨_, e₁₂, n⟩ := power_mul m l
  obtain ⟨_, e₁₃, o⟩ := power_mul n n
  obtain ⟨_, e₁₄, q⟩ := power_mul o a
  obtain ⟨_, e₁₅, r⟩ := power_sqn q 2#usize
  obtain ⟨z, e₁₆, s⟩ := power_mul r a
  refine ⟨z, ?_, s.1, s.2.trans (inv_exp_m31 _)⟩
  simp only [quintic.m31_inv_chain, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄, e₁₅,
    e₁₆, bind_ok]

/-! ### Frobenius tables `FROB1`, `FROB2`, and `frob_apply` -/

abbrev FrobRow := Array U64 5#usize
abbrev FrobMat := Array FrobRow 4#usize

private def fcol (m : FrobMat) (i : ℕ) : FrobRow :=
  m.val[i]?.getD (Array.repeat 5#usize 0#u64)

private def fvec (r : FrobRow) : Vec5 :=
  ⟨(q5Limb r 0).val, (q5Limb r 1).val, (q5Limb r 2).val, (q5Limb r 3).val, (q5Limb r 4).val⟩

private def fsmall (r : FrobRow) : Prop :=
  (q5Limb r 0).val < p ∧ (q5Limb r 1).val < p ∧ (q5Limb r 2).val < p ∧
  (q5Limb r 3).val < p ∧ (q5Limb r 4).val < p

private def fgood (m : FrobMat) : Prop :=
  fsmall (fcol m 0) ∧ fsmall (fcol m 1) ∧ fsmall (fcol m 2) ∧ fsmall (fcol m 3)

private theorem xF5_ne_zero : xF5 ≠ 0 := by
  have eq : xF5 ^ 5 = xF5 + 6 := root5
  intro h
  rw [h, zero_pow (by decide : 5 ≠ 0), zero_add] at eq
  have hk : (0 : F) = 6 := (algebraMap F F5).injective (by rw [map_zero, map_ofNat]; exact eq)
  exact (by decide : (0 : F) ≠ 6) hk

private theorem indet_value : vec5Val xF5 vec5Indet = xF5 := by
  simpa only [pow_zero, pow_one] using (vec5_start xF5).symm

private theorem first_frob_col : vec5Val xF5 (fvec (fcol quintic.FROB1 0)) = xF5 ^ p := by
  have eq : vec5Mul (fvec (fcol quintic.FROB1 0)) vec5Indet =
      ⟨1479562402, 1051477782, 821439466, 1434984012, 274035591⟩ := by
    unfold quintic.FROB1; decide
  apply mul_right_cancel₀ xF5_ne_zero
  rw [← pow_succ, show p + 1 = 2 ^ 31 by decide, (rootPowers xF5 root5).1,
    ← eq, vec5_product xF5 root5, indet_value]

private theorem second_frob_col : vec5Val xF5 (fvec (fcol quintic.FROB2 0)) = xF5 ^ (p ^ 2 : ℕ) := by
  have eq : vec5Mul (fvec (fcol quintic.FROB2 0))
      ⟨1234839538, 1992581654, 1753685157, 802879846, 352792069⟩ =
      vec5Mul ⟨6904711, 143867748, 1735085756, 2059304456, 1083810662⟩ vec5Indet := by
    unfold quintic.FROB2; decide
  obtain ⟨_, u, v⟩ := rootPowers xF5 root5
  apply mul_right_cancel₀ (pow_ne_zero (2 ^ 32 : ℕ) xF5_ne_zero)
  rw [← pow_add, show p ^ 2 + 2 ^ 32 = 2 ^ 62 + 1 by decide, pow_succ xF5 (2 ^ 62), u, v,
    ← vec5_product xF5 root5, eq, vec5_product xF5 root5, indet_value]

private def PowersOf (m : FrobMat) (n : ℕ) : Prop :=
  vec5Val xF5 (fvec (fcol m 0)) = xF5 ^ n ∧
  vec5Val xF5 (fvec (fcol m 1)) = (xF5 ^ n) ^ 2 ∧
  vec5Val xF5 (fvec (fcol m 2)) = (xF5 ^ n) ^ 3 ∧
  vec5Val xF5 (fvec (fcol m 3)) = (xF5 ^ n) ^ 4

private theorem frob_columns (m : FrobMat) (n : ℕ) (h : vec5Val xF5 (fvec (fcol m 0)) = xF5 ^ n)
    (h1 : vec5Mul (fvec (fcol m 0)) (fvec (fcol m 0)) = fvec (fcol m 1))
    (h2 : vec5Mul (fvec (fcol m 1)) (fvec (fcol m 0)) = fvec (fcol m 2))
    (h3 : vec5Mul (fvec (fcol m 2)) (fvec (fcol m 0)) = fvec (fcol m 3)) :
    PowersOf m n := by
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [← h1, vec5_product xF5 root5, h, pow_two]
  · rw [← h2, vec5_product xF5 root5, ← h1, vec5_product xF5 root5, h, pow_succ _ 2, pow_two]
  · rw [← h3, vec5_product xF5 root5, ← h2, vec5_product xF5 root5,
      ← h1, vec5_product xF5 root5, h, pow_succ _ 3, pow_succ _ 2, pow_two]

private theorem frob_table1 : fgood quintic.FROB1 ∧ PowersOf quintic.FROB1 p := by
  refine ⟨?_, frob_columns _ _ first_frob_col ?_ ?_ ?_⟩
  · unfold fgood fsmall quintic.FROB1; decide
  all_goals unfold quintic.FROB1; decide

private theorem frob_table2 : fgood quintic.FROB2 ∧ PowersOf quintic.FROB2 (p ^ 2) := by
  refine ⟨?_, frob_columns _ _ second_frob_col ?_ ?_ ?_⟩
  · unfold fgood fsmall quintic.FROB2; decide
  all_goals unfold quintic.FROB2; decide

private theorem frob_dot_product {a : U32} {b : U64} (ha : CanonM31 a) (hb : b.val < p) :
    Fits5 (U64.wrapping_mul (UScalar.cast .U64 a) b) 4611686009837453316
      (absM31 a * (b.val : F)) := by
  have h := canonical_limb_product_bound _ _ ha hb
  rw [Fits5, mul64s (by rw [cast64]; omega), cast64, Nat.cast_mul]
  exact ⟨h, rfl⟩

private def fdot (b c d e : F) (m : FrobMat) (i : ℕ) : F :=
  b * (q5Limb (fcol m 0) i).val + c * (q5Limb (fcol m 1) i).val +
  d * (q5Limb (fcol m 2) i).val + e * (q5Limb (fcol m 3) i).val

private theorem fmat_value (a b c d e : F) (m : FrobMat) :
    let f := fdot b c d e m
    let j := algebraMap F F5
    eval5 (a + f 0) (f 1) (f 2) (f 3) (f 4) =
      j a + j b * vec5Val xF5 (fvec (fcol m 0)) + j c * vec5Val xF5 (fvec (fcol m 1)) +
        j d * vec5Val xF5 (fvec (fcol m 2)) + j e * vec5Val xF5 (fvec (fcol m 3)) := by
  simp only [eval5, fdot, map_add, map_mul, map_natCast, vec5Val, fvec]
  ring

private theorem fcol0 (m : FrobMat) : Array.index_usize m 0#usize = Result.ok (fcol m 0) := by
  have h : 0 < m.val.length := by rw [m.property]; simp
  simp [Array.index_usize, fcol]

private theorem fcol1 (m : FrobMat) : Array.index_usize m 1#usize = Result.ok (fcol m 1) := by
  have h : 1 < m.val.length := by rw [m.property]; simp
  simp [Array.index_usize, fcol]

private theorem fcol2 (m : FrobMat) : Array.index_usize m 2#usize = Result.ok (fcol m 2) := by
  have h : 2 < m.val.length := by rw [m.property]; simp
  simp [Array.index_usize, fcol]

private theorem fcol3 (m : FrobMat) : Array.index_usize m 3#usize = Result.ok (fcol m 3) := by
  have h : 3 < m.val.length := by rw [m.property]; simp
  simp [Array.index_usize, fcol]

private theorem frob_matrix_apply (x : quintic.Quintic) (m : FrobMat) (hx : Canon5 x) (hm : fgood m) :
    let j := algebraMap F F5
    ∃ z, quintic.frob_apply x m = Result.ok z ∧ Canon5 z ∧
      absF5 z = j (absM31 (q5Limb x 0)) +
        j (absM31 (q5Limb x 1)) * vec5Val xF5 (fvec (fcol m 0)) +
        j (absM31 (q5Limb x 2)) * vec5Val xF5 (fvec (fcol m 1)) +
        j (absM31 (q5Limb x 3)) * vec5Val xF5 (fvec (fcol m 2)) +
        j (absM31 (q5Limb x 4)) * vec5Val xF5 (fvec (fcol m 3)) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨⟨a0, a1, a2, a3, a4⟩, ⟨b0, b1, b2, b3, b4⟩, ⟨c0, c1, c2, c3, c4⟩, ⟨d0, d1, d2, d3, d4⟩⟩ := hm
  have s0 := sum_fit (sum_fit (sum_fit (sum_fit (limb_fit x0) (frob_dot_product x1 a0)
    (by decide)) (frob_dot_product x2 b0) (by decide)) (frob_dot_product x3 c0) (by decide))
    (frob_dot_product x4 d0) (by decide)
  have s1 := sum_fit (sum_fit (sum_fit (frob_dot_product x1 a1) (frob_dot_product x2 b1)
    (by decide)) (frob_dot_product x3 c1) (by decide)) (frob_dot_product x4 d1) (by decide)
  have s2 := sum_fit (sum_fit (sum_fit (frob_dot_product x1 a2) (frob_dot_product x2 b2)
    (by decide)) (frob_dot_product x3 c2) (by decide)) (frob_dot_product x4 d2) (by decide)
  have s3 := sum_fit (sum_fit (sum_fit (frob_dot_product x1 a3) (frob_dot_product x2 b3)
    (by decide)) (frob_dot_product x3 c3) (by decide)) (frob_dot_product x4 d3) (by decide)
  have s4 := sum_fit (sum_fit (sum_fit (frob_dot_product x1 a4) (frob_dot_product x2 b4)
    (by decide)) (frob_dot_product x3 c4) (by decide)) (frob_dot_product x4 d4) (by decide)
  obtain ⟨z0, e0, k0, r0⟩ := reduce_fit s0
  obtain ⟨z1, e1, k1, r1⟩ := reduce_fit s1
  obtain ⟨z2, e2, k2, r2⟩ := reduce_fit s2
  obtain ⟨z3, e3, k3, r3⟩ := reduce_fit s3
  obtain ⟨z4, e4, k4, r4⟩ := reduce_fit s4
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨k0, k1, k2, k3, k4⟩, ?_⟩
  · simp only [quintic.frob_apply, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      fcol0, fcol1, fcol2, fcol3, bind_lift, bind_ok, cn_add64, cn_mul64, e0, e1, e2, e3, e4, five]
  · rw [abs_five, r0, r1, r2, r3, r4]
    have h0 : absM31 (q5Limb x 0) + absM31 (q5Limb x 1) * ↑(q5Limb (fcol m 0) 0).val +
        absM31 (q5Limb x 2) * ↑(q5Limb (fcol m 1) 0).val +
        absM31 (q5Limb x 3) * ↑(q5Limb (fcol m 2) 0).val +
        absM31 (q5Limb x 4) * ↑(q5Limb (fcol m 3) 0).val =
        absM31 (q5Limb x 0) + fdot (absM31 (q5Limb x 1)) (absM31 (q5Limb x 2))
          (absM31 (q5Limb x 3)) (absM31 (q5Limb x 4)) m 0 := by unfold fdot; ring
    rw [h0]
    exact fmat_value (absM31 (q5Limb x 0)) (absM31 (q5Limb x 1)) (absM31 (q5Limb x 2))
      (absM31 (q5Limb x 3)) (absM31 (q5Limb x 4)) m

private theorem frob_power (x : quintic.Quintic) (m : FrobMat) (k : ℕ)
    (hx : Canon5 x) (hm : fgood m) (ht : PowersOf m (p ^ k)) :
    ∃ z, quintic.frob_apply x m = Result.ok z ∧ Canon5 z ∧ absF5 z = absF5 x ^ (p ^ k) := by
  obtain ⟨z, e, c, r⟩ := frob_matrix_apply x m hx hm
  obtain ⟨a, b, d, f⟩ := ht
  refine ⟨z, e, c, ?_⟩
  rw [r, a, b, d, f, absF5, eval5]
  have fixed (u : F) : (algebraMap F F5 u) ^ (p ^ k) = algebraMap F F5 u := by
    rw [← map_pow]
    have h := FiniteField.pow_card_pow k u
    rw [ZMod.card] at h
    rw [h]
  simp only [add_pow_char_pow, mul_pow, fixed]
  rw [pow_right_comm _ 2, pow_right_comm _ 3, pow_right_comm _ 4]

/-- **`frob_apply`** applies any `4 × 5` matrix with entries strictly below `p` to limbs `1..5` of a
canonical `Quintic`, adding limb `0` to coordinate `0`. -/
theorem frob_apply_correct (x : quintic.Quintic) (m : FrobMat)
    (hx : Canon5 x)
    (hm : ∀ i < 4, ∀ j < 5, (q5Limb (m.val[i]?.getD (Array.repeat 5#usize 0#u64)) j).val < p) :
    let j := algebraMap F F5
    let rowVal (i : ℕ) : F5 :=
      let r := m.val[i]?.getD (Array.repeat 5#usize 0#u64)
      eval5 ((q5Limb r 0).val : F) ((q5Limb r 1).val : F) ((q5Limb r 2).val : F)
        ((q5Limb r 3).val : F) ((q5Limb r 4).val : F)
    ∃ z, quintic.frob_apply x m = Result.ok z ∧ Canon5 z ∧
      absF5 z = j (absM31 (q5Limb x 0)) +
        j (absM31 (q5Limb x 1)) * rowVal 0 +
        j (absM31 (q5Limb x 2)) * rowVal 1 +
        j (absM31 (q5Limb x 3)) * rowVal 2 +
        j (absM31 (q5Limb x 4)) * rowVal 3 := by
  have hgood : fgood m :=
    ⟨⟨hm 0 (by decide) 0 (by decide), hm 0 (by decide) 1 (by decide), hm 0 (by decide) 2 (by decide),
      hm 0 (by decide) 3 (by decide), hm 0 (by decide) 4 (by decide)⟩,
     ⟨hm 1 (by decide) 0 (by decide), hm 1 (by decide) 1 (by decide), hm 1 (by decide) 2 (by decide),
      hm 1 (by decide) 3 (by decide), hm 1 (by decide) 4 (by decide)⟩,
     ⟨hm 2 (by decide) 0 (by decide), hm 2 (by decide) 1 (by decide), hm 2 (by decide) 2 (by decide),
      hm 2 (by decide) 3 (by decide), hm 2 (by decide) 4 (by decide)⟩,
     ⟨hm 3 (by decide) 0 (by decide), hm 3 (by decide) 1 (by decide), hm 3 (by decide) 2 (by decide),
      hm 3 (by decide) 3 (by decide), hm 3 (by decide) 4 (by decide)⟩⟩
  obtain ⟨z, ez, cz, rz⟩ := frob_matrix_apply x m hx hgood
  refine ⟨z, ez, cz, ?_⟩
  simpa only [vec5Val, fvec, fcol, eval5, map_natCast] using rz

/-- **`frob_apply` with `FROB1`** computes the Frobenius endomorphism `x ↦ x^p` on `F5`. -/
theorem frob1_correct (x : quintic.Quintic) (hx : Canon5 x) :
    ∃ z, quintic.frob_apply x quintic.FROB1 = Result.ok z ∧ Canon5 z ∧ absF5 z = absF5 x ^ p := by
  simpa only [pow_one] using frob_power x quintic.FROB1 1 hx frob_table1.1 (by rw [pow_one]; exact frob_table1.2)

/-- **`frob_apply` with `FROB2`** computes `x ↦ x^(p^2)` on `F5`. -/
theorem frob2_correct (x : quintic.Quintic) (hx : Canon5 x) :
    ∃ z, quintic.frob_apply x quintic.FROB2 = Result.ok z ∧ Canon5 z ∧ absF5 z = absF5 x ^ (p ^ 2) :=
  frob_power x quintic.FROB2 2 hx frob_table2.1 frob_table2.2

/-! ### Norm, zero test, `inv_f`, and `Quintic::try_inv` -/

private noncomputable def adjoint5 (x : F5) : F5 :=
  let a := x ^ p * x ^ (p ^ 2 : ℕ)
  a * a ^ (p ^ 2 : ℕ)

private theorem norm_fixed5 (x : F5) : (x * adjoint5 x) ^ p = x * adjoint5 x := by
  have : Finite F5 := Nat.finite_of_card_ne_zero (by rw [card_f5]; exact pow_ne_zero _ prime_p.ne_zero)
  let _ := Fintype.ofFinite F5
  have hx : x ^ (p ^ 5 : ℕ) = x := by
    rw [← card_f5, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  have ha : adjoint5 x = x ^ p * x ^ (p ^ 2 : ℕ) * (x ^ (p ^ 3 : ℕ) * x ^ (p ^ 4 : ℕ)) := by
    unfold adjoint5
    dsimp only
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_succ' p 2, ← pow_add p 2 2]
  rw [ha, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_succ, ← pow_succ, ← pow_succ, ← pow_two p, hx]
  ring

private theorem norm_base5 (x : F5) : ∃ a : F, algebraMap F F5 a = x * adjoint5 x := by
  have h := (Subfield.mem_bot_iff_pow_eq_self F5 p).mpr (norm_fixed5 x)
  obtain ⟨k, e⟩ := (mem_bot_iff_intCast p F5).mp h
  exact ⟨k, by rw [map_intCast, e]⟩

private theorem norm_limb5 (x y : quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y)
    (h : absF5 y = adjoint5 (absF5 x)) :
    let w := fun i j => wide5 (q5Limb x i) (q5Limb y j)
    let add := U64.wrapping_add
    let v := fold64 (add (add (add (w 1 4) (w 2 3)) (w 3 2)) (w 4 1))
    ∃ z, quintic.red1 (add (w 0 0) (U64.wrapping_mul 6#u64 v)) = Result.ok z ∧
      CanonM31 z ∧ algebraMap F F5 (absM31 z) = absF5 x * adjoint5 (absF5 x) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  have u := product_fit x0 y0
  have v := fold_fit_p (sum_fit (sum_fit (sum_fit (product_fit x1 y4) (product_fit x2 y3)
    (by decide)) (product_fit x3 y2) (by decide)) (product_fit x4 y1) (by decide))
  obtain ⟨z, ez, cz, rz⟩ := reduce_fit (sum_fit u (six_fit_p v) (by decide))
  obtain ⟨a, ha⟩ := norm_base5 (absF5 x)
  refine ⟨z, ez, cz, ?_⟩
  rw [← ha]
  congr 1
  rw [rz, ← base_coord a, ha, ← h, absF5, absF5, ← eval5_mul, constant_coord]

private theorem all_eq_u32 (xs ys : List U32) (h : xs.length = ys.length) :
    (List.allM (fun (x, y) => do
      let b ← core.cmp.PartialEqU32.ne x y
      Result.ok (decide (¬ b = true))) (List.zip xs ys)) =
    Result.ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => cases ys; rfl; simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have e := ih ys (by simpa using h)
      by_cases eq : a = b
      · subst b
        simp [liftFun2] at e ⊢
        exact e
      · have ne : a.val ≠ b.val := fun v => eq (UScalar.val_eq_imp _ _ v)
        simp [liftFun2, eq, ne]
        rfl

theorem quintic_eq_val (x y : quintic.Quintic) :
    quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq x y = Result.ok (decide (x.val = y.val)) := by
  unfold quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq core.array.equality.PartialEqArray.eq
  have h : x.val.length = y.val.length := by rw [x.property, y.property]
  rw [ite_eq_left (show x.length = y.length from h)]
  exact all_eq_u32 _ _ h

theorem quintic_zero_iff (x : quintic.Quintic) (hx : Canon5 x) :
    x.val = quintic.Quintic.ZERO.val ↔ absF5 x = 0 := by
  constructor
  · intro h
    rw [show x = quintic.Quintic.ZERO from Aeneas.Std.Array.ext _ _ h, quintic_zero_correct.2]
  intro h
  have l (i : Fin 5) (hi : CanonM31 (q5Limb x i.val)) : q5Limb x i.val = 0#u32 := by
    have e := congrFun ((quintic_coords x).symm.trans
      ((congrArg quinticBasis (h.trans quintic_zero_correct.2.symm)).trans
        (quintic_coords quintic.Quintic.ZERO))) i
    have hz : q5Limb quintic.Quintic.ZERO i.val = 0#u32 := by
      rw [quintic.Quintic.ZERO]; fin_cases i <;> rfl
    rw [hz] at e
    apply UScalar.val_eq_imp
    have u := congrArg ZMod.val e
    rw [absM31, absM31, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi] at u
    exact u
  obtain ⟨a, b, c, d, e⟩ := hx
  have h0 : q5Limb x 0 = 0#u32 := l 0 a
  have h1 : q5Limb x 1 = 0#u32 := l 1 b
  have h2 : q5Limb x 2 = 0#u32 := l 2 c
  have h3 : q5Limb x 3 = 0#u32 := l 3 d
  have h4 : q5Limb x 4 = 0#u32 := l 4 e
  rw [← expand_five x, h0, h1, h2, h3, h4, quintic.Quintic.ZERO]
  rfl

theorem quintic_one_iff (x : quintic.Quintic) (hx : Canon5 x) :
    x.val = quintic.Quintic.ONE.val ↔ absF5 x = 1 := by
  constructor
  · intro h
    rw [show x = quintic.Quintic.ONE from Aeneas.Std.Array.ext _ _ h, quintic_one_correct.2]
  intro h
  have l (i : Fin 5) (hi : CanonM31 (q5Limb x i.val)) :
      q5Limb x i.val = q5Limb quintic.Quintic.ONE i.val := by
    have e := congrFun ((quintic_coords x).symm.trans
      ((congrArg quinticBasis (h.trans quintic_one_correct.2.symm)).trans
        (quintic_coords quintic.Quintic.ONE))) i
    have ho : CanonM31 (q5Limb quintic.Quintic.ONE i.val) := by
      fin_cases i
      · exact quintic_one_correct.1.1
      · exact quintic_one_correct.1.2.1
      · exact quintic_one_correct.1.2.2.1
      · exact quintic_one_correct.1.2.2.2.1
      · exact quintic_one_correct.1.2.2.2.2
    apply UScalar.val_eq_imp
    have u := congrArg ZMod.val e
    rw [absM31, absM31, ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt ho] at u
    exact u
  obtain ⟨a, b, c, d, e⟩ := hx
  have h0 : q5Limb x 0 = q5Limb quintic.Quintic.ONE 0 := l 0 a
  have h1 : q5Limb x 1 = q5Limb quintic.Quintic.ONE 1 := l 1 b
  have h2 : q5Limb x 2 = q5Limb quintic.Quintic.ONE 2 := l 2 c
  have h3 : q5Limb x 3 = q5Limb quintic.Quintic.ONE 3 := l 3 d
  have h4 : q5Limb x 4 = q5Limb quintic.Quintic.ONE 4 := l 4 e
  rw [← expand_five x, h0, h1, h2, h3, h4, expand_five]

/-- **`inv_f`** computes the exact multiplicative inverse in `F5 = F[X] / (X^5 - X - 6)` via Itoh–Tsujii. -/
theorem inv_f_correct (x : quintic.Quintic) (hx : Canon5 x) :
    ∃ r, quintic.inv_f x = Result.ok r ∧
      (r = none ↔ absF5 x = 0) ∧
      (∀ z, r = some z → Canon5 z ∧ absF5 z = (absF5 x)⁻¹) := by
  by_cases h : absF5 x = 0
  · refine ⟨none, ?_, by simp [h], by simp⟩
    simp only [quintic.inv_f, quintic_eq_val, (quintic_zero_iff x hx).mpr h,
      decide_true, bind_ok, ↓reduceIte]
  obtain ⟨t1, et1, ct1, rt1⟩ := frob1_correct x hx
  obtain ⟨a, ea, ca, ra⟩ := quintic_mul_correct x t1 hx ct1
  obtain ⟨b, eb, cb, rb⟩ := frob1_correct a ca
  obtain ⟨c, ec, cc, rc⟩ := frob2_correct b cb
  obtain ⟨y, ey, cy, ry⟩ := quintic_mul_correct b c cb cc
  have hb_eq : absF5 b = absF5 x ^ p * absF5 x ^ (p ^ 2 : ℕ) := by
    rw [rb, ra, rt1, mul_pow, ← pow_mul, ← pow_two]
  have adj : absF5 y = adjoint5 (absF5 x) := by
    rw [ry, rc, hb_eq]; rfl
  obtain ⟨n, en, cn, rn⟩ := norm_limb5 x y hx cy adj
  obtain ⟨m, em, cm, rm⟩ := m31_inv_chain_correct n cn
  obtain ⟨z, ez, cz, rz⟩ := quintic_mul_m31_correct y m cy cm
  refine ⟨some z, ?_, by simp [h], ?_⟩
  · have ne := mt (quintic_zero_iff x hx).mp h
    simp only [wide5] at en
    simp only [quintic.inv_f, quintic_eq_val, ne, decide_false, Bool.false_eq_true, ↓reduceIte,
      bind_ok, bind_lift, cn_add64, cn_mul64, et1, ea, eb, ec, ey,
      q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, rem_p_eq, en, em, ez]
  · intro w hw
    cases hw
    refine ⟨cz, ?_⟩
    have hadj_ne : adjoint5 (absF5 x) ≠ 0 := by
      unfold adjoint5
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ h))
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ h)))
    rw [rz, rm, map_inv₀, rn, adj, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hadj_ne, one_mul]

/-- **`Quintic::try_inv`** computes the exact multiplicative inverse in `F5`. -/
theorem quintic_try_inv_correct (x : quintic.Quintic) (hx : Canon5 x) :
    ∃ r, quintic.Quintic.try_inv x = Result.ok r ∧
      (r = none ↔ absF5 x = 0) ∧
      (∀ z, r = some z → Canon5 z ∧ absF5 z = (absF5 x)⁻¹) :=
  inv_f_correct x hx

/-! ## Packing, dot products, and rational circle parameterisation -/

private theorem pack_coefficients (a b c d e f g h i j k l m n o p q r s t : F) :
    let u := j + n + r
    let v := o + s
    eval5 (a + 6 * u) (b + f + u + 6 * v) (c + g + k + v + 6 * t) (d + h + l + p + t) (e + i + m + q) =
      eval5 a b c d e + xF5 * eval5 f g h i j + xF5 ^ 2 * eval5 k l m n o + xF5 ^ 3 * eval5 p q r s t := by
  simp only [eval5, map_add, map_mul, map_ofNat]
  generalize hx : xF5 = x
  have eq := root5
  rw [hx] at eq
  let z := algebraMap F F5
  linear_combination -(z j + z n + z r + (z o + z s) * x + z t * x ^ 2) * eq

private theorem pack_scale {x : U64} {a : F} {n : ℕ} (h : Fits5 x n a) (hn : n ≤ 10737418238) :
    Fits5 (U64.wrapping_mul 6#u64 x) 64424509428 (6 * a) :=
  six_fit ⟨le_trans h.1 hn, h.2⟩

/-- **`pack_base4`** packs four `Quintic` elements as `a + X*b + X^2*c + X^3*d` in `F5`. -/
theorem pack_base4_correct (u : Array quintic.Quintic 4#usize) (a b c d : quintic.Quintic)
    (ea : Array.index_usize u 0#usize = Result.ok a)
    (eb : Array.index_usize u 1#usize = Result.ok b)
    (ec : Array.index_usize u 2#usize = Result.ok c)
    (ed : Array.index_usize u 3#usize = Result.ok d)
    (ha : Canon5 a) (hb : Canon5 b) (hc : Canon5 c) (hd : Canon5 d) :
    ∃ z, quintic.pack_base4 u = Result.ok z ∧ Canon5 z ∧
      absF5 z = absF5 a + xF5 * absF5 b + xF5 ^ 2 * absF5 c + xF5 ^ 3 * absF5 d := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := ha
  obtain ⟨b0, b1, b2, b3, b4⟩ := hb
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  obtain ⟨d0, d1, d2, d3, d4⟩ := hd
  have t0 := sum_fit (sum_fit (limb_fit b4) (limb_fit c3) (by decide)) (limb_fit d2) (by decide)
  have t1 := sum_fit (limb_fit c4) (limb_fit d3) (by decide)
  have r0 := sum_fit (limb_fit a0) (pack_scale t0 (by decide)) (by decide)
  have r1 := sum_fit (sum_fit (sum_fit (limb_fit a1) (limb_fit b0) (by decide)) t0 (by decide))
    (pack_scale t1 (by decide)) (by decide)
  have r2 := sum_fit (sum_fit (sum_fit (sum_fit (limb_fit a2) (limb_fit b1) (by decide))
    (limb_fit c0) (by decide)) t1 (by decide)) (pack_scale (limb_fit d4) (by decide)) (by decide)
  have r3 := sum_fit (sum_fit (sum_fit (sum_fit (limb_fit a3) (limb_fit b2) (by decide))
    (limb_fit c1) (by decide)) (limb_fit d0) (by decide)) (limb_fit d4) (by decide)
  have r4 := sum_fit (sum_fit (sum_fit (limb_fit a4) (limb_fit b3) (by decide))
    (limb_fit c2) (by decide)) (limb_fit d1) (by decide)
  obtain ⟨z0, e0, h0, v0⟩ := reduce_fit r0
  obtain ⟨z1, e1, h1, v1⟩ := reduce_fit r1
  obtain ⟨z2, e2, h2, v2⟩ := reduce_fit r2
  obtain ⟨z3, e3, h3, v3⟩ := reduce_fit r3
  obtain ⟨z4, e4, h4, v4⟩ := reduce_fit r4
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨h0, h1, h2, h3, h4⟩, ?_⟩
  · simp only [quintic.pack_base4, ea, eb, ec, ed, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      e0, e1, e2, e3, e4, bind_ok, bind_lift, cn_add64, cn_mul64, five]
  · rw [abs_five, v0, v1, v2, v3, v4]
    exact pack_coefficients _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ### `DenseDot` and `sum_products*` -/

noncomputable def evalWide5 (s : Array U64 5#usize) : F5 :=
  eval5 (q5Limb s 0).val (q5Limb s 1).val (q5Limb s 2).val (q5Limb s 3).val (q5Limb s 4).val

/-- Invariant for `DenseDot` after `n` pushed products. -/
def DenseDotInv (d : quintic.DenseDot) (n : ℕ) (v : F5) : Prop :=
  (∀ i < 5, (q5Limb d.sums i).val ≤ n * cap5) ∧ evalWide5 d.sums = v

private theorem q5_set_untouched {α : Type} [Inhabited α] (a : Array α 5#usize)
    (i : Usize) (x : α) (j : ℕ) (hij : i.val ≠ j) (hj : j < 5) :
    q5Limb (Aeneas.Std.Array.set a i x) j = q5Limb a j := by
  have hlen : j < a.val.length := by rw [a.property]; exact hj
  have hlen' : j < (a.val.set i.val x).length := by rw [List.length_set]; exact hlen
  simp only [q5Limb, Aeneas.Std.Array.set_val_eq, List.getElem?_eq_getElem hlen,
    List.getElem?_eq_getElem hlen', Option.getD_some, List.getElem_set_ne hij]

private theorem q5_set_all {α : Type} (a : Array α 5#usize) (v0 v1 v2 v3 v4 : α) :
    Aeneas.Std.Array.set (Aeneas.Std.Array.set (Aeneas.Std.Array.set
      (Aeneas.Std.Array.set (Aeneas.Std.Array.set a 0#usize v0) 1#usize v1)
      2#usize v2) 3#usize v3) 4#usize v4 = five v0 v1 v2 v3 v4 := by
  apply Aeneas.Std.Array.ext
  have h : a.val.length = 5 := a.property
  simp only [Aeneas.Std.Array.set_val_eq, UScalar.ofNatCore_val_eq, five, Array.make_val]
  generalize a.val = l at h ⊢
  match l with
  | [_, _, _, _, _] => rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h

theorem dense_dot_new_correct :
    ∃ d, quintic.DenseDot.new = Result.ok d ∧ DenseDotInv d 0 0 := by
  refine ⟨⟨Array.repeat 5#usize 0#u64⟩, rfl, ?_, ?_⟩
  · intro i hi; interval_cases i <;> decide
  · change eval5 (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) = 0
    simp [eval5]

theorem dense_dot_push_correct {d : quintic.DenseDot} {n : ℕ} {v : F5}
    (hd : DenseDotInv d n v) (room : (n + 1) * cap5 < 18446744073709551616)
    {x y : quintic.Quintic} (hx : Canon5 x) (hy : Canon5 y) :
    ∃ t, quintic.DenseDot.push d x y = Result.ok t ∧ DenseDotInv t (n + 1) (v + absF5 x * absF5 y) := by
  obtain ⟨r, er, a, b, c, d', e, ha, hb, hc, hd', he, hval⟩ := quintic_mul_raw_correct x y hx hy
  let w : ℕ → U64 := fun i => U64.wrapping_add (q5Limb d.sums i) (q5Limb r i)
  refine ⟨⟨five (w 0) (w 1) (w 2) (w 3) (w 4)⟩, ?_, ?_⟩
  · simp only [quintic.DenseDot.push, er, bind_lift, bind_ok, cn_add64,
      q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      q5_write_at _ 0#usize _ (by decide), q5_write_at _ 1#usize _ (by decide),
      q5_write_at _ 2#usize _ (by decide), q5_write_at _ 3#usize _ (by decide),
      q5_write_at _ 4#usize _ (by decide)]
    simp only [q5_set_untouched _ 0#usize _ 1 (by decide) (by decide),
      q5_set_untouched _ 0#usize _ 2 (by decide) (by decide),
      q5_set_untouched _ 0#usize _ 3 (by decide) (by decide),
      q5_set_untouched _ 0#usize _ 4 (by decide) (by decide),
      q5_set_untouched _ 1#usize _ 2 (by decide) (by decide),
      q5_set_untouched _ 1#usize _ 3 (by decide) (by decide),
      q5_set_untouched _ 1#usize _ 4 (by decide) (by decide),
      q5_set_untouched _ 2#usize _ 3 (by decide) (by decide),
      q5_set_untouched _ 2#usize _ 4 (by decide) (by decide),
      q5_set_untouched _ 3#usize _ 4 (by decide) (by decide), q5_set_all]
    rfl
  · have fits {i : ℕ} {z : F} (hi : i < 5) (hf : Fits5 (q5Limb r i) cap5 z) :
        Fits5 (w i) ((n + 1) * cap5) ((q5Limb d.sums i).val + z) := by
      rw [Nat.succ_mul] at room ⊢
      exact sum_fit ⟨hd.1 i hi, rfl⟩ hf room
    have e0 := fits (by decide) ha
    have e1 := fits (by decide) hb
    have e2 := fits (by decide) hc
    have e3 := fits (by decide) hd'
    have e4 := fits (by decide) he
    refine ⟨?_, ?_⟩
    · intro i hi
      interval_cases i <;> first | exact e0.1 | exact e1.1 | exact e2.1 | exact e3.1 | exact e4.1
    · change eval5 (w 0).val (w 1).val (w 2).val (w 3).val (w 4).val = _
      rw [e0.2, e1.2, e2.2, e3.2, e4.2, eval5_add, hval, ← hd.2]
      rfl

theorem dense_dot_finish_correct (d : quintic.DenseDot) :
    ∃ z, quintic.DenseDot.finish d = Result.ok z ∧ Canon5 z ∧ absF5 z = evalWide5 d.sums := by
  obtain ⟨z0, e0, c0, v0⟩ := red_u64_correct (q5Limb d.sums 0)
  obtain ⟨z1, e1, c1, v1⟩ := red_u64_correct (q5Limb d.sums 1)
  obtain ⟨z2, e2, c2, v2⟩ := red_u64_correct (q5Limb d.sums 2)
  obtain ⟨z3, e3, c3, v3⟩ := red_u64_correct (q5Limb d.sums 3)
  obtain ⟨z4, e4, c4, v4⟩ := red_u64_correct (q5Limb d.sums 4)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · simp only [quintic.DenseDot.finish, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      e0, e1, e2, e3, e4, bind_ok, five]
  · rw [abs_five, v0, v1, v2, v3, v4]; rfl

private theorem arr_idxD {α : Type} {n : Usize} (a : Array α n) (i : Usize) (k : ℕ) (d : α)
    (hk : i.val = k) (hi : k < n.val) :
    Array.index_usize a i = Result.ok (a.val.getD k d) := by
  have hlt : i.val < n.val := hk ▸ hi
  rw [index_ok a i hlt]
  congr 1
  have hlen : k < a.val.length := by rw [a.property]; exact hi
  rw [List.getD_eq_getElem _ _ hlen]
  subst hk
  rfl

theorem sum_products2_correct (x y : Array quintic.Quintic 2#usize)
    (hx : ∀ i < 2, Canon5 (x.val.getD i quintic.Quintic.ZERO))
    (hy : ∀ i < 2, Canon5 (y.val.getD i quintic.Quintic.ZERO)) :
    ∃ z, quintic.sum_products2 x y = Result.ok z ∧ Canon5 z ∧
      absF5 z = absF5 (x.val.getD 0 quintic.Quintic.ZERO) * absF5 (y.val.getD 0 quintic.Quintic.ZERO) +
        absF5 (x.val.getD 1 quintic.Quintic.ZERO) * absF5 (y.val.getD 1 quintic.Quintic.ZERO) := by
  obtain ⟨d0, ed0, hd0⟩ := dense_dot_new_correct
  have ix0 := arr_idxD x 0#usize 0 quintic.Quintic.ZERO rfl (by decide)
  have ix1 := arr_idxD x 1#usize 1 quintic.Quintic.ZERO rfl (by decide)
  have iy0 := arr_idxD y 0#usize 0 quintic.Quintic.ZERO rfl (by decide)
  have iy1 := arr_idxD y 1#usize 1 quintic.Quintic.ZERO rfl (by decide)
  obtain ⟨d1, ed1, hd1⟩ := dense_dot_push_correct hd0 (by decide) (hx 0 (by decide)) (hy 0 (by decide))
  obtain ⟨d2, ed2, hd2⟩ := dense_dot_push_correct hd1 (by decide) (hx 1 (by decide)) (hy 1 (by decide))
  obtain ⟨z, ez, cz, rz⟩ := dense_dot_finish_correct d2
  refine ⟨z, ?_, cz, ?_⟩
  · simp only [quintic.sum_products2, ed0, ix0, iy0, ed1, ix1, iy1, ed2, ez, bind_ok]
  · rw [rz, hd2.2, zero_add]

theorem sum_products3_correct (x y : Array quintic.Quintic 3#usize)
    (hx : ∀ i < 3, Canon5 (x.val.getD i quintic.Quintic.ZERO))
    (hy : ∀ i < 3, Canon5 (y.val.getD i quintic.Quintic.ZERO)) :
    ∃ z, quintic.sum_products3 x y = Result.ok z ∧ Canon5 z ∧
      absF5 z = absF5 (x.val.getD 0 quintic.Quintic.ZERO) * absF5 (y.val.getD 0 quintic.Quintic.ZERO) +
        absF5 (x.val.getD 1 quintic.Quintic.ZERO) * absF5 (y.val.getD 1 quintic.Quintic.ZERO) +
        absF5 (x.val.getD 2 quintic.Quintic.ZERO) * absF5 (y.val.getD 2 quintic.Quintic.ZERO) := by
  obtain ⟨d0, ed0, hd0⟩ := dense_dot_new_correct
  have ix0 := arr_idxD x 0#usize 0 quintic.Quintic.ZERO rfl (by decide)
  have ix1 := arr_idxD x 1#usize 1 quintic.Quintic.ZERO rfl (by decide)
  have ix2 := arr_idxD x 2#usize 2 quintic.Quintic.ZERO rfl (by decide)
  have iy0 := arr_idxD y 0#usize 0 quintic.Quintic.ZERO rfl (by decide)
  have iy1 := arr_idxD y 1#usize 1 quintic.Quintic.ZERO rfl (by decide)
  have iy2 := arr_idxD y 2#usize 2 quintic.Quintic.ZERO rfl (by decide)
  obtain ⟨d1, ed1, hd1⟩ := dense_dot_push_correct hd0 (by decide) (hx 0 (by decide)) (hy 0 (by decide))
  obtain ⟨d2, ed2, hd2⟩ := dense_dot_push_correct hd1 (by decide) (hx 1 (by decide)) (hy 1 (by decide))
  obtain ⟨d3, ed3, hd3⟩ := dense_dot_push_correct hd2 (by decide) (hx 2 (by decide)) (hy 2 (by decide))
  obtain ⟨z, ez, cz, rz⟩ := dense_dot_finish_correct d3
  refine ⟨z, ?_, cz, ?_⟩
  · simp only [quintic.sum_products3, ed0, ix0, iy0, ed1, ix1, iy1, ed2, ix2, iy2, ed3, ez, bind_ok]
  · rw [rz, hd3.2, zero_add]

theorem sum_products4_correct (x y : Array quintic.Quintic 4#usize)
    (hx : ∀ i < 4, Canon5 (x.val.getD i quintic.Quintic.ZERO))
    (hy : ∀ i < 4, Canon5 (y.val.getD i quintic.Quintic.ZERO)) :
    ∃ z, quintic.sum_products4 x y = Result.ok z ∧ Canon5 z ∧
      absF5 z = absF5 (x.val.getD 0 quintic.Quintic.ZERO) * absF5 (y.val.getD 0 quintic.Quintic.ZERO) +
        absF5 (x.val.getD 1 quintic.Quintic.ZERO) * absF5 (y.val.getD 1 quintic.Quintic.ZERO) +
        absF5 (x.val.getD 2 quintic.Quintic.ZERO) * absF5 (y.val.getD 2 quintic.Quintic.ZERO) +
        absF5 (x.val.getD 3 quintic.Quintic.ZERO) * absF5 (y.val.getD 3 quintic.Quintic.ZERO) := by
  obtain ⟨d0, ed0, hd0⟩ := dense_dot_new_correct
  have ix0 := arr_idxD x 0#usize 0 quintic.Quintic.ZERO rfl (by decide)
  have ix1 := arr_idxD x 1#usize 1 quintic.Quintic.ZERO rfl (by decide)
  have ix2 := arr_idxD x 2#usize 2 quintic.Quintic.ZERO rfl (by decide)
  have ix3 := arr_idxD x 3#usize 3 quintic.Quintic.ZERO rfl (by decide)
  have iy0 := arr_idxD y 0#usize 0 quintic.Quintic.ZERO rfl (by decide)
  have iy1 := arr_idxD y 1#usize 1 quintic.Quintic.ZERO rfl (by decide)
  have iy2 := arr_idxD y 2#usize 2 quintic.Quintic.ZERO rfl (by decide)
  have iy3 := arr_idxD y 3#usize 3 quintic.Quintic.ZERO rfl (by decide)
  obtain ⟨d1, ed1, hd1⟩ := dense_dot_push_correct hd0 (by decide) (hx 0 (by decide)) (hy 0 (by decide))
  obtain ⟨d2, ed2, hd2⟩ := dense_dot_push_correct hd1 (by decide) (hx 1 (by decide)) (hy 1 (by decide))
  obtain ⟨d3, ed3, hd3⟩ := dense_dot_push_correct hd2 (by decide) (hx 2 (by decide)) (hy 2 (by decide))
  obtain ⟨d4, ed4, hd4⟩ := dense_dot_push_correct hd3 (by decide) (hx 3 (by decide)) (hy 3 (by decide))
  obtain ⟨z, ez, cz, rz⟩ := dense_dot_finish_correct d4
  refine ⟨z, ?_, cz, ?_⟩
  · simp only [quintic.sum_products4, ed0, ix0, iy0, ed1, ix1, iy1, ed2, ix2, iy2, ed3, ix3, iy3,
      ed4, ez, bind_ok]
  · rw [rz, hd4.2, zero_add]

theorem sum_products3_prepared_correct (x : Array quintic.Prepared 3#usize) (y : Array quintic.Quintic 3#usize)
    (p0 p1 p2 : quintic.Prepared)
    (ep0 : Array.index_usize x 0#usize = Result.ok p0)
    (ep1 : Array.index_usize x 1#usize = Result.ok p1)
    (ep2 : Array.index_usize x 2#usize = Result.ok p2)
    (hp0 : Canon5 p0.value) (hp1 : Canon5 p1.value) (hp2 : Canon5 p2.value)
    (hy : ∀ i < 3, Canon5 (y.val.getD i quintic.Quintic.ZERO)) :
    ∃ z, quintic.sum_products3_prepared x y = Result.ok z ∧ Canon5 z ∧
      absF5 z = absF5 p0.value * absF5 (y.val.getD 0 quintic.Quintic.ZERO) +
        absF5 p1.value * absF5 (y.val.getD 1 quintic.Quintic.ZERO) +
        absF5 p2.value * absF5 (y.val.getD 2 quintic.Quintic.ZERO) := by
  obtain ⟨d0, ed0, hd0⟩ := dense_dot_new_correct
  have iy0 := arr_idxD y 0#usize 0 quintic.Quintic.ZERO rfl (by decide)
  have iy1 := arr_idxD y 1#usize 1 quintic.Quintic.ZERO rfl (by decide)
  have iy2 := arr_idxD y 2#usize 2 quintic.Quintic.ZERO rfl (by decide)
  obtain ⟨d1, ed1, hd1⟩ := dense_dot_push_correct hd0 (by decide) hp0 (hy 0 (by decide))
  obtain ⟨d2, ed2, hd2⟩ := dense_dot_push_correct hd1 (by decide) hp1 (hy 1 (by decide))
  obtain ⟨d3, ed3, hd3⟩ := dense_dot_push_correct hd2 (by decide) hp2 (hy 2 (by decide))
  obtain ⟨z, ez, cz, rz⟩ := dense_dot_finish_correct d3
  refine ⟨z, ?_, cz, ?_⟩
  · simp only [quintic.sum_products3_prepared, ed0, ep0, iy0, ed1, ep1, iy1, ed2, ep2, iy2, ed3, ez,
      bind_ok]
  · rw [rz, hd3.2, zero_add]

/-! ### `ScalarDot` and `m31_dot` -/

abbrev productCap5 : ℕ := 4611686009837453316

/-- Invariant for `ScalarDot` after `n` pushed terms (with 4-product fold cadence). -/
def ScalarDotInv (s : quintic.ScalarDot) (n : ℕ) (v : F5) : Prop :=
  s.count.val = n ∧
  (∀ i < 5, (q5Limb s.sums i).val ≤ (n % 4) * productCap5 + 10737418238) ∧
  evalWide5 s.sums = v

theorem scalar_dot_new_correct :
    ∃ s, quintic.ScalarDot.new = Result.ok s ∧ ScalarDotInv s 0 0 := by
  refine ⟨⟨Array.repeat 5#usize 0#u64, 0#usize⟩, rfl, rfl, ?_, ?_⟩
  · intro i hi; interval_cases i <;> decide
  · change eval5 (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) = 0
    simp [eval5]

private theorem q5_limb_five0 {α : Type} [Inhabited α] (a b c d e : α) : q5Limb (five a b c d e) 0 = a := rfl
private theorem q5_limb_five1 {α : Type} [Inhabited α] (a b c d e : α) : q5Limb (five a b c d e) 1 = b := rfl
private theorem q5_limb_five2 {α : Type} [Inhabited α] (a b c d e : α) : q5Limb (five a b c d e) 2 = c := rfl
private theorem q5_limb_five3 {α : Type} [Inhabited α] (a b c d e : α) : q5Limb (five a b c d e) 3 = d := rfl
private theorem q5_limb_five4 {α : Type} [Inhabited α] (a b c d e : α) : q5Limb (five a b c d e) 4 = e := rfl

private def dotAcc (s : quintic.ScalarDot) (x : quintic.Quintic) (y : m31.M31) (i : ℕ) : U64 :=
  U64.wrapping_add (q5Limb s.sums i) (wide5 (q5Limb x i) y)

private theorem bind_index_mut4 {α β : Type} [Inhabited α] (a : Array α 5#usize)
    (f : α → (α → Array α 5#usize) → Result β) :
    (do let (x, back) ← Array.index_mut_usize a 4#usize; f x back) =
    f (q5Limb a 4) (Aeneas.Std.Array.set a 4#usize) := by
  have h : Array.index_mut_usize a 4#usize = Result.ok (q5Limb a 4, Aeneas.Std.Array.set a 4#usize) := by
    simp [Array.index_mut_usize, q5_idx4]
  rw [h, bind_ok]
  rfl

private theorem scalar_dot_push_eval (s : quintic.ScalarDot) (x : quintic.Quintic) (y : m31.M31) :
    quintic.ScalarDot.push s x y =
      Result.ok (if (Usize.wrapping_add s.count 1#usize &&& 3#usize) = 0#usize
        then ⟨five (fold64 (dotAcc s x y 0)) (fold64 (dotAcc s x y 1)) (fold64 (dotAcc s x y 2))
                (fold64 (dotAcc s x y 3)) (fold64 (dotAcc s x y 4)),
              Usize.wrapping_add s.count 1#usize⟩
        else ⟨five (dotAcc s x y 0) (dotAcc s x y 1) (dotAcc s x y 2)
                (dotAcc s x y 3) (dotAcc s x y 4),
              Usize.wrapping_add s.count 1#usize⟩) := by
  unfold quintic.ScalarDot.push
  simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, bind_lift, bind_ok,
    cn_add64, cn_mul64, cn_add_usize,
    q5_write_at _ 0#usize _ (by decide), q5_write_at _ 1#usize _ (by decide),
    q5_write_at _ 2#usize _ (by decide), q5_write_at _ 3#usize _ (by decide),
    bind_index_mut4]
  simp only [q5_set_untouched _ 0#usize _ 1 (by decide) (by decide),
    q5_set_untouched _ 0#usize _ 2 (by decide) (by decide),
    q5_set_untouched _ 0#usize _ 3 (by decide) (by decide),
    q5_set_untouched _ 0#usize _ 4 (by decide) (by decide),
    q5_set_untouched _ 1#usize _ 2 (by decide) (by decide),
    q5_set_untouched _ 1#usize _ 3 (by decide) (by decide),
    q5_set_untouched _ 1#usize _ 4 (by decide) (by decide),
    q5_set_untouched _ 2#usize _ 3 (by decide) (by decide),
    q5_set_untouched _ 2#usize _ 4 (by decide) (by decide),
    q5_set_untouched _ 3#usize _ 4 (by decide) (by decide), q5_set_all]
  split_ifs with h
  · simp only [fold_eq, bind_ok, q5_write_at _ 4#usize _ (by decide), q5_set_all,
      q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
    rfl
  · rfl

private theorem dotAcc_fit {s : quintic.ScalarDot} {n : ℕ} {v : F5}
    (hs : ScalarDotInv s n v) {x : quintic.Quintic} {y : m31.M31}
    (hx : Canon5 x) (hy : CanonM31 y) (i : ℕ) (hi : i < 5) :
    Fits5 (dotAcc s x y i) ((n % 4 + 1) * productCap5 + 10737418238)
      ((q5Limb s.sums i).val + absM31 (q5Limb x i) * absM31 y) := by
  have cx : CanonM31 (q5Limb x i) := (canon5_forall x).mp hx i hi
  have hr : n % 4 ≤ 3 := Nat.le_of_lt_succ (Nat.mod_lt n (by decide : 0 < 4))
  have hlt : (n % 4) * productCap5 + 10737418238 + productCap5 < 18446744073709551616 :=
    lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right productCap5 hr) _) _)
      (by norm_num [productCap5])
  have hsum := sum_fit (show Fits5 (q5Limb s.sums i) ((n % 4) * productCap5 + 10737418238)
      (q5Limb s.sums i).val from ⟨hs.2.1 i hi, rfl⟩)
    (product_fit cx hy) hlt
  unfold dotAcc
  refine ⟨?_, hsum.2⟩
  rw [Nat.add_mul, one_mul, Nat.add_right_comm]
  exact hsum.1

theorem scalar_dot_push_correct {s : quintic.ScalarDot} {n : ℕ} {v : F5}
    (hs : ScalarDotInv s n v) (hcnt : n + 1 < UScalar.size .Usize)
    {x : quintic.Quintic} {y : m31.M31} (hx : Canon5 x) (hy : CanonM31 y) :
    ∃ t, quintic.ScalarDot.push s x y = Result.ok t ∧
      ScalarDotInv t (n + 1) (v + absF5 x * algebraMap F F5 (absM31 y)) := by
  have hc1 : (Usize.wrapping_add s.count 1#usize).val = n + 1 := by
    rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, hs.1]
    exact Nat.mod_eq_of_lt hcnt
  have hmod : (Usize.wrapping_add s.count 1#usize &&& 3#usize).val = (n + 1) % 4 := by
    rw [UScalar.val_and, hc1, UScalar.ofNatCore_val_eq]
    exact Nat.and_two_pow_sub_one_eq_mod (n + 1) 2
  have hfit0 := dotAcc_fit hs hx hy 0 (by decide)
  have hfit1 := dotAcc_fit hs hx hy 1 (by decide)
  have hfit2 := dotAcc_fit hs hx hy 2 (by decide)
  have hfit3 := dotAcc_fit hs hx hy 3 (by decide)
  have hfit4 := dotAcc_fit hs hx hy 4 (by decide)
  have heval_w : eval5 (dotAcc s x y 0).val (dotAcc s x y 1).val (dotAcc s x y 2).val
      (dotAcc s x y 3).val (dotAcc s x y 4).val =
      v + absF5 x * algebraMap F F5 (absM31 y) := by
    rw [hfit0.2, hfit1.2, hfit2.2, hfit3.2, hfit4.2, eval5_add, ← hs.2.2]
    simp only [evalWide5, absF5, eval5, map_mul]
    ring
  have heval := scalar_dot_push_eval s x y
  by_cases hfl : (Usize.wrapping_add s.count 1#usize &&& 3#usize) = 0#usize
  · have hzero : (n + 1) % 4 = 0 := by rw [← hmod, hfl, UScalar.ofNatCore_val_eq]
    refine ⟨⟨five (fold64 (dotAcc s x y 0)) (fold64 (dotAcc s x y 1)) (fold64 (dotAcc s x y 2))
        (fold64 (dotAcc s x y 3)) (fold64 (dotAcc s x y 4)),
        Usize.wrapping_add s.count 1#usize⟩,
      by rw [heval, ite_eq_left hfl], hc1, ?_, ?_⟩
    · intro i hi
      rw [hzero, zero_mul, zero_add]
      interval_cases i
      · rw [q5_limb_five0]; exact (fold_fit hfit0).1
      · rw [q5_limb_five1]; exact (fold_fit hfit1).1
      · rw [q5_limb_five2]; exact (fold_fit hfit2).1
      · rw [q5_limb_five3]; exact (fold_fit hfit3).1
      · rw [q5_limb_five4]; exact (fold_fit hfit4).1
    · unfold evalWide5
      rw [q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4,
        fold_residue, fold_residue, fold_residue, fold_residue, fold_residue]
      exact heval_w
  · have hnz : (n + 1) % 4 ≠ 0 := by
      intro h0
      exact hfl (UScalar.val_eq_imp _ _ (by rw [hmod, h0, UScalar.ofNatCore_val_eq]))
    have hrem : (n + 1) % 4 = n % 4 + 1 := by omega
    refine ⟨⟨five (dotAcc s x y 0) (dotAcc s x y 1) (dotAcc s x y 2)
        (dotAcc s x y 3) (dotAcc s x y 4), Usize.wrapping_add s.count 1#usize⟩,
      by rw [heval, ite_eq_right hfl], hc1, ?_, ?_⟩
    · intro i hi
      rw [hrem]
      interval_cases i
      · rw [q5_limb_five0]; exact hfit0.1
      · rw [q5_limb_five1]; exact hfit1.1
      · rw [q5_limb_five2]; exact hfit2.1
      · rw [q5_limb_five3]; exact hfit3.1
      · rw [q5_limb_five4]; exact hfit4.1
    · unfold evalWide5
      rw [q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
      exact heval_w

theorem scalar_dot_finish_correct (s : quintic.ScalarDot) :
    ∃ z, quintic.ScalarDot.finish s = Result.ok z ∧ Canon5 z ∧ absF5 z = evalWide5 s.sums := by
  obtain ⟨z0, e0, c0, v0⟩ := red_u64_correct (q5Limb s.sums 0)
  obtain ⟨z1, e1, c1, v1⟩ := red_u64_correct (q5Limb s.sums 1)
  obtain ⟨z2, e2, c2, v2⟩ := red_u64_correct (q5Limb s.sums 2)
  obtain ⟨z3, e3, c3, v3⟩ := red_u64_correct (q5Limb s.sums 3)
  obtain ⟨z4, e4, c4, v4⟩ := red_u64_correct (q5Limb s.sums 4)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · simp only [quintic.ScalarDot.finish, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      e0, e1, e2, e3, e4, bind_ok, five]
  · rw [abs_five, v0, v1, v2, v3, v4]; rfl

private theorem slice_idxD {α : Type} (s : Slice α) (i : Usize) (d : α) (hi : i.val < s.val.length) :
    Slice.index_usize s i = Result.ok (s.val.getD i.val d) := by
  unfold Slice.index_usize
  change (match s.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) =
    ok (s.val.getD i.val d)
  rw [List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]

private noncomputable def m31DotTerm (x : Slice quintic.Quintic) (w : Slice m31.M31) (k : ℕ) : F5 :=
  absF5 (x.val.getD k quintic.Quintic.ZERO) * algebraMap F F5 (absM31 (w.val.getD k 0#u32))

private theorem m31_dot_limb_block (s : U64) (hs : s.val < p)
    (a0 a1 a2 a3 w0 w1 w2 w3 : U32)
    (ha0 : CanonM31 a0) (ha1 : CanonM31 a1) (ha2 : CanonM31 a2) (ha3 : CanonM31 a3)
    (hw0 : CanonM31 w0) (hw1 : CanonM31 w1) (hw2 : CanonM31 w2) (hw3 : CanonM31 w3) :
    let acc := U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add s
      (wide5 a0 w0)) (wide5 a1 w1)) (wide5 a2 w2)) (wide5 a3 w3)
    (fold64 acc).val < p ∧
    ((fold64 acc).val : F) = (s.val : F) + absM31 a0 * absM31 w0 + absM31 a1 * absM31 w1 +
      absM31 a2 * absM31 w2 + absM31 a3 * absM31 w3 := by
  have hs' : Fits5 s 2147483646 (s.val : F) := ⟨by unfold p at hs; omega, rfl⟩
  have h1 := sum_fit hs' (product_fit ha0 hw0) (by decide)
  have h2 := sum_fit h1 (product_fit ha1 hw1) (by decide)
  have h3 := sum_fit h2 (product_fit ha2 hw2) (by decide)
  have h4 := sum_fit h3 (product_fit ha3 hw3) (by decide)
  exact ⟨fold_lt_p _, (fold_fit_p h4).2⟩

private theorem eval5_m31_dot_step4 (s0 s1 s2 s3 s4 : F)
    (q0 q1 q2 q3 : quintic.Quintic) (v0 v1 v2 v3 : m31.M31) :
    eval5
      (s0 + absM31 (q5Limb q0 0) * absM31 v0 + absM31 (q5Limb q1 0) * absM31 v1 +
        absM31 (q5Limb q2 0) * absM31 v2 + absM31 (q5Limb q3 0) * absM31 v3)
      (s1 + absM31 (q5Limb q0 1) * absM31 v0 + absM31 (q5Limb q1 1) * absM31 v1 +
        absM31 (q5Limb q2 1) * absM31 v2 + absM31 (q5Limb q3 1) * absM31 v3)
      (s2 + absM31 (q5Limb q0 2) * absM31 v0 + absM31 (q5Limb q1 2) * absM31 v1 +
        absM31 (q5Limb q2 2) * absM31 v2 + absM31 (q5Limb q3 2) * absM31 v3)
      (s3 + absM31 (q5Limb q0 3) * absM31 v0 + absM31 (q5Limb q1 3) * absM31 v1 +
        absM31 (q5Limb q2 3) * absM31 v2 + absM31 (q5Limb q3 3) * absM31 v3)
      (s4 + absM31 (q5Limb q0 4) * absM31 v0 + absM31 (q5Limb q1 4) * absM31 v1 +
        absM31 (q5Limb q2 4) * absM31 v2 + absM31 (q5Limb q3 4) * absM31 v3) =
    eval5 s0 s1 s2 s3 s4 +
      absF5 q0 * algebraMap F F5 (absM31 v0) +
      absF5 q1 * algebraMap F F5 (absM31 v1) +
      absF5 q2 * algebraMap F F5 (absM31 v2) +
      absF5 q3 * algebraMap F F5 (absM31 v3) := by
  simp only [absF5, eval5, map_add, map_mul]
  ring

private theorem eval5_m31_dot_step1 (s0 s1 s2 s3 s4 : F)
    (q : quintic.Quintic) (v : m31.M31) :
    eval5
      (s0 + absM31 (q5Limb q 0) * absM31 v)
      (s1 + absM31 (q5Limb q 1) * absM31 v)
      (s2 + absM31 (q5Limb q 2) * absM31 v)
      (s3 + absM31 (q5Limb q 3) * absM31 v)
      (s4 + absM31 (q5Limb q 4) * absM31 v) =
    eval5 s0 s1 s2 s3 s4 + absF5 q * algebraMap F F5 (absM31 v) := by
  simp only [absF5, eval5, map_add, map_mul]
  ring

private theorem m31_dot_loop0_correct :
    ∀ (n : ℕ) (x : Slice quintic.Quintic) (w : Slice m31.M31)
      (s0 s1 s2 s3 s4 : U64),
      min x.val.length w.val.length = n →
      (∀ k < min x.val.length w.val.length, Canon5 (x.val.getD k quintic.Quintic.ZERO)) →
      (∀ k < min x.val.length w.val.length, CanonM31 (w.val.getD k 0#u32)) →
      s0.val < p → s1.val < p → s2.val < p → s3.val < p → s4.val < p →
      ∃ x' w' t0 t1 t2 t3 t4,
        quintic.m31_dot_loop0 x w s0 s1 s2 s3 s4 = Result.ok (x', w', t0, t1, t2, t3, t4) ∧
        min x'.val.length w'.val.length < 4 ∧
        (∀ k < min x'.val.length w'.val.length, Canon5 (x'.val.getD k quintic.Quintic.ZERO)) ∧
        (∀ k < min x'.val.length w'.val.length, CanonM31 (w'.val.getD k 0#u32)) ∧
        t0.val < p ∧ t1.val < p ∧ t2.val < p ∧ t3.val < p ∧ t4.val < p ∧
        eval5 t0.val t1.val t2.val t3.val t4.val +
          ∑ k ∈ Finset.range (min x'.val.length w'.val.length), m31DotTerm x' w' k =
        eval5 s0.val s1.val s2.val s3.val s4.val +
          ∑ k ∈ Finset.range (min x.val.length w.val.length), m31DotTerm x w k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x w s0 s1 s2 s3 s4 hn hx hw hs0 hs1 hs2 hs3 hs4
    by_cases h4 : min x.val.length w.val.length < 4
    · refine ⟨x, w, s0, s1, s2, s3, s4, ?_, h4, hx, hw, hs0, hs1, hs2, hs3, hs4, rfl⟩
      unfold quintic.m31_dot_loop0
      rw [loop]
      by_cases hx4 : x.val.length < 4
      · have hnge : ¬ Slice.len x >= 4#usize := by
          change ¬ ((4#usize).val ≤ (Slice.len x).val)
          rw [Slice.len_val, Slice.length]; simp only [UScalar.ofNatCore_val_eq]; omega
        simp only [quintic.m31_dot_loop0.body, hnge, ↓reduceIte, bind_ok]
      · have hge_x : Slice.len x >= 4#usize := by
          change (4#usize).val ≤ (Slice.len x).val
          rw [Slice.len_val, Slice.length]; simp only [UScalar.ofNatCore_val_eq]; omega
        have hngw : ¬ Slice.len w >= 4#usize := by
          change ¬ ((4#usize).val ≤ (Slice.len w).val)
          rw [Slice.len_val, Slice.length]; simp only [UScalar.ofNatCore_val_eq]; omega
        simp only [quintic.m31_dot_loop0.body, hge_x, hngw, ↓reduceIte, bind_ok]
    · have hge4 : 4 ≤ min x.val.length w.val.length := by omega
      have hge_x : Slice.len x >= 4#usize := by
        change (4#usize).val ≤ (Slice.len x).val
        rw [Slice.len_val, Slice.length]; simp only [UScalar.ofNatCore_val_eq]; omega
      have hge_w : Slice.len w >= 4#usize := by
        change (4#usize).val ≤ (Slice.len w).val
        rw [Slice.len_val, Slice.length]; simp only [UScalar.ofNatCore_val_eq]; omega
      have ex0 := slice_idxD x 0#usize quintic.Quintic.ZERO (by change 0 < x.val.length; omega)
      have ex1 := slice_idxD x 1#usize quintic.Quintic.ZERO (by change 1 < x.val.length; omega)
      have ex2 := slice_idxD x 2#usize quintic.Quintic.ZERO (by change 2 < x.val.length; omega)
      have ex3 := slice_idxD x 3#usize quintic.Quintic.ZERO (by change 3 < x.val.length; omega)
      have ew0 := slice_idxD w 0#usize 0#u32 (by change 0 < w.val.length; omega)
      have ew1 := slice_idxD w 1#usize 0#u32 (by change 1 < w.val.length; omega)
      have ew2 := slice_idxD w 2#usize 0#u32 (by change 2 < w.val.length; omega)
      have ew3 := slice_idxD w 3#usize 0#u32 (by change 3 < w.val.length; omega)
      set q0 := x.val.getD 0 quintic.Quintic.ZERO
      set q1 := x.val.getD 1 quintic.Quintic.ZERO
      set q2 := x.val.getD 2 quintic.Quintic.ZERO
      set q3 := x.val.getD 3 quintic.Quintic.ZERO
      set v0 := w.val.getD 0 0#u32
      set v1 := w.val.getD 1 0#u32
      set v2 := w.val.getD 2 0#u32
      set v3 := w.val.getD 3 0#u32
      obtain ⟨cq00, cq01, cq02, cq03, cq04⟩ := hx 0 (by omega)
      obtain ⟨cq10, cq11, cq12, cq13, cq14⟩ := hx 1 (by omega)
      obtain ⟨cq20, cq21, cq22, cq23, cq24⟩ := hx 2 (by omega)
      obtain ⟨cq30, cq31, cq32, cq33, cq34⟩ := hx 3 (by omega)
      have cv0 := hw 0 (by omega)
      have cv1 := hw 1 (by omega)
      have cv2 := hw 2 (by omega)
      have cv3 := hw 3 (by omega)
      obtain ⟨hb0, hr0⟩ := m31_dot_limb_block s0 hs0 _ _ _ _ _ _ _ _ cq00 cq10 cq20 cq30 cv0 cv1 cv2 cv3
      obtain ⟨hb1, hr1⟩ := m31_dot_limb_block s1 hs1 _ _ _ _ _ _ _ _ cq01 cq11 cq21 cq31 cv0 cv1 cv2 cv3
      obtain ⟨hb2, hr2⟩ := m31_dot_limb_block s2 hs2 _ _ _ _ _ _ _ _ cq02 cq12 cq22 cq32 cv0 cv1 cv2 cv3
      obtain ⟨hb3, hr3⟩ := m31_dot_limb_block s3 hs3 _ _ _ _ _ _ _ _ cq03 cq13 cq23 cq33 cv0 cv1 cv2 cv3
      obtain ⟨hb4, hr4⟩ := m31_dot_limb_block s4 hs4 _ _ _ _ _ _ _ _ cq04 cq14 cq24 cq34 cv0 cv1 cv2 cv3
      set s0' := fold64 (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add s0
        (wide5 (q5Limb q0 0) v0)) (wide5 (q5Limb q1 0) v1)) (wide5 (q5Limb q2 0) v2)) (wide5 (q5Limb q3 0) v3))
      set s1' := fold64 (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add s1
        (wide5 (q5Limb q0 1) v0)) (wide5 (q5Limb q1 1) v1)) (wide5 (q5Limb q2 1) v2)) (wide5 (q5Limb q3 1) v3))
      set s2' := fold64 (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add s2
        (wide5 (q5Limb q0 2) v0)) (wide5 (q5Limb q1 2) v1)) (wide5 (q5Limb q2 2) v2)) (wide5 (q5Limb q3 2) v3))
      set s3' := fold64 (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add s3
        (wide5 (q5Limb q0 3) v0)) (wide5 (q5Limb q1 3) v1)) (wide5 (q5Limb q2 3) v2)) (wide5 (q5Limb q3 3) v3))
      set s4' := fold64 (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add s4
        (wide5 (q5Limb q0 4) v0)) (wide5 (q5Limb q1 4) v1)) (wide5 (q5Limb q2 4) v2)) (wide5 (q5Limb q3 4) v3))
      have hdx := slice_drop_ok x 4#usize (by change 4 ≤ x.val.length; omega)
      have hdw := slice_drop_ok w 4#usize (by change 4 ≤ w.val.length; omega)
      set x1 := x.drop 4#usize
      set w1 := w.drop 4#usize
      have hlx1 : x1.val.length = x.val.length - 4 := by
        rw [slice_drop_val, List.length_drop]; rfl
      have hlw1 : w1.val.length = w.val.length - 4 := by
        rw [slice_drop_val, List.length_drop]; rfl
      have hlmin1 : min x1.val.length w1.val.length = min x.val.length w.val.length - 4 := by
        rw [hlx1, hlw1]; omega
      have hgetx : ∀ k < min x1.val.length w1.val.length, x1.val.getD k quintic.Quintic.ZERO = x.val.getD (4 + k) quintic.Quintic.ZERO := by
        intro k hk
        rw [List.getD_eq_getElem _ _ (by omega : k < x1.val.length),
            List.getD_eq_getElem _ _ (by omega : 4 + k < x.val.length)]
        simp only [x1, Slice.drop, Slice.from_val, List.getElem_drop, UScalar.ofNatCore_val_eq]
      have hgetw : ∀ k < min x1.val.length w1.val.length, w1.val.getD k 0#u32 = w.val.getD (4 + k) 0#u32 := by
        intro k hk
        rw [List.getD_eq_getElem _ _ (by omega : k < w1.val.length),
            List.getD_eq_getElem _ _ (by omega : 4 + k < w.val.length)]
        simp only [w1, Slice.drop, Slice.from_val, List.getElem_drop, UScalar.ofNatCore_val_eq]
      have hx1 : ∀ k < min x1.val.length w1.val.length, Canon5 (x1.val.getD k quintic.Quintic.ZERO) := by
        intro k hk; rw [hgetx k hk]; exact hx (4 + k) (by omega)
      have hw1 : ∀ k < min x1.val.length w1.val.length, CanonM31 (w1.val.getD k 0#u32) := by
        intro k hk; rw [hgetw k hk]; exact hw (4 + k) (by omega)
      obtain ⟨x', w', t0, t1, t2, t3, t4, er, hlt4, hx', hw', ht0, ht1, ht2, ht3, ht4, hsum⟩ :=
        ih (min x.val.length w.val.length - 4) (by omega) x1 w1 s0' s1' s2' s3' s4' hlmin1 hx1 hw1 hb0 hb1 hb2 hb3 hb4
      have hbody : quintic.m31_dot_loop0.body x w s0 s1 s2 s3 s4 =
          Result.ok (ControlFlow.cont (x1, w1, s0', s1', s2', s3', s4')) := by
        unfold quintic.m31_dot_loop0.body
        simp only [hge_x, hge_w, ↓reduceIte, ew0, ew1, ew2, ew3, ex0, ex1, ex2, ex3,
          q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, bind_ok, bind_lift,
          cn_add64, cn_mul64, rem_p_eq, hdx, hdw]
        rfl
      refine ⟨x', w', t0, t1, t2, t3, t4, ?_, hlt4, hx', hw', ht0, ht1, ht2, ht3, ht4, ?_⟩
      · unfold quintic.m31_dot_loop0 at er ⊢
        rw [loop]
        dsimp only
        rw [hbody, bind_ok]
        exact er
      · rw [hsum]
        have hstep_eval : eval5 s0'.val s1'.val s2'.val s3'.val s4'.val =
            eval5 s0.val s1.val s2.val s3.val s4.val +
              m31DotTerm x w 0 + m31DotTerm x w 1 + m31DotTerm x w 2 + m31DotTerm x w 3 := by
          rw [hr0, hr1, hr2, hr3, hr4]
          exact eval5_m31_dot_step4 s0.val s1.val s2.val s3.val s4.val q0 q1 q2 q3 v0 v1 v2 v3
        have hsum4 : ∑ k ∈ Finset.range 4, m31DotTerm x w k =
            m31DotTerm x w 0 + m31DotTerm x w 1 + m31DotTerm x w 2 + m31DotTerm x w 3 := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have hsum_tail : ∑ k ∈ Finset.range (min x1.val.length w1.val.length), m31DotTerm x w (4 + k) =
            ∑ k ∈ Finset.range (min x1.val.length w1.val.length), m31DotTerm x1 w1 k := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk' := Finset.mem_range.mp hk
          simp only [m31DotTerm, hgetx k hk', hgetw k hk']
        have hsum_split : ∑ k ∈ Finset.range (min x.val.length w.val.length), m31DotTerm x w k =
            (m31DotTerm x w 0 + m31DotTerm x w 1 + m31DotTerm x w 2 + m31DotTerm x w 3) +
            ∑ k ∈ Finset.range (min x1.val.length w1.val.length), m31DotTerm x1 w1 k := by
          rw [show min x.val.length w.val.length = 4 + min x1.val.length w1.val.length by omega,
            Finset.sum_range_add, hsum4, hsum_tail]
        rw [hstep_eval, hsum_split]; ring

private theorem m31_dot_loop1_correct (x : Slice quintic.Quintic) (w : Slice m31.M31)
    (hlt4 : min x.val.length w.val.length < 4)
    (hx : ∀ k < min x.val.length w.val.length, Canon5 (x.val.getD k quintic.Quintic.ZERO))
    (hw : ∀ k < min x.val.length w.val.length, CanonM31 (w.val.getD k 0#u32))
    (s0 s1 s2 s3 s4 : U64) (i : Usize) (hi : i.val ≤ min x.val.length w.val.length)
    (hs0 : s0.val ≤ 2147483646 + i.val * productCap5)
    (hs1 : s1.val ≤ 2147483646 + i.val * productCap5)
    (hs2 : s2.val ≤ 2147483646 + i.val * productCap5)
    (hs3 : s3.val ≤ 2147483646 + i.val * productCap5)
    (hs4 : s4.val ≤ 2147483646 + i.val * productCap5) :
    ∃ t0 t1 t2 t3 t4,
      quintic.m31_dot_loop1 x w s0 s1 s2 s3 s4 i = Result.ok (t0, t1, t2, t3, t4) ∧
      eval5 t0.val t1.val t2.val t3.val t4.val =
        eval5 s0.val s1.val s2.val s3.val s4.val +
          ∑ k ∈ Finset.range (min x.val.length w.val.length - i.val), m31DotTerm x w (i.val + k) := by
  generalize hk : min x.val.length w.val.length - i.val = rem
  induction rem generalizing s0 s1 s2 s3 s4 i with
  | zero =>
    refine ⟨s0, s1, s2, s3, s4, ?_, by simp⟩
    unfold quintic.m31_dot_loop1
    rw [loop]
    by_cases hgx : i.val < x.val.length
    · have hltx : i < Slice.len x := hgx
      have hngw : ¬ i < Slice.len w := by change ¬ (i.val < w.val.length); omega
      simp only [quintic.m31_dot_loop1.body, hltx, hngw, ↓reduceIte, bind_ok]
    · have hngx : ¬ i < Slice.len x := by change ¬ (i.val < x.val.length); omega
      simp only [quintic.m31_dot_loop1.body, hngx, ↓reduceIte, bind_ok]
  | succ rem ih =>
    have hlt_x : i < Slice.len x := by change i.val < x.val.length; omega
    have hlt_w : i < Slice.len w := by change i.val < w.val.length; omega
    have hilt : i.val < min x.val.length w.val.length := by omega
    have hi2 : i.val ≤ 2 := by omega
    have hcnt : i.val + 1 < UScalar.size .Usize := by
      have hxlen : x.val.length < UScalar.size .Usize := by
        rw [UScalar.size_def]; exact (Slice.len x).hBounds
      omega
    have hnext : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq]
      exact Nat.mod_eq_of_lt hcnt
    have ex := slice_idxD x i quintic.Quintic.ZERO (by omega)
    have ew := slice_idxD w i 0#u32 (by omega)
    set qi := x.val.getD i.val quintic.Quintic.ZERO
    set wi := w.val.getD i.val 0#u32
    obtain ⟨c0, c1, c2, c3, c4⟩ := hx i.val hilt
    have cw := hw i.val hilt
    have hcap : 2147483646 + i.val * productCap5 + productCap5 < 18446744073709551616 := by
      have : i.val * productCap5 ≤ 2 * productCap5 := Nat.mul_le_mul_right productCap5 hi2
      unfold productCap5 at *; omega
    have hf0 := sum_fit (show Fits5 s0 (2147483646 + i.val * productCap5) s0.val from ⟨hs0, rfl⟩) (product_fit c0 cw) hcap
    have hf1 := sum_fit (show Fits5 s1 (2147483646 + i.val * productCap5) s1.val from ⟨hs1, rfl⟩) (product_fit c1 cw) hcap
    have hf2 := sum_fit (show Fits5 s2 (2147483646 + i.val * productCap5) s2.val from ⟨hs2, rfl⟩) (product_fit c2 cw) hcap
    have hf3 := sum_fit (show Fits5 s3 (2147483646 + i.val * productCap5) s3.val from ⟨hs3, rfl⟩) (product_fit c3 cw) hcap
    have hf4 := sum_fit (show Fits5 s4 (2147483646 + i.val * productCap5) s4.val from ⟨hs4, rfl⟩) (product_fit c4 cw) hcap
    have hb_eq : 2147483646 + i.val * productCap5 + productCap5 =
        2147483646 + (Usize.wrapping_add i 1#usize).val * productCap5 := by
      rw [hnext, Nat.add_mul, one_mul, Nat.add_assoc]
    obtain ⟨t0, t1, t2, t3, t4, et, hsum⟩ := ih
      (U64.wrapping_add s0 (wide5 (q5Limb qi 0) wi))
      (U64.wrapping_add s1 (wide5 (q5Limb qi 1) wi))
      (U64.wrapping_add s2 (wide5 (q5Limb qi 2) wi))
      (U64.wrapping_add s3 (wide5 (q5Limb qi 3) wi))
      (U64.wrapping_add s4 (wide5 (q5Limb qi 4) wi))
      (Usize.wrapping_add i 1#usize) (by rw [hnext]; omega)
      (hb_eq ▸ hf0.1) (hb_eq ▸ hf1.1) (hb_eq ▸ hf2.1) (hb_eq ▸ hf3.1) (hb_eq ▸ hf4.1)
      (by rw [hnext]; omega)
    have hbody : quintic.m31_dot_loop1.body x w s0 s1 s2 s3 s4 i =
        Result.ok (ControlFlow.cont (
          U64.wrapping_add s0 (wide5 (q5Limb qi 0) wi),
          U64.wrapping_add s1 (wide5 (q5Limb qi 1) wi),
          U64.wrapping_add s2 (wide5 (q5Limb qi 2) wi),
          U64.wrapping_add s3 (wide5 (q5Limb qi 3) wi),
          U64.wrapping_add s4 (wide5 (q5Limb qi 4) wi),
          Usize.wrapping_add i 1#usize)) := by
      unfold quintic.m31_dot_loop1.body
      simp only [hlt_x, hlt_w, ↓reduceIte, ew, ex, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
        bind_ok, bind_lift, cn_add64, cn_mul64, cn_add_usize]
    refine ⟨t0, t1, t2, t3, t4, ?_, ?_⟩
    · unfold quintic.m31_dot_loop1 at et ⊢
      rw [loop]
      dsimp only
      rw [hbody, bind_ok]
      exact et
    · rw [hsum, hf0.2, hf1.2, hf2.2, hf3.2, hf4.2]
      have hstep : eval5 (↑s0.val + absM31 (q5Limb qi 0) * absM31 wi)
          (↑s1.val + absM31 (q5Limb qi 1) * absM31 wi)
          (↑s2.val + absM31 (q5Limb qi 2) * absM31 wi)
          (↑s3.val + absM31 (q5Limb qi 3) * absM31 wi)
          (↑s4.val + absM31 (q5Limb qi 4) * absM31 wi) =
          eval5 s0.val s1.val s2.val s3.val s4.val + m31DotTerm x w i.val :=
        eval5_m31_dot_step1 s0.val s1.val s2.val s3.val s4.val qi wi
      have hsum_shift : ∑ k ∈ Finset.range rem, m31DotTerm x w (i.val + (k + 1)) =
          ∑ k ∈ Finset.range rem, m31DotTerm x w ((Usize.wrapping_add i 1#usize).val + k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hnext, show i.val + (k + 1) = i.val + 1 + k by omega]
      have htail : ∑ k ∈ Finset.range (rem + 1), m31DotTerm x w (i.val + k) =
          m31DotTerm x w i.val + ∑ k ∈ Finset.range rem, m31DotTerm x w ((Usize.wrapping_add i 1#usize).val + k) := by
        rw [Finset.sum_range_succ', Nat.add_zero, hsum_shift, add_comm]
      rw [hstep, htail, add_assoc]

/-- **`m31_dot`** computes `∑ k < min x.len w.len, x[k] * w[k]` in `F5` for canonical slices. -/
theorem m31_dot_correct (x : Slice quintic.Quintic) (w : Slice m31.M31)
    (hx : ∀ k < min x.val.length w.val.length, Canon5 (x.val.getD k quintic.Quintic.ZERO))
    (hw : ∀ k < min x.val.length w.val.length, CanonM31 (w.val.getD k 0#u32)) :
    ∃ z, quintic.m31_dot x w = Result.ok z ∧ Canon5 z ∧
      absF5 z = ∑ k ∈ Finset.range (min x.val.length w.val.length),
        absF5 (x.val.getD k quintic.Quintic.ZERO) * algebraMap F F5 (absM31 (w.val.getD k 0#u32)) := by
  have hz0 : (0#u64).val < p := by decide
  obtain ⟨x', w', s0, s1, s2, s3, s4, el0, hlt4, hx', hw', hs0, hs1, hs2, hs3, hs4, hsum0⟩ :=
    m31_dot_loop0_correct (min x.val.length w.val.length) x w 0#u64 0#u64 0#u64 0#u64 0#u64 rfl hx hw hz0 hz0 hz0 hz0 hz0
  have hle0 (u : U64) (hu : u.val < p) : u.val ≤ 2147483646 + (0#usize).val * productCap5 := by
    change u.val ≤ 2147483646 + 0 * productCap5; unfold p at hu; omega
  obtain ⟨t0, t1, t2, t3, t4, el1, hsum1⟩ :=
    m31_dot_loop1_correct x' w' hlt4 hx' hw' s0 s1 s2 s3 s4 0#usize (Nat.zero_le _)
      (hle0 s0 hs0) (hle0 s1 hs1) (hle0 s2 hs2) (hle0 s3 hs3) (hle0 s4 hs4)
  obtain ⟨z0, ez0, cz0, rz0⟩ := red_u64_correct t0
  obtain ⟨z1, ez1, cz1, rz1⟩ := red_u64_correct t1
  obtain ⟨z2, ez2, cz2, rz2⟩ := red_u64_correct t2
  obtain ⟨z3, ez3, cz3, rz3⟩ := red_u64_correct t3
  obtain ⟨z4, ez4, cz4, rz4⟩ := red_u64_correct t4
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨cz0, cz1, cz2, cz3, cz4⟩, ?_⟩
  · unfold quintic.m31_dot
    rw [el0, bind_ok]
    change (do
      let (s01, s11, s21, s31, s41) ← quintic.m31_dot_loop1 x' w' s0 s1 s2 s3 s4 0#usize
      let i ← quintic.red_u64 s01
      let i1 ← quintic.red_u64 s11
      let i2 ← quintic.red_u64 s21
      let i3 ← quintic.red_u64 s31
      let i4 ← quintic.red_u64 s41
      ok (Array.make 5#usize [ i, i1, i2, i3, i4 ])) = ok (five z0 z1 z2 z3 z4)
    rw [el1, bind_ok]
    change (do
      let i ← quintic.red_u64 t0
      let i1 ← quintic.red_u64 t1
      let i2 ← quintic.red_u64 t2
      let i3 ← quintic.red_u64 t3
      let i4 ← quintic.red_u64 t4
      ok (Array.make 5#usize [ i, i1, i2, i3, i4 ])) = ok (five z0 z1 z2 z3 z4)
    simp only [ez0, ez1, ez2, ez3, ez4, bind_ok, five]
  · rw [abs_five, rz0, rz1, rz2, rz3, rz4, hsum1]
    simp only [UScalar.ofNatCore_val_eq, Nat.sub_zero, Nat.zero_add] at hsum1 ⊢
    rw [hsum0]
    have hez : eval5 ((0#u64).val : F) ((0#u64).val : F) ((0#u64).val : F)
        ((0#u64).val : F) ((0#u64).val : F) = 0 := by simp [eval5]
    rw [hez, zero_add]
    rfl

/-! ### Circle operations: `QuinticCirclePoint`, `double_x_f`, and `circle_point_from_param_f` -/

/-- **`QuinticCirclePoint::new`** accepts `(x, y)` iff `x^2 + y^2 = 1` in `F5`. -/
theorem circle_point_new_correct (x y : quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ r, quintic.QuinticCirclePoint.new x y = Result.ok r ∧
      (r = some ⟨x, y⟩ ↔ absF5 x ^ 2 + absF5 y ^ 2 = 1) ∧
      (r = none ↔ absF5 x ^ 2 + absF5 y ^ 2 ≠ 1) := by
  obtain ⟨qx, eqx, cqx, rqx⟩ := quintic_square_correct x hx
  obtain ⟨qy, eqy, cqy, rqy⟩ := quintic_square_correct y hy
  obtain ⟨s, es, cs, rs⟩ := quintic_add_correct qx qy cqx cqy
  rw [rqx, rqy] at rs
  have hiff : s.val = quintic.Quintic.ONE.val ↔ absF5 x ^ 2 + absF5 y ^ 2 = 1 := by
    rw [quintic_one_iff s cs, rs]
  by_cases h : absF5 x ^ 2 + absF5 y ^ 2 = 1
  · refine ⟨some ⟨x, y⟩, ?_, by simp [h], by simp [h]⟩
    simp only [quintic.QuinticCirclePoint.new, eqx, eqy, es, quintic_eq_val,
      hiff.mpr h, decide_true, bind_ok, ↓reduceIte]
  · refine ⟨none, ?_, by simp [h], by simp [h]⟩
    simp only [quintic.QuinticCirclePoint.new, eqx, eqy, es, quintic_eq_val,
      mt hiff.mp h, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- **`QuinticCirclePoint::x`** returns the first circle coordinate. -/
theorem circle_point_x_correct (pt : quintic.QuinticCirclePoint) :
    quintic.QuinticCirclePoint.impl.x pt = Result.ok pt.x := rfl

/-- **`QuinticCirclePoint::y`** returns the second circle coordinate. -/
theorem circle_point_y_correct (pt : quintic.QuinticCirclePoint) :
    quintic.QuinticCirclePoint.impl.y pt = Result.ok pt.y := rfl

/-- **`double_x_f`** computes the circle x-coordinate doubling map `2 x^2 - 1` in `F5`. -/
theorem double_x_f_correct (x : quintic.Quintic) (hx : Canon5 x) :
    ∃ z, quintic.double_x_f x = Result.ok z ∧ Canon5 z ∧ absF5 z = 2 * absF5 x ^ 2 - 1 := by
  obtain ⟨s, es, cs, rs⟩ := quintic_square_correct x hx
  obtain ⟨q, eq, cq, rq⟩ := quintic_add_correct s s cs cs
  obtain ⟨z, ez, cz, rz⟩ := quintic_sub_correct q quintic.Quintic.ONE cq quintic_one_correct.1
  refine ⟨z, ?_, cz, ?_⟩
  · simp only [quintic.double_x_f, es, eq, ez, bind_ok]
  · rw [rz, rq, rs, quintic_one_correct.2]; ring

private def UpperZero5 (x : quintic.Quintic) : Prop :=
  q5Limb x 1 = 0#u32 ∧ q5Limb x 2 = 0#u32 ∧ q5Limb x 3 = 0#u32 ∧ q5Limb x 4 = 0#u32

private theorem in_base_iff (x : quintic.Quintic) (hx : Canon5 x) :
    UpperZero5 x ↔ ∃ a : F, absF5 x = algebraMap F F5 a := by
  constructor
  · rintro ⟨a, b, c, d⟩
    refine ⟨absM31 (q5Limb x 0), ?_⟩
    simp [absF5, a, b, c, d, absM31, eval5]
  · rintro ⟨a, e⟩
    let v : Fin 5 → F := ![a, 0, 0, 0, 0]
    have eq : quinticBasis (absF5 x) = v := by
      apply quinticBasis.symm.injective
      rw [Equiv.symm_apply_apply, e, basis5]
      change algebraMap F F5 a = eval5 a 0 0 0 0
      simp [eval5]
    rw [quintic_coords] at eq
    have zero (i : Fin 5) (h : CanonM31 (q5Limb x i.val)) (hi : v i = 0) : q5Limb x i.val = 0#u32 := by
      have f : absM31 (q5Limb x i.val) = 0 := (congrFun eq i).trans hi
      apply UScalar.val_eq_imp
      have z := congrArg ZMod.val f
      rw [absM31, ZMod.val_natCast, Nat.mod_eq_of_lt h, ZMod.val_zero] at z
      exact z
    obtain ⟨_, b, c, d, f⟩ := hx
    exact ⟨zero 1 b rfl, zero 2 c rfl, zero 3 d rfl, zero 4 f rfl⟩

private theorem upper_zero_or (x : quintic.Quintic) :
    (((q5Limb x 1 ||| q5Limb x 2) ||| q5Limb x 3) ||| q5Limb x 4) = 0#u32 ↔ UpperZero5 x := by
  have eq (u : U32) : u = 0#u32 ↔ u.val = 0 :=
    ⟨fun h => congrArg UScalar.val h, fun h => UScalar.val_eq_imp _ _ h⟩
  have both (a b : ℕ) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro e
      constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
        have h := congrArg (fun n => Nat.testBit n i) e <;> simp at h ⊢
      · exact h.1
      · exact h.2
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [UpperZero5, eq, UScalar.val_or, both, and_assoc]

theorem den_f5_ne_zero (t : F5) : t ^ 2 + 1 ≠ 0 := by
  intro e
  have sqr : IsSquare (-1 : F5) := ⟨t, by rw [← sq, eq_neg_of_add_eq_zero_left e]⟩
  have : Finite F5 := Nat.finite_of_card_ne_zero (by rw [card_f5]; exact pow_ne_zero _ prime_p.ne_zero)
  let _ := Fintype.ofFinite F5
  apply FiniteField.isSquare_neg_one_iff.mp sqr
  rw [← Nat.card_eq_fintype_card, card_f5]
  exact (show p ≡ 3 [MOD 4] by decide).pow 5 |>.trans (by decide : 3 ^ 5 ≡ 3 [MOD 4])

/-- **`circle_point_from_param_f`** maps `t ∈ F5 \ F` to `((1 - t^2)/(1 + t^2), 2t/(1 + t^2))` on `x^2 + y^2 = 1`. -/
theorem circle_point_from_param_f_correct (t : quintic.Quintic) (ht : Canon5 t) :
    ∃ r, quintic.circle_point_from_param_f t = Result.ok r ∧
      (r = none ↔ ∃ a : F, absF5 t = algebraMap F F5 a) ∧
      (∀ pt, r = some pt →
        Canon5 pt.x ∧ Canon5 pt.y ∧
        absF5 pt.x = (1 - absF5 t ^ 2) / (absF5 t ^ 2 + 1) ∧
        absF5 pt.y = (2 * absF5 t) / (absF5 t ^ 2 + 1) ∧
        absF5 pt.x ^ 2 + absF5 pt.y ^ 2 = 1) := by
  by_cases bad : ∃ a : F, absF5 t = algebraMap F F5 a
  · refine ⟨none, ?_, by simp only [true_iff]; exact bad, by simp⟩
    simp only [quintic.circle_point_from_param_f, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      bind_ok, bind_lift, upper_zero_or, in_base_iff t ht, bad, ↓reduceIte]
  · obtain ⟨s, es, cs, rs⟩ := quintic_square_correct t ht
    obtain ⟨d, ed, cd, rd⟩ := quintic_add_correct s quintic.Quintic.ONE cs quintic_one_correct.1
    rw [rs, quintic_one_correct.2] at rd
    obtain ⟨r, er, hrnone, hrsome⟩ := inv_f_correct d cd
    cases r with
    | none =>
      exfalso
      exact den_f5_ne_zero (absF5 t) (rd ▸ hrnone.mp rfl)
    | some v =>
      obtain ⟨cv, rv⟩ := hrsome v rfl
      obtain ⟨nx, enx, cnx, rnx⟩ := quintic_sub_correct quintic.Quintic.ONE s quintic_one_correct.1 cs
      obtain ⟨ny, eny, cny, rny⟩ := quintic_double_correct t ht
      obtain ⟨px, epx, cpx, rpx⟩ := quintic_mul_correct nx v cnx cv
      obtain ⟨py, epy, cpy, rpy⟩ := quintic_mul_correct ny v cny cv
      refine ⟨some ⟨px, py⟩, ?_, by simp only [reduceCtorEq, false_iff]; exact bad, ?_⟩
      · simp only [quintic.circle_point_from_param_f, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
          bind_ok, bind_lift, upper_zero_or, in_base_iff t ht, bad, ↓reduceIte,
          es, ed, er, core.option.Option.Insts.CoreOpsTry_traitTry.branch, enx, eny, epx, epy]
      · intro pt hpt
        cases hpt
        have hpx : absF5 px = (1 - absF5 t ^ 2) / (absF5 t ^ 2 + 1) := by
          rw [rpx, rnx, quintic_one_correct.2, rs, rv, rd, div_eq_mul_inv]
        have hpy : absF5 py = (2 * absF5 t) / (absF5 t ^ 2 + 1) := by
          rw [rpy, rny, rv, rd, div_eq_mul_inv, two_mul]
        refine ⟨cpx, cpy, hpx, hpy, ?_⟩
        rw [hpx, hpy]
        have hden := den_f5_ne_zero (absF5 t)
        field_simp [hden]
        ring

/-! ## Byte codecs and samplers -/

/-- Base-`p` integer value of the five limbs of a `Quintic`. -/
def baseP (x : quintic.Quintic) : ℕ :=
  (q5Limb x 0).val + (q5Limb x 1).val * p + (q5Limb x 2).val * p ^ 2 +
    (q5Limb x 3).val * p ^ 3 + (q5Limb x 4).val * p ^ 4

theorem baseP_lt {x : quintic.Quintic} (hx : Canon5 x) : baseP x < p ^ 5 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hx
  unfold baseP CanonM31 at *
  have hp1 : 1 ≤ p := by decide
  have hle : (q5Limb x 0).val + (q5Limb x 1).val * p + (q5Limb x 2).val * p ^ 2 +
      (q5Limb x 3).val * p ^ 3 + (q5Limb x 4).val * p ^ 4 ≤
      (p - 1) + (p - 1) * p + (p - 1) * p ^ 2 + (p - 1) * p ^ 3 + (p - 1) * p ^ 4 := by
    gcongr <;> omega
  have heq : (p - 1) + (p - 1) * p + (p - 1) * p ^ 2 + (p - 1) * p ^ 3 + (p - 1) * p ^ 4 + 1 = p ^ 5 := by
    generalize p = P at hp1 ⊢
    zify [hp1]; ring
  omega

theorem baseP_zero_eq : baseP quintic.Quintic.ZERO = 0 := by
  unfold baseP q5Limb quintic.Quintic.ZERO
  rfl

theorem baseP_ne_zero_absF5 {x : quintic.Quintic} (hx : Canon5 x) (h : baseP x ≠ 0) :
    absF5 x ≠ 0 := by
  intro hz
  have hzv := (quintic_zero_iff x hx).mpr hz
  have hx0 : x = quintic.Quintic.ZERO := Aeneas.Std.Array.ext _ _ hzv
  rw [hx0, baseP_zero_eq] at h
  exact h rfl

theorem leVal_append (l1 l2 : List U8) : leVal (l1 ++ l2) = leVal l1 + 256 ^ l1.length * leVal l2 := by
  induction l1 with
  | nil => simp [leVal]
  | cons b l ih =>
    simp only [List.cons_append, List.length_cons, leVal, ih, pow_succ]
    ring

theorem slice_list_len {α : Type} (l : List α) (s e : ℕ) (hse : s ≤ e) (he : e ≤ l.length) :
    (l.slice s e).length = e - s := by
  unfold List.slice
  rw [List.length_take, List.length_drop]
  omega

theorem array_index_mut_copy_range {N M : Usize} (out : Array U8 N) (src : Array U8 M)
    (s e : Usize) (hse : s.val ≤ e.val) (he : e.val ≤ N.val) (hlen : e.val - s.val = M.val) :
    ∃ sl back,
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
        out { start := s, «end» := e } = .ok (sl, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 sl (Array.to_slice src) =
        .ok (Array.to_slice src) ∧
      (back (Array.to_slice src)).val = List.setSlice! out.val s.val src.val := by
  have h1 : s ≤ e := hse
  have h2 : e ≤ N := he
  refine ⟨Slice.from (out.val.slice s.val e.val) (by scalar_tac),
    fun o => out.from_slice (Slice.from (List.setSlice! out.val s.val o.val) (by scalar_tac)), ?_, ?_, ?_⟩
  · simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
      Array.to_slice, Slice.length]
    simp only [UScalar.le_equiv] at h1 h2
    simp [h1, h2]
  · have hsl : (Slice.from (out.val.slice s.val e.val) (by scalar_tac)).len = (Array.to_slice src).len := by
      apply UScalar.val_eq_imp
      simp only [Slice.len_val, Slice.length, Slice.from_val, Array.to_slice, src.property,
        slice_list_len out.val s.val e.val hse (by rw [out.property]; exact he), hlen]
    simp [core.slice.Slice.copy_from_slice, hsl]
  · simp [Array.from_slice, Array.to_slice]

theorem array_index_mut_copy_range_to {N M : Usize} (out : Array U8 N) (src : Array U8 M)
    (e : Usize) (he : e.val ≤ N.val) (hlen : e.val = M.val) :
    ∃ sl back,
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        out { «end» := e } = .ok (sl, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 sl (Array.to_slice src) =
        .ok (Array.to_slice src) ∧
      (back (Array.to_slice src)).val = List.setSlice! out.val 0 src.val := by
  have h2 : e ≤ N := he
  refine ⟨Slice.from (out.val.slice 0 e.val) (by scalar_tac),
    fun o => out.from_slice (Slice.from (List.setSlice! out.val 0 o.val) (by scalar_tac)), ?_, ?_, ?_⟩
  · simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
      Array.to_slice, Slice.length]
    simp only [UScalar.le_equiv] at h2
    simp [h2]
  · have hmin : min e.val N.val = M.val := by omega
    simp [core.slice.Slice.copy_from_slice, hmin]
  · simp [Array.from_slice, Array.to_slice]

/-- **`Quintic::from_le_bytes`** returns `None` if the slice length is not 20; otherwise it
decodes five little-endian `u32` words and accepts them without reduction iff all five are `< p`. -/
theorem quintic_from_le_bytes_correct (b : Slice U8) :
    quintic.Quintic.from_le_bytes b = .ok (
      if b.val.length = 20 then
        let l := fun k => core.num.U32.from_le_bytes (Array.make 4#usize
          [b.val.getD (4 * k) default, b.val.getD (4 * k + 1) default,
           b.val.getD (4 * k + 2) default, b.val.getD (4 * k + 3) default])
        if (l 0).val < p ∧ (l 1).val < p ∧ (l 2).val < p ∧ (l 3).val < p ∧ (l 4).val < p then
          some (Array.make 5#usize [l 0, l 1, l 2, l 3, l 4])
        else none
      else none) := by
  unfold quintic.Quintic.from_le_bytes
  have hne : (Slice.len b != 20#usize) = decide (b.val.length ≠ 20) := by
    simp only [bne]
    have : Slice.len b = 20#usize ↔ b.val.length = 20 := by
      constructor
      · intro h; have := congrArg UScalar.val h; simpa [Slice.len_val, Slice.length] using this
      · intro h; apply UScalar.val_eq_imp; simpa [Slice.len_val, Slice.length] using h
    by_cases hb : b.val.length = 20 <;> simp [this, hb]
  by_cases hlen : b.val.length = 20
  · simp only [hne, hlen, ↓reduceIte,
      slice_idx_k b 0#usize 0 rfl (by omega), slice_idx_k b 1#usize 1 rfl (by omega),
      slice_idx_k b 2#usize 2 rfl (by omega), slice_idx_k b 3#usize 3 rfl (by omega),
      slice_idx_k b 4#usize 4 rfl (by omega), slice_idx_k b 5#usize 5 rfl (by omega),
      slice_idx_k b 6#usize 6 rfl (by omega), slice_idx_k b 7#usize 7 rfl (by omega),
      slice_idx_k b 8#usize 8 rfl (by omega), slice_idx_k b 9#usize 9 rfl (by omega),
      slice_idx_k b 10#usize 10 rfl (by omega), slice_idx_k b 11#usize 11 rfl (by omega),
      slice_idx_k b 12#usize 12 rfl (by omega), slice_idx_k b 13#usize 13 rfl (by omega),
      slice_idx_k b 14#usize 14 rfl (by omega), slice_idx_k b 15#usize 15 rfl (by omega),
      slice_idx_k b 16#usize 16 rfl (by omega), slice_idx_k b 17#usize 17 rfl (by omega),
      slice_idx_k b 18#usize 18 rfl (by omega), slice_idx_k b 19#usize 19 rfl (by omega),
      lift, bind_ok, quintic_from_limbs_correct]
    rfl
  · simp [hne, hlen]

theorem list_setSlice!_eq {α : Type} (l s : List α) (k : ℕ) (hk : k + s.length ≤ l.length) :
    l.setSlice! k s = l.take k ++ s ++ l.drop (k + s.length) := by
  unfold List.setSlice!
  dsimp only
  have hmin : min s.length (l.length - k) = s.length := Nat.min_eq_left (by omega)
  rw [hmin, List.take_length]

/-- **`Quintic::write_le_bytes`** overwrites all 20 bytes of `out` with the five little-endian
4-byte limbs of `x` without panicking. -/
theorem quintic_write_le_bytes_correct (x : quintic.Quintic) (out : Array U8 20#usize) :
    ∃ bs : Array U8 20#usize, quintic.Quintic.write_le_bytes x out = .ok bs ∧
      bs.val = (core.num.U32.to_le_bytes (q5Limb x 0)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 1)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 2)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 3)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 4)).val := by
  let b0 := core.num.U32.to_le_bytes (q5Limb x 0)
  let b1 := core.num.U32.to_le_bytes (q5Limb x 1)
  let b2 := core.num.U32.to_le_bytes (q5Limb x 2)
  let b3 := core.num.U32.to_le_bytes (q5Limb x 3)
  let b4 := core.num.U32.to_le_bytes (q5Limb x 4)
  obtain ⟨sl0, bk0, him0, hc0, hv0⟩ := array_index_mut_copy_range out b0 0#usize 4#usize (by decide) (by decide) (by decide)
  let o1 := bk0 (Array.to_slice b0)
  obtain ⟨sl1, bk1, him1, hc1, hv1⟩ := array_index_mut_copy_range o1 b1 4#usize 8#usize (by decide) (by decide) (by decide)
  let o2 := bk1 (Array.to_slice b1)
  obtain ⟨sl2, bk2, him2, hc2, hv2⟩ := array_index_mut_copy_range o2 b2 8#usize 12#usize (by decide) (by decide) (by decide)
  let o3 := bk2 (Array.to_slice b2)
  obtain ⟨sl3, bk3, him3, hc3, hv3⟩ := array_index_mut_copy_range o3 b3 12#usize 16#usize (by decide) (by decide) (by decide)
  let o4 := bk3 (Array.to_slice b3)
  obtain ⟨sl4, bk4, him4, hc4, hv4⟩ := array_index_mut_copy_range o4 b4 16#usize 20#usize (by decide) (by decide) (by decide)
  let o5 := bk4 (Array.to_slice b4)
  refine ⟨o5, ?_, ?_⟩
  · have h4 :
        (do
          let (s12, index_mut_back4) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) o4 { start := 16#usize, «end» := 20#usize }
          let i4 ← Array.index_usize x 4#usize
          let a4 ← lift (core.num.U32.to_le_bytes i4)
          let s13 ← lift (Array.to_slice a4)
          let s14 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s12 s13
          ok (index_mut_back4 s14)) = .ok o5 := by
      rw [him4]; refine (Aeneas.Std.bind_ok _ _).trans ?_
      rw [q5_idx4]; refine (Aeneas.Std.bind_ok _ _).trans ((bind_lift _ _).trans ((bind_lift _ _).trans ?_))
      rw [hc4]; exact Aeneas.Std.bind_ok _ _
    have h3 :
        (do
          let (s9, index_mut_back3) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) o3 { start := 12#usize, «end» := 16#usize }
          let i3 ← Array.index_usize x 3#usize
          let a3 ← lift (core.num.U32.to_le_bytes i3)
          let s10 ← lift (Array.to_slice a3)
          let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
          let out4 := index_mut_back3 s11
          let (s12, index_mut_back4) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) out4 { start := 16#usize, «end» := 20#usize }
          let i4 ← Array.index_usize x 4#usize
          let a4 ← lift (core.num.U32.to_le_bytes i4)
          let s13 ← lift (Array.to_slice a4)
          let s14 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s12 s13
          ok (index_mut_back4 s14)) = .ok o5 := by
      rw [him3]; refine (Aeneas.Std.bind_ok _ _).trans ?_
      rw [q5_idx3]; refine (Aeneas.Std.bind_ok _ _).trans ((bind_lift _ _).trans ((bind_lift _ _).trans ?_))
      rw [hc3]; exact (Aeneas.Std.bind_ok _ _).trans h4
    have h2 :
        (do
          let (s6, index_mut_back2) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) o2 { start := 8#usize, «end» := 12#usize }
          let i2 ← Array.index_usize x 2#usize
          let a2 ← lift (core.num.U32.to_le_bytes i2)
          let s7 ← lift (Array.to_slice a2)
          let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
          let out3 := index_mut_back2 s8
          let (s9, index_mut_back3) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) out3 { start := 12#usize, «end» := 16#usize }
          let i3 ← Array.index_usize x 3#usize
          let a3 ← lift (core.num.U32.to_le_bytes i3)
          let s10 ← lift (Array.to_slice a3)
          let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
          let out4 := index_mut_back3 s11
          let (s12, index_mut_back4) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) out4 { start := 16#usize, «end» := 20#usize }
          let i4 ← Array.index_usize x 4#usize
          let a4 ← lift (core.num.U32.to_le_bytes i4)
          let s13 ← lift (Array.to_slice a4)
          let s14 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s12 s13
          ok (index_mut_back4 s14)) = .ok o5 := by
      rw [him2]; refine (Aeneas.Std.bind_ok _ _).trans ?_
      rw [q5_idx2]; refine (Aeneas.Std.bind_ok _ _).trans ((bind_lift _ _).trans ((bind_lift _ _).trans ?_))
      rw [hc2]; exact (Aeneas.Std.bind_ok _ _).trans h3
    have h1 :
        (do
          let (s3, index_mut_back1) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) o1 { start := 4#usize, «end» := 8#usize }
          let i1 ← Array.index_usize x 1#usize
          let a1 ← lift (core.num.U32.to_le_bytes i1)
          let s4 ← lift (Array.to_slice a1)
          let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
          let out2 := index_mut_back1 s5
          let (s6, index_mut_back2) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) out2 { start := 8#usize, «end» := 12#usize }
          let i2 ← Array.index_usize x 2#usize
          let a2 ← lift (core.num.U32.to_le_bytes i2)
          let s7 ← lift (Array.to_slice a2)
          let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
          let out3 := index_mut_back2 s8
          let (s9, index_mut_back3) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) out3 { start := 12#usize, «end» := 16#usize }
          let i3 ← Array.index_usize x 3#usize
          let a3 ← lift (core.num.U32.to_le_bytes i3)
          let s10 ← lift (Array.to_slice a3)
          let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
          let out4 := index_mut_back3 s11
          let (s12, index_mut_back4) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) out4 { start := 16#usize, «end» := 20#usize }
          let i4 ← Array.index_usize x 4#usize
          let a4 ← lift (core.num.U32.to_le_bytes i4)
          let s13 ← lift (Array.to_slice a4)
          let s14 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s12 s13
          ok (index_mut_back4 s14)) = .ok o5 := by
      rw [him1]; refine (Aeneas.Std.bind_ok _ _).trans ?_
      rw [q5_idx1]; refine (Aeneas.Std.bind_ok _ _).trans ((bind_lift _ _).trans ((bind_lift _ _).trans ?_))
      rw [hc1]; exact (Aeneas.Std.bind_ok _ _).trans h2
    unfold quintic.Quintic.write_le_bytes
    rw [him0]; refine (Aeneas.Std.bind_ok _ _).trans ?_
    rw [q5_idx0]; refine (Aeneas.Std.bind_ok _ _).trans ((bind_lift _ _).trans ((bind_lift _ _).trans ?_))
    rw [hc0]; exact (Aeneas.Std.bind_ok _ _).trans h1
  · have l0 : b0.val.length = 4 := b0.property
    have l1 : b1.val.length = 4 := b1.property
    have l2 : b2.val.length = 4 := b2.property
    have l3 : b3.val.length = 4 := b3.property
    have l4 : b4.val.length = 4 := b4.property
    have h0 : out.val.length = 20 := out.property
    have h1 : o1.val.length = 20 := o1.property
    have h2 : o2.val.length = 20 := o2.property
    have h3 : o3.val.length = 20 := o3.property
    have h4 : o4.val.length = 20 := o4.property
    have e1 : o1.val = b0.val ++ out.val.drop 4 := by
      have : o1.val = out.val.setSlice! 0 b0.val := hv0
      rw [this, list_setSlice!_eq _ _ _ (by omega)]; simp [l0]
    have e2 : o2.val = b0.val ++ b1.val ++ out.val.drop 8 := by
      have : o2.val = o1.val.setSlice! 4 b1.val := hv1
      rw [this, list_setSlice!_eq _ _ _ (by omega), e1, l1]
      rw [List.take_left' l0, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
      simp [l0, List.append_assoc]
    have e3 : o3.val = b0.val ++ b1.val ++ b2.val ++ out.val.drop 12 := by
      have : o3.val = o2.val.setSlice! 8 b2.val := hv2
      rw [this, list_setSlice!_eq _ _ _ (by omega), e2, l2]
      have hlen : (b0.val ++ b1.val).length = 8 := by simp [l0, l1]
      rw [List.take_left' hlen, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
      simp [hlen, List.append_assoc]
    have e4 : o4.val = b0.val ++ b1.val ++ b2.val ++ b3.val ++ out.val.drop 16 := by
      have : o4.val = o3.val.setSlice! 12 b3.val := hv3
      rw [this, list_setSlice!_eq _ _ _ (by omega), e3, l3]
      have hlen : (b0.val ++ b1.val ++ b2.val).length = 12 := by simp [l0, l1, l2]
      rw [List.take_left' hlen, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
      simp [List.append_assoc]
    have e5 : o5.val = b0.val ++ b1.val ++ b2.val ++ b3.val ++ b4.val := by
      have : o5.val = o4.val.setSlice! 16 b4.val := hv4
      rw [this, list_setSlice!_eq _ _ _ (by omega), e4, l4]
      have hlen : (b0.val ++ b1.val ++ b2.val ++ b3.val).length = 16 := by simp [l0, l1, l2, l3]
      rw [List.take_left' hlen, List.drop_eq_nil_of_le (by simp [h0])]
      simp
    exact e5

/-- **`Quintic::to_le_bytes`** encodes the five limbs as 20 little-endian bytes. -/
theorem quintic_to_le_bytes_correct (x : quintic.Quintic) :
    ∃ bs : Array U8 20#usize, quintic.Quintic.to_le_bytes x = .ok bs ∧
      bs.val = (core.num.U32.to_le_bytes (q5Limb x 0)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 1)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 2)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 3)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 4)).val := by
  unfold quintic.Quintic.to_le_bytes
  exact quintic_write_le_bytes_correct x (Array.repeat 20#usize 0#u8)

private theorem q5_eta (x : quintic.Quintic) :
    Array.make 5#usize [q5Limb x 0, q5Limb x 1, q5Limb x 2, q5Limb x 3, q5Limb x 4] = x := by
  apply Aeneas.Std.Array.ext
  have h : x.val.length = 5 := x.property
  simp only [Array.make_val, q5Limb]
  generalize x.val = l at h ⊢
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | l⟩⟩⟩⟩⟩ <;> simp_all

/-- **`Quintic::from_le_bytes` inverts `Quintic::to_le_bytes`** on canonical elements. -/
theorem quintic_bytes_roundtrip (x : quintic.Quintic) (hx : Canon5 x) :
    ∃ bs : Array U8 20#usize, quintic.Quintic.to_le_bytes x = .ok bs ∧
      quintic.Quintic.from_le_bytes bs.to_slice = .ok (some x) := by
  obtain ⟨bs, hto, hbs⟩ := quintic_to_le_bytes_correct x
  refine ⟨bs, hto, ?_⟩
  rw [quintic_from_le_bytes_correct bs.to_slice]
  have hlen : bs.to_slice.val.length = 20 := by simp [Array.to_slice, bs.property]
  simp only [hlen, ↓reduceIte]
  set b0 := core.num.U32.to_le_bytes (q5Limb x 0)
  set b1 := core.num.U32.to_le_bytes (q5Limb x 1)
  set b2 := core.num.U32.to_le_bytes (q5Limb x 2)
  set b3 := core.num.U32.to_le_bytes (q5Limb x 3)
  set b4 := core.num.U32.to_le_bytes (q5Limb x 4)
  have hchunk : ∀ k < 5,
      core.num.U32.from_le_bytes (Array.make 4#usize
        [bs.to_slice.val.getD (4 * k) default, bs.to_slice.val.getD (4 * k + 1) default,
         bs.to_slice.val.getD (4 * k + 2) default, bs.to_slice.val.getD (4 * k + 3) default]) =
        q5Limb x k := by
    intro k hk
    have ha : Array.make 4#usize
        [bs.to_slice.val.getD (4 * k) default, bs.to_slice.val.getD (4 * k + 1) default,
         bs.to_slice.val.getD (4 * k + 2) default, bs.to_slice.val.getD (4 * k + 3) default] =
        core.num.U32.to_le_bytes (q5Limb x k) := by
      apply Aeneas.Std.Array.ext
      have l0 := b0.property; have l1 := b1.property; have l2 := b2.property
      have l3 := b3.property; have l4 := b4.property
      have he : bs.to_slice.val = b0.val ++ b1.val ++ b2.val ++ b3.val ++ b4.val := by
        simpa [Array.to_slice] using hbs
      have e4 : ∀ (u : Array U8 4#usize), u.val =
          [u.val.getD 0 default, u.val.getD 1 default, u.val.getD 2 default, u.val.getD 3 default] :=
        fun u => len4 u.val default u.property
      have hb : bs.to_slice.val =
          [b0.val.getD 0 default, b0.val.getD 1 default, b0.val.getD 2 default, b0.val.getD 3 default,
           b1.val.getD 0 default, b1.val.getD 1 default, b1.val.getD 2 default, b1.val.getD 3 default,
           b2.val.getD 0 default, b2.val.getD 1 default, b2.val.getD 2 default, b2.val.getD 3 default,
           b3.val.getD 0 default, b3.val.getD 1 default, b3.val.getD 2 default, b3.val.getD 3 default,
           b4.val.getD 0 default, b4.val.getD 1 default, b4.val.getD 2 default, b4.val.getD 3 default] := by
        rw [he, e4 b0, e4 b1, e4 b2, e4 b3, e4 b4]; rfl
      rw [Array.make_val, hb]
      interval_cases k
      · exact (e4 b0).symm
      · exact (e4 b1).symm
      · exact (e4 b2).symm
      · exact (e4 b3).symm
      · exact (e4 b4).symm
    rw [ha, u32_bytes_roundtrip]
  obtain ⟨h0, h1, h2, h3, h4⟩ := hx
  rw [hchunk 0 (by decide), hchunk 1 (by decide), hchunk 2 (by decide), hchunk 3 (by decide),
    hchunk 4 (by decide), ite_eq_left ⟨h0, h1, h2, h3, h4⟩, q5_eta x]

/-! ### Samplers (`ordinary_sample_f`, `gamma_sample_f`) -/

private def blockWord (block : Array U8 32#usize) (k : ℕ) : U32 :=
  core.num.U32.from_le_bytes (Array.make 4#usize
    [block.val.getD (4 * k) default, block.val.getD (4 * k + 1) default,
     block.val.getD (4 * k + 2) default, block.val.getD (4 * k + 3) default])

private theorem block_slice_ok (block : Array U8 32#usize) (s e : Usize) (k : ℕ)
    (hs : s.val = 4 * k) (he : e.val = 4 * k + 4) (hk : k < 8) :
    ∃ sl,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) block { start := s, «end» := e } = .ok sl ∧
      core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 sl =
        .ok (.Ok (Array.make 4#usize
          [block.val.getD (4 * k) default, block.val.getD (4 * k + 1) default,
           block.val.getD (4 * k + 2) default, block.val.getD (4 * k + 3) default])) := by
  have hb32 : block.val.length = 32 := block.property
  refine ⟨Slice.from (block.val.slice s.val e.val) (by scalar_tac), ?_, ?_⟩
  · simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeUsizeSlice.index, Array.to_slice, Slice.length]
    have h1 : s.val ≤ e.val := by omega
    have h2 : e.val ≤ 32 := by omega
    have h32 : (32#usize).val = 32 := rfl
    have hc : s ≤ e ∧ e ≤ 32#usize := ⟨h1, by change e.val ≤ (32#usize).val; rw [h32]; exact h2⟩
    simp [hc, h2]
  · have hlen : (Slice.from (block.val.slice s.val e.val) (by scalar_tac)).length = (4#usize).val := by
      have hl : (block.val.slice s.val e.val).length = 4 := by
        rw [slice_list_len block.val s.val e.val (by omega) (by omega)]; omega
      have h4 : (4#usize).val = 4 := rfl
      simp only [Slice.length, Slice.from_val, hl, h4]
    have haeq : Array.from (block.val.slice s.val e.val) (by scalar_tac) =
        Array.make 4#usize
          [block.val.getD (4 * k) default, block.val.getD (4 * k + 1) default,
           block.val.getD (4 * k + 2) default, block.val.getD (4 * k + 3) default] := by
      apply Aeneas.Std.Array.ext
      have hlen' : (block.val.slice s.val e.val).length = 4 := by
        rw [slice_list_len block.val s.val e.val (by omega) (by omega)]; omega
      rw [Array.from_val, Array.make_val, len4 _ default hlen']
      have hget : ∀ j < 4, (block.val.slice s.val e.val).getD j default = block.val.getD (4 * k + j) default := by
        intro j hj
        have h1 : j < (block.val.slice s.val e.val).length := by omega
        have h2 : 4 * k + j < block.val.length := by omega
        rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
        simp [List.slice, List.getElem_take, List.getElem_drop, hs]
      rw [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]
      simp only [Nat.add_zero]
    simp only [core.array.TryFromArrayCopySlice.try_from, hlen, ↓reduceDIte, Slice.from_val, haeq]

private theorem block_word_bind {α : Type} (block : Array U8 32#usize) (s e : Usize) (k : ℕ)
    (hs : s.val = 4 * k) (he : e.val = 4 * k + 4) (hk : k < 8)
    (f : U64 → Result α) :
    (do
      let sl ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) block { start := s, «end» := e }
      let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 sl
      let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
      let i ← lift (core.num.U32.from_le_bytes a)
      let x ← lift (UScalar.cast .U64 i)
      f x) = f (UScalar.cast .U64 (blockWord block k)) := by
  obtain ⟨sl, hi, ht⟩ := block_slice_ok block s e k hs he hk
  rw [hi, bind_ok, ht, bind_ok]
  simp only [core.result.Result.unwrap, lift, bind_ok, blockWord]

private theorem leVal_block_words (block : Array U8 32#usize) :
    leVal block.val =
      (blockWord block 0).val +
      2 ^ 32 * (blockWord block 1).val +
      (2 ^ 32) ^ 2 * (blockWord block 2).val +
      (2 ^ 32) ^ 3 * (blockWord block 3).val +
      (2 ^ 32) ^ 4 * (blockWord block 4).val +
      (2 ^ 32) ^ 5 * (blockWord block 5).val +
      (2 ^ 32) ^ 6 * (blockWord block 6).val +
      (2 ^ 32) ^ 7 * (blockWord block 7).val := by
  have hbw : ∀ k < 8, (blockWord block k).val =
      leVal [block.val.getD (4 * k) default, block.val.getD (4 * k + 1) default,
             block.val.getD (4 * k + 2) default, block.val.getD (4 * k + 3) default] :=
    fun k _ => u32_from_le_val _
  rw [hbw 0 (by decide), hbw 1 (by decide), hbw 2 (by decide), hbw 3 (by decide),
    hbw 4 (by decide), hbw 5 (by decide), hbw 6 (by decide), hbw 7 (by decide)]
  have h32 : block.val.length = 32 := block.property
  have hsplit : ∀ (l : List U8) (n : ℕ), l.length = n + 4 →
      leVal l = leVal (l.take 4) + 2 ^ 32 * leVal (l.drop 4) := by
    intro l n hl
    have h1 := leVal_append (l.take 4) (l.drop 4)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega)] at h1
    simpa [show (256 : ℕ) ^ 4 = 2 ^ 32 by decide] using h1
  have hget : ∀ (l : List U8) (k : ℕ), (l.drop k).length ≥ 4 →
      (l.drop k).take 4 = [l.getD k default, l.getD (k + 1) default,
                          l.getD (k + 2) default, l.getD (k + 3) default] := by
    intro l k hk
    have hl : ((l.drop k).take 4).length = 4 := by rw [List.length_take]; omega
    rw [len4 _ default hl]
    have hg : ∀ j < 4, ((l.drop k).take 4).getD j default = l.getD (k + j) default := by
      intro j hj
      have hlen : k + j < l.length := by rw [List.length_drop] at hk; omega
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : j < ((l.drop k).take 4).length),
        List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_take, List.getElem_drop]
    rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]
    simp only [Nat.add_zero]
  have s0 := hsplit block.val 28 h32
  have s1 := hsplit (block.val.drop 4) 24 (by rw [List.length_drop]; omega)
  have s2 := hsplit (block.val.drop 8) 20 (by rw [List.length_drop]; omega)
  have s3 := hsplit (block.val.drop 12) 16 (by rw [List.length_drop]; omega)
  have s4 := hsplit (block.val.drop 16) 12 (by rw [List.length_drop]; omega)
  have s5 := hsplit (block.val.drop 20) 8 (by rw [List.length_drop]; omega)
  have s6 := hsplit (block.val.drop 24) 4 (by rw [List.length_drop]; omega)
  have s7 : block.val.drop 28 = (block.val.drop 28).take 4 := by
    rw [List.take_of_length_le (by rw [List.length_drop]; omega)]
  simp only [List.drop_drop] at s1 s2 s3 s4 s5 s6
  rw [s0, s1, s2, s3, s4, s5, s6, s7]
  have g0 := hget block.val 0 (by simp [h32])
  have g1 := hget block.val 4 (by rw [List.length_drop]; omega)
  have g2 := hget block.val 8 (by rw [List.length_drop]; omega)
  have g3 := hget block.val 12 (by rw [List.length_drop]; omega)
  have g4 := hget block.val 16 (by rw [List.length_drop]; omega)
  have g5 := hget block.val 20 (by rw [List.length_drop]; omega)
  have g6 := hget block.val 24 (by rw [List.length_drop]; omega)
  have g7 := hget block.val 28 (by rw [List.length_drop]; omega)
  simp only [List.drop_zero] at g0
  rw [g0, g1, g2, g3, g4, g5, g6, g7]
  ring

private theorem u64_and_p (a : U64) : (a &&& quintic.P_U64).val = a.val % 2 ^ 31 := by
  have hp : quintic.P_U64.val = 2 ^ 31 - 1 := by unfold quintic.P_U64; rfl
  change (a.bv &&& quintic.P_U64.bv).toNat = a.val % 2 ^ 31
  rw [BitVec.toNat_and]
  change a.val &&& quintic.P_U64.val = a.val % 2 ^ 31
  rw [hp, Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_shr31 (a : U64) : (U64.wrapping_shr a 31#u32).val = a.val / 2 ^ 31 := by
  change (a.bv >>> (31 % 64)).toNat = a.val / 2 ^ 31
  rw [BitVec.toNat_ushiftRight]
  exact Nat.shiftRight_eq_div_pow a.val 31

private def m31Stage (a : U64) : U64 × U64 :=
  let h := U64.wrapping_shr a 31#u32
  let t := U64.wrapping_add (a &&& quintic.P_U64) h
  let e := U64.wrapping_shr (U64.wrapping_add t 1#u64) 31#u32
  let d := U64.wrapping_sub t (U64.wrapping_mul e quintic.P_U64)
  let c := U64.wrapping_add h e
  (d, c)

private theorem m31Stage_spec (a : U64) (ha : a.val < 2 ^ 60) :
    (m31Stage a).1.val < p ∧ a.val = (m31Stage a).1.val + (m31Stage a).2.val * p ∧
      (m31Stage a).2.val = a.val / p := by
  unfold m31Stage
  dsimp only
  have hp : p = 2147483647 := rfl
  have hp64 : quintic.P_U64.val = p := by unfold quintic.P_U64; rfl
  have hh : (U64.wrapping_shr a 31#u32).val = a.val / 2 ^ 31 := u64_shr31 a
  have hlo : (a &&& quintic.P_U64).val = a.val % 2 ^ 31 := u64_and_p a
  have ht : (U64.wrapping_add (a &&& quintic.P_U64) (U64.wrapping_shr a 31#u32)).val =
      a.val % 2 ^ 31 + a.val / 2 ^ 31 := by
    rw [U64.wrapping_add_val_eq, size64, hlo, hh]
    exact Nat.mod_eq_of_lt (by omega)
  have ht1 : (U64.wrapping_add (U64.wrapping_add (a &&& quintic.P_U64) (U64.wrapping_shr a 31#u32)) 1#u64).val =
      a.val % 2 ^ 31 + a.val / 2 ^ 31 + 1 := by
    rw [U64.wrapping_add_val_eq, size64, ht, UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have he : (U64.wrapping_shr (U64.wrapping_add (U64.wrapping_add (a &&& quintic.P_U64)
      (U64.wrapping_shr a 31#u32)) 1#u64) 31#u32).val = (a.val % 2 ^ 31 + a.val / 2 ^ 31 + 1) / 2 ^ 31 := by
    rw [u64_shr31, ht1]
  have he_le : (a.val % 2 ^ 31 + a.val / 2 ^ 31 + 1) / 2 ^ 31 ≤ 1 := by omega
  have hem : (U64.wrapping_mul (U64.wrapping_shr (U64.wrapping_add (U64.wrapping_add (a &&& quintic.P_U64)
      (U64.wrapping_shr a 31#u32)) 1#u64) 31#u32) quintic.P_U64).val =
      ((a.val % 2 ^ 31 + a.val / 2 ^ 31 + 1) / 2 ^ 31) * p := by
    rw [U64.wrapping_mul_val_eq, size64, he, hp64]
    exact Nat.mod_eq_of_lt (by rw [hp]; omega)
  have hd : (U64.wrapping_sub (U64.wrapping_add (a &&& quintic.P_U64) (U64.wrapping_shr a 31#u32))
      (U64.wrapping_mul (U64.wrapping_shr (U64.wrapping_add (U64.wrapping_add (a &&& quintic.P_U64)
      (U64.wrapping_shr a 31#u32)) 1#u64) 31#u32) quintic.P_U64)).val =
      (a.val % 2 ^ 31 + a.val / 2 ^ 31) - ((a.val % 2 ^ 31 + a.val / 2 ^ 31 + 1) / 2 ^ 31) * p := by
    rw [U64.wrapping_sub_val_eq, size64, ht, hem]
    have hge : ((a.val % 2 ^ 31 + a.val / 2 ^ 31 + 1) / 2 ^ 31) * p ≤ a.val % 2 ^ 31 + a.val / 2 ^ 31 := by
      rw [hp]; omega
    have hlt : a.val % 2 ^ 31 + a.val / 2 ^ 31 < 2 ^ 64 := by omega
    omega
  have hc : (U64.wrapping_add (U64.wrapping_shr a 31#u32)
      (U64.wrapping_shr (U64.wrapping_add (U64.wrapping_add (a &&& quintic.P_U64)
      (U64.wrapping_shr a 31#u32)) 1#u64) 31#u32)).val =
      a.val / 2 ^ 31 + (a.val % 2 ^ 31 + a.val / 2 ^ 31 + 1) / 2 ^ 31 := by
    rw [U64.wrapping_add_val_eq, size64, hh, he]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hd, hc]
  have hd_lt : a.val % 2 ^ 31 + a.val / 2 ^ 31 - (a.val % 2 ^ 31 + a.val / 2 ^ 31 + 1) / 2 ^ 31 * p < p := by
    rw [hp]; omega
  have ha_eq : a.val = (a.val % 2 ^ 31 + a.val / 2 ^ 31 -
      (a.val % 2 ^ 31 + a.val / 2 ^ 31 + 1) / 2 ^ 31 * p) +
      (a.val / 2 ^ 31 + (a.val % 2 ^ 31 + a.val / 2 ^ 31 + 1) / 2 ^ 31) * p := by
    rw [hp]; omega
  refine ⟨hd_lt, ha_eq, ?_⟩
  conv_rhs => rw [ha_eq]
  rw [Nat.add_mul_div_right _ _ (by decide : 0 < p), Nat.div_eq_of_lt hd_lt, Nat.zero_add]

private theorem m31Stage_bind {α : Type} (a : U64) (f : U64 → U64 → Result α) :
    (do
      let h ← lift (U64.wrapping_shr a 31#u32)
      let i ← lift (a &&& quintic.P_U64)
      let t ← lift (U64.wrapping_add i h)
      let i1 ← lift (U64.wrapping_add t 1#u64)
      let e ← lift (U64.wrapping_shr i1 31#u32)
      let i2 ← lift (U64.wrapping_mul e quintic.P_U64)
      let d ← lift (U64.wrapping_sub t i2)
      let c ← lift (U64.wrapping_add h e)
      f d c) = f (m31Stage a).1 (m31Stage a).2 := by
  simp only [lift, bind_ok, m31Stage]

private theorem m31Stage_u32_bind {α : Type} (a : U64) (f : U32 → U64 → Result α) :
    (do
      let h ← lift (U64.wrapping_shr a 31#u32)
      let i ← lift (a &&& quintic.P_U64)
      let t ← lift (U64.wrapping_add i h)
      let i1 ← lift (U64.wrapping_add t 1#u64)
      let e ← lift (U64.wrapping_shr i1 31#u32)
      let i2 ← lift (U64.wrapping_mul e quintic.P_U64)
      let d0 ← lift (U64.wrapping_sub t i2)
      let d ← lift (UScalar.cast .U32 d0)
      let c ← lift (U64.wrapping_add h e)
      f d c) = f (UScalar.cast .U32 (m31Stage a).1) (m31Stage a).2 := by
  simp only [lift, bind_ok, m31Stage]

private theorem m31Stage_u32_last {α : Type} (a : U64) (f : U32 → Result α) :
    (do
      let h ← lift (U64.wrapping_shr a 31#u32)
      let i ← lift (a &&& quintic.P_U64)
      let t ← lift (U64.wrapping_add i h)
      let i1 ← lift (U64.wrapping_add t 1#u64)
      let e ← lift (U64.wrapping_shr i1 31#u32)
      let i2 ← lift (U64.wrapping_mul e quintic.P_U64)
      let d0 ← lift (U64.wrapping_sub t i2)
      let d ← lift (UScalar.cast .U32 d0)
      f d) = f (UScalar.cast .U32 (m31Stage a).1) := by
  simp only [lift, bind_ok, m31Stage]

/-- **`quintic::ordinary_sample_f`** never panics on any 32-byte block and returns the canonical
`Quintic` whose base-`p` integer value is `leVal block.val % p ^ 5`. -/
theorem ordinary_sample_f_correct (block : Array U8 32#usize) :
    ∃ q : quintic.Quintic, quintic.ordinary_sample_f block = .ok q ∧
      Canon5 q ∧ baseP q = leVal block.val % p ^ 5 := by
  have hM : quintic.ordinary_sample_f.M = quintic.P_U64 := by unfold quintic.ordinary_sample_f.M; rfl
  have hp : p = 2147483647 := rfl
  unfold quintic.ordinary_sample_f
  simp only [cn_add64, cn_sub64, cn_mul64]
  rw [block_word_bind block 0#usize 4#usize 0 rfl rfl (by decide)]
  rw [block_word_bind block 4#usize 8#usize 1 rfl rfl (by decide)]
  rw [block_word_bind block 8#usize 12#usize 2 rfl rfl (by decide)]
  rw [block_word_bind block 12#usize 16#usize 3 rfl rfl (by decide)]
  rw [block_word_bind block 16#usize 20#usize 4 rfl rfl (by decide)]
  rw [block_word_bind block 20#usize 24#usize 5 rfl rfl (by decide)]
  rw [block_word_bind block 24#usize 28#usize 6 rfl rfl (by decide)]
  rw [block_word_bind block 28#usize 32#usize 7 rfl rfl (by decide)]
  rw [hM]
  have vx0 : (UScalar.cast .U64 (blockWord block 0)).val = (blockWord block 0).val := cast64 _
  have vx1 : (UScalar.cast .U64 (blockWord block 1)).val = (blockWord block 1).val := cast64 _
  have vx2 : (UScalar.cast .U64 (blockWord block 2)).val = (blockWord block 2).val := cast64 _
  have vx3 : (UScalar.cast .U64 (blockWord block 3)).val = (blockWord block 3).val := cast64 _
  have vx4 : (UScalar.cast .U64 (blockWord block 4)).val = (blockWord block 4).val := cast64 _
  have vx5 : (UScalar.cast .U64 (blockWord block 5)).val = (blockWord block 5).val := cast64 _
  have vx6 : (UScalar.cast .U64 (blockWord block 6)).val = (blockWord block 6).val := cast64 _
  have vx7 : (UScalar.cast .U64 (blockWord block 7)).val = (blockWord block 7).val := cast64 _
  rw [leVal_block_words block, ← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5, ← vx6, ← vx7]
  have bx0 : (UScalar.cast .U64 (blockWord block 0)).val < 2 ^ 32 := by rw [vx0]; exact u32v _
  have bx1 : (UScalar.cast .U64 (blockWord block 1)).val < 2 ^ 32 := by rw [vx1]; exact u32v _
  have bx2 : (UScalar.cast .U64 (blockWord block 2)).val < 2 ^ 32 := by rw [vx2]; exact u32v _
  have bx3 : (UScalar.cast .U64 (blockWord block 3)).val < 2 ^ 32 := by rw [vx3]; exact u32v _
  have bx4 : (UScalar.cast .U64 (blockWord block 4)).val < 2 ^ 32 := by rw [vx4]; exact u32v _
  have bx5 : (UScalar.cast .U64 (blockWord block 5)).val < 2 ^ 32 := by rw [vx5]; exact u32v _
  have bx6 : (UScalar.cast .U64 (blockWord block 6)).val < 2 ^ 32 := by rw [vx6]; exact u32v _
  have bx7 : (UScalar.cast .U64 (blockWord block 7)).val < 2 ^ 32 := by rw [vx7]; exact u32v _
  generalize UScalar.cast .U64 (blockWord block 0) = x0 at bx0 ⊢
  generalize UScalar.cast .U64 (blockWord block 1) = x1 at bx1 ⊢
  generalize UScalar.cast .U64 (blockWord block 2) = x2 at bx2 ⊢
  generalize UScalar.cast .U64 (blockWord block 3) = x3 at bx3 ⊢
  generalize UScalar.cast .U64 (blockWord block 4) = x4 at bx4 ⊢
  generalize UScalar.cast .U64 (blockWord block 5) = x5 at bx5 ⊢
  generalize UScalar.cast .U64 (blockWord block 6) = x6 at bx6 ⊢
  generalize UScalar.cast .U64 (blockWord block 7) = x7 at bx7 ⊢
  -- Stage 0
  iterate 14 rw [bind_lift]
  generalize ha0 : U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add x0 (U64.wrapping_mul 2#u64 x1))
    (U64.wrapping_mul 4#u64 x2)) (U64.wrapping_mul 8#u64 x3)) (U64.wrapping_mul 16#u64 x4))
    (U64.wrapping_mul 32#u64 x5)) (U64.wrapping_mul 64#u64 x6)) (U64.wrapping_mul 128#u64 x7) = a0
  have va0 : a0.val = x0.val + 2 * x1.val + 4 * x2.val + 8 * x3.val + 16 * x4.val +
      32 * x5.val + 64 * x6.val + 128 * x7.val := by
    rw [← ha0]
    simp only [U64.wrapping_add_val_eq, U64.wrapping_mul_val_eq, size64, UScalar.ofNatCore_val_eq]
    simp (disch := omega) only [Nat.mod_eq_of_lt]
  obtain ⟨hd0, ha0_eq, hc0_eq⟩ := m31Stage_spec a0 (by omega)
  rw [m31Stage_u32_bind]
  generalize hs0 : m31Stage a0 = s0 at hd0 ha0_eq hc0_eq ⊢
  have bc0 : s0.2.val < 2 ^ 16 := by rw [hc0_eq, va0, hp]; omega
  -- Stage 1
  iterate 14 rw [bind_lift]
  generalize ha1 : U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add s0.2 (U64.wrapping_mul 2#u64 x1))
    (U64.wrapping_mul 8#u64 x2)) (U64.wrapping_mul 24#u64 x3)) (U64.wrapping_mul 64#u64 x4))
    (U64.wrapping_mul 160#u64 x5)) (U64.wrapping_mul 384#u64 x6)) (U64.wrapping_mul 896#u64 x7) = a1
  have va1 : a1.val = s0.2.val + 2 * x1.val + 8 * x2.val + 24 * x3.val + 64 * x4.val +
      160 * x5.val + 384 * x6.val + 896 * x7.val := by
    rw [← ha1]
    simp only [U64.wrapping_add_val_eq, U64.wrapping_mul_val_eq, size64, UScalar.ofNatCore_val_eq]
    simp (disch := omega) only [Nat.mod_eq_of_lt]
  obtain ⟨hd1, ha1_eq, hc1_eq⟩ := m31Stage_spec a1 (by omega)
  rw [m31Stage_u32_bind]
  generalize hs1 : m31Stage a1 = s1 at hd1 ha1_eq hc1_eq ⊢
  have bc1 : s1.2.val < 2 ^ 16 := by rw [hc1_eq, va1, hp]; omega
  -- Stage 2
  iterate 12 rw [bind_lift]
  generalize ha2 : U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (U64.wrapping_add (U64.wrapping_add s1.2 (U64.wrapping_mul 4#u64 x2))
    (U64.wrapping_mul 24#u64 x3)) (U64.wrapping_mul 96#u64 x4))
    (U64.wrapping_mul 320#u64 x5)) (U64.wrapping_mul 960#u64 x6)) (U64.wrapping_mul 2688#u64 x7) = a2
  have va2 : a2.val = s1.2.val + 4 * x2.val + 24 * x3.val + 96 * x4.val +
      320 * x5.val + 960 * x6.val + 2688 * x7.val := by
    rw [← ha2]
    simp only [U64.wrapping_add_val_eq, U64.wrapping_mul_val_eq, size64, UScalar.ofNatCore_val_eq]
    simp (disch := omega) only [Nat.mod_eq_of_lt]
  obtain ⟨hd2, ha2_eq, hc2_eq⟩ := m31Stage_spec a2 (by omega)
  rw [m31Stage_u32_bind]
  generalize hs2 : m31Stage a2 = s2 at hd2 ha2_eq hc2_eq ⊢
  have bc2 : s2.2.val < 2 ^ 16 := by rw [hc2_eq, va2, hp]; omega
  -- Stage 3
  iterate 10 rw [bind_lift]
  generalize ha3 : U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (U64.wrapping_add s2.2 (U64.wrapping_mul 8#u64 x3)) (U64.wrapping_mul 64#u64 x4))
    (U64.wrapping_mul 320#u64 x5)) (U64.wrapping_mul 1280#u64 x6)) (U64.wrapping_mul 4480#u64 x7) = a3
  have va3 : a3.val = s2.2.val + 8 * x3.val + 64 * x4.val + 320 * x5.val +
      1280 * x6.val + 4480 * x7.val := by
    rw [← ha3]
    simp only [U64.wrapping_add_val_eq, U64.wrapping_mul_val_eq, size64, UScalar.ofNatCore_val_eq]
    simp (disch := omega) only [Nat.mod_eq_of_lt]
  obtain ⟨hd3, ha3_eq, hc3_eq⟩ := m31Stage_spec a3 (by omega)
  rw [m31Stage_u32_bind]
  generalize hs3 : m31Stage a3 = s3 at hd3 ha3_eq hc3_eq ⊢
  have bc3 : s3.2.val < 2 ^ 16 := by rw [hc3_eq, va3, hp]; omega
  -- Stage 4
  iterate 8 rw [bind_lift]
  generalize ha4 : U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (U64.wrapping_add s3.2 (U64.wrapping_mul 16#u64 x4)) (U64.wrapping_mul 160#u64 x5))
    (U64.wrapping_mul 960#u64 x6)) (U64.wrapping_mul 4480#u64 x7) = a4
  have va4 : a4.val = s3.2.val + 16 * x4.val + 160 * x5.val + 960 * x6.val + 4480 * x7.val := by
    rw [← ha4]
    simp only [U64.wrapping_add_val_eq, U64.wrapping_mul_val_eq, size64, UScalar.ofNatCore_val_eq]
    simp (disch := omega) only [Nat.mod_eq_of_lt]
  obtain ⟨hd4, ha4_eq, _⟩ := m31Stage_spec a4 (by omega)
  rw [m31Stage_u32_last]
  generalize hs4 : m31Stage a4 = s4 at hd4 ha4_eq ⊢
  refine ⟨_, rfl, ?_⟩
  have vd0 : (UScalar.cast .U32 s0.1).val = s0.1.val := cast32 (lt_trans hd0 (by decide))
  have vd1 : (UScalar.cast .U32 s1.1).val = s1.1.val := cast32 (lt_trans hd1 (by decide))
  have vd2 : (UScalar.cast .U32 s2.1).val = s2.1.val := cast32 (lt_trans hd2 (by decide))
  have vd3 : (UScalar.cast .U32 s3.1).val = s3.1.val := cast32 (lt_trans hd3 (by decide))
  have vd4 : (UScalar.cast .U32 s4.1).val = s4.1.val := cast32 (lt_trans hd4 (by decide))
  have hcan : Canon5 (Array.make 5#usize [UScalar.cast .U32 s0.1, UScalar.cast .U32 s1.1,
      UScalar.cast .U32 s2.1, UScalar.cast .U32 s3.1, UScalar.cast .U32 s4.1]) :=
    ⟨by change (UScalar.cast .U32 s0.1).val < p; rw [vd0]; exact hd0,
     by change (UScalar.cast .U32 s1.1).val < p; rw [vd1]; exact hd1,
     by change (UScalar.cast .U32 s2.1).val < p; rw [vd2]; exact hd2,
     by change (UScalar.cast .U32 s3.1).val < p; rw [vd3]; exact hd3,
     by change (UScalar.cast .U32 s4.1).val < p; rw [vd4]; exact hd4⟩
  refine ⟨hcan, ?_⟩
  have hbp : baseP (Array.make 5#usize [UScalar.cast .U32 s0.1, UScalar.cast .U32 s1.1,
      UScalar.cast .U32 s2.1, UScalar.cast .U32 s3.1, UScalar.cast .U32 s4.1]) =
      s0.1.val + s1.1.val * p + s2.1.val * p ^ 2 + s3.1.val * p ^ 3 + s4.1.val * p ^ 4 := by
    simp only [baseP, q5Limb, Array.make_val, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, vd0, vd1, vd2, vd3, vd4]
  have hbp_lt : s0.1.val + s1.1.val * p + s2.1.val * p ^ 2 + s3.1.val * p ^ 3 + s4.1.val * p ^ 4 < p ^ 5 := by
    rw [← hbp]; exact baseP_lt hcan
  rw [hbp]
  have h232 : (2 : ℕ) ^ 32 = 2 * p + 2 := by rw [hp]; norm_num
  have hdecomp : x0.val + 2 ^ 32 * x1.val + (2 ^ 32) ^ 2 * x2.val + (2 ^ 32) ^ 3 * x3.val +
      (2 ^ 32) ^ 4 * x4.val + (2 ^ 32) ^ 5 * x5.val + (2 ^ 32) ^ 6 * x6.val + (2 ^ 32) ^ 7 * x7.val =
      (s0.1.val + s1.1.val * p + s2.1.val * p ^ 2 + s3.1.val * p ^ 3 + s4.1.val * p ^ 4) +
      p ^ 5 * (s4.2.val + 32 * x5.val + 384 * x6.val + 2688 * x7.val +
        p * (64 * x6.val + 896 * x7.val) + p ^ 2 * (128 * x7.val)) := by
    rw [h232]
    have e0 : x0.val + 2 * x1.val + 4 * x2.val + 8 * x3.val + 16 * x4.val +
        32 * x5.val + 64 * x6.val + 128 * x7.val = s0.1.val + s0.2.val * p := va0.symm.trans ha0_eq
    have e1 : s0.2.val + 2 * x1.val + 8 * x2.val + 24 * x3.val + 64 * x4.val +
        160 * x5.val + 384 * x6.val + 896 * x7.val = s1.1.val + s1.2.val * p := va1.symm.trans ha1_eq
    have e2 : s1.2.val + 4 * x2.val + 24 * x3.val + 96 * x4.val +
        320 * x5.val + 960 * x6.val + 2688 * x7.val = s2.1.val + s2.2.val * p := va2.symm.trans ha2_eq
    have e3 : s2.2.val + 8 * x3.val + 64 * x4.val + 320 * x5.val +
        1280 * x6.val + 4480 * x7.val = s3.1.val + s3.2.val * p := va3.symm.trans ha3_eq
    have e4 : s3.2.val + 16 * x4.val + 160 * x5.val + 960 * x6.val + 4480 * x7.val =
        s4.1.val + s4.2.val * p := va4.symm.trans ha4_eq
    generalize p = P at e0 e1 e2 e3 e4 ⊢
    linear_combination e0 + P * e1 + P ^ 2 * e2 + P ^ 3 * e3 + P ^ 4 * e4
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbp_lt]

private theorem gamma_sample_f_loops (loArr hiArr : Array U64 5#usize) (loVal hiVal rankVal : ℕ)
    (hlo_b : ∀ j < 5, (loArr.val.getD j default).val < p)
    (hhi_b : ∀ j < 5, (hiArr.val.getD j default).val < p)
    (hlo_sum : ∑ j ∈ Finset.range 5, (loArr.val.getD j default).val * p ^ j = loVal)
    (hhi_sum : ∑ j ∈ Finset.range 5, (hiArr.val.getD j default).val * p ^ j = hiVal)
    (hlo_lt : loVal < p ^ 5) (hhi_lt : hiVal < p ^ 5 - 1)
    (hrank : rankVal = loVal + p ^ 5 * hiVal) :
    ∃ q : quintic.Quintic,
      (do
        let (out1, c) ← quintic.gamma_sample_f_loop0 loArr hiArr (Array.repeat 5#usize 0#u32) 1#u64 0#usize
        if c > 0#u64 then
          let out2 ← quintic.gamma_sample_f_loop1 out1 c 0#usize
          ok out2
        else ok out1) = .ok q ∧
      Canon5 q ∧ absF5 q ≠ 0 ∧ baseP q = rankVal % (p ^ 5 - 1) + 1 := by
  have hM : quintic.gamma_sample_f.M = quintic.P_U64 := by unfold quintic.gamma_sample_f.M; rfl
  have hp : p = 2147483647 := rfl
  have hp1 : 1 ≤ p := by decide
  have hp64 : quintic.P_U64.val = p := by unfold quintic.P_U64; rfl
  let partSum (arr : Array U32 5#usize) (k : ℕ) : ℕ :=
    ∑ j ∈ Finset.range k, (q5Limb arr j).val * p ^ j
  let partSum64 (arr : Array U64 5#usize) (k : ℕ) : ℕ :=
    ∑ j ∈ Finset.range k, (arr.val.getD j default).val * p ^ j
  have hps_lo5 : partSum64 loArr 5 = loVal := hlo_sum
  have hps_hi5 : partSum64 hiArr 5 = hiVal := hhi_sum
  have hps_out5 : ∀ arr : Array U32 5#usize, partSum arr 5 = baseP arr := by
    intro arr
    simp only [partSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, baseP]
    ring
  let I0 : ℕ → (Array U32 5#usize × U64 × Usize) → Prop := fun k s =>
    s.2.2.val ≤ 5 ∧ k = 5 - s.2.2.val ∧ s.2.1.val ≤ 2 ∧
    (∀ j < s.2.2.val, (q5Limb s.1 j).val < p) ∧
    partSum s.1 s.2.2.val + s.2.1.val * p ^ s.2.2.val =
      1 + partSum64 loArr s.2.2.val + partSum64 hiArr s.2.2.val
  let P0 : (Array U32 5#usize × U64) → Prop := fun r =>
    Canon5 r.1 ∧ r.2.val ≤ 2 ∧ baseP r.1 + r.2.val * p ^ 5 = 1 + loVal + hiVal
  have step0 : ∀ k s, I0 (k + 1) s →
      ∃ s', quintic.gamma_sample_f_loop0.body loArr hiArr s.1 s.2.1 s.2.2 = .ok (.cont s') ∧ I0 k s' := by
    rintro k ⟨out, c, i⟩ ⟨hle, hk, hc, hcan, hsum⟩
    dsimp only at hle hk hc hcan hsum ⊢
    have hi : i < 5#usize := by change i.val < (5#usize).val; change i.val < 5; omega
    have hilt : i.val < 5 := by omega
    have hli := hlo_b i.val hilt
    have hhi := hhi_b i.val hilt
    have h2p : (U64.wrapping_mul 2#u64 quintic.P_U64).val = 2 * p := by
      rw [U64.wrapping_mul_val_eq, size64, hp64]; change (2 * p) % 2 ^ 64 = 2 * p; rw [hp]; omega
    have hsval : (U64.wrapping_add (U64.wrapping_add (loArr.val.getD i.val default)
        (hiArr.val.getD i.val default)) c).val =
        (loArr.val.getD i.val default).val + (hiArr.val.getD i.val default).val + c.val := by
      simp only [U64.wrapping_add_val_eq, size64]
      simp (disch := (rw [hp] at *; omega)) only [Nat.mod_eq_of_lt]
    have his : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.size_def]
      have h1v : (1#usize).val = 1 := rfl
      have h5b : 5 < 2 ^ UScalarTy.Usize.numBits := (5#usize).hBounds
      rw [h1v]
      exact Nat.mod_eq_of_lt (by omega)
    have hupd : ∀ (v : U32), ∃ a, Array.update out i v = .ok a ∧
        (∀ j < i.val, q5Limb a j = q5Limb out j) ∧ q5Limb a i.val = v := by
      intro v
      refine ⟨Aeneas.Std.Array.set out i v, ?_, ?_, ?_⟩
      · have hlt : i.val < out.val.length := by rw [out.property]; exact hilt
        simp [Array.update, List.getElem?_eq_getElem hlt, Aeneas.Std.Array.set]
      · intro j hj
        simp only [q5Limb, Aeneas.Std.Array.set_val_eq, List.getElem?_set_ne (by omega : i.val ≠ j)]
      · simp only [q5Limb, Aeneas.Std.Array.set_val_eq,
          List.getElem?_set_self (by rw [out.property]; exact hilt), Option.getD_some]
    have hps_upd : ∀ (a : Array U32 5#usize) (v : U32),
        (∀ j < i.val, q5Limb a j = q5Limb out j) → q5Limb a i.val = v →
        partSum a (i.val + 1) = partSum out i.val + v.val * p ^ i.val := by
      intro a v hprev hcur
      rw [show partSum a (i.val + 1) = partSum a i.val + (q5Limb a i.val).val * p ^ i.val from
        Finset.sum_range_succ _ i.val, hcur]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj; rw [hprev j (Finset.mem_range.mp hj)]
    unfold quintic.gamma_sample_f_loop0.body
    simp only [cn_add64, cn_sub64, cn_mul64, cn_add_usize,
      hM, hi, ↓reduceIte, idxD loArr i (by change i.val < 5; omega),
      idxD hiArr i (by change i.val < 5; omega), lift, bind_ok]
    set s := U64.wrapping_add (U64.wrapping_add (loArr.val.getD i.val default) (hiArr.val.getD i.val default)) c
    by_cases hge2 : s ≥ U64.wrapping_mul 2#u64 quintic.P_U64
    · have hge2' : 2 * p ≤ s.val := by
        have := hge2; change (U64.wrapping_mul 2#u64 quintic.P_U64).val ≤ s.val at this; rwa [h2p] at this
      set v := UScalar.cast .U32 (U64.wrapping_sub s (U64.wrapping_mul 2#u64 quintic.P_U64))
      have hv : v.val = s.val - 2 * p := by
        have hsub : (U64.wrapping_sub s (U64.wrapping_mul 2#u64 quintic.P_U64)).val = s.val - 2 * p := by
          rw [U64.wrapping_sub_val_eq, size64, h2p]; rw [hp] at *; omega
        rw [cast32 (by rw [hsub, hsval, hp] at *; omega), hsub]
      obtain ⟨a, ha, hprev, hcur⟩ := hupd v
      simp only [hge2, ↓reduceIte, ha, bind_ok]
      refine ⟨_, rfl, by dsimp only; rw [his]; omega, by dsimp only; rw [his]; omega,
        by dsimp only; decide, ?_, ?_⟩
      · dsimp only; intro j hj; rw [his] at hj
        by_cases hje : j = i.val
        · subst hje; rw [hcur, hv, hsval]; rw [hp] at *; omega
        · rw [hprev j (by omega)]; exact hcan j (by omega)
      · dsimp only; rw [his, hps_upd a v hprev hcur, hv]
        simp only [partSum64, Finset.sum_range_succ, UScalar.ofNatCore_val_eq, pow_succ] at hsum ⊢
        have : s.val = (loArr.val.getD i.val default).val + (hiArr.val.getD i.val default).val + c.val := hsval
        zify [hge2'] at hsum this ⊢
        linear_combination hsum + (p : ℤ) ^ i.val * this
    · by_cases hge1 : s ≥ quintic.P_U64
      · have hlt2' : s.val < 2 * p := by
          by_contra h; exact hge2 (by change (U64.wrapping_mul 2#u64 quintic.P_U64).val ≤ s.val; rw [h2p]; omega)
        have hge1' : p ≤ s.val := by
          have := hge1; change quintic.P_U64.val ≤ s.val at this; rwa [hp64] at this
        set v := UScalar.cast .U32 (U64.wrapping_sub s quintic.P_U64)
        have hv : v.val = s.val - p := by
          have hsub : (U64.wrapping_sub s quintic.P_U64).val = s.val - p := by
            rw [U64.wrapping_sub_val_eq, size64, hp64]; rw [hp] at *; omega
          rw [cast32 (by rw [hsub, hp] at *; omega), hsub]
        obtain ⟨a, ha, hprev, hcur⟩ := hupd v
        simp only [hge2, hge1, ↓reduceIte, ha, bind_ok]
        refine ⟨_, rfl, by dsimp only; rw [his]; omega, by dsimp only; rw [his]; omega,
          by dsimp only; decide, ?_, ?_⟩
        · dsimp only; intro j hj; rw [his] at hj
          by_cases hje : j = i.val
          · subst hje; rw [hcur, hv]; omega
          · rw [hprev j (by omega)]; exact hcan j (by omega)
        · dsimp only; rw [his, hps_upd a v hprev hcur, hv]
          simp only [partSum64, Finset.sum_range_succ, UScalar.ofNatCore_val_eq, pow_succ] at hsum ⊢
          have : s.val = (loArr.val.getD i.val default).val + (hiArr.val.getD i.val default).val + c.val := hsval
          zify [hge1'] at hsum this ⊢
          linear_combination hsum + (p : ℤ) ^ i.val * this
      · have hlt1' : s.val < p := by
          by_contra h; exact hge1 (by change quintic.P_U64.val ≤ s.val; rw [hp64]; omega)
        set v := UScalar.cast .U32 s
        have hv : v.val = s.val := cast32 (lt_trans hlt1' (by decide))
        obtain ⟨a, ha, hprev, hcur⟩ := hupd v
        simp only [hge2, hge1, ↓reduceIte, ha, bind_ok]
        refine ⟨_, rfl, by dsimp only; rw [his]; omega, by dsimp only; rw [his]; omega,
          by dsimp only; decide, ?_, ?_⟩
        · dsimp only; intro j hj; rw [his] at hj
          by_cases hje : j = i.val
          · subst hje; rw [hcur, hv]; exact hlt1'
          · rw [hprev j (by omega)]; exact hcan j (by omega)
        · dsimp only; rw [his, hps_upd a v hprev hcur, hv]
          simp only [partSum64, Finset.sum_range_succ, UScalar.ofNatCore_val_eq, pow_succ] at hsum ⊢
          have : s.val = (loArr.val.getD i.val default).val + (hiArr.val.getD i.val default).val + c.val := hsval
          linear_combination hsum + p ^ i.val * this
  have last0 : ∀ s, I0 0 s → ∃ y, quintic.gamma_sample_f_loop0.body loArr hiArr s.1 s.2.1 s.2.2 = .ok (.done y) ∧ P0 y := by
    rintro ⟨out, c, i⟩ ⟨hle, hk, hc, hcan, hsum⟩
    dsimp only at hle hk hc hcan hsum ⊢
    have hi : ¬ i < 5#usize := by change ¬ i.val < (5#usize).val; change ¬ i.val < 5; omega
    have heq : i.val = 5 := by omega
    unfold quintic.gamma_sample_f_loop0.body
    simp only [hi, ↓reduceIte]
    refine ⟨(out, c), rfl, (canon5_forall out).mpr (heq ▸ hcan), hc, ?_⟩
    rw [heq, hps_out5, hps_lo5, hps_hi5] at hsum
    exact hsum
  obtain ⟨⟨out1, cEnd⟩, hloop0, hcan1, hcEnd2, hsum1⟩ :=
    loop_spec (fun s => quintic.gamma_sample_f_loop0.body loArr hiArr s.1 s.2.1 s.2.2) I0 P0 step0 last0
      5 (Array.repeat 5#usize 0#u32, 1#u64, 0#usize)
      ⟨by decide, by decide, by decide, by intro j hj; exfalso; exact Nat.not_lt_zero j hj, by simp [partSum, partSum64]⟩
  dsimp only at hcan1 hcEnd2 hsum1
  have hstep0 :
      (do
        let (out1, c) ← quintic.gamma_sample_f_loop0 loArr hiArr (Array.repeat 5#usize 0#u32) 1#u64 0#usize
        if c > 0#u64 then do
          let out2 ← quintic.gamma_sample_f_loop1 out1 c 0#usize
          ok out2
        else ok out1) =
      (if cEnd > 0#u64 then do
        let out2 ← quintic.gamma_sample_f_loop1 out1 cEnd 0#usize
        ok out2
      else ok out1) := by
    unfold quintic.gamma_sample_f_loop0
    rw [hloop0]; exact Aeneas.Std.bind_ok _ _
  have hcEnd1 : cEnd.val ≤ 1 := by
    by_contra h
    have h2 : cEnd.val ≥ 2 := by omega
    have : 2 * p ^ 5 ≤ cEnd.val * p ^ 5 := Nat.mul_le_mul_right (p ^ 5) h2
    omega
  have hmod_rank : rankVal % (p ^ 5 - 1) = (loVal + hiVal) % (p ^ 5 - 1) := by
    rw [hrank]
    have hp5 : p ^ 5 = (p ^ 5 - 1) + 1 := by
      have : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp1
      omega
    have h1 : loVal + p ^ 5 * hiVal = (loVal + hiVal) + hiVal * (p ^ 5 - 1) := by
      conv_lhs => rw [hp5]
      ring
    rw [h1, Nat.add_mul_mod_self_right]
  by_cases hcpos : cEnd > 0#u64
  · have hc_eq1 : cEnd.val = 1 := by
      have : (0#u64).val < cEnd.val := hcpos
      change 0 < cEnd.val at this; omega
    have hbp1_lt : baseP out1 < p ^ 5 - 1 := by
      rw [hc_eq1, one_mul] at hsum1; omega
    have loop_le : ∀ {α β : Type} (body : α → Result (ControlFlow α β))
        (I : ℕ → α → Prop) (Q : β → Prop)
        (_ : ∀ n x, I (n + 1) x →
          (∃ x', body x = .ok (.cont x') ∧ I n x') ∨ (∃ y, body x = .ok (.done y) ∧ Q y))
        (_ : ∀ x, I 0 x → ∃ y, body x = .ok (.done y) ∧ Q y),
        ∀ n x, I n x → ∃ y, loop body x = .ok y ∧ Q y := by
      intro α β body I Q hstep hlast n
      induction n with
      | zero =>
        intro x hx
        obtain ⟨y, hb, hq⟩ := hlast x hx
        exact ⟨y, by rw [loop.eq_1, hb, bind_ok], hq⟩
      | succ n ih =>
        intro x hx
        rcases hstep n x hx with ⟨x', hb, hx'⟩ | ⟨y, hb, hq⟩
        · obtain ⟨y, hl, hq⟩ := ih x' hx'
          exact ⟨y, by rw [loop.eq_1, hb, bind_ok]; exact hl, hq⟩
        · exact ⟨y, by rw [loop.eq_1, hb, bind_ok], hq⟩
    let I1 : ℕ → (Array U32 5#usize × U64 × Usize) → Prop := fun k s =>
      s.2.2.val ≤ 5 ∧ k = 5 - s.2.2.val ∧ s.2.1.val ≤ 1 ∧
      Canon5 s.1 ∧ baseP s.1 + s.2.1.val * p ^ s.2.2.val = baseP out1 + 1
    let P1 : Array U32 5#usize → Prop := fun out2 =>
      Canon5 out2 ∧ baseP out2 = baseP out1 + 1
    have step1 : ∀ k s, I1 (k + 1) s →
        (∃ s', quintic.gamma_sample_f_loop1.body s.1 s.2.1 s.2.2 = .ok (.cont s') ∧ I1 k s') ∨
        (∃ y, quintic.gamma_sample_f_loop1.body s.1 s.2.1 s.2.2 = .ok (.done y) ∧ P1 y) := by
      rintro k ⟨out, c, i⟩ ⟨hle, hk, hc, hcan, hsum⟩
      dsimp only at hle hk hc hcan hsum ⊢
      have hilt : i.val < 5 := by omega
      have hi : i < 5#usize := by change i.val < (5#usize).val; change i.val < 5; exact hilt
      by_cases hc0 : c.val = 0
      · right
        have hngt : ¬ c > 0#u64 := by change ¬ (0#u64).val < c.val; change ¬ 0 < c.val; omega
        unfold quintic.gamma_sample_f_loop1.body
        simp only [hi, hngt, ↓reduceIte]
        exact ⟨out, rfl, hcan, by rw [hc0, Nat.zero_mul, Nat.add_zero] at hsum; exact hsum⟩
      · left
        have hc1 : c.val = 1 := by omega
        have hcgt : c > 0#u64 := by change (0#u64).val < c.val; change 0 < c.val; omega
        have houti : (q5Limb out i.val).val < p := (canon5_forall out).mp hcan i.val hilt
        have hsval : (U64.wrapping_add (UScalar.cast .U64 (q5Limb out i.val)) c).val =
            (q5Limb out i.val).val + 1 := by
          rw [U64.wrapping_add_val_eq, size64, cast64, hc1]
          exact Nat.mod_eq_of_lt (by rw [hp] at *; omega)
        have his : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def]
          have h1v : (1#usize).val = 1 := rfl
          have h5b : 5 < 2 ^ UScalarTy.Usize.numBits := (5#usize).hBounds
          rw [h1v]
          exact Nat.mod_eq_of_lt (by omega)
        have hupd : ∀ (v : U32), ∃ a, Array.update out i v = .ok a ∧
            (∀ j < 5, j ≠ i.val → q5Limb a j = q5Limb out j) ∧ q5Limb a i.val = v := by
          intro v
          refine ⟨Aeneas.Std.Array.set out i v, ?_, ?_, ?_⟩
          · have hlt : i.val < out.val.length := by rw [out.property]; exact hilt
            simp [Array.update, List.getElem?_eq_getElem hlt, Aeneas.Std.Array.set]
          · intro j _ hne
            simp only [q5Limb, Aeneas.Std.Array.set_val_eq, List.getElem?_set_ne (Ne.symm hne)]
          · simp only [q5Limb, Aeneas.Std.Array.set_val_eq,
              List.getElem?_set_self (by rw [out.property]; exact hilt), Option.getD_some]
        have hbp_upd : ∀ (a : Array U32 5#usize) (v : U32),
            (∀ j < 5, j ≠ i.val → q5Limb a j = q5Limb out j) → q5Limb a i.val = v →
            baseP a + (q5Limb out i.val).val * p ^ i.val = baseP out + v.val * p ^ i.val := by
          intro a v hother hcur
          unfold baseP
          interval_cases h : i.val
          · rw [hcur, hother 1 (by decide) (by omega), hother 2 (by decide) (by omega),
              hother 3 (by decide) (by omega), hother 4 (by decide) (by omega)]; ring
          · rw [hcur, hother 0 (by decide) (by omega), hother 2 (by decide) (by omega),
              hother 3 (by decide) (by omega), hother 4 (by decide) (by omega)]; ring
          · rw [hcur, hother 0 (by decide) (by omega), hother 1 (by decide) (by omega),
              hother 3 (by decide) (by omega), hother 4 (by decide) (by omega)]; ring
          · rw [hcur, hother 0 (by decide) (by omega), hother 1 (by decide) (by omega),
              hother 2 (by decide) (by omega), hother 4 (by decide) (by omega)]; ring
          · rw [hcur, hother 0 (by decide) (by omega), hother 1 (by decide) (by omega),
              hother 2 (by decide) (by omega), hother 3 (by decide) (by omega)]; ring
        have hidx_q5 : Array.index_usize out i = .ok (q5Limb out i.val) := by
          rw [idxD out i (by change i.val < 5; omega)]; rfl
        unfold quintic.gamma_sample_f_loop1.body
        simp only [cn_add64, cn_sub64, cn_add_usize,
          hM, hi, hcgt, ↓reduceIte, hidx_q5, lift, bind_ok]
        set s := U64.wrapping_add (UScalar.cast .U64 (q5Limb out i.val)) c
        by_cases hge : s ≥ quintic.P_U64
        · have hs_eq : s.val = p := by
            have : p ≤ s.val := by have := hge; change quintic.P_U64.val ≤ s.val at this; rwa [hp64] at this
            omega
          let v := UScalar.cast .U32 (U64.wrapping_sub s quintic.P_U64)
          have hv : v.val = 0 := by
            have hsub : (U64.wrapping_sub s quintic.P_U64).val = 0 := by
              rw [U64.wrapping_sub_val_eq, size64, hp64, hs_eq]; omega
            rw [cast32 (by rw [hsub]; decide), hsub]
          obtain ⟨a, ha, hother, hcur⟩ := hupd v
          simp only [hge, ↓reduceIte]
          refine ⟨(a, 1#u64, i.wrapping_add 1#usize), ?_, by dsimp only; rw [his]; omega,
            by dsimp only; rw [his]; omega, by dsimp only; decide, ?_, ?_⟩
          · rw [ha, Aeneas.Std.bind_ok]; exact Aeneas.Std.bind_ok _ _
          · dsimp only; rw [canon5_forall]; intro j hj
            by_cases hje : j = i.val
            · subst hje; rw [hcur, hv, hp]; decide
            · rw [hother j hj hje]; exact (canon5_forall out).mp hcan j hj
          · dsimp only; rw [his]
            have hupd_eq := hbp_upd a v hother hcur
            rw [hv, Nat.zero_mul, Nat.add_zero] at hupd_eq
            have h1 : p = (q5Limb out i.val).val + 1 := by omega
            have hpow : p ^ (i.val + 1) = p ^ i.val * p := pow_succ p i.val
            rw [hc1, one_mul] at hsum
            change baseP a + 1 * p ^ (i.val + 1) = baseP out1 + 1
            rw [one_mul, hpow]
            linear_combination hupd_eq + hsum + p ^ i.val * h1
        · have hs_lt : s.val < p := by
            by_contra h; exact hge (by change quintic.P_U64.val ≤ s.val; rw [hp64]; omega)
          let v := UScalar.cast .U32 s
          have hv : v.val = (q5Limb out i.val).val + 1 := by
            rw [cast32 (lt_trans hs_lt (by decide)), hsval]
          obtain ⟨a, ha, hother, hcur⟩ := hupd v
          simp only [hge, ↓reduceIte]
          refine ⟨(a, 0#u64, i.wrapping_add 1#usize), ?_, by dsimp only; rw [his]; omega,
            by dsimp only; rw [his]; omega, by dsimp only; decide, ?_, ?_⟩
          · rw [ha, Aeneas.Std.bind_ok]; exact Aeneas.Std.bind_ok _ _
          · dsimp only; rw [canon5_forall]; intro j hj
            by_cases hje : j = i.val
            · subst hje; rw [hcur, hv, ← hsval]; exact hs_lt
            · rw [hother j hj hje]; exact (canon5_forall out).mp hcan j hj
          · dsimp only; rw [his]
            have hupd_eq := hbp_upd a v hother hcur
            rw [hv] at hupd_eq
            rw [hc1, one_mul] at hsum
            change baseP a + 0 * p ^ (i.val + 1) = baseP out1 + 1
            rw [Nat.zero_mul, Nat.add_zero]
            linear_combination hupd_eq + hsum
    have last1 : ∀ s, I1 0 s → ∃ y, quintic.gamma_sample_f_loop1.body s.1 s.2.1 s.2.2 = .ok (.done y) ∧ P1 y := by
      rintro ⟨out, c, i⟩ ⟨hle, hk, hc, hcan, hsum⟩
      dsimp only at hle hk hc hcan hsum ⊢
      have hi5 : i.val = 5 := by omega
      have hni : ¬ i < 5#usize := by change ¬ i.val < (5#usize).val; change ¬ i.val < 5; omega
      have hc0 : c.val = 0 := by
        rw [hi5] at hsum
        by_contra h
        have hc1 : c.val = 1 := by omega
        rw [hc1, one_mul] at hsum
        omega
      unfold quintic.gamma_sample_f_loop1.body
      simp only [hni, ↓reduceIte]
      exact ⟨out, rfl, hcan, by rw [hc0, Nat.zero_mul, Nat.add_zero] at hsum; exact hsum⟩
    obtain ⟨out2, hloop1, hcan2, hbp2⟩ :=
      loop_le (fun s => quintic.gamma_sample_f_loop1.body s.1 s.2.1 s.2.2) I1 P1 step1 last1
        5 (out1, cEnd, 0#usize)
        ⟨by dsimp only; decide, by dsimp only; decide, hcEnd1, hcan1, by dsimp only; rw [hc_eq1]; simp⟩
    have hres :
        (if cEnd > 0#u64 then do
          let out2 ← quintic.gamma_sample_f_loop1 out1 cEnd 0#usize
          ok out2
        else ok out1) = .ok out2 := by
      rw [ite_eq_left hcpos]
      unfold quintic.gamma_sample_f_loop1
      rw [hloop1]; exact Aeneas.Std.bind_ok _ _
    have hbp2_eq : baseP out2 = rankVal % (p ^ 5 - 1) + 1 := by
      rw [hmod_rank, hbp2]
      rw [hc_eq1, one_mul] at hsum1
      have hge : p ^ 5 - 1 ≤ loVal + hiVal := by omega
      have hlt : loVal + hiVal - (p ^ 5 - 1) < p ^ 5 - 1 := by omega
      have hsplit : loVal + hiVal = (loVal + hiVal - (p ^ 5 - 1)) + 1 * (p ^ 5 - 1) := by omega
      rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      omega
    exact ⟨out2, hstep0.trans hres, hcan2, baseP_ne_zero_absF5 hcan2 (by omega), hbp2_eq⟩
  · have hc_eq0 : cEnd.val = 0 := by
      by_contra h; exact hcpos (by change (0#u64).val < cEnd.val; change 0 < cEnd.val; omega)
    have hres :
        (if cEnd > 0#u64 then do
          let out2 ← quintic.gamma_sample_f_loop1 out1 cEnd 0#usize
          ok out2
        else ok out1) = .ok out1 := by
      rw [ite_eq_right hcpos]
    have hbp1 : baseP out1 = 1 + loVal + hiVal := by rw [hc_eq0, Nat.zero_mul, Nat.add_zero] at hsum1; exact hsum1
    have hsum_lt : loVal + hiVal < p ^ 5 - 1 := by
      have := baseP_lt hcan1; omega
    have hbp_eq : baseP out1 = rankVal % (p ^ 5 - 1) + 1 := by
      rw [hmod_rank, Nat.mod_eq_of_lt hsum_lt]; omega
    exact ⟨out1, hstep0.trans hres, hcan1, baseP_ne_zero_absF5 hcan1 (by omega), hbp_eq⟩

/-- **`quintic::gamma_sample_f`** never panics on any 32-byte block and returns the canonical
nonzero `Quintic` whose base-`p` integer value is `leVal block.val % (p ^ 5 - 1) + 1`. -/
theorem gamma_sample_f_correct (block : Array U8 32#usize) :
    ∃ q : quintic.Quintic, quintic.gamma_sample_f block = .ok q ∧
      Canon5 q ∧ absF5 q ≠ 0 ∧ baseP q = leVal block.val % (p ^ 5 - 1) + 1 := by
  have hM : quintic.gamma_sample_f.M = quintic.P_U64 := by unfold quintic.gamma_sample_f.M; rfl
  have hp : p = 2147483647 := rfl
  unfold quintic.gamma_sample_f
  simp only [cn_add64, cn_sub64, cn_mul64]
  rw [block_word_bind block 0#usize 4#usize 0 rfl rfl (by decide)]
  rw [block_word_bind block 4#usize 8#usize 1 rfl rfl (by decide)]
  rw [block_word_bind block 8#usize 12#usize 2 rfl rfl (by decide)]
  rw [block_word_bind block 12#usize 16#usize 3 rfl rfl (by decide)]
  rw [block_word_bind block 16#usize 20#usize 4 rfl rfl (by decide)]
  rw [block_word_bind block 20#usize 24#usize 5 rfl rfl (by decide)]
  rw [block_word_bind block 24#usize 28#usize 6 rfl rfl (by decide)]
  rw [block_word_bind block 28#usize 32#usize 7 rfl rfl (by decide)]
  rw [hM]
  have vx0 : (UScalar.cast .U64 (blockWord block 0)).val = (blockWord block 0).val := cast64 _
  have vx1 : (UScalar.cast .U64 (blockWord block 1)).val = (blockWord block 1).val := cast64 _
  have vx2 : (UScalar.cast .U64 (blockWord block 2)).val = (blockWord block 2).val := cast64 _
  have vx3 : (UScalar.cast .U64 (blockWord block 3)).val = (blockWord block 3).val := cast64 _
  have vx4 : (UScalar.cast .U64 (blockWord block 4)).val = (blockWord block 4).val := cast64 _
  have vx5 : (UScalar.cast .U64 (blockWord block 5)).val = (blockWord block 5).val := cast64 _
  have vx6 : (UScalar.cast .U64 (blockWord block 6)).val = (blockWord block 6).val := cast64 _
  have vx7 : (UScalar.cast .U64 (blockWord block 7)).val = (blockWord block 7).val := cast64 _
  rw [leVal_block_words block, ← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5, ← vx6, ← vx7]
  have bx0 : (UScalar.cast .U64 (blockWord block 0)).val < 2 ^ 32 := by rw [vx0]; exact u32v _
  have bx1 : (UScalar.cast .U64 (blockWord block 1)).val < 2 ^ 32 := by rw [vx1]; exact u32v _
  have bx2 : (UScalar.cast .U64 (blockWord block 2)).val < 2 ^ 32 := by rw [vx2]; exact u32v _
  have bx3 : (UScalar.cast .U64 (blockWord block 3)).val < 2 ^ 32 := by rw [vx3]; exact u32v _
  have bx4 : (UScalar.cast .U64 (blockWord block 4)).val < 2 ^ 32 := by rw [vx4]; exact u32v _
  have bx5 : (UScalar.cast .U64 (blockWord block 5)).val < 2 ^ 32 := by rw [vx5]; exact u32v _
  have bx6 : (UScalar.cast .U64 (blockWord block 6)).val < 2 ^ 32 := by rw [vx6]; exact u32v _
  have bx7 : (UScalar.cast .U64 (blockWord block 7)).val < 2 ^ 32 := by rw [vx7]; exact u32v _
  generalize UScalar.cast .U64 (blockWord block 0) = x0 at bx0 ⊢
  generalize UScalar.cast .U64 (blockWord block 1) = x1 at bx1 ⊢
  generalize UScalar.cast .U64 (blockWord block 2) = x2 at bx2 ⊢
  generalize UScalar.cast .U64 (blockWord block 3) = x3 at bx3 ⊢
  generalize UScalar.cast .U64 (blockWord block 4) = x4 at bx4 ⊢
  generalize UScalar.cast .U64 (blockWord block 5) = x5 at bx5 ⊢
  generalize UScalar.cast .U64 (blockWord block 6) = x6 at bx6 ⊢
  generalize UScalar.cast .U64 (blockWord block 7) = x7 at bx7 ⊢
  set rankVal := x0.val + 2 ^ 32 * x1.val + (2 ^ 32) ^ 2 * x2.val + (2 ^ 32) ^ 3 * x3.val +
      (2 ^ 32) ^ 4 * x4.val + (2 ^ 32) ^ 5 * x5.val + (2 ^ 32) ^ 6 * x6.val + (2 ^ 32) ^ 7 * x7.val
  -- Stage 0
  iterate 14 rw [bind_lift]
  generalize ha0 : U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add x0 (U64.wrapping_mul 2#u64 x1))
    (U64.wrapping_mul 4#u64 x2)) (U64.wrapping_mul 8#u64 x3)) (U64.wrapping_mul 16#u64 x4))
    (U64.wrapping_mul 32#u64 x5)) (U64.wrapping_mul 64#u64 x6)) (U64.wrapping_mul 128#u64 x7) = a0
  have va0 : a0.val = x0.val + 2 * x1.val + 4 * x2.val + 8 * x3.val + 16 * x4.val +
      32 * x5.val + 64 * x6.val + 128 * x7.val := by
    rw [← ha0]; simp only [U64.wrapping_add_val_eq, U64.wrapping_mul_val_eq, size64, UScalar.ofNatCore_val_eq]
    simp (disch := omega) only [Nat.mod_eq_of_lt]
  obtain ⟨hd0, ha0_eq, hc0_eq⟩ := m31Stage_spec a0 (by omega)
  rw [m31Stage_bind]
  generalize hs0 : m31Stage a0 = s0 at hd0 ha0_eq hc0_eq ⊢
  have bc0 : s0.2.val < 2 ^ 16 := by rw [hc0_eq, va0, hp]; omega
  -- Stage 1
  iterate 14 rw [bind_lift]
  generalize ha1 : U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add s0.2 (U64.wrapping_mul 2#u64 x1))
    (U64.wrapping_mul 8#u64 x2)) (U64.wrapping_mul 24#u64 x3)) (U64.wrapping_mul 64#u64 x4))
    (U64.wrapping_mul 160#u64 x5)) (U64.wrapping_mul 384#u64 x6)) (U64.wrapping_mul 896#u64 x7) = a1
  have va1 : a1.val = s0.2.val + 2 * x1.val + 8 * x2.val + 24 * x3.val + 64 * x4.val +
      160 * x5.val + 384 * x6.val + 896 * x7.val := by
    rw [← ha1]; simp only [U64.wrapping_add_val_eq, U64.wrapping_mul_val_eq, size64, UScalar.ofNatCore_val_eq]
    simp (disch := omega) only [Nat.mod_eq_of_lt]
  obtain ⟨hd1, ha1_eq, hc1_eq⟩ := m31Stage_spec a1 (by omega)
  rw [m31Stage_bind]
  generalize hs1 : m31Stage a1 = s1 at hd1 ha1_eq hc1_eq ⊢
  have bc1 : s1.2.val < 2 ^ 16 := by rw [hc1_eq, va1, hp]; omega
  -- Stage 2
  iterate 12 rw [bind_lift]
  generalize ha2 : U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (U64.wrapping_add (U64.wrapping_add s1.2 (U64.wrapping_mul 4#u64 x2))
    (U64.wrapping_mul 24#u64 x3)) (U64.wrapping_mul 96#u64 x4))
    (U64.wrapping_mul 320#u64 x5)) (U64.wrapping_mul 960#u64 x6)) (U64.wrapping_mul 2688#u64 x7) = a2
  have va2 : a2.val = s1.2.val + 4 * x2.val + 24 * x3.val + 96 * x4.val +
      320 * x5.val + 960 * x6.val + 2688 * x7.val := by
    rw [← ha2]; simp only [U64.wrapping_add_val_eq, U64.wrapping_mul_val_eq, size64, UScalar.ofNatCore_val_eq]
    simp (disch := omega) only [Nat.mod_eq_of_lt]
  obtain ⟨hd2, ha2_eq, hc2_eq⟩ := m31Stage_spec a2 (by omega)
  rw [m31Stage_bind]
  generalize hs2 : m31Stage a2 = s2 at hd2 ha2_eq hc2_eq ⊢
  have bc2 : s2.2.val < 2 ^ 16 := by rw [hc2_eq, va2, hp]; omega
  -- Stage 3
  iterate 10 rw [bind_lift]
  generalize ha3 : U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (U64.wrapping_add s2.2 (U64.wrapping_mul 8#u64 x3)) (U64.wrapping_mul 64#u64 x4))
    (U64.wrapping_mul 320#u64 x5)) (U64.wrapping_mul 1280#u64 x6)) (U64.wrapping_mul 4480#u64 x7) = a3
  have va3 : a3.val = s2.2.val + 8 * x3.val + 64 * x4.val + 320 * x5.val +
      1280 * x6.val + 4480 * x7.val := by
    rw [← ha3]; simp only [U64.wrapping_add_val_eq, U64.wrapping_mul_val_eq, size64, UScalar.ofNatCore_val_eq]
    simp (disch := omega) only [Nat.mod_eq_of_lt]
  obtain ⟨hd3, ha3_eq, hc3_eq⟩ := m31Stage_spec a3 (by omega)
  rw [m31Stage_bind]
  generalize hs3 : m31Stage a3 = s3 at hd3 ha3_eq hc3_eq ⊢
  have bc3 : s3.2.val < 2 ^ 16 := by rw [hc3_eq, va3, hp]; omega
  -- Stage 4
  iterate 8 rw [bind_lift]
  generalize ha4 : U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (U64.wrapping_add s3.2 (U64.wrapping_mul 16#u64 x4)) (U64.wrapping_mul 160#u64 x5))
    (U64.wrapping_mul 960#u64 x6)) (U64.wrapping_mul 4480#u64 x7) = a4
  have va4 : a4.val = s3.2.val + 16 * x4.val + 160 * x5.val + 960 * x6.val + 4480 * x7.val := by
    rw [← ha4]; simp only [U64.wrapping_add_val_eq, U64.wrapping_mul_val_eq, size64, UScalar.ofNatCore_val_eq]
    simp (disch := omega) only [Nat.mod_eq_of_lt]
  obtain ⟨hd4, ha4_eq, hc4_eq⟩ := m31Stage_spec a4 (by omega)
  rw [m31Stage_bind]
  generalize hs4 : m31Stage a4 = s4 at hd4 ha4_eq hc4_eq ⊢
  have bc4 : s4.2.val < 2 ^ 16 := by rw [hc4_eq, va4, hp]; omega
  -- Stage 5
  iterate 6 rw [bind_lift]
  generalize ha5 : U64.wrapping_add (U64.wrapping_add (U64.wrapping_add s4.2 (U64.wrapping_mul 32#u64 x5))
    (U64.wrapping_mul 384#u64 x6)) (U64.wrapping_mul 2688#u64 x7) = a5
  have va5 : a5.val = s4.2.val + 32 * x5.val + 384 * x6.val + 2688 * x7.val := by
    rw [← ha5]; simp only [U64.wrapping_add_val_eq, U64.wrapping_mul_val_eq, size64, UScalar.ofNatCore_val_eq]
    simp (disch := omega) only [Nat.mod_eq_of_lt]
  obtain ⟨hd5, ha5_eq, hc5_eq⟩ := m31Stage_spec a5 (by omega)
  rw [m31Stage_bind]
  generalize hs5 : m31Stage a5 = s5 at hd5 ha5_eq hc5_eq ⊢
  have bc5 : s5.2.val < 2 ^ 16 := by rw [hc5_eq, va5, hp]; omega
  -- Stage 6
  iterate 4 rw [bind_lift]
  generalize ha6 : U64.wrapping_add (U64.wrapping_add s5.2 (U64.wrapping_mul 64#u64 x6))
    (U64.wrapping_mul 896#u64 x7) = a6
  have va6 : a6.val = s5.2.val + 64 * x6.val + 896 * x7.val := by
    rw [← ha6]; simp only [U64.wrapping_add_val_eq, U64.wrapping_mul_val_eq, size64, UScalar.ofNatCore_val_eq]
    simp (disch := omega) only [Nat.mod_eq_of_lt]
  obtain ⟨hd6, ha6_eq, hc6_eq⟩ := m31Stage_spec a6 (by omega)
  rw [m31Stage_bind]
  generalize hs6 : m31Stage a6 = s6 at hd6 ha6_eq hc6_eq ⊢
  have bc6 : s6.2.val < 2 ^ 16 := by rw [hc6_eq, va6, hp]; omega
  -- Stage 7
  iterate 2 rw [bind_lift]
  generalize ha7 : U64.wrapping_add s6.2 (U64.wrapping_mul 128#u64 x7) = a7
  have va7 : a7.val = s6.2.val + 128 * x7.val := by
    rw [← ha7]; simp only [U64.wrapping_add_val_eq, U64.wrapping_mul_val_eq, size64, UScalar.ofNatCore_val_eq]
    simp (disch := omega) only [Nat.mod_eq_of_lt]
  obtain ⟨hd7, ha7_eq, hc7_eq⟩ := m31Stage_spec a7 (by omega)
  rw [m31Stage_bind]
  generalize hs7 : m31Stage a7 = s7 at hd7 ha7_eq hc7_eq ⊢
  have hd8 : s7.2.val < 257 := by rw [hc7_eq, va7, hp]; omega
  have hd8_p : s7.2.val < p := by rw [hp]; omega
  set loVal := s0.1.val + s1.1.val * p + s2.1.val * p ^ 2 + s3.1.val * p ^ 3 + s4.1.val * p ^ 4
  set hiVal := s5.1.val + s6.1.val * p + s7.1.val * p ^ 2 + s7.2.val * p ^ 3
  have hrank : rankVal = loVal + p ^ 5 * hiVal := by
    have h232 : (2 : ℕ) ^ 32 = 2 * p + 2 := by rw [hp]; norm_num
    dsimp only [rankVal, loVal, hiVal]
    rw [h232]
    have e0 : x0.val + 2 * x1.val + 4 * x2.val + 8 * x3.val + 16 * x4.val +
        32 * x5.val + 64 * x6.val + 128 * x7.val = s0.1.val + s0.2.val * p := va0.symm.trans ha0_eq
    have e1 : s0.2.val + 2 * x1.val + 8 * x2.val + 24 * x3.val + 64 * x4.val +
        160 * x5.val + 384 * x6.val + 896 * x7.val = s1.1.val + s1.2.val * p := va1.symm.trans ha1_eq
    have e2 : s1.2.val + 4 * x2.val + 24 * x3.val + 96 * x4.val +
        320 * x5.val + 960 * x6.val + 2688 * x7.val = s2.1.val + s2.2.val * p := va2.symm.trans ha2_eq
    have e3 : s2.2.val + 8 * x3.val + 64 * x4.val + 320 * x5.val +
        1280 * x6.val + 4480 * x7.val = s3.1.val + s3.2.val * p := va3.symm.trans ha3_eq
    have e4 : s3.2.val + 16 * x4.val + 160 * x5.val + 960 * x6.val + 4480 * x7.val =
        s4.1.val + s4.2.val * p := va4.symm.trans ha4_eq
    have e5 : s4.2.val + 32 * x5.val + 384 * x6.val + 2688 * x7.val = s5.1.val + s5.2.val * p := va5.symm.trans ha5_eq
    have e6 : s5.2.val + 64 * x6.val + 896 * x7.val = s6.1.val + s6.2.val * p := va6.symm.trans ha6_eq
    have e7 : s6.2.val + 128 * x7.val = s7.1.val + s7.2.val * p := va7.symm.trans ha7_eq
    generalize p = P at e0 e1 e2 e3 e4 e5 e6 e7 ⊢
    linear_combination e0 + P * e1 + P ^ 2 * e2 + P ^ 3 * e3 + P ^ 4 * e4 + P ^ 5 * e5 + P ^ 6 * e6 + P ^ 7 * e7
  have hp1 : 1 ≤ p := by decide
  have hlo_lt : loVal < p ^ 5 := by
    have hle : loVal ≤ (p - 1) + (p - 1) * p + (p - 1) * p ^ 2 + (p - 1) * p ^ 3 + (p - 1) * p ^ 4 := by
      dsimp only [loVal]; gcongr <;> omega
    have heq : (p - 1) + (p - 1) * p + (p - 1) * p ^ 2 + (p - 1) * p ^ 3 + (p - 1) * p ^ 4 + 1 = p ^ 5 := by
      generalize p = P at hp1 ⊢; zify [hp1]; ring
    omega
  have hhi_lt : hiVal < p ^ 5 - 1 := by
    have hle : hiVal ≤ (p - 1) + (p - 1) * p + (p - 1) * p ^ 2 + 256 * p ^ 3 := by
      dsimp only [hiVal]; gcongr <;> omega
    have hp258 : 258 ≤ p := by decide
    have hlt : (p - 1) + (p - 1) * p + (p - 1) * p ^ 2 + 256 * p ^ 3 + 2 ≤ p ^ 5 := by
      generalize p = P at hp1 hp258 ⊢
      have hsum : (P - 1) + (P - 1) * P + (P - 1) * P ^ 2 + 256 * P ^ 3 + 1 = 257 * P ^ 3 := by
        zify [hp1]; ring
      have h1 : 258 * P ^ 3 ≤ P * P ^ 3 := Nat.mul_le_mul_right _ hp258
      have h2 : P * P ^ 3 ≤ P ^ 5 := by
        have h45 : P ^ 4 ≤ P ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
        simpa [pow_succ'] using h45
      have h3 : 1 ≤ P ^ 3 := Nat.one_le_pow 3 P (by omega)
      omega
    omega
  exact gamma_sample_f_loops
    (Array.make 5#usize [s0.1, s1.1, s2.1, s3.1, s4.1])
    (Array.make 5#usize [s5.1, s6.1, s7.1, s7.2, 0#u64])
    loVal hiVal rankVal
    (by intro j hj; interval_cases j <;> simpa)
    (by intro j hj; interval_cases j
        · simpa using hd5
        · simpa using hd6
        · simpa using hd7
        · simpa using hd8_p
        · simp [hp])
    (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Array.make_val, List.getD_cons_zero, List.getD_cons_succ, loVal]; ring)
    (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Array.make_val, List.getD_cons_zero, List.getD_cons_succ, hiVal, UScalar.ofNatCore_val_eq]; ring)
    hlo_lt hhi_lt hrank

#print axioms quintic_irreducible
#print axioms card_f5
#print axioms fold_m31_correct
#print axioms fold_m31_canonical
#print axioms red1_correct
#print axioms red_u64_correct
#print axioms quintic_zero_correct
#print axioms quintic_one_correct
#print axioms quintic_x_correct
#print axioms quintic_from_m31_correct
#print axioms quintic_from_limbs_correct
#print axioms quintic_to_limbs_correct
#print axioms quintic_add_correct
#print axioms quintic_sub_correct
#print axioms quintic_neg_correct
#print axioms quintic_double_correct
#print axioms quintic_add_m31_correct
#print axioms quintic_mul_m31_correct
#print axioms quintic_mul_raw_correct
#print axioms quintic_mul_lazy_correct
#print axioms quintic_mul_correct
#print axioms quintic_mul_add_correct
#print axioms quintic_mul_double_correct
#print axioms quintic_square_correct
#print axioms quintic_pow5_correct
#print axioms quintic_pow_correct
#print axioms prepared_new_correct
#print axioms prepared_value_correct
#print axioms prepared_mul_correct
#print axioms prepared_mul_add_correct
#print axioms m31_inv_chain_correct
#print axioms frob_apply_correct
#print axioms frob1_correct
#print axioms frob2_correct
#print axioms inv_f_correct
#print axioms quintic_try_inv_correct
#print axioms pack_base4_correct
#print axioms dense_dot_new_correct
#print axioms dense_dot_push_correct
#print axioms dense_dot_finish_correct
#print axioms sum_products2_correct
#print axioms sum_products3_correct
#print axioms sum_products4_correct
#print axioms sum_products3_prepared_correct
#print axioms scalar_dot_new_correct
#print axioms scalar_dot_push_correct
#print axioms scalar_dot_finish_correct
#print axioms m31_dot_correct
#print axioms circle_point_new_correct
#print axioms circle_point_x_correct
#print axioms circle_point_y_correct
#print axioms double_x_f_correct
#print axioms circle_point_from_param_f_correct
#print axioms quintic_from_le_bytes_correct
#print axioms quintic_write_le_bytes_correct
#print axioms quintic_to_le_bytes_correct
#print axioms quintic_bytes_roundtrip
#print axioms ordinary_sample_f_correct
#print axioms gamma_sample_f_correct

end SolmathFields.Correct
