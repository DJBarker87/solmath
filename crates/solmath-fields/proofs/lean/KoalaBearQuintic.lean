import KoalaBear
import Bytes
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination

/-! # Correctness of `solmath_fields::koala_bear::quintic` over `F5 = KoalaBear[X] / (X^5 + X^2 - 1)`

Proves that `X^5 + X^2 - 1` is irreducible over `F = ZMod (2^31 - 2^24 + 1)` (so `F5` is a field
of cardinality `p^5`) and that every public function in `src/koala_bear/quintic.rs` is overflow-free
and exact in `F5` on canonical representatives.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace SolmathFields.Correct.KoalaBearQuintic
open Aeneas Aeneas.Std Aeneas.Std.Result Polynomial
open SolmathFields.Correct.KoalaBear

abbrev p : ℕ := KoalaBear.pKB
abbrev F := KoalaBear.FKB

/-! ## Field tower: `F5 = KoalaBear[X] / (X^5 + X^2 - 1)` -/

/-- Defining polynomial `X^5 + X^2 - 1` over `KoalaBear`. -/
noncomputable def kbQuinticPoly : F[X] := X ^ 5 + X ^ 2 - 1

/-- The degree-5 extension `F5 = KoalaBear[X] / (X^5 + X^2 - 1)`. -/
abbrev F5 := AdjoinRoot kbQuinticPoly

theorem quotient_card {K : Type} [Field K] {f : K[X]} (hf : f ≠ 0) :
    Nat.card (AdjoinRoot f) = Nat.card K ^ f.natDegree := by
  let _ := Module.Finite.of_basis (AdjoinRoot.powerBasis hf).basis
  rw [Module.natCard_eq_pow_finrank (K := K), (AdjoinRoot.powerBasis hf).finrank,
    AdjoinRoot.powerBasis_dim]

theorem degree_f5 : kbQuinticPoly.natDegree = 5 := by
  have h52 : (X ^ 5 + X ^ 2 : F[X]).natDegree = 5 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 5
    · rw [natDegree_X_pow, natDegree_X_pow]; decide
  rw [kbQuinticPoly, show (1 : F[X]) = C 1 from rfl, natDegree_sub_C, h52]

theorem card_f5 : Nat.card F5 = p ^ 5 := by
  have hn : kbQuinticPoly ≠ 0 := fun h => by simpa [h] using degree_f5
  have cardM (n : ℕ) [NeZero n] : Nat.card (ZMod n) = n :=
    Nat.card_eq_fintype_card.trans (ZMod.card n)
  exact (quotient_card hn).trans (congrArg₂ (fun a b : ℕ => a ^ b) (cardM p) degree_f5)

/-! ### Irreducibility certificate for `X^5 + X^2 - 1` -/

private structure Vec5 where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq

private def vec5Mul (u v : Vec5) : Vec5 :=
  let c5 := (u.b * v.e + u.c * v.d + u.d * v.c + u.e * v.b) % p
  let c6 := (u.c * v.e + u.d * v.d + u.e * v.c) % p
  let c7 := (u.d * v.e + u.e * v.d) % p
  let c8 := (u.e * v.e) % p
  ⟨(u.a * v.a + c5 + p - c8) % p,
   (u.a * v.b + u.b * v.a + c6) % p,
   (u.a * v.c + u.b * v.b + u.c * v.a + c7 + c8 + p - c5) % p,
   (u.a * v.d + u.b * v.c + u.c * v.b + u.d * v.a + c8 + p - c6) % p,
   (u.a * v.e + u.b * v.d + u.c * v.c + u.d * v.b + u.e * v.a + p - c7) % p⟩

private def vec5Lin (u r0 r1 r2 r3 : Vec5) : Vec5 :=
  ⟨(u.a + u.b * r0.a + u.c * r1.a + u.d * r2.a + u.e * r3.a) % p,
   (u.b * r0.b + u.c * r1.b + u.d * r2.b + u.e * r3.b) % p,
   (u.b * r0.c + u.c * r1.c + u.d * r2.c + u.e * r3.c) % p,
   (u.b * r0.d + u.c * r1.d + u.d * r2.d + u.e * r3.d) % p,
   (u.b * r0.e + u.c * r1.e + u.d * r2.e + u.e * r3.e) % p⟩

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

private theorem vec5_product {K : Type} [Field K] [CharP K p] (x : K) (hx : x ^ 5 = 1 - x ^ 2)
    (u v : Vec5) : vec5Val x (vec5Mul u v) = vec5Val x u * vec5Val x v := by
  have hp_pos : 0 < p := pKB_pos
  have hc5 : (u.b * v.e + u.c * v.d + u.d * v.c + u.e * v.b) % p < p := Nat.mod_lt _ hp_pos
  have hc6 : (u.c * v.e + u.d * v.d + u.e * v.c) % p < p := Nat.mod_lt _ hp_pos
  have hc7 : (u.d * v.e + u.e * v.d) % p < p := Nat.mod_lt _ hp_pos
  have hc8 : (u.e * v.e) % p < p := Nat.mod_lt _ hp_pos
  have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
  simp only [vec5Mul, vec5Val, ← CharP.cast_eq_mod K p]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  simp only [Nat.cast_add, Nat.cast_mul, ← CharP.cast_eq_mod K p, hp0]
  symm
  calc
    _ = (u.a : K) * v.a + ((u.a : K) * v.b + (u.b : K) * v.a) * x +
        ((u.a : K) * v.c + (u.b : K) * v.b + (u.c : K) * v.a) * x ^ 2 +
        ((u.a : K) * v.d + (u.b : K) * v.c + (u.c : K) * v.b + (u.d : K) * v.a) * x ^ 3 +
        ((u.a : K) * v.e + (u.b : K) * v.d + (u.c : K) * v.c + (u.d : K) * v.b + (u.e : K) * v.a) * x ^ 4 +
        x ^ 5 * (((u.b : K) * v.e + (u.c : K) * v.d + (u.d : K) * v.c + (u.e : K) * v.b) +
          ((u.c : K) * v.e + (u.d : K) * v.d + (u.e : K) * v.c) * x +
          ((u.d : K) * v.e + (u.e : K) * v.d) * x ^ 2 + (u.e : K) * v.e * x ^ 3) := by ring
    _ = (u.a : K) * v.a + ((u.a : K) * v.b + (u.b : K) * v.a) * x +
        ((u.a : K) * v.c + (u.b : K) * v.b + (u.c : K) * v.a) * x ^ 2 +
        ((u.a : K) * v.d + (u.b : K) * v.c + (u.c : K) * v.b + (u.d : K) * v.a) * x ^ 3 +
        ((u.a : K) * v.e + (u.b : K) * v.d + (u.c : K) * v.c + (u.d : K) * v.b + (u.e : K) * v.a) * x ^ 4 +
        (1 - x ^ 2) * (((u.b : K) * v.e + (u.c : K) * v.d + (u.d : K) * v.c + (u.e : K) * v.b) +
          ((u.c : K) * v.e + (u.d : K) * v.d + (u.e : K) * v.c) * x +
          ((u.d : K) * v.e + (u.e : K) * v.d) * x ^ 2) +
        (1 - x ^ 2) * ((u.e : K) * v.e * x ^ 3) := by rw [hx]; ring
    _ = (u.a : K) * v.a + ((u.a : K) * v.b + (u.b : K) * v.a) * x +
        ((u.a : K) * v.c + (u.b : K) * v.b + (u.c : K) * v.a) * x ^ 2 +
        ((u.a : K) * v.d + (u.b : K) * v.c + (u.c : K) * v.b + (u.d : K) * v.a) * x ^ 3 +
        ((u.a : K) * v.e + (u.b : K) * v.d + (u.c : K) * v.c + (u.d : K) * v.b + (u.e : K) * v.a) * x ^ 4 +
        (1 - x ^ 2) * (((u.b : K) * v.e + (u.c : K) * v.d + (u.d : K) * v.c + (u.e : K) * v.b) +
          ((u.c : K) * v.e + (u.d : K) * v.d + (u.e : K) * v.c) * x +
          ((u.d : K) * v.e + (u.e : K) * v.d) * x ^ 2) +
        (u.e : K) * v.e * x ^ 3 - (u.e : K) * v.e * x ^ 5 := by ring
    _ = _ := by rw [hx]; ring

private theorem vec5_square {K : Type} [Field K] [CharP K p] (x : K) (hx : x ^ 5 = 1 - x ^ 2)
    {n : ℕ} {u : Vec5} (v : Vec5) (prev : x ^ (2 ^ n : ℕ) = vec5Val x u)
    (cell : vec5Mul u u = v) : x ^ (2 ^ (n + 1) : ℕ) = vec5Val x v := by
  rw [pow_succ, pow_mul, prev, sq, ← cell, vec5_product x hx]

private theorem vec5_mul_pow {K : Type} [Field K] [CharP K p] (x : K) (hx : x ^ 5 = 1 - x ^ 2)
    {e1 e2 : ℕ} {u v : Vec5} (w : Vec5)
    (h1 : x ^ e1 = vec5Val x u) (h2 : x ^ e2 = vec5Val x v) (cell : vec5Mul u v = w) :
    x ^ (e1 + e2) = vec5Val x w := by
  rw [pow_add, h1, h2, ← cell, vec5_product x hx]

private theorem nat_cast_pow_p {K : Type} [Field K] [CharP K p] (n : ℕ) : (n : K) ^ p = (n : K) := by
  haveI : Fact (Nat.Prime p) := ⟨pKB_prime⟩
  induction n with
  | zero => simp [pKB_prime.ne_zero]
  | succ k ih => rw [Nat.cast_succ, add_pow_char, ih, one_pow]

private theorem vec5_pow_p {K : Type} [Field K] [CharP K p] (x : K) (u : Vec5) :
    (vec5Val x u) ^ p = vec5Val (x ^ p) u := by
  haveI : Fact (Nat.Prime p) := ⟨pKB_prime⟩
  simp only [vec5Val, add_pow_char, mul_pow, nat_cast_pow_p, ← pow_mul, mul_comm _ p]

private theorem vec5_lin_val {K : Type} [Field K] [CharP K p] (x y : K)
    (u r0 r1 r2 r3 : Vec5)
    (h1 : y = vec5Val x r0) (h2 : y ^ 2 = vec5Val x r1)
    (h3 : y ^ 3 = vec5Val x r2) (h4 : y ^ 4 = vec5Val x r3) :
    vec5Val y u = vec5Val x (vec5Lin u r0 r1 r2 r3) := by
  rw [vec5Val, h4, h3, h2, h1]
  simp only [vec5Lin, vec5Val, ← CharP.cast_eq_mod K p, Nat.cast_add, Nat.cast_mul]
  ring

private theorem vec5_separate {K : Type} [Field K] [CharP K p] (x : K) (hx : x ^ 5 = 1 - x ^ 2)
    {u : Vec5} (a c : Vec5)
    (hf2 : x ^ (p ^ 2 : ℕ) = vec5Val x u)
    (lo : vec5Mul a vec5Indet = c) (hi : vec5Mul a u = vec5Inc c) :
    x ^ (p ^ 2 : ℕ) ≠ x := by
  intro eq
  have hxid : x = vec5Val x vec5Indet := by simp [vec5Val, vec5Indet]
  have e : vec5Val x (vec5Inc c) = vec5Val x c := by
    calc vec5Val x (vec5Inc c)
        = vec5Val x (vec5Mul a u) := by rw [← hi]
      _ = vec5Val x a * vec5Val x u := vec5_product x hx a u
      _ = vec5Val x a * x := by rw [← hf2, eq]
      _ = vec5Val x a * vec5Val x vec5Indet := by rw [← hxid]
      _ = vec5Val x (vec5Mul a vec5Indet) := (vec5_product x hx a vec5Indet).symm
      _ = vec5Val x c := by rw [lo]
  rw [vec5_increase] at e
  exact one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))

private theorem rootPowers {K : Type} [Field K] [CharP K p] (x : K) (hx : x ^ 5 = 1 - x ^ 2) :
    x ^ p = vec5Val x ⟨1576402667, 1173144480, 1567662457, 1206866823, 2428146⟩ ∧
    (x ^ 2) ^ p = vec5Val x ⟨1680345488, 1381986, 615237464, 1380104858, 295431824⟩ ∧
    (x ^ 3) ^ p = vec5Val x ⟨441230756, 323126830, 704986542, 1445620072, 503505220⟩ ∧
    (x ^ 4) ^ p = vec5Val x ⟨1364444097, 1144738982, 2008416047, 143367062, 1027410849⟩ ∧
    x ^ (p ^ 2 : ℕ) = vec5Val x ⟨361322221, 1970254932, 446925412, 2022674657, 1632465862⟩ ∧
    (x ^ 2) ^ (p ^ 2 : ℕ) = vec5Val x ⟨38642385, 43998532, 505661721, 64403975, 183375883⟩ ∧
    (x ^ 3) ^ (p ^ 2 : ℕ) = vec5Val x ⟨606751683, 704817071, 1858809488, 1011252806, 1228083580⟩ ∧
    (x ^ 4) ^ (p ^ 2 : ℕ) = vec5Val x ⟨29971245, 1609062143, 1047268670, 49952075, 774243406⟩ := by
  have h0 := vec5_start x
  have h1 := vec5_square x hx ⟨0, 0, 1, 0, 0⟩ h0 (by decide)
  have h2 := vec5_square x hx ⟨0, 0, 0, 0, 1⟩ h1 (by decide)
  have h3 := vec5_square x hx ⟨2130706432, 0, 1, 1, 0⟩ h2 (by decide)
  have h4 := vec5_square x hx ⟨3, 1, 2130706429, 2130706430, 1⟩ h3 (by decide)
  have h5 := vec5_square x hx ⟨34, 7, 2130706379, 2130706407, 22⟩ h4 (by decide)
  have h6 := vec5_square x hx ⟨3788, 2130705209, 2130699034, 2130706093, 5192⟩ h5 (by decide)
  have h7 := vec5_square x hx ⟨2110419817, 2044717793, 2107254785, 119209392, 98442673⟩ h6 (by decide)
  have h8 := vec5_square x hx ⟨1962757147, 1517752019, 2034103327, 1821522190, 1486994651⟩ h7 (by decide)
  have h9 := vec5_square x hx ⟨1769126182, 159161379, 1716678059, 1359437718, 1832431749⟩ h8 (by decide)
  have h10 := vec5_square x hx ⟨992533826, 1049099903, 1999262994, 91642174, 863970281⟩ h9 (by decide)
  have h11 := vec5_square x hx ⟨409320760, 528924425, 608828729, 2124114134, 475824548⟩ h10 (by decide)
  have h12 := vec5_square x hx ⟨2111237692, 396498471, 1124300053, 961203683, 1585691692⟩ h11 (by decide)
  have h13 := vec5_square x hx ⟨413260470, 409516856, 1431989188, 1641019207, 1704057837⟩ h12 (by decide)
  have h14 := vec5_square x hx ⟨1108180128, 308487541, 156248939, 2116951396, 1974449295⟩ h13 (by decide)
  have h15 := vec5_square x hx ⟨41990483, 2006079421, 1821017144, 874368254, 1995630240⟩ h14 (by decide)
  have h16 := vec5_square x hx ⟨1566642517, 395592644, 2090964960, 1639164963, 985945876⟩ h15 (by decide)
  have h17 := vec5_square x hx ⟨187322181, 1526360033, 1126590339, 101840703, 593878992⟩ h16 (by decide)
  have h18 := vec5_square x hx ⟨1436296730, 309967013, 1477441957, 817455747, 1777251330⟩ h17 (by decide)
  have h19 := vec5_square x hx ⟨1185135385, 1081768488, 619543182, 836527214, 1154033604⟩ h18 (by decide)
  have h20 := vec5_square x hx ⟨490029673, 1131493085, 1304097286, 337236161, 1481816257⟩ h19 (by decide)
  have h21 := vec5_square x hx ⟨2021857567, 854001862, 1175881365, 2053477554, 391696094⟩ h20 (by decide)
  have h22 := vec5_square x hx ⟨687510172, 769974275, 355032796, 1909331372, 942441006⟩ h21 (by decide)
  have h23 := vec5_square x hx ⟨297794260, 880422823, 1923160268, 1699843207, 1741026385⟩ h22 (by decide)
  have h24 := vec5_square x hx ⟨1245429030, 2123323988, 1997199567, 840428791, 934310696⟩ h23 (by decide)
  have h25 := vec5_square x hx ⟨569013304, 236098224, 758792048, 1272633629, 2052091549⟩ h24 (by decide)
  have h26 := vec5_square x hx ⟨170464830, 492509808, 868271568, 272443740, 1531518663⟩ h25 (by decide)
  have h27 := vec5_square x hx ⟨1874282980, 1066852937, 1433697031, 1765783253, 377756129⟩ h26 (by decide)
  have h28 := vec5_square x hx ⟨1830263855, 1832006692, 688110156, 388686197, 6993364⟩ h27 (by decide)
  have h29 := vec5_square x hx ⟨220557930, 1557796740, 232394723, 1347875738, 808949557⟩ h28 (by decide)
  have h30 := vec5_square x hx ⟨275177653, 1039982331, 1461735331, 1496659274, 1976841709⟩ h29 (by decide)
  have m0 := vec5_mul_pow x hx ⟨934310696, 1245429030, 1189013292, 1997199567, 840428791⟩ h0 h24 (by decide)
  have m1 := vec5_mul_pow x hx ⟨78578137, 1005356281, 1402323593, 829536938, 1920234478⟩ m0 h25 (by decide)
  have m2 := vec5_mul_pow x hx ⟨1623801883, 1618018827, 1328573738, 1971443181, 2096062663⟩ m1 h26 (by decide)
  have m3 := vec5_mul_pow x hx ⟨1937559527, 1218796366, 1613924574, 464770754, 771098794⟩ m2 h27 (by decide)
  have m4 := vec5_mul_pow x hx ⟨916898090, 1805775463, 355032256, 2067633800, 94336012⟩ m3 h28 (by decide)
  have m5 := vec5_mul_pow x hx ⟨1945075070, 1842761310, 727104311, 202406256, 1818472179⟩ m4 h29 (by decide)
  have m6 := vec5_mul_pow x hx ⟨1576402667, 1173144480, 1567662457, 1206866823, 2428146⟩ m5 h30 (by decide)
  have hf1_0 : x ^ p = vec5Val x ⟨1576402667, 1173144480, 1567662457, 1206866823, 2428146⟩ := by
    have hexp : 2 ^ 0 + 2 ^ 24 + 2 ^ 25 + 2 ^ 26 + 2 ^ 27 + 2 ^ 28 + 2 ^ 29 + 2 ^ 30 = p := by decide
    rw [← hexp]; exact m6
  have hf1_1 : (x ^ 2) ^ p = vec5Val x ⟨1680345488, 1381986, 615237464, 1380104858, 295431824⟩ := by
    rw [← pow_mul, mul_comm 2 p, pow_mul, sq, hf1_0, ← vec5_product x hx]
    have hc : vec5Mul ⟨1576402667, 1173144480, 1567662457, 1206866823, 2428146⟩ ⟨1576402667, 1173144480, 1567662457, 1206866823, 2428146⟩ = ⟨1680345488, 1381986, 615237464, 1380104858, 295431824⟩ := by decide
    rw [hc]
  have hf1_2 : (x ^ 3) ^ p = vec5Val x ⟨441230756, 323126830, 704986542, 1445620072, 503505220⟩ := by
    rw [show x ^ 3 = x ^ 2 * x by ring, mul_pow, hf1_1, hf1_0, ← vec5_product x hx]
    have hc : vec5Mul ⟨1680345488, 1381986, 615237464, 1380104858, 295431824⟩ ⟨1576402667, 1173144480, 1567662457, 1206866823, 2428146⟩ = ⟨441230756, 323126830, 704986542, 1445620072, 503505220⟩ := by decide
    rw [hc]
  have hf1_3 : (x ^ 4) ^ p = vec5Val x ⟨1364444097, 1144738982, 2008416047, 143367062, 1027410849⟩ := by
    rw [show x ^ 4 = x ^ 3 * x by ring, mul_pow, hf1_2, hf1_0, ← vec5_product x hx]
    have hc : vec5Mul ⟨441230756, 323126830, 704986542, 1445620072, 503505220⟩ ⟨1576402667, 1173144480, 1567662457, 1206866823, 2428146⟩ = ⟨1364444097, 1144738982, 2008416047, 143367062, 1027410849⟩ := by decide
    rw [hc]
  have hf2_0 : x ^ (p ^ 2 : ℕ) = vec5Val x ⟨361322221, 1970254932, 446925412, 2022674657, 1632465862⟩ := by
    rw [sq, pow_mul, hf1_0, vec5_pow_p]
    have hl := vec5_lin_val x (x ^ p) ⟨1576402667, 1173144480, 1567662457, 1206866823, 2428146⟩ ⟨1576402667, 1173144480, 1567662457, 1206866823, 2428146⟩ ⟨1680345488, 1381986, 615237464, 1380104858, 295431824⟩ ⟨441230756, 323126830, 704986542, 1445620072, 503505220⟩ ⟨1364444097, 1144738982, 2008416047, 143367062, 1027410849⟩
      hf1_0 (by rw [← pow_mul, mul_comm p 2, pow_mul]; exact hf1_1)
      (by rw [← pow_mul, mul_comm p 3, pow_mul]; exact hf1_2)
      (by rw [← pow_mul, mul_comm p 4, pow_mul]; exact hf1_3)
    have hc : vec5Lin ⟨1576402667, 1173144480, 1567662457, 1206866823, 2428146⟩ ⟨1576402667, 1173144480, 1567662457, 1206866823, 2428146⟩ ⟨1680345488, 1381986, 615237464, 1380104858, 295431824⟩ ⟨441230756, 323126830, 704986542, 1445620072, 503505220⟩ ⟨1364444097, 1144738982, 2008416047, 143367062, 1027410849⟩ = ⟨361322221, 1970254932, 446925412, 2022674657, 1632465862⟩ := by decide
    rw [hl, hc]
  have hf2_1 : (x ^ 2) ^ (p ^ 2 : ℕ) = vec5Val x ⟨38642385, 43998532, 505661721, 64403975, 183375883⟩ := by
    rw [← pow_mul, mul_comm 2 (p ^ 2), pow_mul, sq, hf2_0, ← vec5_product x hx]
    have hc : vec5Mul ⟨361322221, 1970254932, 446925412, 2022674657, 1632465862⟩ ⟨361322221, 1970254932, 446925412, 2022674657, 1632465862⟩ = ⟨38642385, 43998532, 505661721, 64403975, 183375883⟩ := by decide
    rw [hc]
  have hf2_2 : (x ^ 3) ^ (p ^ 2 : ℕ) = vec5Val x ⟨606751683, 704817071, 1858809488, 1011252806, 1228083580⟩ := by
    rw [show x ^ 3 = x ^ 2 * x by ring, mul_pow, hf2_1, hf2_0, ← vec5_product x hx]
    have hc : vec5Mul ⟨38642385, 43998532, 505661721, 64403975, 183375883⟩ ⟨361322221, 1970254932, 446925412, 2022674657, 1632465862⟩ = ⟨606751683, 704817071, 1858809488, 1011252806, 1228083580⟩ := by decide
    rw [hc]
  have hf2_3 : (x ^ 4) ^ (p ^ 2 : ℕ) = vec5Val x ⟨29971245, 1609062143, 1047268670, 49952075, 774243406⟩ := by
    rw [show x ^ 4 = x ^ 3 * x by ring, mul_pow, hf2_2, hf2_0, ← vec5_product x hx]
    have hc : vec5Mul ⟨606751683, 704817071, 1858809488, 1011252806, 1228083580⟩ ⟨361322221, 1970254932, 446925412, 2022674657, 1632465862⟩ = ⟨29971245, 1609062143, 1047268670, 49952075, 774243406⟩ := by decide
    rw [hc]
  exact ⟨hf1_0, hf1_1, hf1_2, hf1_3, hf2_0, hf2_1, hf2_2, hf2_3⟩

private theorem no_small_root {K : Type} [Field K] [CharP K p]
    (x : K) (hx : x ^ 5 = 1 - x ^ 2) (size : Nat.card K = p ∨ Nat.card K = p ^ 2) : False := by
  have hn : Nat.card K ≠ 0 := by
    rcases size with h | h
    · exact h ▸ pKB_prime.ne_zero
    · rw [h]; exact pow_ne_zero _ pKB_prime.ne_zero
  let _ : Finite K := Nat.finite_of_card_ne_zero hn
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at size
  have he : x ^ (p ^ 2 : ℕ) = x := by
    rcases size with h | h
    · rw [← h]; exact FiniteField.pow_card_pow 2 x
    · rw [← h]; exact FiniteField.pow_card x
  obtain ⟨_, _, _, _, hf2, _, _, _⟩ := rootPowers x hx
  have hne := vec5_separate x hx ⟨1343531823, 1698899459, 883535105, 297500383, 1627497517⟩ ⟨1627497517, 1343531823, 71401942, 883535105, 297500383⟩ hf2 (by decide) (by decide)
  exact hne he

/-- `X^5 + X^2 - 1` is irreducible over `KoalaBear`. -/
theorem kb_quintic_irreducible : Irreducible kbQuinticPoly := by
  have hn : kbQuinticPoly ≠ 0 := fun h => by simpa [h] using degree_f5
  have hu : ¬ IsUnit kbQuinticPoly := fun h => by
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
  have root : aeval (AdjoinRoot.root r) kbQuinticPoly = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact dr.trans dvd
  simp only [kbQuinticPoly, map_sub, map_add, map_pow, aeval_X, map_one] at root
  apply no_small_root (AdjoinRoot.root r) (by linear_combination root)
  rw [quotient_card hr.ne_zero, Nat.card_eq_fintype_card, ZMod.card]
  rcases small with h | h
  · exact Or.inl (by rw [h, pow_one])
  · exact Or.inr (by rw [h])

instance instFactIrredKBQuintic : Fact (Irreducible kbQuinticPoly) := ⟨kb_quintic_irreducible⟩

instance instCharPF5 : CharP F5 p :=
  charP_of_injective_algebraMap (algebraMap F F5).injective p

/-- Generator `X` in `F5 = KoalaBear[X] / (X^5 + X^2 - 1)`. -/
noncomputable def xF5 : F5 := AdjoinRoot.root kbQuinticPoly

theorem root5 : xF5 ^ 5 = 1 - xF5 ^ 2 := by
  have h : aeval xF5 kbQuinticPoly = 0 := by
    unfold xF5; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  simp only [kbQuinticPoly, map_sub, map_add, map_pow, aeval_X, map_one] at h
  linear_combination h


/-! ## Five-limb arrays and abstraction into `F5` -/

def five {α : Type} (a b c d e : α) : Array α 5#usize := Array.make 5#usize [a, b, c, d, e]

def q5Limb {α : Type} [Inhabited α] (x : Array α 5#usize) (i : ℕ) : α := x.val.getD i default

theorem expand_five {α : Type} [Inhabited α] (x : Array α 5#usize) :
    five (q5Limb x 0) (q5Limb x 1) (q5Limb x 2) (q5Limb x 3) (q5Limb x 4) = x := by
  apply Aeneas.Std.Array.ext
  have h : x.val.length = 5 := x.property
  simp only [five, Array.make_val, q5Limb]
  generalize x.val = l at h ⊢
  match l with
  | [a, b, c, d, e] => rfl

theorem q5_idx0 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 0#usize = .ok (q5Limb x 0) := by rw [← expand_five x]; rfl
theorem q5_idx1 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 1#usize = .ok (q5Limb x 1) := by rw [← expand_five x]; rfl
theorem q5_idx2 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 2#usize = .ok (q5Limb x 2) := by rw [← expand_five x]; rfl
theorem q5_idx3 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 3#usize = .ok (q5Limb x 3) := by rw [← expand_five x]; rfl
theorem q5_idx4 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 4#usize = .ok (q5Limb x 4) := by rw [← expand_five x]; rfl

theorem q5_limb_five0 {α : Type} [Inhabited α] (a b c d e : α) : q5Limb (five a b c d e) 0 = a := rfl
theorem q5_limb_five1 {α : Type} [Inhabited α] (a b c d e : α) : q5Limb (five a b c d e) 1 = b := rfl
theorem q5_limb_five2 {α : Type} [Inhabited α] (a b c d e : α) : q5Limb (five a b c d e) 2 = c := rfl
theorem q5_limb_five3 {α : Type} [Inhabited α] (a b c d e : α) : q5Limb (five a b c d e) 3 = d := rfl
theorem q5_limb_five4 {α : Type} [Inhabited α] (a b c d e : α) : q5Limb (five a b c d e) 4 = e := rfl

theorem q5_upd0 {α : Type} [Inhabited α] (a b c d e v : α) :
    Array.update (five a b c d e) 0#usize v = .ok (five v b c d e) := rfl
theorem q5_upd1 {α : Type} [Inhabited α] (a b c d e v : α) :
    Array.update (five a b c d e) 1#usize v = .ok (five a v c d e) := rfl
theorem q5_upd2 {α : Type} [Inhabited α] (a b c d e v : α) :
    Array.update (five a b c d e) 2#usize v = .ok (five a b v d e) := rfl
theorem q5_upd3 {α : Type} [Inhabited α] (a b c d e v : α) :
    Array.update (five a b c d e) 3#usize v = .ok (five a b c v e) := rfl
theorem q5_upd4 {α : Type} [Inhabited α] (a b c d e v : α) :
    Array.update (five a b c d e) 4#usize v = .ok (five a b c d v) := rfl

/-- Canonical limbs: every coordinate is below `p`. -/
def Canon5 (x : koala_bear.quintic.Quintic) : Prop :=
  (q5Limb x 0).val < p ∧ (q5Limb x 1).val < p ∧ (q5Limb x 2).val < p ∧
    (q5Limb x 3).val < p ∧ (q5Limb x 4).val < p

theorem canon5_forall (x : koala_bear.quintic.Quintic) :
    Canon5 x ↔ ∀ i < 5, (q5Limb x i).val < p := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩ i hi; interval_cases i <;> assumption
  · intro h; exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩

/-- Embed five base-field elements into `F5`. -/
noncomputable def eval5 (a b c d e : F) : F5 :=
  algebraMap F F5 a + algebraMap F F5 b * xF5 + algebraMap F F5 c * xF5 ^ 2 +
    algebraMap F F5 d * xF5 ^ 3 + algebraMap F F5 e * xF5 ^ 4

/-- Value of a `Quintic` element in `F5`. -/
noncomputable def absF5 (x : koala_bear.quintic.Quintic) : F5 :=
  eval5 ((q5Limb x 0).val : F) ((q5Limb x 1).val : F) ((q5Limb x 2).val : F)
    ((q5Limb x 3).val : F) ((q5Limb x 4).val : F)

/-- Value of five unreduced `u64` limbs in `F5`. -/
noncomputable def evalWide5 (x : Array U64 5#usize) : F5 :=
  eval5 ((q5Limb x 0).val : F) ((q5Limb x 1).val : F) ((q5Limb x 2).val : F)
    ((q5Limb x 3).val : F) ((q5Limb x 4).val : F)

theorem abs_five (a b c d e : U32) :
    absF5 (five a b c d e) = eval5 (a.val : F) (b.val : F) (c.val : F) (d.val : F) (e.val : F) := rfl

theorem eval5_add (a b c d e f g h i j : F) :
    eval5 (a + f) (b + g) (c + h) (d + i) (e + j) = eval5 a b c d e + eval5 f g h i j := by
  simp only [eval5, map_add]; ring

theorem eval5_sub (a b c d e f g h i j : F) :
    eval5 (a - f) (b - g) (c - h) (d - i) (e - j) = eval5 a b c d e - eval5 f g h i j := by
  simp only [eval5, map_sub]; ring

theorem eval5_neg (a b c d e : F) :
    eval5 (-a) (-b) (-c) (-d) (-e) = -eval5 a b c d e := by
  simp only [eval5, map_neg]; ring

theorem eval5_smul (a b c d e s : F) :
    eval5 (a * s) (b * s) (c * s) (d * s) (e * s) = eval5 a b c d e * algebraMap F F5 s := by
  simp only [eval5, map_mul]; ring


theorem eval5_mul (a b c d e f g h i j : F) :
    eval5
      (a * f + (b * j + c * i + d * h + e * g) - e * j)
      (a * g + b * f + (c * j + d * i + e * h))
      (a * h + b * g + c * f + (d * j + e * i) + e * j - (b * j + c * i + d * h + e * g))
      (a * i + b * h + c * g + d * f + e * j - (c * j + d * i + e * h))
      (a * j + b * i + c * h + d * g + e * f - (d * j + e * i)) =
    eval5 a b c d e * eval5 f g h i j := by
  simp only [eval5, map_add, map_sub, map_mul]
  have hr5 : xF5 ^ 5 = 1 - xF5 ^ 2 := root5
  have hr6 : xF5 ^ 6 = xF5 - xF5 ^ 3 := by linear_combination xF5 * hr5
  have hr7 : xF5 ^ 7 = xF5 ^ 2 - xF5 ^ 4 := by linear_combination xF5 ^ 2 * hr5
  have hr8 : xF5 ^ 8 = -1 + xF5 ^ 2 + xF5 ^ 3 := by linear_combination (xF5 ^ 3 - 1) * hr5
  linear_combination
    -(algebraMap F F5 b * algebraMap F F5 j + algebraMap F F5 c * algebraMap F F5 i +
      algebraMap F F5 d * algebraMap F F5 h + algebraMap F F5 e * algebraMap F F5 g) * hr5 -
    (algebraMap F F5 c * algebraMap F F5 j + algebraMap F F5 d * algebraMap F F5 i +
      algebraMap F F5 e * algebraMap F F5 h) * hr6 -
    (algebraMap F F5 d * algebraMap F F5 j + algebraMap F F5 e * algebraMap F F5 i) * hr7 -
    (algebraMap F F5 e * algebraMap F F5 j) * hr8

theorem eval5_square (a b c d e : F) :
    eval5
      (a * a + 2 * (b * e + c * d) - e * e)
      (2 * (a * b) + (2 * (c * e) + d * d))
      (2 * (a * c) + b * b + 2 * (d * e) + e * e - 2 * (b * e + c * d))
      (2 * (a * d + b * c) + e * e - (2 * (c * e) + d * d))
      (2 * (a * e + b * d) + c * c - 2 * (d * e)) =
    eval5 a b c d e * eval5 a b c d e := by
  rw [← eval5_mul]
  congr 1 <;> ring


private noncomputable def quinticBasis : F5 ≃ₗ[F] (Fin 5 → F) :=
  let b := AdjoinRoot.powerBasis kb_quintic_irreducible.ne_zero
  have hd : b.dim = 5 := (AdjoinRoot.powerBasis_dim kb_quintic_irreducible.ne_zero).trans degree_f5
  b.basis.equivFun.trans (LinearEquiv.funCongrLeft F F (finCongr hd).symm)

theorem basis5 (x : Fin 5 → F) :
    quinticBasis.symm x = eval5 (x 0) (x 1) (x 2) (x 3) (x 4) := by
  let b := AdjoinRoot.powerBasis kb_quintic_irreducible.ne_zero
  have hd : b.dim = 5 := (AdjoinRoot.powerBasis_dim kb_quintic_irreducible.ne_zero).trans degree_f5
  change b.basis.equivFun.symm (fun i => x (finCongr hd i)) = _
  rw [Module.Basis.equivFun_symm_apply, ← (finCongr hd).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fin.sum_univ_five]
  have hpow : ∀ i : Fin 5, b.basis ((finCongr hd).symm i) = xF5 ^ (i : ℕ) := by
    intro i
    rw [b.basis_eq_pow]
    simp [b, xF5]
  simp only [hpow, Algebra.smul_def, eval5, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 5) : ℕ) = 3 by decide, show ((4 : Fin 5) : ℕ) = 4 by decide,
    pow_zero, mul_one, pow_one]

theorem eval5_inj {a b c d e f g h i j : F}
    (eq : eval5 a b c d e = eval5 f g h i j) :
    a = f ∧ b = g ∧ c = h ∧ d = i ∧ e = j := by
  let u : Fin 5 → F := ![a, b, c, d, e]
  let v : Fin 5 → F := ![f, g, h, i, j]
  have h : quinticBasis.symm u = quinticBasis.symm v := by
    rw [basis5, basis5]; exact eq
  have hv : u = v := quinticBasis.symm.injective h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact congrFun hv 0
  · exact congrFun hv 1
  · exact congrFun hv 2
  · exact congrFun hv 3
  · exact congrFun hv 4

theorem absF5_eq_zero_iff (x : koala_bear.quintic.Quintic) (hx : Canon5 x) :
    absF5 x = 0 ↔ x = koala_bear.quintic.Quintic.ZERO := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hx
  constructor
  · intro hz
    have h0' : eval5 ((q5Limb x 0).val : F) ((q5Limb x 1).val : F) ((q5Limb x 2).val : F)
        ((q5Limb x 3).val : F) ((q5Limb x 4).val : F) = eval5 0 0 0 0 0 := by
      simpa [absF5, eval5] using hz
    obtain ⟨e0, e1, e2, e3, e4⟩ := eval5_inj h0'
    have to0 : ∀ u : U32, u.val < p → (u.val : F) = 0 → u = 0#u32 := by
      intro u hu hz
      apply UScalar.eq_of_val_eq
      have hdiv : p ∣ u.val := (ZMod.natCast_eq_zero_iff u.val p).mp hz
      exact Nat.eq_zero_of_dvd_of_lt hdiv hu
    rw [← expand_five x]
    rw [to0 _ h0 e0, to0 _ h1 e1, to0 _ h2 e2, to0 _ h3 e3, to0 _ h4 e4]
    unfold koala_bear.quintic.Quintic.ZERO; rfl
  · intro h; rw [h]; unfold koala_bear.quintic.Quintic.ZERO; simp [absF5, eval5, q5Limb]


/-! ## Bounded `u64` limb arithmetic (`Fits`) and scalar reducers -/

theorem P_U64_val : koala_bear.quintic.P_U64.val = p := by unfold koala_bear.quintic.P_U64; rfl
theorem P_U32_val : koala_bear.quintic.P_U32.val = p := by unfold koala_bear.quintic.P_U32; rfl



def udiv (x y : U64) : U64 := ⟨BitVec.udiv x.bv y.bv⟩

theorem udiv_val (x y : U64) : (udiv x y).val = x.val / y.val := BitVec.toNat_udiv

theorem divPQ (x : U64) :
    (x / koala_bear.quintic.P_U64 : Result U64) = .ok (udiv x koala_bear.quintic.P_U64) := by
  have h : koala_bear.quintic.P_U64.bv ≠ 0#64 := by
    intro heq
    have : koala_bear.quintic.P_U64.val = 0 := congrArg BitVec.toNat heq
    rw [P_U64_val] at this; exact (by decide : p ≠ 0) this
  change UScalar.div x koala_bear.quintic.P_U64 = .ok (udiv x koala_bear.quintic.P_U64)
  unfold UScalar.div
  simp [h, udiv]

theorem remPQ (x : U64) :
    (x % koala_bear.quintic.P_U64 : Result U64) = .ok (umod x koala_bear.quintic.P_U64) :=
  rem_eq _ _ (by rw [P_U64_val]; decide)

theorem umodPQ_val (x : U64) : (umod x koala_bear.quintic.P_U64).val = x.val % p := by
  rw [umod_val, P_U64_val]

/-- Bounded `u64` limb carrying field value `v`. -/
def Fits (x : U64) (cap : ℕ) (v : F) : Prop := x.val ≤ cap ∧ (x.val : F) = v

theorem fits_weaken {x : U64} {c1 c2 : ℕ} {v : F} (h : Fits x c1 v) (hle : c1 ≤ c2) :
    Fits x c2 v := ⟨le_trans h.1 hle, h.2⟩

theorem fits_cast {a : U32} (ha : a.val < p) :
    Fits (UScalar.cast .U64 a) (p - 1) (a.val : F) := by
  refine ⟨?_, ?_⟩
  · rw [cast64]; omega
  · rw [cast64]

theorem fits_u64_lt {a : U64} (ha : a.val < p) :
    Fits a (p - 1) (a.val : F) := ⟨by omega, rfl⟩

theorem fits_mul {x y : U64} {cx cy : ℕ} {vx vy : F}
    (hx : Fits x cx vx) (hy : Fits y cy vy) (hcap : cx * cy < 2 ^ 64) :
    Fits (core.num.U64.wrapping_mul x y) (cx * cy) (vx * vy) := by
  have hle : x.val * y.val ≤ cx * cy := Nat.mul_le_mul hx.1 hy.1
  have hlt : x.val * y.val < 2 ^ 64 := lt_of_le_of_lt hle hcap
  rw [Fits, wmul, Nat.mod_eq_of_lt hlt, Nat.cast_mul, hx.2, hy.2]
  exact ⟨hle, rfl⟩

theorem fits_add {x y : U64} {cx cy : ℕ} {vx vy : F}
    (hx : Fits x cx vx) (hy : Fits y cy vy) (hcap : cx + cy < 2 ^ 64) :
    Fits (core.num.U64.wrapping_add x y) (cx + cy) (vx + vy) := by
  have hle : x.val + y.val ≤ cx + cy := Nat.add_le_add hx.1 hy.1
  have hlt : x.val + y.val < 2 ^ 64 := lt_of_le_of_lt hle hcap
  rw [Fits, wadd, Nat.mod_eq_of_lt hlt, Nat.cast_add, hx.2, hy.2]
  exact ⟨hle, rfl⟩

theorem fits_shl1 {x : U64} {cx : ℕ} {vx : F}
    (hx : Fits x cx vx) (hcap : 2 * cx < 2 ^ 64) :
    Fits (U64.wrapping_shl x 1#u32) (2 * cx) (2 * vx) := by
  have hle : 2 * x.val ≤ 2 * cx := Nat.mul_le_mul_left 2 hx.1
  have hv : (U64.wrapping_shl x 1#u32).val = 2 * x.val := dbl64 (lt_of_le_of_lt hle hcap)
  rw [Fits, hv, Nat.cast_mul, Nat.cast_ofNat, hx.2]
  exact ⟨hle, rfl⟩

theorem fits_shl2 {x : U64} {cx : ℕ} {vx : F}
    (hx : Fits x cx vx) (hcap : 4 * cx < 2 ^ 64) :
    Fits (U64.wrapping_shl x 2#u32) (4 * cx) (4 * vx) := by
  have hle : x.val * 4 ≤ 4 * cx := by have := hx.1; omega
  have hv : (U64.wrapping_shl x 2#u32).val = x.val * 4 := by
    have h := shl64 (by decide : (2#u32).val < 64) (by change x.val * 2 ^ 2 < 2 ^ 64; omega)
    simpa using h
  rw [Fits, hv, Nat.cast_mul, Nat.cast_ofNat, hx.2]
  exact ⟨hle, by ring⟩

theorem fits_rem {x : U64} {cx : ℕ} {vx : F} (hx : Fits x cx vx) :
    Fits (umod x koala_bear.quintic.P_U64) (p - 1) vx := by
  rw [Fits, umodPQ_val]
  refine ⟨Nat.le_pred_of_lt (Nat.mod_lt _ (by decide)), ?_⟩
  rw [ZMod.natCast_mod, hx.2]

/-- **`fold_u64`**: reduces any `u64` modulo `P` to `[0, P)`. -/
theorem fold_u64_correct (x : U64) :
    ∃ r : U64, koala_bear.quintic.fold_u64 x = .ok r ∧ r.val < p ∧ (r.val : F) = (x.val : F) := by
  unfold koala_bear.quintic.fold_u64
  rw [remPQ]
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [umodPQ_val]; exact Nat.mod_lt _ (by decide)
  · rw [umodPQ_val, ZMod.natCast_mod]

/-- **`red1`**: reduces any `u64` modulo `P` to a canonical `u32`. -/
theorem red1_correct (x : U64) :
    ∃ r : U32, koala_bear.quintic.red1 x = .ok r ∧ r.val < p ∧ (r.val : F) = (x.val : F) := by
  unfold koala_bear.quintic.red1
  rw [remPQ]
  simp only [bind_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [cast32v, umodPQ_val, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ pKB_pos) (by decide : p < 2 ^ 32))]
    exact Nat.mod_lt _ pKB_pos
  · rw [cast32v, umodPQ_val, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide : p < 2 ^ 32)),
      ZMod.natCast_mod]

/-- **`red_u64`**: reduces any `u64` modulo `P` to a canonical `u32`. -/
theorem red_u64_correct (x : U64) :
    ∃ r : U32, koala_bear.quintic.red_u64 x = .ok r ∧ r.val < p ∧ (r.val : F) = (x.val : F) := by
  unfold koala_bear.quintic.red_u64
  rw [remPQ]
  simp only [bind_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [cast32v, umodPQ_val, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ pKB_pos) (by decide : p < 2 ^ 32))]
    exact Nat.mod_lt _ pKB_pos
  · rw [cast32v, umodPQ_val, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide : p < 2 ^ 32)),
      ZMod.natCast_mod]

theorem fits_red1 {x : U64} {cx : ℕ} {vx : F} (hx : Fits x cx vx) :
    ∃ r : U32, koala_bear.quintic.red1 x = .ok r ∧ r.val < p ∧ (r.val : F) = vx := by
  obtain ⟨r, hr, hlt, hv⟩ := red1_correct x
  exact ⟨r, hr, hlt, hv.trans hx.2⟩

theorem fits_fold {x : U64} {cx : ℕ} {vx : F} (hx : Fits x cx vx) :
    ∃ r : U64, koala_bear.quintic.fold_u64 x = .ok r ∧ Fits r (p - 1) vx := by
  obtain ⟨r, hr, hlt, hv⟩ := fold_u64_correct x
  exact ⟨r, hr, Nat.le_pred_of_lt hlt, hv.trans hx.2⟩


theorem fits_sub_lt_p {x y : U64} {cx : ℕ} {vx vy : F}
    (hx : Fits x cx vx) (hy : Fits y (p - 1) vy) (hlim : cx + p < 2 ^ 64) :
    Fits (core.num.U64.wrapping_sub (core.num.U64.wrapping_add x koala_bear.quintic.P_U64) y)
      (cx + p) (vx - vy) := by
  have hp_pos : 0 < p := pKB_pos
  have hval : (core.num.U64.wrapping_sub (core.num.U64.wrapping_add x koala_bear.quintic.P_U64) y).val =
      x.val + p - y.val := by
    rw [wsub, wadd, P_U64_val]
    have h1 : x.val + p < 2 ^ 64 := lt_of_le_of_lt (Nat.add_le_add_right hx.1 p) hlim
    rw [Nat.mod_eq_of_lt h1]
    have h2 : x.val + p + (2 ^ 64 - y.val) = 2 ^ 64 + (x.val + p - y.val) := by have := hy.1; omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := hy.1; omega)]
  refine ⟨by rw [hval]; have := hx.1; omega, ?_⟩
  rw [hval, Nat.cast_sub (by have := hy.1; omega), Nat.cast_add, ZMod.natCast_self, hx.2, hy.2]
  ring

theorem fits_sub_const {x y kU : U64} {cx cy k : ℕ} {vx vy : F}
    (hx : Fits x cx vx) (hy : Fits y cy vy) (hkU : kU.val = k * p)
    (hge : cy ≤ k * p) (hlim : cx + k * p < 2 ^ 64) :
    Fits (core.num.U64.wrapping_sub (core.num.U64.wrapping_add x kU) y)
      (cx + k * p) (vx - vy) := by
  have hval : (core.num.U64.wrapping_sub (core.num.U64.wrapping_add x kU) y).val =
      x.val + k * p - y.val := by
    rw [wsub, wadd, hkU]
    have h1 : x.val + k * p < 2 ^ 64 := lt_of_le_of_lt (Nat.add_le_add_right hx.1 _) hlim
    rw [Nat.mod_eq_of_lt h1]
    have h2 : x.val + k * p + (2 ^ 64 - y.val) = 2 ^ 64 + (x.val + k * p - y.val) := by have := hy.1; omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := hy.1; omega)]
  refine ⟨by rw [hval]; have := hx.1; omega, ?_⟩
  rw [hval, Nat.cast_sub (by have := hy.1; omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, hx.2, hy.2]
  ring


/-! ## Constants and constructors -/

theorem zero_correct : Canon5 koala_bear.quintic.Quintic.ZERO ∧ absF5 koala_bear.quintic.Quintic.ZERO = 0 := by
  unfold koala_bear.quintic.Quintic.ZERO
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  simp [absF5, eval5, q5Limb]

theorem one_correct : Canon5 koala_bear.quintic.Quintic.ONE ∧ absF5 koala_bear.quintic.Quintic.ONE = 1 := by
  unfold koala_bear.quintic.Quintic.ONE
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  simp [absF5, eval5, q5Limb]

theorem x_correct : Canon5 koala_bear.quintic.Quintic.X ∧ absF5 koala_bear.quintic.Quintic.X = xF5 := by
  unfold koala_bear.quintic.Quintic.X
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  simp [absF5, eval5, q5Limb]

theorem from_base_correct (v : koala_bear.KoalaBear) (hv : v.val < p) :
    ∃ z, koala_bear.quintic.Quintic.from_base v = .ok z ∧ Canon5 z ∧
      absF5 z = algebraMap F F5 (v.val : F) := by
  have h0p : (0#u32).val < p := by decide
  refine ⟨five v 0#u32 0#u32 0#u32 0#u32, rfl, ?_, ?_⟩
  · simp only [Canon5, q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
    exact ⟨hv, h0p, h0p, h0p, h0p⟩
  · simp [abs_five, eval5]

theorem to_limbs_correct (x : koala_bear.quintic.Quintic) :
    koala_bear.quintic.Quintic.to_limbs x = .ok x := rfl

open Classical in
theorem from_limbs_correct (limbs : Array U32 5#usize) :
    koala_bear.quintic.Quintic.from_limbs limbs =
      .ok (if Canon5 limbs then some limbs else none) := by
  have ltP : ∀ u : U32, (u < koala_bear.quintic.P_U32) ↔ u.val < p := fun u => by
    change u.val < koala_bear.quintic.P_U32.val ↔ _; rw [P_U32_val]
  unfold koala_bear.quintic.Quintic.from_limbs
  simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, bind_ok]
  by_cases h0 : (q5Limb limbs 0).val < p <;>
  by_cases h1 : (q5Limb limbs 1).val < p <;>
  by_cases h2 : (q5Limb limbs 2).val < p <;>
  by_cases h3 : (q5Limb limbs 3).val < p <;>
  by_cases h4 : (q5Limb limbs 4).val < p <;>
  simp [Canon5, ltP, h0, h1, h2, h3, h4]

/-! ## Basic arithmetic (`add`, `sub`, `neg`, `double`, `mul_base`, `add_base`) -/

private theorem add_limb_ok (a b : U32) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : U32,
      koala_bear.quintic.red1
        (core.num.U64.wrapping_add (core.num.U64.wrapping_add (UScalar.cast .U64 a) (UScalar.cast .U64 b))
          koala_bear.quintic.P_U64) = .ok r ∧
      r.val < p ∧ (r.val : F) = (a.val : F) + (b.val : F) := by
  have hp0 : ((p : ℕ) : F) = 0 := ZMod.natCast_self p
  have hP : Fits koala_bear.quintic.P_U64 p 0 := ⟨le_of_eq P_U64_val, by rw [P_U64_val, hp0]⟩
  have hsum := fits_add (fits_add (fits_cast ha) (fits_cast hb) (by decide)) hP (by decide)
  obtain ⟨r, hr, hlt, hv⟩ := fits_red1 hsum
  exact ⟨r, hr, hlt, by simpa using hv⟩

theorem add_correct (x y : koala_bear.quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ z, koala_bear.quintic.Quintic.add x y = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x + absF5 y := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  obtain ⟨z0, e0, c0, v0⟩ := add_limb_ok _ _ x0 y0
  obtain ⟨z1, e1, c1, v1⟩ := add_limb_ok _ _ x1 y1
  obtain ⟨z2, e2, c2, v2⟩ := add_limb_ok _ _ x2 y2
  obtain ⟨z3, e3, c3, v3⟩ := add_limb_ok _ _ x3 y3
  obtain ⟨z4, e4, c4, v4⟩ := add_limb_ok _ _ x4 y4
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold koala_bear.quintic.Quintic.add
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok, e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4, eval5_add]; rfl

private theorem sub_P2_ok : koala_bear.quintic.Quintic.sub.P2 = .ok (4261412866#u64) := by
  unfold koala_bear.quintic.Quintic.sub.P2 koala_bear.quintic.P_U64; rfl

private theorem sub_limb_ok (a b : U32) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : U32,
      koala_bear.quintic.red1
        (core.num.U64.wrapping_sub (core.num.U64.wrapping_add (UScalar.cast .U64 a) 4261412866#u64)
          (UScalar.cast .U64 b)) = .ok r ∧
      r.val < p ∧ (r.val : F) = (a.val : F) - (b.val : F) := by
  obtain ⟨r, hr, hlt, hv⟩ := red1_correct _
  refine ⟨r, hr, hlt, ?_⟩
  rw [hv]
  have hv2 : (core.num.U64.wrapping_sub
      (core.num.U64.wrapping_add (UScalar.cast .U64 a) 4261412866#u64) (UScalar.cast .U64 b)).val =
      a.val + 2 * p - b.val := by
    rw [wsub, wadd, cast64, cast64]
    have h1 : a.val + (4261412866#u64).val < 2 ^ 64 := by
      change a.val + 4261412866 < 2 ^ 64; simp only [p, KoalaBear.pKB] at *; omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : a.val + 4261412866 + (2 ^ 64 - b.val) = 2 ^ 64 + (a.val + 2 * p - b.val) := by
      simp only [p, KoalaBear.pKB] at *; omega
    change (a.val + 4261412866 + (2 ^ 64 - b.val)) % 2 ^ 64 = _
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by simp only [p, KoalaBear.pKB] at *; omega)]
  rw [hv2, Nat.cast_sub (by simp only [p, KoalaBear.pKB] at *; omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]
  ring

theorem sub_correct (x y : koala_bear.quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ z, koala_bear.quintic.Quintic.sub x y = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x - absF5 y := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  obtain ⟨z0, e0, c0, v0⟩ := sub_limb_ok _ _ x0 y0
  obtain ⟨z1, e1, c1, v1⟩ := sub_limb_ok _ _ x1 y1
  obtain ⟨z2, e2, c2, v2⟩ := sub_limb_ok _ _ x2 y2
  obtain ⟨z3, e3, c3, v3⟩ := sub_limb_ok _ _ x3 y3
  obtain ⟨z4, e4, c4, v4⟩ := sub_limb_ok _ _ x4 y4
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold koala_bear.quintic.Quintic.sub
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, sub_P2_ok, lift, bind_ok,
      e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4, eval5_sub]; rfl

private theorem neg_limb_ok (a : U32) (ha : a.val < p) :
    ∃ r : U32,
      koala_bear.quintic.red1 (core.num.U64.wrapping_sub koala_bear.quintic.P_U64 (UScalar.cast .U64 a)) = .ok r ∧
      r.val < p ∧ (r.val : F) = -(a.val : F) := by
  obtain ⟨r, hr, hlt, hv⟩ := red1_correct _
  refine ⟨r, hr, hlt, ?_⟩
  rw [hv]
  have hv2 : (core.num.U64.wrapping_sub koala_bear.quintic.P_U64 (UScalar.cast .U64 a)).val = p - a.val := by
    rw [wsub, P_U64_val, cast64]
    have h2 : p + (2 ^ 64 - a.val) = 2 ^ 64 + (p - a.val) := by simp only [p, KoalaBear.pKB] at *; omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by simp only [p, KoalaBear.pKB] at *; omega)]
  rw [hv2, Nat.cast_sub (by omega), ZMod.natCast_self]; ring

theorem neg_correct (x : koala_bear.quintic.Quintic) (hx : Canon5 x) :
    ∃ z, koala_bear.quintic.Quintic.neg x = .ok z ∧ Canon5 z ∧ absF5 z = -absF5 x := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨z0, e0, c0, v0⟩ := neg_limb_ok _ x0
  obtain ⟨z1, e1, c1, v1⟩ := neg_limb_ok _ x1
  obtain ⟨z2, e2, c2, v2⟩ := neg_limb_ok _ x2
  obtain ⟨z3, e3, c3, v3⟩ := neg_limb_ok _ x3
  obtain ⟨z4, e4, c4, v4⟩ := neg_limb_ok _ x4
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold koala_bear.quintic.Quintic.neg
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok, e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4, eval5_neg]; rfl

theorem double_correct (x : koala_bear.quintic.Quintic) (hx : Canon5 x) :
    ∃ z, koala_bear.quintic.Quintic.double x = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x + absF5 x := by
  unfold koala_bear.quintic.Quintic.double
  exact add_correct x x hx hx

theorem mul_base_correct (x : koala_bear.quintic.Quintic) (y : koala_bear.KoalaBear)
    (hx : Canon5 x) (hy : y.val < p) :
    ∃ z, koala_bear.quintic.Quintic.mul_base x y = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 x * algebraMap F F5 (y.val : F) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨z0, e0, c0, v0⟩ := fits_red1 (fits_mul (fits_cast x0) (fits_cast hy) (by decide))
  obtain ⟨z1, e1, c1, v1⟩ := fits_red1 (fits_mul (fits_cast x1) (fits_cast hy) (by decide))
  obtain ⟨z2, e2, c2, v2⟩ := fits_red1 (fits_mul (fits_cast x2) (fits_cast hy) (by decide))
  obtain ⟨z3, e3, c3, v3⟩ := fits_red1 (fits_mul (fits_cast x3) (fits_cast hy) (by decide))
  obtain ⟨z4, e4, c4, v4⟩ := fits_red1 (fits_mul (fits_cast x4) (fits_cast hy) (by decide))
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold koala_bear.quintic.Quintic.mul_base
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok, e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4, eval5_smul]; rfl

theorem add_base_correct (x : koala_bear.quintic.Quintic) (c : U32)
    (hx : Canon5 x) (hc : c.val < p) :
    ∃ z, koala_bear.quintic.Quintic.add_base x c = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 x + algebraMap F F5 (c.val : F) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨z0, e0, c0, v0⟩ := add_limb_ok _ _ x0 hc
  refine ⟨five z0 (q5Limb x 1) (q5Limb x 2) (q5Limb x 3) (q5Limb x 4), ?_,
    ⟨c0, x1, x2, x3, x4⟩, ?_⟩
  · unfold koala_bear.quintic.Quintic.add_base
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok, e0]
    rfl
  · rw [abs_five, v0, absF5]; simp only [eval5, map_add]; ring


/-! ## Delayed-reduction multiplication (`mul_raw`, `mul_lazy`, `mul_double`, `mul`, `mul_add`, `square`) -/

def rawCap : ℕ := 4 * p
def lazyCap : ℕ := 4 * (p - 1) ^ 2 + 3 * p

theorem mul_raw_correct (x y : koala_bear.quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ r, koala_bear.quintic.Quintic.mul_raw x y = .ok r ∧
      (∀ i < 5, (q5Limb r i).val ≤ rawCap) ∧
      evalWide5 r = absF5 x * absF5 y := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  obtain ⟨c5, ec5, fc5⟩ := fits_fold (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x1) (fits_cast y4) P2)
      (fits_mul (fits_cast x2) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x4) (fits_cast y1) P2) (by decide))
  obtain ⟨c6, ec6, fc6⟩ := fits_fold (fits_add (fits_add
      (fits_mul (fits_cast x2) (fits_cast y4) P2)
      (fits_mul (fits_cast x3) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x4) (fits_cast y2) P2) (by decide))
  obtain ⟨c7, ec7, fc7⟩ := fits_fold (fits_add
      (fits_mul (fits_cast x3) (fits_cast y4) P2)
      (fits_mul (fits_cast x4) (fits_cast y3) P2) (by decide))
  obtain ⟨c8, ec8, fc8⟩ := fits_fold (fits_mul (fits_cast x4) (fits_cast y4) P2)
  obtain ⟨l0, el0, fl0⟩ := fits_fold (fits_mul (fits_cast x0) (fits_cast y0) P2)
  obtain ⟨l1, el1, fl1⟩ := fits_fold (fits_add
      (fits_mul (fits_cast x0) (fits_cast y1) P2)
      (fits_mul (fits_cast x1) (fits_cast y0) P2) (by decide))
  obtain ⟨l2, el2, fl2⟩ := fits_fold (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y2) P2)
      (fits_mul (fits_cast x1) (fits_cast y1) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y0) P2) (by decide))
  obtain ⟨l3, el3, fl3⟩ := fits_fold (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y3) P2)
      (fits_mul (fits_cast x1) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y1) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y0) P2) (by decide))
  obtain ⟨l4a, el4a, fl4a⟩ := fits_fold (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y4) P2)
      (fits_mul (fits_cast x1) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y1) P2) (by decide))
  obtain ⟨l4, el4, fl4⟩ := fits_fold (fits_add fl4a (fits_mul (fits_cast x4) (fits_cast y0) P2) (by decide))
  have fr0 := fits_sub_lt_p (fits_add fl0 fc5 (by decide)) fc8 (by decide)
  have fr1 := fits_add fl1 fc6 (by decide)
  have fr2 := fits_sub_lt_p (fits_add (fits_add fl2 fc7 (by decide)) fc8 (by decide)) fc5 (by decide)
  have fr3 := fits_sub_lt_p (fits_add fl3 fc8 (by decide)) fc6 (by decide)
  have fr4 := fits_sub_lt_p fl4 fc7 (by decide)
  let r0 := core.num.U64.wrapping_sub (core.num.U64.wrapping_add (core.num.U64.wrapping_add l0 c5) koala_bear.quintic.P_U64) c8
  let r1 := core.num.U64.wrapping_add l1 c6
  let r2 := core.num.U64.wrapping_sub (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add l2 c7) c8) koala_bear.quintic.P_U64) c5
  let r3 := core.num.U64.wrapping_sub (core.num.U64.wrapping_add (core.num.U64.wrapping_add l3 c8) koala_bear.quintic.P_U64) c6
  let r4 := core.num.U64.wrapping_sub (core.num.U64.wrapping_add l4 koala_bear.quintic.P_U64) c7
  refine ⟨five r0 r1 r2 r3 r4, ?_, ?_, ?_⟩
  · unfold koala_bear.quintic.Quintic.mul_raw
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok,
      ec5, ec6, ec7, ec8, el0, el1, el2, el3, el4a, el4]
    rfl
  · intro i hi
    interval_cases i
    · exact le_trans fr0.1 (by decide)
    · exact le_trans fr1.1 (by decide)
    · exact le_trans fr2.1 (by decide)
    · exact le_trans fr3.1 (by decide)
    · exact le_trans fr4.1 (by decide)
  · unfold evalWide5
    rw [q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4,
      fr0.2, fr1.2, fr2.2, fr3.2, fr4.2]
    rw [absF5, absF5, ← eval5_mul]

theorem mul_lazy_correct (x y : koala_bear.quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ r, koala_bear.quintic.Quintic.mul_lazy x y = .ok r ∧
      (∀ i < 5, (q5Limb r i).val ≤ lazyCap) ∧
      evalWide5 r = absF5 x * absF5 y := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  have fc5 := fits_rem (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x1) (fits_cast y4) P2)
      (fits_mul (fits_cast x2) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x4) (fits_cast y1) P2) (by decide))
  have fc6 := fits_rem (fits_add (fits_add
      (fits_mul (fits_cast x2) (fits_cast y4) P2)
      (fits_mul (fits_cast x3) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x4) (fits_cast y2) P2) (by decide))
  have fc7 := fits_rem (fits_add
      (fits_mul (fits_cast x3) (fits_cast y4) P2)
      (fits_mul (fits_cast x4) (fits_cast y3) P2) (by decide))
  have fc8 := fits_rem (fits_mul (fits_cast x4) (fits_cast y4) P2)
  have fl4a := fits_rem (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y4) P2)
      (fits_mul (fits_cast x1) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y1) P2) (by decide))
  have fr0 := fits_sub_lt_p (fits_add (fits_mul (fits_cast x0) (fits_cast y0) P2) fc5 (by decide)) fc8 (by decide)
  have fr1 := fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y1) P2)
      (fits_mul (fits_cast x1) (fits_cast y0) P2) (by decide)) fc6 (by decide)
  have fr2 := fits_sub_lt_p (fits_add (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y2) P2)
      (fits_mul (fits_cast x1) (fits_cast y1) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y0) P2) (by decide)) fc7 (by decide)) fc8 (by decide)) fc5 (by decide)
  have fr3 := fits_sub_lt_p (fits_add (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y3) P2)
      (fits_mul (fits_cast x1) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y1) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y0) P2) (by decide)) fc8 (by decide)) fc6 (by decide)
  have fr4 := fits_sub_lt_p (fits_add fl4a (fits_mul (fits_cast x4) (fits_cast y0) P2) (by decide)) fc7 (by decide)
  refine ⟨five
    (core.num.U64.wrapping_sub (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 0)) (UScalar.cast .U64 (q5Limb y 0)))
      (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 1)) (UScalar.cast .U64 (q5Limb y 4)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 2)) (UScalar.cast .U64 (q5Limb y 3))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 3)) (UScalar.cast .U64 (q5Limb y 2))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 (q5Limb y 1)))) koala_bear.quintic.P_U64))
      koala_bear.quintic.P_U64)
      (umod (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 (q5Limb y 4))) koala_bear.quintic.P_U64))
    (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 0)) (UScalar.cast .U64 (q5Limb y 1)))
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 1)) (UScalar.cast .U64 (q5Limb y 0))))
      (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 2)) (UScalar.cast .U64 (q5Limb y 4)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 3)) (UScalar.cast .U64 (q5Limb y 3))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 (q5Limb y 2)))) koala_bear.quintic.P_U64))
    (core.num.U64.wrapping_sub (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 0)) (UScalar.cast .U64 (q5Limb y 2)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 1)) (UScalar.cast .U64 (q5Limb y 1))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 2)) (UScalar.cast .U64 (q5Limb y 0))))
      (umod (core.num.U64.wrapping_add
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 3)) (UScalar.cast .U64 (q5Limb y 4)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 (q5Limb y 3)))) koala_bear.quintic.P_U64))
      (umod (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 (q5Limb y 4))) koala_bear.quintic.P_U64))
      koala_bear.quintic.P_U64)
      (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 1)) (UScalar.cast .U64 (q5Limb y 4)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 2)) (UScalar.cast .U64 (q5Limb y 3))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 3)) (UScalar.cast .U64 (q5Limb y 2))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 (q5Limb y 1)))) koala_bear.quintic.P_U64))
    (core.num.U64.wrapping_sub (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 0)) (UScalar.cast .U64 (q5Limb y 3)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 1)) (UScalar.cast .U64 (q5Limb y 2))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 2)) (UScalar.cast .U64 (q5Limb y 1))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 3)) (UScalar.cast .U64 (q5Limb y 0))))
      (umod (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 (q5Limb y 4))) koala_bear.quintic.P_U64))
      koala_bear.quintic.P_U64)
      (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 2)) (UScalar.cast .U64 (q5Limb y 4)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 3)) (UScalar.cast .U64 (q5Limb y 3))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 (q5Limb y 2)))) koala_bear.quintic.P_U64))
    (core.num.U64.wrapping_sub (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 0)) (UScalar.cast .U64 (q5Limb y 4)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 1)) (UScalar.cast .U64 (q5Limb y 3))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 2)) (UScalar.cast .U64 (q5Limb y 2))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 3)) (UScalar.cast .U64 (q5Limb y 1)))) koala_bear.quintic.P_U64)
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 (q5Limb y 0))))
      koala_bear.quintic.P_U64)
      (umod (core.num.U64.wrapping_add
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 3)) (UScalar.cast .U64 (q5Limb y 4)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 (q5Limb y 3)))) koala_bear.quintic.P_U64)),
    ?_, ?_, ?_⟩
  · unfold koala_bear.quintic.Quintic.mul_lazy
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, remPQ, bind_ok]
    rfl
  · intro i hi
    interval_cases i
    · exact le_trans fr0.1 (by decide)
    · exact le_trans fr1.1 (by decide)
    · exact le_trans fr2.1 (by decide)
    · exact le_trans fr3.1 (by decide)
    · exact le_trans fr4.1 (by decide)
  · unfold evalWide5
    rw [q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4,
      fr0.2, fr1.2, fr2.2, fr3.2, fr4.2]
    rw [absF5, absF5, ← eval5_mul]

theorem mul_double_correct (x y : koala_bear.quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ z, koala_bear.quintic.Quintic.mul_double x y = .ok z ∧ Canon5 z ∧
      absF5 z = 2 * (absF5 x * absF5 y) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  have fc5 := fits_rem (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x1) (fits_cast y4) P2)
      (fits_mul (fits_cast x2) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x4) (fits_cast y1) P2) (by decide))
  have fc6 := fits_rem (fits_add (fits_add
      (fits_mul (fits_cast x2) (fits_cast y4) P2)
      (fits_mul (fits_cast x3) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x4) (fits_cast y2) P2) (by decide))
  have fc7 := fits_rem (fits_add
      (fits_mul (fits_cast x3) (fits_cast y4) P2)
      (fits_mul (fits_cast x4) (fits_cast y3) P2) (by decide))
  have fc8 := fits_rem (fits_mul (fits_cast x4) (fits_cast y4) P2)
  have fl2 := fits_rem (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y2) P2)
      (fits_mul (fits_cast x1) (fits_cast y1) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y0) P2) (by decide))
  have fl3 := fits_rem (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y3) P2)
      (fits_mul (fits_cast x1) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y1) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y0) P2) (by decide))
  have fl4a := fits_rem (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y4) P2)
      (fits_mul (fits_cast x1) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y1) P2) (by decide))
  have fs0 := fits_sub_lt_p (fits_add (fits_mul (fits_cast x0) (fits_cast y0) P2) fc5 (by decide)) fc8 (by decide)
  have fs1 := fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y1) P2)
      (fits_mul (fits_cast x1) (fits_cast y0) P2) (by decide)) fc6 (by decide)
  have fs2 := fits_sub_lt_p (fits_add (fits_add fl2 fc7 (by decide)) fc8 (by decide)) fc5 (by decide)
  have fs3 := fits_sub_lt_p (fits_add fl3 fc8 (by decide)) fc6 (by decide)
  have fs4 := fits_sub_lt_p (fits_add fl4a (fits_mul (fits_cast x4) (fits_cast y0) P2) (by decide)) fc7 (by decide)
  obtain ⟨r0, er0, cr0, vr0⟩ := fits_red1 (fits_add fs0 fs0 (by decide))
  obtain ⟨r1, er1, cr1, vr1⟩ := fits_red1 (fits_add fs1 fs1 (by decide))
  obtain ⟨r2, er2, cr2, vr2⟩ := fits_red1 (fits_add fs2 fs2 (by decide))
  obtain ⟨r3, er3, cr3, vr3⟩ := fits_red1 (fits_add fs3 fs3 (by decide))
  obtain ⟨r4, er4, cr4, vr4⟩ := fits_red1 (fits_add fs4 fs4 (by decide))
  refine ⟨five r0 r1 r2 r3 r4, ?_, ⟨cr0, cr1, cr2, cr3, cr4⟩, ?_⟩
  · unfold koala_bear.quintic.Quintic.mul_double
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, remPQ, bind_ok,
      er0, er1, er2, er3, er4]
    rfl
  · rw [abs_five, vr0, vr1, vr2, vr3, vr4, absF5, absF5, ← eval5_mul,
      show (2 : F5) = algebraMap F F5 2 from (map_ofNat _ 2).symm, mul_comm (algebraMap F F5 2), ← eval5_smul]
    congr 1 <;> ring

theorem mul_correct (x y : koala_bear.quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ z, koala_bear.quintic.Quintic.mul x y = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x * absF5 y := by
  obtain ⟨r, hr, _, vr⟩ := mul_lazy_correct x y hx hy
  obtain ⟨z0, e0, c0, v0⟩ := red1_correct (q5Limb r 0)
  obtain ⟨z1, e1, c1, v1⟩ := red1_correct (q5Limb r 1)
  obtain ⟨z2, e2, c2, v2⟩ := red1_correct (q5Limb r 2)
  obtain ⟨z3, e3, c3, v3⟩ := red1_correct (q5Limb r 3)
  obtain ⟨z4, e4, c4, v4⟩ := red1_correct (q5Limb r 4)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold koala_bear.quintic.Quintic.mul
    simp only [hr, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, bind_ok, e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4]; exact vr

theorem mul_add_correct (x y w : koala_bear.quintic.Quintic)
    (hx : Canon5 x) (hy : Canon5 y) (hw : Canon5 w) :
    ∃ z, koala_bear.quintic.Quintic.mul_add x y w = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 x * absF5 y + absF5 w := by
  obtain ⟨r, hr, hrb, vr⟩ := mul_lazy_correct x y hx hy
  obtain ⟨w0, w1, w2, w3, w4⟩ := hw
  have step : ∀ (i : ℕ) (hi : i < 5) (wi : U32), wi.val < p →
      ∃ zi, koala_bear.quintic.red1 (core.num.U64.wrapping_add (q5Limb r i) (UScalar.cast .U64 wi)) = .ok zi ∧
        zi.val < p ∧ (zi.val : F) = ((q5Limb r i).val : F) + (wi.val : F) := fun i hi wi hwi =>
    fits_red1 (fits_add ⟨hrb i hi, rfl⟩ (fits_cast hwi) (by decide))
  obtain ⟨z0, e0, c0, v0⟩ := step 0 (by decide) _ w0
  obtain ⟨z1, e1, c1, v1⟩ := step 1 (by decide) _ w1
  obtain ⟨z2, e2, c2, v2⟩ := step 2 (by decide) _ w2
  obtain ⟨z3, e3, c3, v3⟩ := step 3 (by decide) _ w3
  obtain ⟨z4, e4, c4, v4⟩ := step 4 (by decide) _ w4
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold koala_bear.quintic.Quintic.mul_add
    simp only [hr, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok, e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4, eval5_add]; exact congrArg (· + _) vr

theorem square_correct (x : koala_bear.quintic.Quintic) (hx : Canon5 x) :
    ∃ z, koala_bear.quintic.Quintic.square x = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x * absF5 x := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  have ft5 := fits_add (fits_mul (fits_cast x1) (fits_cast x4) P2) (fits_mul (fits_cast x2) (fits_cast x3) P2) (by decide)
  have fc5 := fits_rem (fits_add ft5 ft5 (by decide))
  have ft6 := fits_mul (fits_cast x2) (fits_cast x4) P2
  have fc6 := fits_rem (fits_add (fits_add ft6 ft6 (by decide)) (fits_mul (fits_cast x3) (fits_cast x3) P2) (by decide))
  have ft7 := fits_mul (fits_cast x3) (fits_cast x4) P2
  have fc7 := fits_rem (fits_add ft7 ft7 (by decide))
  have fc8 := fits_rem (fits_mul (fits_cast x4) (fits_cast x4) P2)
  have ft1 := fits_mul (fits_cast x0) (fits_cast x1) P2
  have ft2 := fits_mul (fits_cast x0) (fits_cast x2) P2
  have ft3 := fits_add (fits_mul (fits_cast x0) (fits_cast x3) P2) (fits_mul (fits_cast x1) (fits_cast x2) P2) (by decide)
  have ft4 := fits_add (fits_mul (fits_cast x0) (fits_cast x4) P2) (fits_mul (fits_cast x1) (fits_cast x3) P2) (by decide)
  have fl4a := fits_rem (fits_add ft4 ft4 (by decide))
  obtain ⟨r0, er0, cr0, vr0⟩ := fits_red1 (fits_sub_lt_p (fits_add (fits_mul (fits_cast x0) (fits_cast x0) P2) fc5 (by decide)) fc8 (by decide))
  obtain ⟨r1, er1, cr1, vr1⟩ := fits_red1 (fits_add (fits_add ft1 ft1 (by decide)) fc6 (by decide))
  obtain ⟨r2, er2, cr2, vr2⟩ := fits_red1 (fits_sub_lt_p
    (fits_add (fits_add (fits_add (fits_add ft2 ft2 (by decide)) (fits_mul (fits_cast x1) (fits_cast x1) P2) (by decide))
      fc7 (by decide)) fc8 (by decide)) fc5 (by decide))
  obtain ⟨r3, er3, cr3, vr3⟩ := fits_red1 (fits_sub_lt_p (fits_add (fits_add ft3 ft3 (by decide)) fc8 (by decide)) fc6 (by decide))
  obtain ⟨r4, er4, cr4, vr4⟩ := fits_red1 (fits_sub_lt_p (fits_add fl4a (fits_mul (fits_cast x2) (fits_cast x2) P2) (by decide)) fc7 (by decide))
  refine ⟨five r0 r1 r2 r3 r4, ?_, ⟨cr0, cr1, cr2, cr3, cr4⟩, ?_⟩
  · unfold koala_bear.quintic.Quintic.square
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, remPQ, bind_ok,
      er0, er1, er2, er3, er4]
    rfl
  · rw [abs_five, vr0, vr1, vr2, vr3, vr4, absF5, ← eval5_square]
    congr 1 <;> ring


theorem pow5_correct (x : koala_bear.quintic.Quintic) (hx : Canon5 x) :
    ∃ z, koala_bear.quintic.Quintic.pow5 x = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x ^ 5 := by
  obtain ⟨s, hs, cs, vs⟩ := square_correct x hx
  obtain ⟨q, hq, cq, vq⟩ := square_correct s cs
  obtain ⟨z, hz, cz, vz⟩ := mul_correct q x cq hx
  refine ⟨z, ?_, cz, ?_⟩
  · unfold koala_bear.quintic.Quintic.pow5; simp only [hs, hq, hz, bind_ok]
  · rw [vz, vq, vs]; ring

private theorem pow_loop_step (e : U64) (base acc : koala_bear.quintic.Quintic) :
    koala_bear.quintic.Quintic.pow_loop e base acc =
      (do let r ← koala_bear.quintic.Quintic.pow_loop.body e base acc
          match r with
          | .cont (e1, b1, a1) => koala_bear.quintic.Quintic.pow_loop e1 b1 a1
          | .done y => ok y) := by
  unfold koala_bear.quintic.Quintic.pow_loop; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

theorem pow_correct (x : koala_bear.quintic.Quintic) (exp : U64) (hx : Canon5 x) :
    ∃ z, koala_bear.quintic.Quintic.pow x exp = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x ^ exp.val := by
  have hloop : ∀ (n : ℕ) (e : U64) (base acc : koala_bear.quintic.Quintic),
      e.val < n → Canon5 base → Canon5 acc →
      ∃ z, koala_bear.quintic.Quintic.pow_loop e base acc = .ok z ∧ Canon5 z ∧
        absF5 z = absF5 acc * absF5 base ^ e.val := by
    intro n
    induction n with
    | zero => intro e _ _ h; omega
    | succ n ih =>
      intro e base acc he hbase hacc
      rw [pow_loop_step]
      unfold koala_bear.quintic.Quintic.pow_loop.body
      by_cases h0 : e > 0#u64
      · have he0 : e.val > 0 := h0
        simp only [h0, ↓reduceIte, lift, bind_ok]
        let e1 := Std.U64.wrapping_shr e 1#u32
        have hshr_val : e1.val = e.val / 2 := by
          change (e.bv >>> (1 % 64)).toNat = e.bv.toNat / 2
          rw [BitVec.toNat_ushiftRight]
          exact Nat.shiftRight_eq_div_pow e.bv.toNat 1
        have hlt_shr : e1.val < n := by rw [hshr_val]; omega
        have hbit : (e &&& 1#u64).val = e.val % 2 := by
          rw [UScalar.val_and, UScalar.ofNatCore_val_eq]
          exact Nat.and_one_is_mod e.val
        have step_acc : ∃ acc1,
            (if (e &&& 1#u64) = 1#u64 then koala_bear.quintic.Quintic.mul acc base else .ok acc) = .ok acc1 ∧
            Canon5 acc1 ∧ absF5 acc1 = absF5 acc * absF5 base ^ (e.val % 2) := by
          by_cases hb : (e &&& 1#u64) = 1#u64
          · have hm : e.val % 2 = 1 := by rw [← hbit, hb]; rfl
            obtain ⟨a1, ha1, ca1, va1⟩ := mul_correct acc base hacc hbase
            exact ⟨a1, by simp [hb, ha1], ca1, by rw [hm, pow_one, va1]⟩
          · have hm : e.val % 2 = 0 := by
              have hle : e.val % 2 < 2 := Nat.mod_lt _ (by decide)
              have hne : e.val % 2 ≠ 1 := fun h => hb (UScalar.eq_of_val_eq (by rw [hbit, h]; rfl))
              omega
            exact ⟨acc, by simp [hb], hacc, by rw [hm, pow_zero, mul_one]⟩
        obtain ⟨acc1, hacc1_eq, cacc1, vacc1⟩ := step_acc
        rw [hacc1_eq]
        simp only [bind_ok]
        by_cases hgt : e1 > 0#u64
        · obtain ⟨b1, hb1, cb1, vb1⟩ := square_correct base hbase
          obtain ⟨z, hz, cz, vz⟩ := ih e1 b1 acc1 hlt_shr cb1 cacc1
          refine ⟨z, ?_, cz, ?_⟩
          · simp only [show (Std.U64.wrapping_shr e 1#u32 > 0#u64) from hgt, ↓reduceIte, hb1, bind_ok]
            exact hz
          · rw [vz, vacc1, vb1, ← sq, ← pow_mul, mul_assoc, ← pow_add, hshr_val]
            congr 2; omega
        · have heq0 : e1.val = 0 := by
            change ¬ (e1.val > 0) at hgt; omega
          obtain ⟨z, hz, cz, vz⟩ := ih e1 base acc1 hlt_shr hbase cacc1
          refine ⟨z, ?_, cz, ?_⟩
          · simp only [show ¬(Std.U64.wrapping_shr e 1#u32 > 0#u64) from hgt, ↓reduceIte, bind_ok]
            exact hz
          · rw [vz, vacc1, heq0, pow_zero, mul_one]
            have : e.val = e.val % 2 := by rw [hshr_val] at heq0; omega
            rw [← this]
      · have he0 : e.val = 0 := by change ¬ (e.val > 0) at h0; omega
        simp only [h0, ↓reduceIte, bind_ok]
        exact ⟨acc, rfl, hacc, by rw [he0, pow_zero, mul_one]⟩
  unfold koala_bear.quintic.Quintic.pow
  obtain ⟨z, hz, cz, vz⟩ := hloop (exp.val + 1) exp x koala_bear.quintic.Quintic.ONE (by omega) hx one_correct.1
  exact ⟨z, hz, cz, by rw [vz, one_correct.2, one_mul]⟩


/-! ## Frobenius maps and Itoh-Tsujii inversion -/

abbrev FrobMat := Array (Array U64 5#usize) 4#usize

def FrobMatCanon (mat : FrobMat) : Prop :=
  ∀ r < 4, ∀ c < 5, (q5Limb (mat.val.getD r default) c).val < p

noncomputable def frobRowVal (mat : FrobMat) (r : ℕ) : F5 :=
  evalWide5 (mat.val.getD r default)

private theorem mat_idx_ok (mat : FrobMat) (k : Usize) (hk : k.val < 4) :
    Array.index_usize mat k = .ok (mat.val.getD k.val default) := by
  have hl : k.val < mat.val.length := by rw [mat.property]; exact hk
  simp [Array.index_usize, List.getElem?_eq_getElem hl, List.getD_eq_getElem _ _ hl]

theorem frob_apply_correct (a : koala_bear.quintic.Quintic) (mat : FrobMat)
    (ha : Canon5 a) (hm : FrobMatCanon mat) :
    ∃ r, koala_bear.quintic.frob_apply a mat = .ok r ∧ Canon5 r ∧
      absF5 r = algebraMap F F5 ((q5Limb a 0).val : F) +
        algebraMap F F5 ((q5Limb a 1).val : F) * frobRowVal mat 0 +
        algebraMap F F5 ((q5Limb a 2).val : F) * frobRowVal mat 1 +
        algebraMap F F5 ((q5Limb a 3).val : F) * frobRowVal mat 2 +
        algebraMap F F5 ((q5Limb a 4).val : F) * frobRowVal mat 3 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := ha
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  have mlt : ∀ r < 4, ∀ c < 5, (q5Limb (mat.val.getD r default) c).val < p := hm
  obtain ⟨r0, er0, cr0, vr0⟩ := fits_red1 (fits_add (fits_add (fits_add (fits_add
      (fits_cast a0)
      (fits_mul (fits_cast a1) (fits_u64_lt (mlt 0 (by decide) 0 (by decide))) P2) (by decide))
      (fits_mul (fits_cast a2) (fits_u64_lt (mlt 1 (by decide) 0 (by decide))) P2) (by decide))
      (fits_mul (fits_cast a3) (fits_u64_lt (mlt 2 (by decide) 0 (by decide))) P2) (by decide))
      (fits_mul (fits_cast a4) (fits_u64_lt (mlt 3 (by decide) 0 (by decide))) P2) (by decide))
  have colStep : ∀ c (hc : c < 5),
      ∃ rc : U32,
        koala_bear.quintic.red1
          (core.num.U64.wrapping_add
            (core.num.U64.wrapping_add
              (core.num.U64.wrapping_add
                (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb a 1)) (q5Limb (mat.val.getD 0 default) c))
                (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb a 2)) (q5Limb (mat.val.getD 1 default) c)))
              (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb a 3)) (q5Limb (mat.val.getD 2 default) c)))
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb a 4)) (q5Limb (mat.val.getD 3 default) c))) = .ok rc ∧
        rc.val < p ∧
        (rc.val : F) =
          ((q5Limb a 1).val : F) * ((q5Limb (mat.val.getD 0 default) c).val : F) +
          ((q5Limb a 2).val : F) * ((q5Limb (mat.val.getD 1 default) c).val : F) +
          ((q5Limb a 3).val : F) * ((q5Limb (mat.val.getD 2 default) c).val : F) +
          ((q5Limb a 4).val : F) * ((q5Limb (mat.val.getD 3 default) c).val : F) := fun c hc =>
    fits_red1 (fits_add (fits_add (fits_add
      (fits_mul (fits_cast a1) (fits_u64_lt (mlt 0 (by decide) c hc)) P2)
      (fits_mul (fits_cast a2) (fits_u64_lt (mlt 1 (by decide) c hc)) P2) (by decide))
      (fits_mul (fits_cast a3) (fits_u64_lt (mlt 2 (by decide) c hc)) P2) (by decide))
      (fits_mul (fits_cast a4) (fits_u64_lt (mlt 3 (by decide) c hc)) P2) (by decide))
  obtain ⟨r1, er1, cr1, vr1⟩ := colStep 1 (by decide)
  obtain ⟨r2, er2, cr2, vr2⟩ := colStep 2 (by decide)
  obtain ⟨r3, er3, cr3, vr3⟩ := colStep 3 (by decide)
  obtain ⟨r4, er4, cr4, vr4⟩ := colStep 4 (by decide)
  refine ⟨five r0 r1 r2 r3 r4, ?_, ⟨cr0, cr1, cr2, cr3, cr4⟩, ?_⟩
  · unfold koala_bear.quintic.frob_apply
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      mat_idx_ok mat 0#usize (by decide), mat_idx_ok mat 1#usize (by decide),
      mat_idx_ok mat 2#usize (by decide), mat_idx_ok mat 3#usize (by decide),
      UScalar.ofNatCore_val_eq, lift, bind_ok, er0, er1, er2, er3, er4]
    rfl
  · rw [abs_five, vr0, vr1, vr2, vr3, vr4]
    simp only [frobRowVal, evalWide5, eval5, map_add, map_mul]
    ring

private theorem vec5_eq_eval5 (v : Vec5) :
    vec5Val xF5 v = eval5 (v.a : F) (v.b : F) (v.c : F) (v.d : F) (v.e : F) := by
  simp only [vec5Val, eval5, map_natCast]

private theorem frob1_canon : FrobMatCanon koala_bear.quintic.FROB1 := by
  intro r hr c hc
  unfold koala_bear.quintic.FROB1 q5Limb
  interval_cases r <;> interval_cases c <;> decide

private theorem frob2_canon : FrobMatCanon koala_bear.quintic.FROB2 := by
  intro r hr c hc
  unfold koala_bear.quintic.FROB2 q5Limb
  interval_cases r <;> interval_cases c <;> decide

private theorem frob1_rows :
    frobRowVal koala_bear.quintic.FROB1 0 = xF5 ^ p ∧
    frobRowVal koala_bear.quintic.FROB1 1 = (xF5 ^ 2) ^ p ∧
    frobRowVal koala_bear.quintic.FROB1 2 = (xF5 ^ 3) ^ p ∧
    frobRowVal koala_bear.quintic.FROB1 3 = (xF5 ^ 4) ^ p := by
  obtain ⟨h0, h1, h2, h3, _, _, _, _⟩ := rootPowers xF5 root5
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, vec5_eq_eval5]; unfold frobRowVal evalWide5 koala_bear.quintic.FROB1 q5Limb
    simp only [Array.make_val, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, UScalar.ofNatCore_val_eq]
  · rw [h1, vec5_eq_eval5]; unfold frobRowVal evalWide5 koala_bear.quintic.FROB1 q5Limb
    simp only [Array.make_val, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, UScalar.ofNatCore_val_eq]
  · rw [h2, vec5_eq_eval5]; unfold frobRowVal evalWide5 koala_bear.quintic.FROB1 q5Limb
    simp only [Array.make_val, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, UScalar.ofNatCore_val_eq]
  · rw [h3, vec5_eq_eval5]; unfold frobRowVal evalWide5 koala_bear.quintic.FROB1 q5Limb
    simp only [Array.make_val, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, UScalar.ofNatCore_val_eq]

private theorem frob2_rows :
    frobRowVal koala_bear.quintic.FROB2 0 = xF5 ^ (p ^ 2) ∧
    frobRowVal koala_bear.quintic.FROB2 1 = (xF5 ^ 2) ^ (p ^ 2) ∧
    frobRowVal koala_bear.quintic.FROB2 2 = (xF5 ^ 3) ^ (p ^ 2) ∧
    frobRowVal koala_bear.quintic.FROB2 3 = (xF5 ^ 4) ^ (p ^ 2) := by
  obtain ⟨_, _, _, _, h0, h1, h2, h3⟩ := rootPowers xF5 root5
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, vec5_eq_eval5]; unfold frobRowVal evalWide5 koala_bear.quintic.FROB2 q5Limb
    simp only [Array.make_val, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, UScalar.ofNatCore_val_eq]
  · rw [h1, vec5_eq_eval5]; unfold frobRowVal evalWide5 koala_bear.quintic.FROB2 q5Limb
    simp only [Array.make_val, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, UScalar.ofNatCore_val_eq]
  · rw [h2, vec5_eq_eval5]; unfold frobRowVal evalWide5 koala_bear.quintic.FROB2 q5Limb
    simp only [Array.make_val, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, UScalar.ofNatCore_val_eq]
  · rw [h3, vec5_eq_eval5]; unfold frobRowVal evalWide5 koala_bear.quintic.FROB2 q5Limb
    simp only [Array.make_val, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, UScalar.ofNatCore_val_eq]

private theorem eval5_pow_p (a b c d e : F) :
    (eval5 a b c d e) ^ p =
      algebraMap F F5 a + algebraMap F F5 b * xF5 ^ p + algebraMap F F5 c * (xF5 ^ 2) ^ p +
      algebraMap F F5 d * (xF5 ^ 3) ^ p + algebraMap F F5 e * (xF5 ^ 4) ^ p := by
  haveI : Fact (Nat.Prime p) := ⟨pKB_prime⟩
  have hf : ∀ t : F, (algebraMap F F5 t) ^ p = algebraMap F F5 t := fun t => by
    rw [← map_pow, ZMod.pow_card]
  simp only [eval5, add_pow_char, mul_pow, hf]

private theorem eval5_pow_p2 (a b c d e : F) :
    (eval5 a b c d e) ^ (p ^ 2) =
      algebraMap F F5 a + algebraMap F F5 b * xF5 ^ (p ^ 2) + algebraMap F F5 c * (xF5 ^ 2) ^ (p ^ 2) +
      algebraMap F F5 d * (xF5 ^ 3) ^ (p ^ 2) + algebraMap F F5 e * (xF5 ^ 4) ^ (p ^ 2) := by
  haveI : Fact (Nat.Prime p) := ⟨pKB_prime⟩
  have hf : ∀ t : F, (algebraMap F F5 t) ^ p = algebraMap F F5 t := fun t => by
    rw [← map_pow, ZMod.pow_card]
  rw [sq, pow_mul, eval5_pow_p]
  simp only [add_pow_char, mul_pow, hf, ← pow_mul, mul_assoc, ← sq]

theorem frob1_correct (a : koala_bear.quintic.Quintic) (ha : Canon5 a) :
    ∃ r, koala_bear.quintic.frob_apply a koala_bear.quintic.FROB1 = .ok r ∧ Canon5 r ∧
      absF5 r = absF5 a ^ p := by
  obtain ⟨r, er, cr, vr⟩ := frob_apply_correct a koala_bear.quintic.FROB1 ha frob1_canon
  obtain ⟨r0, r1, r2, r3⟩ := frob1_rows
  refine ⟨r, er, cr, ?_⟩
  rw [vr, r0, r1, r2, r3, absF5, eval5_pow_p]

theorem frob2_correct (a : koala_bear.quintic.Quintic) (ha : Canon5 a) :
    ∃ r, koala_bear.quintic.frob_apply a koala_bear.quintic.FROB2 = .ok r ∧ Canon5 r ∧
      absF5 r = absF5 a ^ (p ^ 2) := by
  obtain ⟨r, er, cr, vr⟩ := frob_apply_correct a koala_bear.quintic.FROB2 ha frob2_canon
  obtain ⟨r0, r1, r2, r3⟩ := frob2_rows
  refine ⟨r, er, cr, ?_⟩
  rw [vr, r0, r1, r2, r3, absF5, eval5_pow_p2]

theorem frobenius_correct (x : koala_bear.quintic.Quintic) (hx : Canon5 x) :
    ∃ z, koala_bear.quintic.Quintic.frobenius x = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x ^ p := by
  unfold koala_bear.quintic.Quintic.frobenius
  exact frob1_correct x hx

theorem frobenius2_correct (x : koala_bear.quintic.Quintic) (hx : Canon5 x) :
    ∃ z, koala_bear.quintic.Quintic.frobenius2 x = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x ^ (p ^ 2) := by
  unfold koala_bear.quintic.Quintic.frobenius2
  exact frob2_correct x hx

instance instFiniteF5 : Finite F5 :=
  Nat.finite_of_card_ne_zero (by rw [card_f5]; exact pow_ne_zero 5 pKB_prime.ne_zero)

private theorem fixed_by_frob_mem_base {y : F5} (hy : y ^ p = y) :
    ∃ c : F, y = algebraMap F F5 c := by
  let _ := Fintype.ofFinite F5
  have hp_card : (Finset.univ.image (algebraMap F F5)).card = p := by
    rw [Finset.card_image_of_injective _ (algebraMap F F5).injective, Finset.card_univ, ZMod.card]
  let poly : F5[X] := X ^ p - X
  have hpoly_ne : poly ≠ 0 := by
    intro h0
    have hdeg : poly.natDegree = p := by
      rw [show poly = X ^ p - X from rfl, natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow p
      · rw [natDegree_X, natDegree_X_pow]; decide
    simpa [h0] using hdeg
  have hdeg_le : poly.natDegree ≤ p := by
    rw [show poly = X ^ p - X from rfl, natDegree_sub_eq_left_of_natDegree_lt]
    · rw [natDegree_X_pow]
    · rw [natDegree_X, natDegree_X_pow]; decide
  have hsub : Finset.univ.image (algebraMap F F5) ⊆ poly.roots.toFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨c, _, rfl⟩ := hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
    simp only [poly, eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
  have hroots_card : poly.roots.toFinset.card ≤ p :=
    le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' poly) hdeg_le)
  have heq_set : Finset.univ.image (algebraMap F F5) = poly.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hy_mem : y ∈ poly.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
    simp only [poly, eval_sub, eval_pow, eval_X, hy, sub_self]
  rw [← heq_set, Finset.mem_image] at hy_mem
  obtain ⟨c, _, hc⟩ := hy_mem
  exact ⟨c, hc.symm⟩

theorem inv_f_correct (x : koala_bear.quintic.Quintic) (hx : Canon5 x) :
    (absF5 x = 0 → koala_bear.quintic.inv_f x = .ok none) ∧
    (absF5 x ≠ 0 → ∃ y, koala_bear.quintic.inv_f x = .ok (some y) ∧ Canon5 y ∧
      absF5 x * absF5 y = 1) := by
  obtain ⟨t1, ht1, ct1, vt1⟩ := frob1_correct x hx
  obtain ⟨a, ha, ca, va⟩ := mul_correct x t1 hx ct1
  obtain ⟨b, hb, cb, vb⟩ := frob1_correct a ca
  obtain ⟨c, hc, cc, vc⟩ := frob2_correct b cb
  obtain ⟨adj, hadj, cadj, vadj⟩ := mul_correct b c cb cc
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  have ⟨j0, j1, j2, j3, j4⟩ := cadj
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  have fc5 := fits_rem (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x1) (fits_cast j4) P2)
      (fits_mul (fits_cast x2) (fits_cast j3) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast j2) P2) (by decide))
      (fits_mul (fits_cast x4) (fits_cast j1) P2) (by decide))
  have fc8 := fits_rem (fits_mul (fits_cast x4) (fits_cast j4) P2)
  obtain ⟨norm, enorm, cnorm, vnorm⟩ := fits_red1
    (fits_sub_lt_p (fits_add (fits_mul (fits_cast x0) (fits_cast j0) P2) fc5 (by decide)) fc8 (by decide))
  have hadj_pow : absF5 adj = absF5 x ^ (p + p ^ 2 + p ^ 3 + p ^ 4) := by
    rw [vadj, vc, vb, va, vt1]
    simp only [mul_pow, ← pow_mul, ← pow_add]
    congr 1
  have hnorm_prod : absF5 x * absF5 adj = algebraMap F F5 (norm.val : F) := by
    have hfix : (absF5 x * absF5 adj) ^ p = absF5 x * absF5 adj := by
      have _ := Fintype.ofFinite F5
      have hcard : Fintype.card F5 = p ^ 5 := by rw [← Nat.card_eq_fintype_card, card_f5]
      have hxp5 : absF5 x ^ (p ^ 5) = absF5 x := by rw [← hcard]; exact FiniteField.pow_card _
      rw [hadj_pow, ← pow_succ', ← pow_mul]
      have hexp : (p + p ^ 2 + p ^ 3 + p ^ 4 + 1) * p = p ^ 5 + (p + p ^ 2 + p ^ 3 + p ^ 4) := by ring
      rw [hexp, pow_add, hxp5, ← pow_succ']
    obtain ⟨n0, hn0⟩ := fixed_by_frob_mem_base hfix
    have heq : eval5
        (((q5Limb x 0).val : F) * ((q5Limb adj 0).val : F) +
          (((q5Limb x 1).val : F) * ((q5Limb adj 4).val : F) + ((q5Limb x 2).val : F) * ((q5Limb adj 3).val : F) +
            ((q5Limb x 3).val : F) * ((q5Limb adj 2).val : F) + ((q5Limb x 4).val : F) * ((q5Limb adj 1).val : F)) -
          ((q5Limb x 4).val : F) * ((q5Limb adj 4).val : F))
        (((q5Limb x 0).val : F) * ((q5Limb adj 1).val : F) + ((q5Limb x 1).val : F) * ((q5Limb adj 0).val : F) +
          (((q5Limb x 2).val : F) * ((q5Limb adj 4).val : F) + ((q5Limb x 3).val : F) * ((q5Limb adj 3).val : F) +
            ((q5Limb x 4).val : F) * ((q5Limb adj 2).val : F)))
        (((q5Limb x 0).val : F) * ((q5Limb adj 2).val : F) + ((q5Limb x 1).val : F) * ((q5Limb adj 1).val : F) +
          ((q5Limb x 2).val : F) * ((q5Limb adj 0).val : F) +
          (((q5Limb x 3).val : F) * ((q5Limb adj 4).val : F) + ((q5Limb x 4).val : F) * ((q5Limb adj 3).val : F)) +
          ((q5Limb x 4).val : F) * ((q5Limb adj 4).val : F) -
          (((q5Limb x 1).val : F) * ((q5Limb adj 4).val : F) + ((q5Limb x 2).val : F) * ((q5Limb adj 3).val : F) +
            ((q5Limb x 3).val : F) * ((q5Limb adj 2).val : F) + ((q5Limb x 4).val : F) * ((q5Limb adj 1).val : F)))
        (((q5Limb x 0).val : F) * ((q5Limb adj 3).val : F) + ((q5Limb x 1).val : F) * ((q5Limb adj 2).val : F) +
          ((q5Limb x 2).val : F) * ((q5Limb adj 1).val : F) + ((q5Limb x 3).val : F) * ((q5Limb adj 0).val : F) +
          ((q5Limb x 4).val : F) * ((q5Limb adj 4).val : F) -
          (((q5Limb x 2).val : F) * ((q5Limb adj 4).val : F) + ((q5Limb x 3).val : F) * ((q5Limb adj 3).val : F) +
            ((q5Limb x 4).val : F) * ((q5Limb adj 2).val : F)))
        (((q5Limb x 0).val : F) * ((q5Limb adj 4).val : F) + ((q5Limb x 1).val : F) * ((q5Limb adj 3).val : F) +
          ((q5Limb x 2).val : F) * ((q5Limb adj 2).val : F) + ((q5Limb x 3).val : F) * ((q5Limb adj 1).val : F) +
          ((q5Limb x 4).val : F) * ((q5Limb adj 0).val : F) -
          (((q5Limb x 3).val : F) * ((q5Limb adj 4).val : F) + ((q5Limb x 4).val : F) * ((q5Limb adj 3).val : F))) =
        eval5 n0 0 0 0 0 := by
      rw [eval5_mul]; simpa [absF5, eval5] using hn0
    obtain ⟨e0, _, _, _, _⟩ := eval5_inj heq
    rw [hn0, ← e0, vnorm]
  have heval : koala_bear.quintic.inv_f x =
      (do let o ← koala_bear.KoalaBear.try_inv norm
          match o with
          | none => ok none
          | some v => let q ← koala_bear.quintic.Quintic.mul_base adj v; ok (some q)) := by
    unfold koala_bear.quintic.inv_f
    simp only [ht1, ha, hb, hc, hadj, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      lift, remPQ, bind_ok]
    rw [enorm, bind_ok]
    rfl
  obtain ⟨hinv0, hinv1⟩ := KoalaBear.try_inv_correct norm cnorm
  constructor
  · intro hx0
    have hn0 : (norm.val : F) = 0 := by
      apply (algebraMap F F5).injective
      rw [map_zero, ← hnorm_prod, hx0, zero_mul]
    have hnv : norm.val = 0 :=
      Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff norm.val p).mp hn0) cnorm
    rw [heval, hinv0 hnv]; simp only [bind_ok]
  · intro hxne
    have hne_prod : absF5 x * absF5 adj ≠ 0 := by
      rw [hadj_pow, ← pow_succ']
      exact pow_ne_zero _ hxne
    have hnv : norm.val ≠ 0 := by
      intro h0; apply hne_prod; rw [hnorm_prod, h0, Nat.cast_zero, map_zero]
    obtain ⟨ni, hni, cni, vni, _⟩ := hinv1 hnv
    obtain ⟨y, hy, cy, vy⟩ := mul_base_correct adj ni cadj cni
    refine ⟨y, ?_, cy, ?_⟩
    · rw [heval, hni]; simp only [bind_ok, hy]
    · rw [vy, ← mul_assoc, hnorm_prod, ← map_mul, vni, map_one]

theorem try_inv_correct (x : koala_bear.quintic.Quintic) (hx : Canon5 x) :
    (absF5 x = 0 → koala_bear.quintic.Quintic.try_inv x = .ok none) ∧
    (absF5 x ≠ 0 → ∃ y, koala_bear.quintic.Quintic.try_inv x = .ok (some y) ∧ Canon5 y ∧
      absF5 x * absF5 y = 1) := by
  unfold koala_bear.quintic.Quintic.try_inv
  exact inv_f_correct x hx


/-! ## `Prepared`, `pack_base4`, `DenseDot`, `ScalarDot`, and sum-of-products -/

instance : Inhabited koala_bear.quintic.Prepared :=
  ⟨⟨koala_bear.quintic.Quintic.ZERO, 0#u32, 0#u32, 0#u32, 0#u32⟩⟩

def PreparedInv (b : koala_bear.quintic.Prepared) : Prop :=
  Canon5 b.value ∧
  b.d0.val < p ∧ b.d1.val < p ∧ b.d2.val < p ∧ b.d3.val < p ∧
  (b.d0.val : F) = ((q5Limb b.value 0).val : F) - ((q5Limb b.value 3).val : F) ∧
  (b.d1.val : F) = ((q5Limb b.value 1).val : F) - ((q5Limb b.value 4).val : F) ∧
  (b.d2.val : F) = ((q5Limb b.value 4).val : F) - ((q5Limb b.value 2).val : F) ∧
  (b.d3.val : F) = ((q5Limb b.value 3).val : F) - (b.d1.val : F)

theorem prepared_new_correct (y : koala_bear.quintic.Quintic) (hy : Canon5 y) :
    ∃ b, koala_bear.quintic.Prepared.new y = .ok b ∧ b.value = y ∧ PreparedInv b := by
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  obtain ⟨d0, ed0, cd0, vd0⟩ := fits_red1 (fits_sub_lt_p (fits_cast y0) (fits_cast y3) (by decide))
  obtain ⟨d1, ed1, cd1, vd1⟩ := fits_red1 (fits_sub_lt_p (fits_cast y1) (fits_cast y4) (by decide))
  obtain ⟨d2, ed2, cd2, vd2⟩ := fits_red1 (fits_sub_lt_p (fits_cast y4) (fits_cast y2) (by decide))
  obtain ⟨d3, ed3, cd3, vd3⟩ := fits_red1 (fits_sub_lt_p (fits_cast y3) (fits_cast cd1) (by decide))
  refine ⟨⟨y, d0, d1, d2, d3⟩, ?_, rfl, ⟨y0, y1, y2, y3, y4⟩, cd0, cd1, cd2, cd3, vd0, vd1, vd2, vd3⟩
  unfold koala_bear.quintic.Prepared.new
  simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok, ed0, ed1, ed2, ed3]

theorem prepared_mul_correct (b : koala_bear.quintic.Prepared) (x : koala_bear.quintic.Quintic)
    (hb : PreparedInv b) (hx : Canon5 x) :
    ∃ z, koala_bear.quintic.Prepared.mul b x = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 b.value * absF5 x := by
  obtain ⟨⟨b0, b1, b2, b3, b4⟩, cd0, cd1, cd2, cd3, vd0, vd1, vd2, vd3⟩ := hb
  obtain ⟨a0, a1, a2, a3, a4⟩ := hx
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  have rowStep : ∀ {u0 u1 u2 u3 u4 : U32}, u0.val < p → u1.val < p → u2.val < p → u3.val < p → u4.val < p →
      ∃ r : U32,
        koala_bear.quintic.red1
          (core.num.U64.wrapping_add
            (umod
              (core.num.U64.wrapping_add
                (core.num.U64.wrapping_add
                  (core.num.U64.wrapping_add
                    (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 0)) (UScalar.cast .U64 u0))
                    (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 1)) (UScalar.cast .U64 u1)))
                  (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 2)) (UScalar.cast .U64 u2)))
                (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 3)) (UScalar.cast .U64 u3)))
              koala_bear.quintic.P_U64)
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 u4))) = .ok r ∧
        r.val < p ∧
        (r.val : F) = ((q5Limb x 0).val : F) * (u0.val : F) + ((q5Limb x 1).val : F) * (u1.val : F) +
          ((q5Limb x 2).val : F) * (u2.val : F) + ((q5Limb x 3).val : F) * (u3.val : F) +
          ((q5Limb x 4).val : F) * (u4.val : F) := by
    intro u0 u1 u2 u3 u4 h0 h1 h2 h3 h4
    exact fits_red1 (fits_add
      (fits_rem (fits_add (fits_add (fits_add
        (fits_mul (fits_cast a0) (fits_cast h0) P2)
        (fits_mul (fits_cast a1) (fits_cast h1) P2) (by decide))
        (fits_mul (fits_cast a2) (fits_cast h2) P2) (by decide))
        (fits_mul (fits_cast a3) (fits_cast h3) P2) (by decide)))
      (fits_mul (fits_cast a4) (fits_cast h4) P2) (by decide))
  obtain ⟨r0, er0, cr0, vr0⟩ := rowStep b0 b4 b3 b2 cd1
  obtain ⟨r1, er1, cr1, vr1⟩ := rowStep b1 b0 b4 b3 b2
  obtain ⟨r2, er2, cr2, vr2⟩ := rowStep b2 cd1 cd0 cd2 cd3
  obtain ⟨r3, er3, cr3, vr3⟩ := rowStep b3 b2 cd1 cd0 cd2
  obtain ⟨r4, er4, cr4, vr4⟩ := rowStep b4 b3 b2 cd1 cd0
  refine ⟨five r0 r1 r2 r3 r4, ?_, ⟨cr0, cr1, cr2, cr3, cr4⟩, ?_⟩
  · unfold koala_bear.quintic.Prepared.mul
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, remPQ, bind_ok,
      er0, er1, er2, er3, er4]
    rfl
  · rw [abs_five, vr0, vr1, vr2, vr3, vr4, vd3, vd0, vd1, vd2, mul_comm, absF5, absF5, ← eval5_mul]
    congr 1 <;> ring

theorem prepared_mul_add_correct (b : koala_bear.quintic.Prepared) (x w : koala_bear.quintic.Quintic)
    (hb : PreparedInv b) (hx : Canon5 x) (hw : Canon5 w) :
    ∃ z, koala_bear.quintic.Prepared.mul_add b x w = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 b.value * absF5 x + absF5 w := by
  obtain ⟨⟨b0, b1, b2, b3, b4⟩, cd0, cd1, cd2, cd3, vd0, vd1, vd2, vd3⟩ := hb
  obtain ⟨a0, a1, a2, a3, a4⟩ := hx
  obtain ⟨w0, w1, w2, w3, w4⟩ := hw
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  have rowStep : ∀ {u0 u1 u2 u3 u4 wi : U32},
      u0.val < p → u1.val < p → u2.val < p → u3.val < p → u4.val < p → wi.val < p →
      ∃ r : U32,
        koala_bear.quintic.red1
          (core.num.U64.wrapping_add
            (core.num.U64.wrapping_add
              (umod
                (core.num.U64.wrapping_add
                  (core.num.U64.wrapping_add
                    (core.num.U64.wrapping_add
                      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 0)) (UScalar.cast .U64 u0))
                      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 1)) (UScalar.cast .U64 u1)))
                    (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 2)) (UScalar.cast .U64 u2)))
                  (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 3)) (UScalar.cast .U64 u3)))
                koala_bear.quintic.P_U64)
              (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 u4)))
            (UScalar.cast .U64 wi)) = .ok r ∧
        r.val < p ∧
        (r.val : F) = ((q5Limb x 0).val : F) * (u0.val : F) + ((q5Limb x 1).val : F) * (u1.val : F) +
          ((q5Limb x 2).val : F) * (u2.val : F) + ((q5Limb x 3).val : F) * (u3.val : F) +
          ((q5Limb x 4).val : F) * (u4.val : F) + (wi.val : F) := by
    intro u0 u1 u2 u3 u4 wi h0 h1 h2 h3 h4 hwi
    exact fits_red1 (fits_add (fits_add
      (fits_rem (fits_add (fits_add (fits_add
        (fits_mul (fits_cast a0) (fits_cast h0) P2)
        (fits_mul (fits_cast a1) (fits_cast h1) P2) (by decide))
        (fits_mul (fits_cast a2) (fits_cast h2) P2) (by decide))
        (fits_mul (fits_cast a3) (fits_cast h3) P2) (by decide)))
      (fits_mul (fits_cast a4) (fits_cast h4) P2) (by decide))
      (fits_cast hwi) (by decide))
  obtain ⟨r0, er0, cr0, vr0⟩ := rowStep b0 b4 b3 b2 cd1 w0
  obtain ⟨r1, er1, cr1, vr1⟩ := rowStep b1 b0 b4 b3 b2 w1
  obtain ⟨r2, er2, cr2, vr2⟩ := rowStep b2 cd1 cd0 cd2 cd3 w2
  obtain ⟨r3, er3, cr3, vr3⟩ := rowStep b3 b2 cd1 cd0 cd2 w3
  obtain ⟨r4, er4, cr4, vr4⟩ := rowStep b4 b3 b2 cd1 cd0 w4
  refine ⟨five r0 r1 r2 r3 r4, ?_, ⟨cr0, cr1, cr2, cr3, cr4⟩, ?_⟩
  · unfold koala_bear.quintic.Prepared.mul_add
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, remPQ, bind_ok,
      er0, er1, er2, er3, er4]
    rfl
  · rw [abs_five, vr0, vr1, vr2, vr3, vr4, vd3, vd0, vd1, vd2, mul_comm (absF5 b.value),
      absF5, absF5, absF5, ← eval5_mul, ← eval5_add]
    congr 1 <;> ring

private theorem pack_P2_ok : koala_bear.quintic.pack_base4.P2 = .ok (4261412866#u64) := by
  unfold koala_bear.quintic.pack_base4.P2 koala_bear.quintic.P_U64; rfl

private theorem pack_P3_ok : koala_bear.quintic.pack_base4.P3 = .ok (6392119299#u64) := by
  unfold koala_bear.quintic.pack_base4.P3 koala_bear.quintic.P_U64; rfl

theorem pack_base4_correct (u : Slice koala_bear.quintic.Quintic)
    (hlen : 4 ≤ u.val.length)
    (hu : ∀ i < 4, Canon5 (u.val.getD i default)) :
    ∃ z, koala_bear.quintic.pack_base4 u = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 (u.val.getD 0 default) +
        absF5 (u.val.getD 1 default) * xF5 +
        absF5 (u.val.getD 2 default) * xF5 ^ 2 +
        absF5 (u.val.getD 3 default) * xF5 ^ 3 := by
  have h0 := hu 0 (by decide)
  have h1 := hu 1 (by decide)
  have h2 := hu 2 (by decide)
  have h3 := hu 3 (by decide)
  obtain ⟨a0, a1, a2, a3, a4⟩ := h0
  obtain ⟨b0, b1, b2, b3, b4⟩ := h1
  obtain ⟨c0, c1, c2, c3, c4⟩ := h2
  obtain ⟨d0, d1, d2, d3, d4⟩ := h3
  have ft0 := fits_add (fits_add (fits_cast b4) (fits_cast c3) (by decide)) (fits_cast d2) (by decide)
  have ft1 := fits_add (fits_cast c4) (fits_cast d3) (by decide)
  have ft2 := fits_cast d4
  obtain ⟨r0, er0, cr0, vr0⟩ := fits_red1 (fits_add (fits_cast a0) ft0 (by decide))
  obtain ⟨r1, er1, cr1, vr1⟩ := fits_red1 (fits_add (fits_add (fits_cast a1) (fits_cast b0) (by decide)) ft1 (by decide))
  obtain ⟨r2, er2, cr2, vr2⟩ := fits_red1 (fits_sub_const
    (fits_add (fits_add (fits_add (fits_cast a2) (fits_cast b1) (by decide)) (fits_cast c0) (by decide)) ft2 (by decide))
    ft0 (kU := 6392119299#u64) (k := 3) (by decide) (by decide) (by decide))
  obtain ⟨r3, er3, cr3, vr3⟩ := fits_red1 (fits_sub_const
    (fits_add (fits_add (fits_add (fits_cast a3) (fits_cast b2) (by decide)) (fits_cast c1) (by decide)) (fits_cast d0) (by decide))
    ft1 (kU := 4261412866#u64) (k := 2) (by decide) (by decide) (by decide))
  obtain ⟨r4, er4, cr4, vr4⟩ := fits_red1 (fits_sub_lt_p
    (fits_add (fits_add (fits_add (fits_cast a4) (fits_cast b3) (by decide)) (fits_cast c2) (by decide)) (fits_cast d1) (by decide))
    ft2 (by decide))
  have hs0 : Slice.index_usize u 0#usize = .ok (u.val.getD 0 default) := by
    simp [Slice.index_usize, List.getElem?_eq_getElem (by omega : 0 < u.val.length),
      List.getD_eq_getElem _ _ (by omega : 0 < u.val.length)]
  have hs1 : Slice.index_usize u 1#usize = .ok (u.val.getD 1 default) := by
    simp [Slice.index_usize, List.getElem?_eq_getElem (by omega : 1 < u.val.length),
      List.getD_eq_getElem _ _ (by omega : 1 < u.val.length)]
  have hs2 : Slice.index_usize u 2#usize = .ok (u.val.getD 2 default) := by
    simp [Slice.index_usize, List.getElem?_eq_getElem (by omega : 2 < u.val.length),
      List.getD_eq_getElem _ _ (by omega : 2 < u.val.length)]
  have hs3 : Slice.index_usize u 3#usize = .ok (u.val.getD 3 default) := by
    simp [Slice.index_usize, List.getElem?_eq_getElem (by omega : 3 < u.val.length),
      List.getD_eq_getElem _ _ (by omega : 3 < u.val.length)]
  refine ⟨five r0 r1 r2 r3 r4, ?_, ⟨cr0, cr1, cr2, cr3, cr4⟩, ?_⟩
  · unfold koala_bear.quintic.pack_base4
    simp only [hs0, hs1, hs2, hs3, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      pack_P2_ok, pack_P3_ok, lift, bind_ok, er0, er1, er2, er3, er4]
    rfl
  · rw [abs_five, vr0, vr1, vr2, vr3, vr4]
    simp only [absF5, eval5, map_add, map_sub]
    have hr5 : xF5 ^ 5 = 1 - xF5 ^ 2 := root5
    have hr6 : xF5 ^ 6 = xF5 - xF5 ^ 3 := by linear_combination xF5 * hr5
    have hr7 : xF5 ^ 7 = xF5 ^ 2 - xF5 ^ 4 := by linear_combination xF5 ^ 2 * hr5
    linear_combination
      -(algebraMap F F5 ((q5Limb (u.val.getD 1 default) 4).val : F) +
        algebraMap F F5 ((q5Limb (u.val.getD 2 default) 3).val : F) +
        algebraMap F F5 ((q5Limb (u.val.getD 3 default) 2).val : F)) * hr5 -
      (algebraMap F F5 ((q5Limb (u.val.getD 2 default) 4).val : F) +
        algebraMap F F5 ((q5Limb (u.val.getD 3 default) 3).val : F)) * hr6 -
      (algebraMap F F5 ((q5Limb (u.val.getD 3 default) 4).val : F)) * hr7


def DenseDotInv (d : koala_bear.quintic.DenseDot) (n : ℕ) (v : F5) : Prop :=
  (∀ i < 5, (q5Limb d.sums i).val ≤ n * rawCap) ∧ evalWide5 d.sums = v

theorem dense_dot_new_correct :
    ∃ d, koala_bear.quintic.DenseDot.new = .ok d ∧ DenseDotInv d 0 0 := by
  refine ⟨⟨Array.repeat 5#usize 0#u64⟩, rfl, ?_, ?_⟩
  · intro i hi; interval_cases i <;> decide
  · simp [evalWide5, eval5, q5Limb]

theorem dense_dot_push_correct {d : koala_bear.quintic.DenseDot} {n : ℕ} {v : F5}
    (hd : DenseDotInv d n v) (room : (n + 1) * rawCap < 2 ^ 64)
    {x y : koala_bear.quintic.Quintic} (hx : Canon5 x) (hy : Canon5 y) :
    ∃ d', koala_bear.quintic.DenseDot.push d x y = .ok d' ∧
      DenseDotInv d' (n + 1) (v + absF5 x * absF5 y) := by
  obtain ⟨r, hr, hrcap, hrv⟩ := mul_raw_correct x y hx hy
  have hbound : ∀ i < 5, (q5Limb d.sums i).val + (q5Limb r i).val ≤ (n + 1) * rawCap := by
    intro i hi; have := hd.1 i hi; have := hrcap i hi; rw [Nat.add_mul, one_mul]; omega
  have hadd : ∀ i < 5, (core.num.U64.wrapping_add (q5Limb d.sums i) (q5Limb r i)).val =
      (q5Limb d.sums i).val + (q5Limb r i).val := fun i hi => by
    rw [wadd, Nat.mod_eq_of_lt (lt_of_le_of_lt (hbound i hi) room)]
  refine ⟨⟨five
    (core.num.U64.wrapping_add (q5Limb d.sums 0) (q5Limb r 0))
    (core.num.U64.wrapping_add (q5Limb d.sums 1) (q5Limb r 1))
    (core.num.U64.wrapping_add (q5Limb d.sums 2) (q5Limb r 2))
    (core.num.U64.wrapping_add (q5Limb d.sums 3) (q5Limb r 3))
    (core.num.U64.wrapping_add (q5Limb d.sums 4) (q5Limb r 4))⟩, ?_, ?_, ?_⟩
  · unfold koala_bear.quintic.DenseDot.push
    rw [hr, ← expand_five d.sums]
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4,
      q5_upd0, q5_upd1, q5_upd2, q5_upd3, q5_upd4, lift, bind_ok]
  · intro i hi
    interval_cases i <;> simp only [q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
    · rw [hadd 0 (by decide)]; exact hbound 0 (by decide)
    · rw [hadd 1 (by decide)]; exact hbound 1 (by decide)
    · rw [hadd 2 (by decide)]; exact hbound 2 (by decide)
    · rw [hadd 3 (by decide)]; exact hbound 3 (by decide)
    · rw [hadd 4 (by decide)]; exact hbound 4 (by decide)
  · simp only [evalWide5, q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
    rw [hadd 0 (by decide), hadd 1 (by decide), hadd 2 (by decide), hadd 3 (by decide), hadd 4 (by decide)]
    simp only [Nat.cast_add, eval5_add]
    exact congrArg₂ (· + ·) hd.2 hrv

theorem dense_dot_finish_correct (d : koala_bear.quintic.DenseDot) :
    ∃ z, koala_bear.quintic.DenseDot.finish d = .ok z ∧ Canon5 z ∧ absF5 z = evalWide5 d.sums := by
  obtain ⟨z0, e0, c0, v0⟩ := red_u64_correct (q5Limb d.sums 0)
  obtain ⟨z1, e1, c1, v1⟩ := red_u64_correct (q5Limb d.sums 1)
  obtain ⟨z2, e2, c2, v2⟩ := red_u64_correct (q5Limb d.sums 2)
  obtain ⟨z3, e3, c3, v3⟩ := red_u64_correct (q5Limb d.sums 3)
  obtain ⟨z4, e4, c4, v4⟩ := red_u64_correct (q5Limb d.sums 4)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold koala_bear.quintic.DenseDot.finish
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, bind_ok, e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4]; rfl

theorem sum_products2_correct (x y : Array koala_bear.quintic.Quintic 2#usize)
    (hx0 : Canon5 (x.val.getD 0 default)) (hx1 : Canon5 (x.val.getD 1 default))
    (hy0 : Canon5 (y.val.getD 0 default)) (hy1 : Canon5 (y.val.getD 1 default)) :
    ∃ z, koala_bear.quintic.sum_products2 x y = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 (x.val.getD 0 default) * absF5 (y.val.getD 0 default) +
        absF5 (x.val.getD 1 default) * absF5 (y.val.getD 1 default) := by
  obtain ⟨d0, ed0, id0⟩ := dense_dot_new_correct
  obtain ⟨d1, ed1, id1⟩ := dense_dot_push_correct id0 (by decide) hx0 hy0
  obtain ⟨d2, ed2, id2⟩ := dense_dot_push_correct id1 (by decide) hx1 hy1
  obtain ⟨z, ez, cz, vz⟩ := dense_dot_finish_correct d2
  refine ⟨z, ?_, cz, ?_⟩
  · unfold koala_bear.quintic.sum_products2
    simp only [idxD x 0#usize (by decide), idxD x 1#usize (by decide),
      idxD y 0#usize (by decide), idxD y 1#usize (by decide),
      UScalar.ofNatCore_val_eq, ed0, ed1, ed2, ez, bind_ok]
  · rw [vz, id2.2, zero_add]

theorem sum_products3_correct (x y : Array koala_bear.quintic.Quintic 3#usize)
    (hx : ∀ i < 3, Canon5 (x.val.getD i default)) (hy : ∀ i < 3, Canon5 (y.val.getD i default)) :
    ∃ z, koala_bear.quintic.sum_products3 x y = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 (x.val.getD 0 default) * absF5 (y.val.getD 0 default) +
        absF5 (x.val.getD 1 default) * absF5 (y.val.getD 1 default) +
        absF5 (x.val.getD 2 default) * absF5 (y.val.getD 2 default) := by
  obtain ⟨d0, ed0, id0⟩ := dense_dot_new_correct
  obtain ⟨d1, ed1, id1⟩ := dense_dot_push_correct id0 (by decide) (hx 0 (by decide)) (hy 0 (by decide))
  obtain ⟨d2, ed2, id2⟩ := dense_dot_push_correct id1 (by decide) (hx 1 (by decide)) (hy 1 (by decide))
  obtain ⟨d3, ed3, id3⟩ := dense_dot_push_correct id2 (by decide) (hx 2 (by decide)) (hy 2 (by decide))
  obtain ⟨z, ez, cz, vz⟩ := dense_dot_finish_correct d3
  refine ⟨z, ?_, cz, ?_⟩
  · unfold koala_bear.quintic.sum_products3
    simp only [idxD x 0#usize (by decide), idxD x 1#usize (by decide), idxD x 2#usize (by decide),
      idxD y 0#usize (by decide), idxD y 1#usize (by decide), idxD y 2#usize (by decide),
      UScalar.ofNatCore_val_eq, ed0, ed1, ed2, ed3, ez, bind_ok]
  · rw [vz, id3.2, zero_add]

theorem sum_products4_correct (x y : Array koala_bear.quintic.Quintic 4#usize)
    (hx : ∀ i < 4, Canon5 (x.val.getD i default)) (hy : ∀ i < 4, Canon5 (y.val.getD i default)) :
    ∃ z, koala_bear.quintic.sum_products4 x y = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 (x.val.getD 0 default) * absF5 (y.val.getD 0 default) +
        absF5 (x.val.getD 1 default) * absF5 (y.val.getD 1 default) +
        absF5 (x.val.getD 2 default) * absF5 (y.val.getD 2 default) +
        absF5 (x.val.getD 3 default) * absF5 (y.val.getD 3 default) := by
  obtain ⟨d0, ed0, id0⟩ := dense_dot_new_correct
  obtain ⟨d1, ed1, id1⟩ := dense_dot_push_correct id0 (by decide) (hx 0 (by decide)) (hy 0 (by decide))
  obtain ⟨d2, ed2, id2⟩ := dense_dot_push_correct id1 (by decide) (hx 1 (by decide)) (hy 1 (by decide))
  obtain ⟨d3, ed3, id3⟩ := dense_dot_push_correct id2 (by decide) (hx 2 (by decide)) (hy 2 (by decide))
  obtain ⟨d4, ed4, id4⟩ := dense_dot_push_correct id3 (by decide) (hx 3 (by decide)) (hy 3 (by decide))
  obtain ⟨z, ez, cz, vz⟩ := dense_dot_finish_correct d4
  refine ⟨z, ?_, cz, ?_⟩
  · unfold koala_bear.quintic.sum_products4
    simp only [idxD x 0#usize (by decide), idxD x 1#usize (by decide),
      idxD x 2#usize (by decide), idxD x 3#usize (by decide),
      idxD y 0#usize (by decide), idxD y 1#usize (by decide),
      idxD y 2#usize (by decide), idxD y 3#usize (by decide),
      UScalar.ofNatCore_val_eq, ed0, ed1, ed2, ed3, ed4, ez, bind_ok]
  · rw [vz, id4.2, zero_add]

theorem sum_products3_prepared_correct
    (x : Array koala_bear.quintic.Prepared 3#usize) (y : Array koala_bear.quintic.Quintic 3#usize)
    (hx : ∀ i < 3, Canon5 (x.val.getD i default).value)
    (hy : ∀ i < 3, Canon5 (y.val.getD i default)) :
    ∃ z, koala_bear.quintic.sum_products3_prepared x y = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 (x.val.getD 0 default).value * absF5 (y.val.getD 0 default) +
        absF5 (x.val.getD 1 default).value * absF5 (y.val.getD 1 default) +
        absF5 (x.val.getD 2 default).value * absF5 (y.val.getD 2 default) := by
  obtain ⟨d0, ed0, id0⟩ := dense_dot_new_correct
  obtain ⟨d1, ed1, id1⟩ := dense_dot_push_correct id0 (by decide) (hx 0 (by decide)) (hy 0 (by decide))
  obtain ⟨d2, ed2, id2⟩ := dense_dot_push_correct id1 (by decide) (hx 1 (by decide)) (hy 1 (by decide))
  obtain ⟨d3, ed3, id3⟩ := dense_dot_push_correct id2 (by decide) (hx 2 (by decide)) (hy 2 (by decide))
  obtain ⟨z, ez, cz, vz⟩ := dense_dot_finish_correct d3
  refine ⟨z, ?_, cz, ?_⟩
  · unfold koala_bear.quintic.sum_products3_prepared
    simp only [idxD x 0#usize (by decide), idxD x 1#usize (by decide), idxD x 2#usize (by decide),
      idxD y 0#usize (by decide), idxD y 1#usize (by decide), idxD y 2#usize (by decide),
      UScalar.ofNatCore_val_eq, ed0, ed1, ed2, ed3, ez, bind_ok]
  · rw [vz, id3.2, zero_add]

/-! ## `ScalarDot` -/

def ScalarDotInv (s : koala_bear.quintic.ScalarDot) (n : ℕ) (v : F5) : Prop :=
  s.count.val = n ∧
  (∀ i < 5, (q5Limb s.sums i).val ≤ (n % 4) * ((p - 1) * (p - 1)) + (p - 1)) ∧
  evalWide5 s.sums = v

theorem scalar_dot_new_correct :
    ∃ s, koala_bear.quintic.ScalarDot.new = .ok s ∧ ScalarDotInv s 0 0 := by
  refine ⟨⟨Array.repeat 5#usize 0#u64, 0#usize⟩, rfl, rfl, ?_, ?_⟩
  · intro i hi; interval_cases i <;> decide
  · simp [evalWide5, eval5, q5Limb]

theorem scalar_dot_push_correct {s : koala_bear.quintic.ScalarDot} {n : ℕ} {v : F5}
    (hs : ScalarDotInv s n v) (hcnt : n + 1 < UScalar.size .Usize)
    {x : koala_bear.quintic.Quintic} {y : koala_bear.KoalaBear}
    (hx : Canon5 x) (hy : y.val < p) :
    ∃ t, koala_bear.quintic.ScalarDot.push s x y = .ok t ∧
      ScalarDotInv t (n + 1) (v + absF5 x * algebraMap F F5 (y.val : F)) := by
  obtain ⟨hnc, hcap, hval⟩ := hs
  have hr : n % 4 ≤ 3 := Nat.le_of_lt_succ (Nat.mod_lt n (by decide))
  have hprod : ∀ i < 5, Fits
      (core.num.U64.wrapping_add (q5Limb s.sums i)
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x i)) (UScalar.cast .U64 y)))
      ((n % 4 + 1) * ((p - 1) * (p - 1)) + (p - 1))
      (((q5Limb s.sums i).val : F) + ((q5Limb x i).val : F) * (y.val : F)) := by
    intro i hi
    have hxi : (q5Limb x i).val < p := (canon5_forall x).mp hx i hi
    have hcap_lt : (n % 4) * ((p - 1) * (p - 1)) + (p - 1) + (p - 1) * (p - 1) < 2 ^ 64 := by
      have : (n % 4) * ((p - 1) * (p - 1)) ≤ 3 * ((p - 1) * (p - 1)) := Nat.mul_le_mul_right _ hr
      have : 4 * ((p - 1) * (p - 1)) + (p - 1) < 2 ^ 64 := by decide
      omega
    have hf := fits_add ⟨hcap i hi, rfl⟩ (fits_mul (fits_cast hxi) (fits_cast hy) (by decide)) hcap_lt
    exact fits_weaken hf (by ring_nf; omega)
  have hc1 : (core.num.Usize.wrapping_add s.count 1#usize).val = n + 1 := by
    rw [core.num.Usize.wrapping_add_val_eq, hnc]; exact Nat.mod_eq_of_lt hcnt
  have hmod4 : ((core.num.Usize.wrapping_add s.count 1#usize) &&& 3#usize).val = (n + 1) % 4 := by
    rw [UScalar.val_and, hc1, UScalar.ofNatCore_val_eq]
    exact Nat.and_two_pow_sub_one_eq_mod (n + 1) 2
  let u0 := core.num.U64.wrapping_add (q5Limb s.sums 0) (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 0)) (UScalar.cast .U64 y))
  let u1 := core.num.U64.wrapping_add (q5Limb s.sums 1) (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 1)) (UScalar.cast .U64 y))
  let u2 := core.num.U64.wrapping_add (q5Limb s.sums 2) (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 2)) (UScalar.cast .U64 y))
  let u3 := core.num.U64.wrapping_add (q5Limb s.sums 3) (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 3)) (UScalar.cast .U64 y))
  let u4 := core.num.U64.wrapping_add (q5Limb s.sums 4) (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 y))
  have hbind : ∀ {β : Type} (f : U64 → (U64 → Array U64 5#usize) → Result β),
      (do let (a, b) ← Array.index_mut_usize (five u0 u1 u2 u3 (q5Limb s.sums 4)) 4#usize; f a b) =
      f (q5Limb s.sums 4) (fun v => five u0 u1 u2 u3 v) := by
    intro β f
    have hmut : Array.index_mut_usize (five u0 u1 u2 u3 (q5Limb s.sums 4)) 4#usize =
        .ok (q5Limb s.sums 4, Aeneas.Std.Array.set (five u0 u1 u2 u3 (q5Limb s.sums 4)) 4#usize) := by
      simp [Array.index_mut_usize, q5_idx4, q5_limb_five4]
    have hset4 : Aeneas.Std.Array.set (five u0 u1 u2 u3 (q5Limb s.sums 4)) 4#usize =
        fun v => five u0 u1 u2 u3 v := by
      funext v; apply Aeneas.Std.Array.ext; simp [Aeneas.Std.Array.set_val_eq, five]
    rw [hmut, hset4, bind_ok]; rfl
  have heval_u : evalWide5 (five u0 u1 u2 u3 u4) = v + absF5 x * algebraMap F F5 (y.val : F) := by
    simp only [evalWide5, q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
    rw [(hprod 0 (by decide)).2, (hprod 1 (by decide)).2, (hprod 2 (by decide)).2,
      (hprod 3 (by decide)).2, (hprod 4 (by decide)).2, eval5_add, eval5_smul]
    exact congrArg (· + _) hval
  by_cases hfold : ((core.num.Usize.wrapping_add s.count 1#usize) &&& 3#usize) = 0#usize
  · obtain ⟨f0, ef0, ff0⟩ := fits_fold (hprod 0 (by decide))
    obtain ⟨f1, ef1, ff1⟩ := fits_fold (hprod 1 (by decide))
    obtain ⟨f2, ef2, ff2⟩ := fits_fold (hprod 2 (by decide))
    obtain ⟨f3, ef3, ff3⟩ := fits_fold (hprod 3 (by decide))
    obtain ⟨f4, ef4, ff4⟩ := fits_fold (hprod 4 (by decide))
    refine ⟨⟨five f0 f1 f2 f3 f4, core.num.Usize.wrapping_add s.count 1#usize⟩, ?_, hc1, ?_, ?_⟩
    · unfold koala_bear.quintic.ScalarDot.push
      rw [← expand_five s.sums]
      simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
        q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4,
        q5_upd0, q5_upd1, q5_upd2, q5_upd3, q5_upd4, lift, bind_ok]
      rw [hbind]
      simp only [hfold, ↓reduceIte, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
        q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4,
        u0, u1, u2, u3, u4, ef0, ef1, ef2, ef3, ef4, q5_upd0, q5_upd1, q5_upd2, q5_upd3, q5_upd4, bind_ok]
    · intro i hi
      interval_cases i <;> simp only [q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
      · exact le_trans ff0.1 (Nat.le_add_left _ _)
      · exact le_trans ff1.1 (Nat.le_add_left _ _)
      · exact le_trans ff2.1 (Nat.le_add_left _ _)
      · exact le_trans ff3.1 (Nat.le_add_left _ _)
      · exact le_trans ff4.1 (Nat.le_add_left _ _)
    · simp only [evalWide5, q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
      rw [ff0.2, ff1.2, ff2.2, ff3.2, ff4.2, eval5_add, eval5_smul]
      exact congrArg (· + _) hval
  · have hmod_ne : (n + 1) % 4 ≠ 0 := fun h => hfold (UScalar.eq_of_val_eq (by rw [hmod4, h]; rfl))
    have hmod_eq : (n + 1) % 4 = n % 4 + 1 := by omega
    refine ⟨⟨five u0 u1 u2 u3 u4, core.num.Usize.wrapping_add s.count 1#usize⟩, ?_, hc1, ?_, heval_u⟩
    · unfold koala_bear.quintic.ScalarDot.push
      rw [← expand_five s.sums]
      simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
        q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4,
        q5_upd0, q5_upd1, q5_upd2, q5_upd3, q5_upd4, lift, bind_ok]
      rw [hbind]
      simp only [hfold, ↓reduceIte, u0, u1, u2, u3, u4]
    · intro i hi
      rw [hmod_eq]
      interval_cases i <;> simp only [q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
      · exact (hprod 0 (by decide)).1
      · exact (hprod 1 (by decide)).1
      · exact (hprod 2 (by decide)).1
      · exact (hprod 3 (by decide)).1
      · exact (hprod 4 (by decide)).1

theorem scalar_dot_finish_correct (s : koala_bear.quintic.ScalarDot) :
    ∃ z, koala_bear.quintic.ScalarDot.finish s = .ok z ∧ Canon5 z ∧ absF5 z = evalWide5 s.sums := by
  obtain ⟨z0, e0, c0, v0⟩ := red_u64_correct (q5Limb s.sums 0)
  obtain ⟨z1, e1, c1, v1⟩ := red_u64_correct (q5Limb s.sums 1)
  obtain ⟨z2, e2, c2, v2⟩ := red_u64_correct (q5Limb s.sums 2)
  obtain ⟨z3, e3, c3, v3⟩ := red_u64_correct (q5Limb s.sums 3)
  obtain ⟨z4, e4, c4, v4⟩ := red_u64_correct (q5Limb s.sums 4)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold koala_bear.quintic.ScalarDot.finish
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, bind_ok, e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4]; rfl

/-! ## Slice helpers -/

private theorem fits_lt_p {a : U64} (h : a.val < p) : Fits a (p - 1) (a.val : F) :=
  ⟨by simp only [p, KoalaBear.pKB] at *; omega, rfl⟩

private theorem size64 : UScalar.size .U64 = 2 ^ 64 := by simp [UScalar.size_def]
private theorem size32 : UScalar.size .U32 = 2 ^ 32 := by simp [UScalar.size_def]
private theorem numBits64 : UScalarTy.U64.numBits = 64 := rfl
private theorem numBits32 : UScalarTy.U32.numBits = 32 := rfl

private theorem array_upd_k {α : Type} {N : Usize} (a : Array α N) (i : Usize) (v : α)
    (hlt : i.val < N.val) :
    Array.update a i v = .ok (a.set i v) := by
  have hi : i.val < a.val.length := by rw [a.property]; exact hlt
  unfold Array.update
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some _ => ok (Aeneas.Std.Array.set a i v)) = _
  rw [List.getElem?_eq_getElem hi]

private theorem res_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    (do let y ← Result.ok x; f y) = f x := by
  exact Aeneas.Std.bind_ok x f

private theorem ok_bind {α β : Type} {m : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hm : m = .ok a) (hf : f a = r) : (m >>= f) = r := by
  rw [hm]; exact (Aeneas.Std.bind_ok a f).trans hf

private theorem array_set_getD_self {α : Type} [Inhabited α] {N : Usize} (a : Array α N)
    (i : Usize) (v : α) (hi : i.val < N.val) : (a.set i v).val.getD i.val default = v := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  rw [Aeneas.Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set_self hlt]; rfl

private theorem array_set_getD_ne {α : Type} [Inhabited α] {N : Usize} (a : Array α N)
    (i : Usize) (v : α) (j : ℕ) (hne : i.val ≠ j) :
    (a.set i v).val.getD j default = a.val.getD j default := by
  rw [Aeneas.Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
    ← List.getD_eq_getElem?_getD]

private theorem slice_set_getD_self {α : Type} [Inhabited α] (s : Slice α)
    (i : Usize) (v : α) (hi : i.val < s.val.length) : (s.set i v).val.getD i.val default = v := by
  rw [Slice.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set_self hi]; rfl

private theorem slice_set_getD_ne {α : Type} [Inhabited α] (s : Slice α)
    (i : Usize) (v : α) (j : ℕ) (hne : i.val ≠ j) :
    (s.set i v).val.getD j default = s.val.getD j default := by
  rw [Slice.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
    ← List.getD_eq_getElem?_getD]

private theorem add_usize_val {a b : Usize} (h : a.val + b.val < 2 ^ UScalarTy.Usize.numBits) :
    (core.num.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt h

private theorem sub_usize_val {a b : Usize} (h : b.val ≤ a.val) :
    (core.num.Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.Usize.wrapping_sub_val_eq, UScalar.size_def]
  have ha : a.val < 2 ^ UScalarTy.Usize.numBits := by simpa [UScalar.size_def] using a.hBounds
  have h1 : a.val + (2 ^ UScalarTy.Usize.numBits - b.val) = (a.val - b.val) + 2 ^ UScalarTy.Usize.numBits := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem sub_u64_val {a b : U64} (h : b.val ≤ a.val) :
    (core.num.U64.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.U64.wrapping_sub_val_eq, size64]
  have ha : a.val < 2 ^ 64 := by simpa [size64] using a.hBounds
  have h1 : a.val + (2 ^ 64 - b.val) = (a.val - b.val) + 2 ^ 64 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem slice_idx_k {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (k : ℕ)
    (hk : i.val = k) (hlt : k < s.val.length) :
    Slice.index_usize s i = .ok (s.val.getD k default) := by
  unfold Slice.index_usize
  change (match s.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) =
    ok (s.val.getD k default)
  rw [hk, List.getElem?_eq_getElem hlt, List.getD_eq_getElem _ _ hlt]

private theorem slice_upd_k {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (v : α)
    (hlt : i.val < s.val.length) :
    Slice.update s i v = .ok (s.set i v) := by
  unfold Slice.update
  change (match s.val[i.val]? with | none => fail Error.arrayOutOfBounds | some _ => ok (s.set i v)) = _
  rw [List.getElem?_eq_getElem hlt]

private theorem slice_range_to_ok {α : Type} (s : Slice α) (n : Usize) (hn : n.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) s { «end» := n } =
      .ok (Slice.from (s.val.take n.val) (by scalar_tac)) := by
  have hle : n.val ≤ s.length := hn
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    Slice.length] at hle ⊢
  simp only [hle, ↓reduceIte, List.slice, List.drop_zero]
  rfl

private theorem slice_range_from_ok {α : Type} (s : Slice α) (k : Usize) (hk : k.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) s { start := k } =
      .ok (Slice.from (s.val.drop k.val) (by scalar_tac)) := by
  have hle : k.val ≤ s.length := hk
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Slice.length] at hle ⊢
  simp only [hle, ↓reduceIte]
  apply congrArg Result.ok; apply Slice.ext; simp [Slice.drop]

private theorem slice_is_empty_eq {α : Type} (s : Slice α) :
    core.slice.Slice.is_empty s = .ok (decide (s.val.length = 0)) := by
  unfold core.slice.Slice.is_empty
  by_cases h : s.val.length = 0
  · have hl : Slice.len s = 0#usize := UScalar.eq_of_val_eq (by simp [Slice.len_val, Slice.length, h])
    simp [hl, h]
  · have hl : Slice.len s ≠ 0#usize := fun he => h (by
      have := congrArg UScalar.val he; simpa [Slice.len_val, Slice.length] using this)
    simp [hl, h]

/-! ## `dot_base` and `base_dot` -/

private theorem dot_base_loop0_step
    (a : Slice koala_bear.quintic.Quintic) (b : Slice koala_bear.KoalaBear)
    (s0 s1 s2 s3 s4 : U64) :
    koala_bear.quintic.Quintic.dot_base_loop0 a b s0 s1 s2 s3 s4 =
      (do let r ← koala_bear.quintic.Quintic.dot_base_loop0.body a b s0 s1 s2 s3 s4
          match r with
          | .cont (a1, b1, s01, s11, s21, s31, s41) =>
            koala_bear.quintic.Quintic.dot_base_loop0 a1 b1 s01 s11 s21 s31 s41
          | .done res => ok res) := by
  unfold koala_bear.quintic.Quintic.dot_base_loop0; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem dot_base_loop1_step
    (a : Slice koala_bear.quintic.Quintic) (b : Slice koala_bear.KoalaBear)
    (s0 s1 s2 s3 s4 : U64) (rem i : Usize) :
    koala_bear.quintic.Quintic.dot_base_loop1 a b s0 s1 s2 s3 s4 rem i =
      (do let r ← koala_bear.quintic.Quintic.dot_base_loop1.body a b rem s0 s1 s2 s3 s4 i
          match r with
          | .cont (s01, s11, s21, s31, s41, i1) =>
            koala_bear.quintic.Quintic.dot_base_loop1 a b s01 s11 s21 s31 s41 rem i1
          | .done res => ok res) := by
  unfold koala_bear.quintic.Quintic.dot_base_loop1; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem dot_base_limb4 {s : U64} (hs : s.val < p)
    {q0 q1 q2 q3 w0 w1 w2 w3 : U32}
    (hq0 : q0.val < p) (hq1 : q1.val < p) (hq2 : q2.val < p) (hq3 : q3.val < p)
    (hw0 : w0.val < p) (hw1 : w1.val < p) (hw2 : w2.val < p) (hw3 : w3.val < p) :
    Fits (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add s (core.num.U64.wrapping_mul (UScalar.cast .U64 q0) (UScalar.cast .U64 w0)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 q1) (UScalar.cast .U64 w1)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 q2) (UScalar.cast .U64 w2)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 q3) (UScalar.cast .U64 w3)))
      koala_bear.quintic.P_U64)
      (p - 1)
      ((s.val : F) + (q0.val : F) * (w0.val : F) + (q1.val : F) * (w1.val : F) +
        (q2.val : F) * (w2.val : F) + (q3.val : F) * (w3.val : F)) := by
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  have hs' : Fits s (p - 1) (s.val : F) := ⟨by omega, rfl⟩
  exact fits_rem (fits_add (fits_add (fits_add (fits_add hs'
    (fits_mul (fits_cast hq0) (fits_cast hw0) P2) (by decide))
    (fits_mul (fits_cast hq1) (fits_cast hw1) P2) (by decide))
    (fits_mul (fits_cast hq2) (fits_cast hw2) P2) (by decide))
    (fits_mul (fits_cast hq3) (fits_cast hw3) P2) (by decide))

private theorem dot_base_loop0_correct :
    ∀ (m : ℕ) (a : Slice koala_bear.quintic.Quintic) (b : Slice koala_bear.KoalaBear)
      (s0 s1 s2 s3 s4 : U64),
      a.val.length < m → a.val.length = b.val.length →
      (∀ k < a.val.length, Canon5 (a.val.getD k default)) →
      (∀ k < b.val.length, (b.val.getD k default).val < p) →
      s0.val < p → s1.val < p → s2.val < p → s3.val < p → s4.val < p →
      ∃ a' b' s0' s1' s2' s3' s4',
        koala_bear.quintic.Quintic.dot_base_loop0 a b s0 s1 s2 s3 s4 =
          .ok (a', b', s0', s1', s2', s3', s4') ∧
        a'.val.length = b'.val.length ∧ a'.val.length < 4 ∧
        (∀ k < a'.val.length, Canon5 (a'.val.getD k default)) ∧
        (∀ k < b'.val.length, (b'.val.getD k default).val < p) ∧
        s0'.val < p ∧ s1'.val < p ∧ s2'.val < p ∧ s3'.val < p ∧ s4'.val < p ∧
        eval5 (s0'.val : F) (s1'.val : F) (s2'.val : F) (s3'.val : F) (s4'.val : F) +
          ∑ k ∈ Finset.range a'.val.length,
            absF5 (a'.val.getD k default) * algebraMap F F5 ((b'.val.getD k default).val : F) =
        eval5 (s0.val : F) (s1.val : F) (s2.val : F) (s3.val : F) (s4.val : F) +
          ∑ k ∈ Finset.range a.val.length,
            absF5 (a.val.getD k default) * algebraMap F F5 ((b.val.getD k default).val : F) := by
  intro m
  induction m with
  | zero => intro a _ _ _ _ _ _ hm; omega
  | succ m ih =>
    intro a b s0 s1 s2 s3 s4 hm hlen ha hb hs0 hs1 hs2 hs3 hs4
    rw [dot_base_loop0_step]
    unfold koala_bear.quintic.Quintic.dot_base_loop0.body
    by_cases h4 : a.val.length ≥ 4
    · have ha4 : Slice.len a ≥ 4#usize := by
        change (4#usize).val ≤ (Slice.len a).val; simpa [Slice.len_val, Slice.length] using h4
      have hb4 : Slice.len b ≥ 4#usize := by
        change (4#usize).val ≤ (Slice.len b).val; simpa [Slice.len_val, Slice.length, ← hlen] using h4
      have hq0 := ha 0 (by omega); have hq1 := ha 1 (by omega)
      have hq2 := ha 2 (by omega); have hq3 := ha 3 (by omega)
      have hw0 := hb 0 (by omega); have hw1 := hb 1 (by omega)
      have hw2 := hb 2 (by omega); have hw3 := hb 3 (by omega)
      have f0 := dot_base_limb4 hs0 hq0.1 hq1.1 hq2.1 hq3.1 hw0 hw1 hw2 hw3
      have f1 := dot_base_limb4 hs1 hq0.2.1 hq1.2.1 hq2.2.1 hq3.2.1 hw0 hw1 hw2 hw3
      have f2 := dot_base_limb4 hs2 hq0.2.2.1 hq1.2.2.1 hq2.2.2.1 hq3.2.2.1 hw0 hw1 hw2 hw3
      have f3 := dot_base_limb4 hs3 hq0.2.2.2.1 hq1.2.2.2.1 hq2.2.2.2.1 hq3.2.2.2.1 hw0 hw1 hw2 hw3
      have f4 := dot_base_limb4 hs4 hq0.2.2.2.2 hq1.2.2.2.2 hq2.2.2.2.2 hq3.2.2.2.2 hw0 hw1 hw2 hw3
      let a1 : Slice koala_bear.quintic.Quintic := Slice.from (a.val.drop 4) (by scalar_tac)
      let b1 : Slice koala_bear.KoalaBear := Slice.from (b.val.drop 4) (by scalar_tac)
      have ha1_len : a1.val.length = a.val.length - 4 := by simp [a1]
      have hb1_len : b1.val.length = b.val.length - 4 := by simp [b1]
      have hgeta : ∀ k < a1.val.length, a1.val.getD k default = a.val.getD (4 + k) default := fun k hk => by
        simp only [a1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
      have hgetb : ∀ k < b1.val.length, b1.val.getD k default = b.val.getD (4 + k) default := fun k hk => by
        simp only [b1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
      let s01 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add s0 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 0 default) 0)) (UScalar.cast .U64 (b.val.getD 0 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 1 default) 0)) (UScalar.cast .U64 (b.val.getD 1 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 2 default) 0)) (UScalar.cast .U64 (b.val.getD 2 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 3 default) 0)) (UScalar.cast .U64 (b.val.getD 3 default))))
        koala_bear.quintic.P_U64
      let s11 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add s1 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 0 default) 1)) (UScalar.cast .U64 (b.val.getD 0 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 1 default) 1)) (UScalar.cast .U64 (b.val.getD 1 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 2 default) 1)) (UScalar.cast .U64 (b.val.getD 2 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 3 default) 1)) (UScalar.cast .U64 (b.val.getD 3 default))))
        koala_bear.quintic.P_U64
      let s21 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add s2 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 0 default) 2)) (UScalar.cast .U64 (b.val.getD 0 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 1 default) 2)) (UScalar.cast .U64 (b.val.getD 1 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 2 default) 2)) (UScalar.cast .U64 (b.val.getD 2 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 3 default) 2)) (UScalar.cast .U64 (b.val.getD 3 default))))
        koala_bear.quintic.P_U64
      let s31 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add s3 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 0 default) 3)) (UScalar.cast .U64 (b.val.getD 0 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 1 default) 3)) (UScalar.cast .U64 (b.val.getD 1 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 2 default) 3)) (UScalar.cast .U64 (b.val.getD 2 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 3 default) 3)) (UScalar.cast .U64 (b.val.getD 3 default))))
        koala_bear.quintic.P_U64
      let s41 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add s4 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 0 default) 4)) (UScalar.cast .U64 (b.val.getD 0 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 1 default) 4)) (UScalar.cast .U64 (b.val.getD 1 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 2 default) 4)) (UScalar.cast .U64 (b.val.getD 2 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 3 default) 4)) (UScalar.cast .U64 (b.val.getD 3 default))))
        koala_bear.quintic.P_U64
      obtain ⟨a', b', s0', s1', s2', s3', s4', heq, hlen', hlt4', ha', hb',
          hs0', hs1', hs2', hs3', hs4', hsum'⟩ :=
        ih a1 b1 s01 s11 s21 s31 s41 (by omega) (by omega)
          (fun k hk => by rw [hgeta k hk]; exact ha (4 + k) (by omega))
          (fun k hk => by rw [hgetb k hk]; exact hb (4 + k) (by omega))
          (by dsimp only [s01]; have := f0.1; simp only [p, KoalaBear.pKB] at *; omega)
          (by dsimp only [s11]; have := f1.1; simp only [p, KoalaBear.pKB] at *; omega)
          (by dsimp only [s21]; have := f2.1; simp only [p, KoalaBear.pKB] at *; omega)
          (by dsimp only [s31]; have := f3.1; simp only [p, KoalaBear.pKB] at *; omega)
          (by dsimp only [s41]; have := f4.1; simp only [p, KoalaBear.pKB] at *; omega)
      refine ⟨a', b', s0', s1', s2', s3', s4', ?_, hlen', hlt4', ha', hb',
        hs0', hs1', hs2', hs3', hs4', ?_⟩
      · simp only [ha4, hb4, ↓reduceIte,
          slice_idx_k b 0#usize 0 rfl (by omega), slice_idx_k b 1#usize 1 rfl (by omega),
          slice_idx_k b 2#usize 2 rfl (by omega), slice_idx_k b 3#usize 3 rfl (by omega),
          slice_idx_k a 0#usize 0 rfl (by omega), slice_idx_k a 1#usize 1 rfl (by omega),
          slice_idx_k a 2#usize 2 rfl (by omega), slice_idx_k a 3#usize 3 rfl (by omega),
          q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, remPQ,
          slice_range_from_ok a 4#usize (by simp; omega), slice_range_from_ok b 4#usize (by simp; omega),
          bind_ok]
        exact heq
      · rw [hsum']
        have heval_step :
            eval5 (s01.val : F) (s11.val : F) (s21.val : F) (s31.val : F) (s41.val : F) =
            eval5 (s0.val : F) (s1.val : F) (s2.val : F) (s3.val : F) (s4.val : F) +
              absF5 (a.val.getD 0 default) * algebraMap F F5 ((b.val.getD 0 default).val : F) +
              absF5 (a.val.getD 1 default) * algebraMap F F5 ((b.val.getD 1 default).val : F) +
              absF5 (a.val.getD 2 default) * algebraMap F F5 ((b.val.getD 2 default).val : F) +
              absF5 (a.val.getD 3 default) * algebraMap F F5 ((b.val.getD 3 default).val : F) := by
          dsimp only [s01, s11, s21, s31, s41]
          rw [f0.2, f1.2, f2.2, f3.2, f4.2]
          simp only [eval5_add, eval5_smul, absF5]
        have hsplit : ∑ k ∈ Finset.range a.val.length,
              absF5 (a.val.getD k default) * algebraMap F F5 ((b.val.getD k default).val : F) =
            (∑ k ∈ Finset.range 4,
              absF5 (a.val.getD k default) * algebraMap F F5 ((b.val.getD k default).val : F)) +
            ∑ k ∈ Finset.range a1.val.length,
              absF5 (a1.val.getD k default) * algebraMap F F5 ((b1.val.getD k default).val : F) := by
          rw [show a.val.length = 4 + a1.val.length by omega, Finset.sum_range_add]
          apply congrArg (_ + ·)
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          rw [hgeta k hk, hgetb k (by omega)]
        rw [heval_step, hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        ring
    · have hna4 : ¬(Slice.len a ≥ 4#usize) := by
        change ¬((4#usize).val ≤ (Slice.len a).val); simpa [Slice.len_val, Slice.length] using h4
      refine ⟨a, b, s0, s1, s2, s3, s4, ?_, hlen, by omega, ha, hb, hs0, hs1, hs2, hs3, hs4, rfl⟩
      simp only [hna4, ↓reduceIte, bind_ok]

private theorem dot_base_loop1_correct (a : Slice koala_bear.quintic.Quintic) (b : Slice koala_bear.KoalaBear)
    (rem : Usize) (hrem_a : rem.val = a.val.length) (hrem_b : rem.val = b.val.length) (hrem4 : rem.val < 4)
    (ha : ∀ k < a.val.length, Canon5 (a.val.getD k default))
    (hb : ∀ k < b.val.length, (b.val.getD k default).val < p) :
    ∀ (k : ℕ) (i : Usize) (s0 s1 s2 s3 s4 : U64),
      i.val + k = rem.val →
      s0.val ≤ (p - 1) + i.val * ((p - 1) * (p - 1)) →
      s1.val ≤ (p - 1) + i.val * ((p - 1) * (p - 1)) →
      s2.val ≤ (p - 1) + i.val * ((p - 1) * (p - 1)) →
      s3.val ≤ (p - 1) + i.val * ((p - 1) * (p - 1)) →
      s4.val ≤ (p - 1) + i.val * ((p - 1) * (p - 1)) →
      ∃ s0' s1' s2' s3' s4',
        koala_bear.quintic.Quintic.dot_base_loop1 a b s0 s1 s2 s3 s4 rem i =
          .ok (s0', s1', s2', s3', s4') ∧
        eval5 (s0'.val : F) (s1'.val : F) (s2'.val : F) (s3'.val : F) (s4'.val : F) =
        eval5 (s0.val : F) (s1.val : F) (s2.val : F) (s3.val : F) (s4.val : F) +
          ∑ j ∈ Finset.range k,
            absF5 (a.val.getD (i.val + j) default) * algebraMap F F5 ((b.val.getD (i.val + j) default).val : F) := by
  intro k
  induction k with
  | zero =>
    intro i s0 s1 s2 s3 s4 hik _ _ _ _ _
    rw [dot_base_loop1_step]
    unfold koala_bear.quintic.Quintic.dot_base_loop1.body
    have hni : ¬(i < rem) := by change ¬(i.val < rem.val); omega
    refine ⟨s0, s1, s2, s3, s4, ?_, by simp⟩
    simp only [hni, ↓reduceIte, bind_ok]
  | succ k ih =>
    intro i s0 s1 s2 s3 s4 hik hs0 hs1 hs2 hs3 hs4
    rw [dot_base_loop1_step]
    unfold koala_bear.quintic.Quintic.dot_base_loop1.body
    have hi : i < rem := by change i.val < rem.val; omega
    have hqi := ha i.val (by omega)
    have hwi := hb i.val (by omega)
    have hfit_bound : (p - 1) + i.val * ((p - 1) * (p - 1)) + (p - 1) * (p - 1) < 2 ^ 64 := by
      have hi3 : i.val ≤ 2 := by omega
      have hmul : i.val * ((p - 1) * (p - 1)) ≤ 2 * ((p - 1) * (p - 1)) := Nat.mul_le_mul_right _ hi3
      have h3 : (p - 1) + 3 * ((p - 1) * (p - 1)) < 2 ^ 64 := by decide
      omega
    have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
    have f0 := fits_add ⟨hs0, rfl⟩ (fits_mul (fits_cast hqi.1) (fits_cast hwi) P2) hfit_bound
    have f1 := fits_add ⟨hs1, rfl⟩ (fits_mul (fits_cast hqi.2.1) (fits_cast hwi) P2) hfit_bound
    have f2 := fits_add ⟨hs2, rfl⟩ (fits_mul (fits_cast hqi.2.2.1) (fits_cast hwi) P2) hfit_bound
    have f3 := fits_add ⟨hs3, rfl⟩ (fits_mul (fits_cast hqi.2.2.2.1) (fits_cast hwi) P2) hfit_bound
    have f4 := fits_add ⟨hs4, rfl⟩ (fits_mul (fits_cast hqi.2.2.2.2) (fits_cast hwi) P2) hfit_bound
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have h := add_usize_val (a := i) (b := 1#usize) (by have := rem.hBounds; simp only [UScalar.ofNatCore_val_eq] at *; omega)
      simpa using h
    let s01 := core.num.U64.wrapping_add s0 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD i.val default) 0)) (UScalar.cast .U64 (b.val.getD i.val default)))
    let s11 := core.num.U64.wrapping_add s1 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD i.val default) 1)) (UScalar.cast .U64 (b.val.getD i.val default)))
    let s21 := core.num.U64.wrapping_add s2 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD i.val default) 2)) (UScalar.cast .U64 (b.val.getD i.val default)))
    let s31 := core.num.U64.wrapping_add s3 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD i.val default) 3)) (UScalar.cast .U64 (b.val.getD i.val default)))
    let s41 := core.num.U64.wrapping_add s4 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD i.val default) 4)) (UScalar.cast .U64 (b.val.getD i.val default)))
    have hstep_le : (p - 1) + i.val * ((p - 1) * (p - 1)) + (p - 1) * (p - 1) =
        (p - 1) + (i.val + 1) * ((p - 1) * (p - 1)) := by ring
    obtain ⟨s0', s1', s2', s3', s4', heq, hval⟩ :=
      ih (core.num.Usize.wrapping_add i 1#usize) s01 s11 s21 s31 s41
        (by omega) (by rw [hi1, ← hstep_le]; exact f0.1)
        (by rw [hi1, ← hstep_le]; exact f1.1) (by rw [hi1, ← hstep_le]; exact f2.1)
        (by rw [hi1, ← hstep_le]; exact f3.1) (by rw [hi1, ← hstep_le]; exact f4.1)
    refine ⟨s0', s1', s2', s3', s4', ?_, ?_⟩
    · simp only [hi, ↓reduceIte,
        slice_idx_k b i i.val rfl (by omega), slice_idx_k a i i.val rfl (by omega),
        q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok]
      exact heq
    · rw [hval, f0.2, f1.2, f2.2, f3.2, f4.2, eval5_add, eval5_smul, Finset.sum_range_succ']
      have hshift : ∑ j ∈ Finset.range k,
            absF5 (a.val.getD ((core.num.Usize.wrapping_add i 1#usize).val + j) default) *
              algebraMap F F5 ((b.val.getD ((core.num.Usize.wrapping_add i 1#usize).val + j) default).val : F) =
          ∑ j ∈ Finset.range k,
            absF5 (a.val.getD (i.val + (j + 1)) default) *
              algebraMap F F5 ((b.val.getD (i.val + (j + 1)) default).val : F) := by
        apply Finset.sum_congr rfl; intro j _
        rw [hi1, show i.val + 1 + j = i.val + (j + 1) by omega]
      rw [hshift, Nat.add_zero]; simp only [absF5]; ring

theorem dot_base_correct (a : Slice koala_bear.quintic.Quintic) (b : Slice koala_bear.KoalaBear)
    (ha : ∀ k < min a.val.length b.val.length, Canon5 (a.val.getD k default))
    (hb : ∀ k < min a.val.length b.val.length, (b.val.getD k default).val < p) :
    ∃ z, koala_bear.quintic.Quintic.dot_base a b = .ok z ∧ Canon5 z ∧
      absF5 z = ∑ k ∈ Finset.range (min a.val.length b.val.length),
        absF5 (a.val.getD k default) * algebraMap F F5 ((b.val.getD k default).val : F) := by
  let n : Usize := if Slice.len a < Slice.len b then Slice.len a else Slice.len b
  have hn_val : n.val = min a.val.length b.val.length := by
    by_cases h : Slice.len a < Slice.len b
    · have h' : a.val.length < b.val.length := by simpa [Slice.len_val, Slice.length] using h
      simp [n, h, Slice.len_val, Slice.length, Nat.min_eq_left (Nat.le_of_lt h')]
    · have h' : b.val.length ≤ a.val.length := by
        have : ¬(a.val.length < b.val.length) := by simpa [Slice.len_val, Slice.length] using h
        omega
      simp [n, h, Slice.len_val, Slice.length, Nat.min_eq_right h']
  let a1 : Slice koala_bear.quintic.Quintic := Slice.from (a.val.take n.val) (by scalar_tac)
  let b1 : Slice koala_bear.KoalaBear := Slice.from (b.val.take n.val) (by scalar_tac)
  have ha1_len : a1.val.length = n.val := by simp [a1]; omega
  have hb1_len : b1.val.length = n.val := by simp [b1]; omega
  have hgeta : ∀ k < n.val, a1.val.getD k default = a.val.getD k default := fun k hk => by
    simp only [a1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte]
  have hgetb : ∀ k < n.val, b1.val.getD k default = b.val.getD k default := fun k hk => by
    simp only [b1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte]
  have h0p : (0#u64).val < p := by decide
  obtain ⟨a2, b2, s0, s1, s2, s3, s4, el0, hlen2, hlt4, ha2, hb2, hs0, hs1, hs2, hs3, hs4, hsum0⟩ :=
    dot_base_loop0_correct (n.val + 1) a1 b1 0#u64 0#u64 0#u64 0#u64 0#u64
      (by omega) (by omega)
      (fun k hk => by rw [hgeta k (by omega)]; exact ha k (by omega))
      (fun k hk => by rw [hgetb k (by omega)]; exact hb k (by omega))
      h0p h0p h0p h0p h0p
  have hrem_eq : (if Slice.len a2 < Slice.len b2 then Slice.len a2 else Slice.len b2) = Slice.len b2 := by
    have hnl : ¬(Slice.len a2 < Slice.len b2) := by
      change ¬((Slice.len a2).val < (Slice.len b2).val)
      simp only [Slice.len_val, Slice.length, hlen2]; omega
    simp [hnl]
  have hrem_a : (Slice.len b2).val = a2.val.length := by simp [Slice.len_val, Slice.length, hlen2]
  have hrem_b : (Slice.len b2).val = b2.val.length := by simp [Slice.len_val, Slice.length]
  obtain ⟨s0', s1', s2', s3', s4', el1, hsum1⟩ :=
    dot_base_loop1_correct a2 b2 (Slice.len b2) hrem_a hrem_b (by omega) ha2 hb2
      a2.val.length 0#usize s0 s1 s2 s3 s4 (by simp [hrem_a])
      (by simp only [p, KoalaBear.pKB, UScalar.ofNatCore_val_eq, Nat.zero_mul, Nat.add_zero] at *; omega)
      (by simp only [p, KoalaBear.pKB, UScalar.ofNatCore_val_eq, Nat.zero_mul, Nat.add_zero] at *; omega)
      (by simp only [p, KoalaBear.pKB, UScalar.ofNatCore_val_eq, Nat.zero_mul, Nat.add_zero] at *; omega)
      (by simp only [p, KoalaBear.pKB, UScalar.ofNatCore_val_eq, Nat.zero_mul, Nat.add_zero] at *; omega)
      (by simp only [p, KoalaBear.pKB, UScalar.ofNatCore_val_eq, Nat.zero_mul, Nat.add_zero] at *; omega)
  obtain ⟨z0, ez0, cz0, vz0⟩ := red_u64_correct s0'
  obtain ⟨z1, ez1, cz1, vz1⟩ := red_u64_correct s1'
  obtain ⟨z2, ez2, cz2, vz2⟩ := red_u64_correct s2'
  obtain ⟨z3, ez3, cz3, vz3⟩ := red_u64_correct s3'
  obtain ⟨z4, ez4, cz4, vz4⟩ := red_u64_correct s4'
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨cz0, cz1, cz2, cz3, cz4⟩, ?_⟩
  · unfold koala_bear.quintic.Quintic.dot_base
    have hmin_ok : (if Slice.len a < Slice.len b then ok (Slice.len a) else ok (Slice.len b)) = .ok n := by
      by_cases h : Slice.len a < Slice.len b <;> simp [n, h]
    have hrem_ok : (if Slice.len a2 < Slice.len b2 then ok (Slice.len a2) else ok (Slice.len b2)) =
        .ok (Slice.len b2) := by
      have hnl : ¬(Slice.len a2 < Slice.len b2) := by
        change ¬((Slice.len a2).val < (Slice.len b2).val)
        simp only [Slice.len_val, Slice.length, hlen2]; omega
      simp [hnl]
    refine ok_bind hmin_ok ?_
    refine ok_bind (slice_range_to_ok a n (by omega)) ?_
    refine ok_bind (slice_range_to_ok b n (by omega)) ?_
    refine ok_bind el0 ?_
    refine ok_bind hrem_ok ?_
    refine ok_bind el1 ?_
    refine ok_bind ez0 (ok_bind ez1 (ok_bind ez2 (ok_bind ez3 (ok_bind ez4 rfl))))
  · rw [abs_five, vz0, vz1, vz2, vz3, vz4, hsum1]
    simp only [UScalar.ofNatCore_val_eq, Nat.zero_add]
    rw [hsum0]
    have hzero : eval5 ((0#u64).val : F) ((0#u64).val : F) ((0#u64).val : F)
        ((0#u64).val : F) ((0#u64).val : F) = 0 := by simp [eval5]
    rw [hzero, zero_add, ha1_len, ← hn_val]
    apply Finset.sum_congr rfl
    intro k hk; rw [Finset.mem_range] at hk
    rw [hgeta k hk, hgetb k hk]

theorem base_dot_correct (x : Slice koala_bear.quintic.Quintic) (w : Slice koala_bear.KoalaBear)
    (hx : ∀ k < min x.val.length w.val.length, Canon5 (x.val.getD k default))
    (hw : ∀ k < min x.val.length w.val.length, (w.val.getD k default).val < p) :
    ∃ z, koala_bear.quintic.base_dot x w = .ok z ∧ Canon5 z ∧
      absF5 z = ∑ k ∈ Finset.range (min x.val.length w.val.length),
        absF5 (x.val.getD k default) * algebraMap F F5 ((w.val.getD k default).val : F) :=
  dot_base_correct x w hx hw

/-! ## `dot_product` -/

private theorem dot_product_loop0_step
    (d0 d1 d7 d8 : U64) (pa pb : Slice koala_bear.quintic.Quintic) :
    koala_bear.quintic.Quintic.dot_product_loop0 d0 d1 d7 d8 pa pb =
      (do let r ← koala_bear.quintic.Quintic.dot_product_loop0.body d0 d1 d7 d8 pa pb
          match r with
          | .cont (d0', d1', d7', d8', pa', pb') =>
            koala_bear.quintic.Quintic.dot_product_loop0 d0' d1' d7' d8' pa' pb'
          | .done res => ok res) := by
  unfold koala_bear.quintic.Quintic.dot_product_loop0; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem dot_product_loop1_step
    (d2 d3 d6 : U64) (pa pb : Slice koala_bear.quintic.Quintic) :
    koala_bear.quintic.Quintic.dot_product_loop1 d2 d3 d6 pa pb =
      (do let r ← koala_bear.quintic.Quintic.dot_product_loop1.body d2 d3 d6 pa pb
          match r with
          | .cont (d2', d3', d6', pa', pb') =>
            koala_bear.quintic.Quintic.dot_product_loop1 d2' d3' d6' pa' pb'
          | .done res => ok res) := by
  unfold koala_bear.quintic.Quintic.dot_product_loop1; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem dot_product_loop2_step
    (d4 d5 : U64) (pa pb : Slice koala_bear.quintic.Quintic) :
    koala_bear.quintic.Quintic.dot_product_loop2 d4 d5 pa pb =
      (do let r ← koala_bear.quintic.Quintic.dot_product_loop2.body d4 d5 pa pb
          match r with
          | .cont (d4', d5', pa', pb') =>
            koala_bear.quintic.Quintic.dot_product_loop2 d4' d5' pa' pb'
          | .done res => ok res) := by
  unfold koala_bear.quintic.Quintic.dot_product_loop2; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private def cLimb (q : koala_bear.quintic.Quintic) (i : ℕ) : F := ((q5Limb q i).val : F)

private theorem dot_product_loop0_correct :
    ∀ (m : ℕ) (d0 d1 d7 d8 : U64) (pa pb : Slice koala_bear.quintic.Quintic),
      pa.val.length < m → pa.val.length = pb.val.length →
      (∀ k < pa.val.length, Canon5 (pa.val.getD k default)) →
      (∀ k < pb.val.length, Canon5 (pb.val.getD k default)) →
      d0.val < p → d1.val < p → d7.val < p → d8.val < p →
      ∃ d0' d1' d7' d8' pa' pb',
        koala_bear.quintic.Quintic.dot_product_loop0 d0 d1 d7 d8 pa pb =
          .ok (d0', d1', d7', d8', pa', pb') ∧
        pa'.val.length = pb'.val.length ∧ pa'.val.length < 2 ∧
        (∀ k < pa'.val.length, Canon5 (pa'.val.getD k default)) ∧
        (∀ k < pb'.val.length, Canon5 (pb'.val.getD k default)) ∧
        d0'.val < p ∧ d1'.val < p ∧ d7'.val < p ∧ d8'.val < p ∧
        (d0'.val : F) + ∑ k ∈ Finset.range pa'.val.length,
            cLimb (pa'.val.getD k default) 0 * cLimb (pb'.val.getD k default) 0 =
          (d0.val : F) + ∑ k ∈ Finset.range pa.val.length,
            cLimb (pa.val.getD k default) 0 * cLimb (pb.val.getD k default) 0 ∧
        (d1'.val : F) + ∑ k ∈ Finset.range pa'.val.length,
            (cLimb (pa'.val.getD k default) 0 * cLimb (pb'.val.getD k default) 1 +
             cLimb (pa'.val.getD k default) 1 * cLimb (pb'.val.getD k default) 0) =
          (d1.val : F) + ∑ k ∈ Finset.range pa.val.length,
            (cLimb (pa.val.getD k default) 0 * cLimb (pb.val.getD k default) 1 +
             cLimb (pa.val.getD k default) 1 * cLimb (pb.val.getD k default) 0) ∧
        (d7'.val : F) + ∑ k ∈ Finset.range pa'.val.length,
            (cLimb (pa'.val.getD k default) 3 * cLimb (pb'.val.getD k default) 4 +
             cLimb (pa'.val.getD k default) 4 * cLimb (pb'.val.getD k default) 3) =
          (d7.val : F) + ∑ k ∈ Finset.range pa.val.length,
            (cLimb (pa.val.getD k default) 3 * cLimb (pb.val.getD k default) 4 +
             cLimb (pa.val.getD k default) 4 * cLimb (pb.val.getD k default) 3) ∧
        (d8'.val : F) + ∑ k ∈ Finset.range pa'.val.length,
            cLimb (pa'.val.getD k default) 4 * cLimb (pb'.val.getD k default) 4 =
          (d8.val : F) + ∑ k ∈ Finset.range pa.val.length,
            cLimb (pa.val.getD k default) 4 * cLimb (pb.val.getD k default) 4 := by
  intro m
  induction m with
  | zero => intro _ _ _ _ pa _ hm; omega
  | succ m ih =>
    intro d0 d1 d7 d8 pa pb hm hlen ha hb hd0 hd1 hd7 hd8
    rw [dot_product_loop0_step]
    unfold koala_bear.quintic.Quintic.dot_product_loop0.body
    by_cases h2 : pa.val.length ≥ 2
    · have ha2 : Slice.len pa ≥ 2#usize := by
        change (2#usize).val ≤ (Slice.len pa).val; simpa [Slice.len_val, Slice.length] using h2
      have hb2 : Slice.len pb ≥ 2#usize := by
        change (2#usize).val ≤ (Slice.len pb).val; simpa [Slice.len_val, Slice.length, ← hlen] using h2
      have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
      have hpa0 := ha 0 (by omega); have hpa1 := ha 1 (by omega)
      have hpb0 := hb 0 (by omega); have hpb1 := hb 1 (by omega)
      have f0 := fits_rem (fits_add (fits_add (fits_lt_p hd0)
        (fits_mul (fits_cast hpa0.1) (fits_cast hpb0.1) P2) (by decide))
        (fits_mul (fits_cast hpa1.1) (fits_cast hpb1.1) P2) (by decide))
      have f1 := fits_rem (fits_add (fits_add (fits_add (fits_add (fits_lt_p hd1)
        (fits_mul (fits_cast hpa0.1) (fits_cast hpb0.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.1) (fits_cast hpb0.1) P2) (by decide))
        (fits_mul (fits_cast hpa1.1) (fits_cast hpb1.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa1.2.1) (fits_cast hpb1.1) P2) (by decide))
      have f7 := fits_rem (fits_add (fits_add (fits_add (fits_add (fits_lt_p hd7)
        (fits_mul (fits_cast hpa0.2.2.2.1) (fits_cast hpb0.2.2.2.2) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.2.2) (fits_cast hpb0.2.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa1.2.2.2.1) (fits_cast hpb1.2.2.2.2) P2) (by decide))
        (fits_mul (fits_cast hpa1.2.2.2.2) (fits_cast hpb1.2.2.2.1) P2) (by decide))
      have f8 := fits_rem (fits_add (fits_add (fits_lt_p hd8)
        (fits_mul (fits_cast hpa0.2.2.2.2) (fits_cast hpb0.2.2.2.2) P2) (by decide))
        (fits_mul (fits_cast hpa1.2.2.2.2) (fits_cast hpb1.2.2.2.2) P2) (by decide))
      let pa1 : Slice koala_bear.quintic.Quintic := Slice.from (pa.val.drop 2) (by scalar_tac)
      let pb1 : Slice koala_bear.quintic.Quintic := Slice.from (pb.val.drop 2) (by scalar_tac)
      have hpa1_len : pa1.val.length = pa.val.length - 2 := by simp [pa1]
      have hpb1_len : pb1.val.length = pb.val.length - 2 := by simp [pb1]
      have hgeta : ∀ k < pa1.val.length, pa1.val.getD k default = pa.val.getD (2 + k) default := fun k _ => by
        simp only [pa1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
      have hgetb : ∀ k < pb1.val.length, pb1.val.getD k default = pb.val.getD (2 + k) default := fun k _ => by
        simp only [pb1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
      let d02 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add d0
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 0))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 1 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 1 default) 0))))
        koala_bear.quintic.P_U64
      let d12 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add d1
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 1))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 1)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 0))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 1 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 1 default) 1))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 1 default) 1)) (UScalar.cast .U64 (q5Limb (pb.val.getD 1 default) 0))))
        koala_bear.quintic.P_U64
      let d72 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add d7
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 3)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 4))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 3))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 1 default) 3)) (UScalar.cast .U64 (q5Limb (pb.val.getD 1 default) 4))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 1 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 1 default) 3))))
        koala_bear.quintic.P_U64
      let d82 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add d8
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 4))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 1 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 1 default) 4))))
        koala_bear.quintic.P_U64
      obtain ⟨d0', d1', d7', d8', pa', pb', heq, hlen', hlt2', ha', hb',
          hd0', hd1', hd7', hd8', hs0, hs1, hs7, hs8⟩ :=
        ih d02 d12 d72 d82 pa1 pb1 (by omega) (by omega)
          (fun k hk => by rw [hgeta k hk]; exact ha (2 + k) (by omega))
          (fun k hk => by rw [hgetb k hk]; exact hb (2 + k) (by omega))
          (by dsimp only [d02]; have := f0.1; simp only [p, KoalaBear.pKB] at *; omega)
          (by dsimp only [d12]; have := f1.1; simp only [p, KoalaBear.pKB] at *; omega)
          (by dsimp only [d72]; have := f7.1; simp only [p, KoalaBear.pKB] at *; omega)
          (by dsimp only [d82]; have := f8.1; simp only [p, KoalaBear.pKB] at *; omega)
      have hsplit : ∀ (g : koala_bear.quintic.Quintic → koala_bear.quintic.Quintic → F),
          ∑ k ∈ Finset.range pa.val.length, g (pa.val.getD k default) (pb.val.getD k default) =
          g (pa.val.getD 0 default) (pb.val.getD 0 default) +
          g (pa.val.getD 1 default) (pb.val.getD 1 default) +
          ∑ k ∈ Finset.range pa1.val.length, g (pa1.val.getD k default) (pb1.val.getD k default) := by
        intro g
        rw [show pa.val.length = 2 + pa1.val.length by omega, Finset.sum_range_add,
          Finset.sum_range_succ, Finset.sum_range_one]
        congr 1; apply Finset.sum_congr rfl; intro k hk
        rw [Finset.mem_range] at hk
        rw [hgeta k hk, hgetb k (by omega)]
      refine ⟨d0', d1', d7', d8', pa', pb', ?_, hlen', hlt2', ha', hb',
        hd0', hd1', hd7', hd8', ?_, ?_, ?_, ?_⟩
      · simp only [ha2, hb2, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          q5_idx0, q5_idx1, q5_idx3, q5_idx4, lift, remPQ,
          slice_range_from_ok pa 2#usize (by simp; omega), slice_range_from_ok pb 2#usize (by simp; omega),
          bind_ok]
        exact heq
      · rw [hs0]; dsimp only [d02]; rw [f0.2, hsplit (fun x y => cLimb x 0 * cLimb y 0)]; simp only [cLimb]; ring
      · rw [hs1]; dsimp only [d12]; rw [f1.2, hsplit (fun x y => cLimb x 0 * cLimb y 1 + cLimb x 1 * cLimb y 0)]; simp only [cLimb]; ring
      · rw [hs7]; dsimp only [d72]; rw [f7.2, hsplit (fun x y => cLimb x 3 * cLimb y 4 + cLimb x 4 * cLimb y 3)]; simp only [cLimb]; ring
      · rw [hs8]; dsimp only [d82]; rw [f8.2, hsplit (fun x y => cLimb x 4 * cLimb y 4)]; simp only [cLimb]; ring
    · have hna2 : ¬(Slice.len pa ≥ 2#usize) := by
        change ¬((2#usize).val ≤ (Slice.len pa).val); simpa [Slice.len_val, Slice.length] using h2
      refine ⟨d0, d1, d7, d8, pa, pb, ?_, hlen, by omega, ha, hb,
        hd0, hd1, hd7, hd8, rfl, rfl, rfl, rfl⟩
      simp only [hna2, ↓reduceIte, bind_ok]

private theorem dot_product_loop1_correct :
    ∀ (m : ℕ) (d2 d3 d6 : U64) (pa pb : Slice koala_bear.quintic.Quintic),
      pa.val.length < m → pa.val.length = pb.val.length →
      (∀ k < pa.val.length, Canon5 (pa.val.getD k default)) →
      (∀ k < pb.val.length, Canon5 (pb.val.getD k default)) →
      d2.val < p → d3.val < p → d6.val < p →
      ∃ d2' d3' d6',
        koala_bear.quintic.Quintic.dot_product_loop1 d2 d3 d6 pa pb = .ok (d2', d3', d6') ∧
        d2'.val < p ∧ d3'.val < p ∧ d6'.val < p ∧
        (d2'.val : F) = (d2.val : F) + ∑ k ∈ Finset.range pa.val.length,
            (cLimb (pa.val.getD k default) 0 * cLimb (pb.val.getD k default) 2 +
             cLimb (pa.val.getD k default) 1 * cLimb (pb.val.getD k default) 1 +
             cLimb (pa.val.getD k default) 2 * cLimb (pb.val.getD k default) 0) ∧
        (d3'.val : F) = (d3.val : F) + ∑ k ∈ Finset.range pa.val.length,
            (cLimb (pa.val.getD k default) 0 * cLimb (pb.val.getD k default) 3 +
             cLimb (pa.val.getD k default) 1 * cLimb (pb.val.getD k default) 2 +
             cLimb (pa.val.getD k default) 2 * cLimb (pb.val.getD k default) 1 +
             cLimb (pa.val.getD k default) 3 * cLimb (pb.val.getD k default) 0) ∧
        (d6'.val : F) = (d6.val : F) + ∑ k ∈ Finset.range pa.val.length,
            (cLimb (pa.val.getD k default) 2 * cLimb (pb.val.getD k default) 4 +
             cLimb (pa.val.getD k default) 3 * cLimb (pb.val.getD k default) 3 +
             cLimb (pa.val.getD k default) 4 * cLimb (pb.val.getD k default) 2) := by
  intro m
  induction m with
  | zero => intro _ _ _ pa _ hm; omega
  | succ m ih =>
    intro d2 d3 d6 pa pb hm hlen ha hb hd2 hd3 hd6
    rw [dot_product_loop1_step]
    unfold koala_bear.quintic.Quintic.dot_product_loop1.body
    by_cases h0 : pa.val.length = 0
    · refine ⟨d2, d3, d6, ?_, hd2, hd3, hd6, by simp [h0], by simp [h0], by simp [h0]⟩
      simp only [slice_is_empty_eq, h0, decide_true, ↓reduceIte, bind_ok]
    · have hb0 : pb.val.length ≠ 0 := by omega
      have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
      have hpa0 := ha 0 (by omega); have hpb0 := hb 0 (by omega)
      have f2 := fits_rem (fits_add (fits_add (fits_add (fits_lt_p hd2)
        (fits_mul (fits_cast hpa0.1) (fits_cast hpb0.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.1) (fits_cast hpb0.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.1) (fits_cast hpb0.1) P2) (by decide))
      have f3 := fits_rem (fits_add (fits_add (fits_add (fits_add (fits_lt_p hd3)
        (fits_mul (fits_cast hpa0.1) (fits_cast hpb0.2.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.1) (fits_cast hpb0.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.1) (fits_cast hpb0.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.2.1) (fits_cast hpb0.1) P2) (by decide))
      have f6 := fits_rem (fits_add (fits_add (fits_add (fits_lt_p hd6)
        (fits_mul (fits_cast hpa0.2.2.1) (fits_cast hpb0.2.2.2.2) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.2.1) (fits_cast hpb0.2.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.2.2) (fits_cast hpb0.2.2.1) P2) (by decide))
      let pa1 : Slice koala_bear.quintic.Quintic := Slice.from (pa.val.drop 1) (by scalar_tac)
      let pb1 : Slice koala_bear.quintic.Quintic := Slice.from (pb.val.drop 1) (by scalar_tac)
      have hpa1_len : pa1.val.length = pa.val.length - 1 := by simp [pa1]
      have hpb1_len : pb1.val.length = pb.val.length - 1 := by simp [pb1]
      have hgeta : ∀ k < pa1.val.length, pa1.val.getD k default = pa.val.getD (1 + k) default := fun k _ => by
        simp only [pa1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
      have hgetb : ∀ k < pb1.val.length, pb1.val.getD k default = pb.val.getD (1 + k) default := fun k _ => by
        simp only [pb1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
      let d21 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add d2
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 2))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 1)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 1))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 2)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 0))))
        koala_bear.quintic.P_U64
      let d31 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add d3
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 3))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 1)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 2))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 2)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 1))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 3)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 0))))
        koala_bear.quintic.P_U64
      let d61 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add d6
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 2)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 4))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 3)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 3))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 2))))
        koala_bear.quintic.P_U64
      obtain ⟨d2', d3', d6', heq, hd2', hd3', hd6', hs2, hs3, hs6⟩ :=
        ih d21 d31 d61 pa1 pb1 (by omega) (by omega)
          (fun k hk => by rw [hgeta k hk]; exact ha (1 + k) (by omega))
          (fun k hk => by rw [hgetb k hk]; exact hb (1 + k) (by omega))
          (by dsimp only [d21]; have := f2.1; simp only [p, KoalaBear.pKB] at *; omega)
          (by dsimp only [d31]; have := f3.1; simp only [p, KoalaBear.pKB] at *; omega)
          (by dsimp only [d61]; have := f6.1; simp only [p, KoalaBear.pKB] at *; omega)
      have hsplit : ∀ (g : koala_bear.quintic.Quintic → koala_bear.quintic.Quintic → F),
          ∑ k ∈ Finset.range pa.val.length, g (pa.val.getD k default) (pb.val.getD k default) =
          g (pa.val.getD 0 default) (pb.val.getD 0 default) +
          ∑ k ∈ Finset.range pa1.val.length, g (pa1.val.getD k default) (pb1.val.getD k default) := by
        intro g
        rw [show pa.val.length = 1 + pa1.val.length by omega, Finset.sum_range_add, Finset.sum_range_one]
        congr 1; apply Finset.sum_congr rfl; intro k hk
        rw [Finset.mem_range] at hk
        rw [hgeta k hk, hgetb k (by omega)]
      refine ⟨d2', d3', d6', ?_, hd2', hd3', hd6', ?_, ?_, ?_⟩
      · simp only [slice_is_empty_eq, h0, hb0, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega),
          q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, remPQ,
          slice_range_from_ok pa 1#usize (by simp; omega), slice_range_from_ok pb 1#usize (by simp; omega)]
        exact heq
      · rw [hs2]; dsimp only [d21]; rw [f2.2, hsplit (fun x y => cLimb x 0 * cLimb y 2 + cLimb x 1 * cLimb y 1 + cLimb x 2 * cLimb y 0)]; simp only [cLimb]; ring
      · rw [hs3]; dsimp only [d31]; rw [f3.2, hsplit (fun x y => cLimb x 0 * cLimb y 3 + cLimb x 1 * cLimb y 2 + cLimb x 2 * cLimb y 1 + cLimb x 3 * cLimb y 0)]; simp only [cLimb]; ring
      · rw [hs6]; dsimp only [d61]; rw [f6.2, hsplit (fun x y => cLimb x 2 * cLimb y 4 + cLimb x 3 * cLimb y 3 + cLimb x 4 * cLimb y 2)]; simp only [cLimb]; ring

private theorem dot_product_loop2_correct :
    ∀ (m : ℕ) (d4 d5 : U64) (pa pb : Slice koala_bear.quintic.Quintic),
      pa.val.length < m → pa.val.length = pb.val.length →
      (∀ k < pa.val.length, Canon5 (pa.val.getD k default)) →
      (∀ k < pb.val.length, Canon5 (pb.val.getD k default)) →
      d4.val < p → d5.val < p →
      ∃ d4' d5',
        koala_bear.quintic.Quintic.dot_product_loop2 d4 d5 pa pb = .ok (d4', d5') ∧
        d4'.val < p ∧ d5'.val < p ∧
        (d4'.val : F) = (d4.val : F) + ∑ k ∈ Finset.range pa.val.length,
            (cLimb (pa.val.getD k default) 0 * cLimb (pb.val.getD k default) 4 +
             cLimb (pa.val.getD k default) 1 * cLimb (pb.val.getD k default) 3 +
             cLimb (pa.val.getD k default) 2 * cLimb (pb.val.getD k default) 2 +
             cLimb (pa.val.getD k default) 3 * cLimb (pb.val.getD k default) 1 +
             cLimb (pa.val.getD k default) 4 * cLimb (pb.val.getD k default) 0) ∧
        (d5'.val : F) = (d5.val : F) + ∑ k ∈ Finset.range pa.val.length,
            (cLimb (pa.val.getD k default) 1 * cLimb (pb.val.getD k default) 4 +
             cLimb (pa.val.getD k default) 2 * cLimb (pb.val.getD k default) 3 +
             cLimb (pa.val.getD k default) 3 * cLimb (pb.val.getD k default) 2 +
             cLimb (pa.val.getD k default) 4 * cLimb (pb.val.getD k default) 1) := by
  intro m
  induction m with
  | zero => intro _ _ pa _ hm; omega
  | succ m ih =>
    intro d4 d5 pa pb hm hlen ha hb hd4 hd5
    rw [dot_product_loop2_step]
    unfold koala_bear.quintic.Quintic.dot_product_loop2.body
    by_cases h0 : pa.val.length = 0
    · refine ⟨d4, d5, ?_, hd4, hd5, by simp [h0], by simp [h0]⟩
      simp only [slice_is_empty_eq, h0, decide_true, ↓reduceIte, bind_ok]
    · have hb0 : pb.val.length ≠ 0 := by omega
      have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
      have hpa0 := ha 0 (by omega); have hpb0 := hb 0 (by omega)
      have f4a := fits_rem (fits_add (fits_add (fits_add (fits_add (fits_lt_p hd4)
        (fits_mul (fits_cast hpa0.1) (fits_cast hpb0.2.2.2.2) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.1) (fits_cast hpb0.2.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.1) (fits_cast hpb0.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.2.1) (fits_cast hpb0.2.1) P2) (by decide))
      have f4 := fits_rem (fits_add f4a (fits_mul (fits_cast hpa0.2.2.2.2) (fits_cast hpb0.1) P2) (by decide))
      have f5 := fits_rem (fits_add (fits_add (fits_add (fits_add (fits_lt_p hd5)
        (fits_mul (fits_cast hpa0.2.1) (fits_cast hpb0.2.2.2.2) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.1) (fits_cast hpb0.2.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.2.1) (fits_cast hpb0.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.2.2) (fits_cast hpb0.2.1) P2) (by decide))
      let pa1 : Slice koala_bear.quintic.Quintic := Slice.from (pa.val.drop 1) (by scalar_tac)
      let pb1 : Slice koala_bear.quintic.Quintic := Slice.from (pb.val.drop 1) (by scalar_tac)
      have hpa1_len : pa1.val.length = pa.val.length - 1 := by simp [pa1]
      have hpb1_len : pb1.val.length = pb.val.length - 1 := by simp [pb1]
      have hgeta : ∀ k < pa1.val.length, pa1.val.getD k default = pa.val.getD (1 + k) default := fun k _ => by
        simp only [pa1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
      have hgetb : ∀ k < pb1.val.length, pb1.val.getD k default = pb.val.getD (1 + k) default := fun k _ => by
        simp only [pb1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
      let d41 := umod (core.num.U64.wrapping_add
        (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add d4
          (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 4))))
          (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 1)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 3))))
          (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 2)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 2))))
          (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 3)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 1))))
          koala_bear.quintic.P_U64)
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 0))))
        koala_bear.quintic.P_U64
      let d51 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add d5
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 1)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 4))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 2)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 3))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 3)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 2))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 1))))
        koala_bear.quintic.P_U64
      obtain ⟨d4', d5', heq, hd4', hd5', hs4, hs5⟩ :=
        ih d41 d51 pa1 pb1 (by omega) (by omega)
          (fun k hk => by rw [hgeta k hk]; exact ha (1 + k) (by omega))
          (fun k hk => by rw [hgetb k hk]; exact hb (1 + k) (by omega))
          (by dsimp only [d41]; have := f4.1; simp only [p, KoalaBear.pKB] at *; omega)
          (by dsimp only [d51]; have := f5.1; simp only [p, KoalaBear.pKB] at *; omega)
      have hsplit : ∀ (g : koala_bear.quintic.Quintic → koala_bear.quintic.Quintic → F),
          ∑ k ∈ Finset.range pa.val.length, g (pa.val.getD k default) (pb.val.getD k default) =
          g (pa.val.getD 0 default) (pb.val.getD 0 default) +
          ∑ k ∈ Finset.range pa1.val.length, g (pa1.val.getD k default) (pb1.val.getD k default) := by
        intro g
        rw [show pa.val.length = 1 + pa1.val.length by omega, Finset.sum_range_add, Finset.sum_range_one]
        congr 1; apply Finset.sum_congr rfl; intro k hk
        rw [Finset.mem_range] at hk
        rw [hgeta k hk, hgetb k (by omega)]
      refine ⟨d4', d5', ?_, hd4', hd5', ?_, ?_⟩
      · simp only [slice_is_empty_eq, h0, hb0, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega),
          q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, remPQ,
          slice_range_from_ok pa 1#usize (by simp; omega), slice_range_from_ok pb 1#usize (by simp; omega)]
        exact heq
      · rw [hs4]; dsimp only [d41]; rw [f4.2, hsplit (fun x y => cLimb x 0 * cLimb y 4 + cLimb x 1 * cLimb y 3 + cLimb x 2 * cLimb y 2 + cLimb x 3 * cLimb y 1 + cLimb x 4 * cLimb y 0)]; simp only [cLimb]; ring
      · rw [hs5]; dsimp only [d51]; rw [f5.2, hsplit (fun x y => cLimb x 1 * cLimb y 4 + cLimb x 2 * cLimb y 3 + cLimb x 3 * cLimb y 2 + cLimb x 4 * cLimb y 1)]; simp only [cLimb]; ring

theorem dot_product_correct (a b : Slice koala_bear.quintic.Quintic)
    (ha : ∀ k < min a.val.length b.val.length, Canon5 (a.val.getD k default))
    (hb : ∀ k < min a.val.length b.val.length, Canon5 (b.val.getD k default)) :
    ∃ z, koala_bear.quintic.Quintic.dot_product a b = .ok z ∧ Canon5 z ∧
      absF5 z = ∑ k ∈ Finset.range (min a.val.length b.val.length),
        absF5 (a.val.getD k default) * absF5 (b.val.getD k default) := by
  let n : Usize := if Slice.len a < Slice.len b then Slice.len a else Slice.len b
  have hn_val : n.val = min a.val.length b.val.length := by
    by_cases h : Slice.len a < Slice.len b
    · have h' : a.val.length < b.val.length := by simpa [Slice.len_val, Slice.length] using h
      simp [n, h, Slice.len_val, Slice.length, Nat.min_eq_left (Nat.le_of_lt h')]
    · have h' : b.val.length ≤ a.val.length := by
        have : ¬(a.val.length < b.val.length) := by simpa [Slice.len_val, Slice.length] using h
        omega
      simp [n, h, Slice.len_val, Slice.length, Nat.min_eq_right h']
  let a_eq : Slice koala_bear.quintic.Quintic := Slice.from (a.val.take n.val) (by scalar_tac)
  let b_eq : Slice koala_bear.quintic.Quintic := Slice.from (b.val.take n.val) (by scalar_tac)
  have ha_len : a_eq.val.length = n.val := by simp [a_eq]; omega
  have hb_len : b_eq.val.length = n.val := by simp [b_eq]; omega
  have hgeta : ∀ k < n.val, a_eq.val.getD k default = a.val.getD k default := fun k hk => by
    simp only [a_eq, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte]
  have hgetb : ∀ k < n.val, b_eq.val.getD k default = b.val.getD k default := fun k hk => by
    simp only [b_eq, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte]
  have ha_eq : ∀ k < a_eq.val.length, Canon5 (a_eq.val.getD k default) := fun k hk => by
    rw [hgeta k (by omega)]; exact ha k (by omega)
  have hb_eq : ∀ k < b_eq.val.length, Canon5 (b_eq.val.getD k default) := fun k hk => by
    rw [hgetb k (by omega)]; exact hb k (by omega)
  have h0p : (0#u64).val < p := by decide
  obtain ⟨d0, d1, d7, d8, pa, pb, el0, hlenp, hlt2, hpa, hpb, hd0, hd1, hd7, hd8,
      hs0, hs1, hs7, hs8⟩ :=
    dot_product_loop0_correct (n.val + 1) 0#u64 0#u64 0#u64 0#u64 a_eq b_eq
      (by omega) (by omega) ha_eq hb_eq h0p h0p h0p h0p
  have htail : ∃ d01 d11 d71 d81 : U64,
      (if decide (pa.val.length = 0) then ok (d0, d1, d7, d8)
       else do
          let b2 ← core.slice.Slice.is_empty pb
          if b2 then ok (d0, d1, d7, d8)
          else
            let q ← Slice.index_usize pa 0#usize
            let i2 ← Array.index_usize q 0#usize
            let a0 ← lift (UScalar.cast .U64 i2)
            let i3 ← Array.index_usize q 1#usize
            let a1 ← lift (UScalar.cast .U64 i3)
            let i4 ← Array.index_usize q 3#usize
            let a3 ← lift (UScalar.cast .U64 i4)
            let i5 ← Array.index_usize q 4#usize
            let a4 ← lift (UScalar.cast .U64 i5)
            let q1 ← Slice.index_usize pb 0#usize
            let i6 ← Array.index_usize q1 0#usize
            let b0 ← lift (UScalar.cast .U64 i6)
            let i7 ← Array.index_usize q1 1#usize
            let b11 ← lift (UScalar.cast .U64 i7)
            let i8 ← Array.index_usize q1 3#usize
            let b3 ← lift (UScalar.cast .U64 i8)
            let i9 ← Array.index_usize q1 4#usize
            let b4 ← lift (UScalar.cast .U64 i9)
            let i10 ← lift (core.num.U64.wrapping_mul a0 b0)
            let i11 ← lift (core.num.U64.wrapping_add d0 i10)
            let d02 ← i11 % koala_bear.quintic.P_U64
            let i12 ← lift (core.num.U64.wrapping_mul a0 b11)
            let i13 ← lift (core.num.U64.wrapping_add d1 i12)
            let i14 ← lift (core.num.U64.wrapping_mul a1 b0)
            let i15 ← lift (core.num.U64.wrapping_add i13 i14)
            let d12 ← i15 % koala_bear.quintic.P_U64
            let i16 ← lift (core.num.U64.wrapping_mul a3 b4)
            let i17 ← lift (core.num.U64.wrapping_add d7 i16)
            let i18 ← lift (core.num.U64.wrapping_mul a4 b3)
            let i19 ← lift (core.num.U64.wrapping_add i17 i18)
            let d72 ← i19 % koala_bear.quintic.P_U64
            let i20 ← lift (core.num.U64.wrapping_mul a4 b4)
            let i21 ← lift (core.num.U64.wrapping_add d8 i20)
            let d82 ← i21 % koala_bear.quintic.P_U64
            ok (d02, d12, d72, d82)) = .ok (d01, d11, d71, d81) ∧
      d01.val < p ∧ d11.val < p ∧ d71.val < p ∧ d81.val < p ∧
      (d01.val : F) = ∑ k ∈ Finset.range a_eq.val.length,
          cLimb (a_eq.val.getD k default) 0 * cLimb (b_eq.val.getD k default) 0 ∧
      (d11.val : F) = ∑ k ∈ Finset.range a_eq.val.length,
          (cLimb (a_eq.val.getD k default) 0 * cLimb (b_eq.val.getD k default) 1 +
           cLimb (a_eq.val.getD k default) 1 * cLimb (b_eq.val.getD k default) 0) ∧
      (d71.val : F) = ∑ k ∈ Finset.range a_eq.val.length,
          (cLimb (a_eq.val.getD k default) 3 * cLimb (b_eq.val.getD k default) 4 +
           cLimb (a_eq.val.getD k default) 4 * cLimb (b_eq.val.getD k default) 3) ∧
      (d81.val : F) = ∑ k ∈ Finset.range a_eq.val.length,
          cLimb (a_eq.val.getD k default) 4 * cLimb (b_eq.val.getD k default) 4 := by
    by_cases hemp : pa.val.length = 0
    · refine ⟨d0, d1, d7, d8, by simp [hemp], hd0, hd1, hd7, hd8, ?_, ?_, ?_, ?_⟩
      · simpa [hemp] using hs0
      · simpa [hemp] using hs1
      · simpa [hemp] using hs7
      · simpa [hemp] using hs8
    · have hpa1 : pa.val.length = 1 := by omega
      have hpb1 : pb.val.length = 1 := by omega
      have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
      have hqa := hpa 0 (by omega); have hqb := hpb 0 (by omega)
      have f0 := fits_rem (fits_add (fits_lt_p hd0) (fits_mul (fits_cast hqa.1) (fits_cast hqb.1) P2) (by decide))
      have f1 := fits_rem (fits_add (fits_add (fits_lt_p hd1)
        (fits_mul (fits_cast hqa.1) (fits_cast hqb.2.1) P2) (by decide))
        (fits_mul (fits_cast hqa.2.1) (fits_cast hqb.1) P2) (by decide))
      have f7 := fits_rem (fits_add (fits_add (fits_lt_p hd7)
        (fits_mul (fits_cast hqa.2.2.2.1) (fits_cast hqb.2.2.2.2) P2) (by decide))
        (fits_mul (fits_cast hqa.2.2.2.2) (fits_cast hqb.2.2.2.1) P2) (by decide))
      have f8 := fits_rem (fits_add (fits_lt_p hd8) (fits_mul (fits_cast hqa.2.2.2.2) (fits_cast hqb.2.2.2.2) P2) (by decide))
      let d02 := umod (core.num.U64.wrapping_add d0
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 0))))
        koala_bear.quintic.P_U64
      let d12 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add d1
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 1))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 1)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 0))))
        koala_bear.quintic.P_U64
      let d72 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add d7
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 3)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 4))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 3))))
        koala_bear.quintic.P_U64
      let d82 := umod (core.num.U64.wrapping_add d8
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 4))))
        koala_bear.quintic.P_U64
      refine ⟨d02, d12, d72, d82, ?_,
        by dsimp only [d02]; have := f0.1; simp only [p, KoalaBear.pKB] at *; omega,
        by dsimp only [d12]; have := f1.1; simp only [p, KoalaBear.pKB] at *; omega,
        by dsimp only [d72]; have := f7.1; simp only [p, KoalaBear.pKB] at *; omega,
        by dsimp only [d82]; have := f8.1; simp only [p, KoalaBear.pKB] at *; omega, ?_, ?_, ?_, ?_⟩
      · simp only [hemp, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ok_bind (slice_is_empty_eq pb) ?_
        simp only [show pb.val.length ≠ 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega),
          q5_idx0, q5_idx1, q5_idx3, q5_idx4, lift, remPQ, Bind.bind, bind_ok]
        rfl
      · dsimp only [d02]; rw [f0.2]; rw [hpa1, Finset.sum_range_one] at hs0; simpa [cLimb] using hs0
      · dsimp only [d12]; rw [f1.2]; rw [hpa1, Finset.sum_range_one] at hs1; simpa [cLimb, add_assoc] using hs1
      · dsimp only [d72]; rw [f7.2]; rw [hpa1, Finset.sum_range_one] at hs7; simpa [cLimb, add_assoc] using hs7
      · dsimp only [d82]; rw [f8.2]; rw [hpa1, Finset.sum_range_one] at hs8; simpa [cLimb] using hs8
  obtain ⟨d01, d11, d71, d81, etail, hd01, hd11, hd71, hd81, vd01, vd11, vd71, vd81⟩ := htail
  obtain ⟨d2, d3, d6, el1, hd2, hd3, hd6, vd2, vd3, vd6⟩ :=
    dot_product_loop1_correct (n.val + 1) 0#u64 0#u64 0#u64 a_eq b_eq
      (by omega) (by omega) ha_eq hb_eq h0p h0p h0p
  obtain ⟨d4, d5, el2, hd4, hd5, vd4, vd5⟩ :=
    dot_product_loop2_correct (n.val + 1) 0#u64 0#u64 a_eq b_eq
      (by omega) (by omega) ha_eq hb_eq h0p h0p

  obtain ⟨r0, er0, cr0, vr0⟩ := fits_red1 (fits_sub_lt_p (fits_add (fits_lt_p hd01) (fits_lt_p hd5) (by decide)) (fits_lt_p hd81) (by decide))
  obtain ⟨r1, er1, cr1, vr1⟩ := fits_red1 (fits_add (fits_lt_p hd11) (fits_lt_p hd6) (by decide))
  obtain ⟨r2, er2, cr2, vr2⟩ := fits_red1 (fits_sub_lt_p (fits_add (fits_add (fits_lt_p hd2) (fits_lt_p hd71) (by decide)) (fits_lt_p hd81) (by decide)) (fits_lt_p hd5) (by decide))
  obtain ⟨r3, er3, cr3, vr3⟩ := fits_red1 (fits_sub_lt_p (fits_add (fits_lt_p hd3) (fits_lt_p hd81) (by decide)) (fits_lt_p hd6) (by decide))
  obtain ⟨r4, er4, cr4, vr4⟩ := fits_red1 (fits_sub_lt_p (fits_lt_p hd4) (fits_lt_p hd71) (by decide))
  refine ⟨five r0 r1 r2 r3 r4, ?_, ⟨cr0, cr1, cr2, cr3, cr4⟩, ?_⟩
  · unfold koala_bear.quintic.Quintic.dot_product
    have hmin_ok : (if Slice.len a < Slice.len b then ok (Slice.len a) else ok (Slice.len b)) = .ok n := by
      by_cases h : Slice.len a < Slice.len b <;> simp [n, h]
    refine ok_bind hmin_ok ?_
    refine ok_bind (slice_range_to_ok a n (by omega)) ?_
    refine ok_bind (slice_range_to_ok b n (by omega)) ?_
    refine ok_bind el0 ?_
    refine ok_bind (slice_is_empty_eq pa) ?_
    refine ok_bind etail ?_
    refine ok_bind el1 ?_
    refine ok_bind el2 ?_
    refine ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind er0 ?_)))
    refine ok_bind (rfl : lift _ = .ok _) (ok_bind er1 ?_)
    refine ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind er2 ?_))))
    refine ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind er3 ?_)))
    exact ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind er4 rfl))
  · rw [abs_five, vr0, vr1, vr2, vr3, vr4, vd01, vd11, vd71, vd81]
    simp only [UScalar.ofNatCore_val_eq, Nat.cast_zero, zero_add] at vd2 vd3 vd4 vd5 vd6
    rw [vd2, vd3, vd4, vd5, vd6]
    have hsum_eval : ∀ (f0 f1 f2 f3 f4 : ℕ → F),
        eval5 (∑ k ∈ Finset.range a_eq.val.length, f0 k)
              (∑ k ∈ Finset.range a_eq.val.length, f1 k)
              (∑ k ∈ Finset.range a_eq.val.length, f2 k)
              (∑ k ∈ Finset.range a_eq.val.length, f3 k)
              (∑ k ∈ Finset.range a_eq.val.length, f4 k) =
        ∑ k ∈ Finset.range a_eq.val.length, eval5 (f0 k) (f1 k) (f2 k) (f3 k) (f4 k) := by
      intro f0 f1 f2 f3 f4
      simp only [eval5, map_sum, Finset.sum_mul, Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [hsum_eval, ha_len, ← hn_val]
    apply Finset.sum_congr rfl
    intro k hk; rw [Finset.mem_range] at hk
    rw [hgeta k hk, hgetb k hk, absF5, absF5, ← eval5_mul]
    congr 1 <;> simp only [cLimb] <;> ring


/-! ## `batch_inv` -/

private theorem batch_inv_loop0_step
    (vals : Slice koala_bear.quintic.Quintic) (n : Usize)
    (scratch : Slice koala_bear.quintic.Quintic) (acc : koala_bear.quintic.Quintic) (i : Usize) :
    koala_bear.quintic.Quintic.batch_inv_loop0 vals n scratch acc i =
      (do let r ← koala_bear.quintic.Quintic.batch_inv_loop0.body vals n scratch acc i
          match r with
          | .cont (sc1, acc1, i1) =>
            koala_bear.quintic.Quintic.batch_inv_loop0 vals n sc1 acc1 i1
          | .done res => ok res) := by
  unfold koala_bear.quintic.Quintic.batch_inv_loop0; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem batch_inv_loop1_step
    (vals scratch : Slice koala_bear.quintic.Quintic) (inv : koala_bear.quintic.Quintic) (j : Usize) :
    koala_bear.quintic.Quintic.batch_inv_loop1 vals scratch inv j =
      (do let r ← koala_bear.quintic.Quintic.batch_inv_loop1.body scratch vals inv j
          match r with
          | .cont (vals1, inv1, j1) =>
            koala_bear.quintic.Quintic.batch_inv_loop1 vals1 scratch inv1 j1
          | .done res => ok res) := by
  unfold koala_bear.quintic.Quintic.batch_inv_loop1; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem batch_inv_loop0_correct
    (vals : Slice koala_bear.quintic.Quintic) (n : Usize) (hn : n.val = vals.val.length)
    (hvals : ∀ k < n.val, Canon5 (vals.val.getD k default)) :
    ∀ (m : ℕ) (i : Usize) (scratch : Slice koala_bear.quintic.Quintic) (acc : koala_bear.quintic.Quintic),
      i.val + m = n.val → scratch.val.length = n.val →
      Canon5 acc →
      absF5 acc = ∏ k ∈ Finset.range i.val, absF5 (vals.val.getD k default) →
      (∀ k < i.val, Canon5 (scratch.val.getD k default) ∧
        absF5 (scratch.val.getD k default) = ∏ j ∈ Finset.range k, absF5 (vals.val.getD j default)) →
      ∃ sc' acc',
        koala_bear.quintic.Quintic.batch_inv_loop0 vals n scratch acc i = .ok (sc', acc') ∧
        sc'.val.length = n.val ∧ Canon5 acc' ∧
        absF5 acc' = ∏ k ∈ Finset.range n.val, absF5 (vals.val.getD k default) ∧
        (∀ k < n.val, Canon5 (sc'.val.getD k default) ∧
          absF5 (sc'.val.getD k default) = ∏ j ∈ Finset.range k, absF5 (vals.val.getD j default)) := by
  intro m
  induction m with
  | zero =>
    intro i scratch acc him hsc hacc vacc hpref
    rw [batch_inv_loop0_step]
    unfold koala_bear.quintic.Quintic.batch_inv_loop0.body
    have hni : ¬(i < n) := by change ¬(i.val < n.val); omega
    refine ⟨scratch, acc, ?_, hsc, hacc, by rwa [show i.val = n.val by omega] at vacc,
      by rwa [show i.val = n.val by omega] at hpref⟩
    simp only [hni, ↓reduceIte, bind_ok]
  | succ m ih =>
    intro i scratch acc him hsc hacc vacc hpref
    rw [batch_inv_loop0_step]
    unfold koala_bear.quintic.Quintic.batch_inv_loop0.body
    have hi : i < n := by change i.val < n.val; omega
    obtain ⟨acc1, eacc1, cacc1, vacc1⟩ := mul_correct acc (vals.val.getD i.val default) hacc (hvals i.val (by omega))
    let sc1 := scratch.set i acc
    have hsc1_len : sc1.val.length = n.val := by simp [sc1, Slice.set, hsc]
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have h := add_usize_val (a := i) (b := 1#usize) (by have := n.hBounds; simp only [UScalar.ofNatCore_val_eq] at *; omega)
      simpa using h
    have hpref1 : ∀ k < i.val + 1, Canon5 (sc1.val.getD k default) ∧
        absF5 (sc1.val.getD k default) = ∏ j ∈ Finset.range k, absF5 (vals.val.getD j default) := by
      intro k hk
      by_cases hki : k = i.val
      · subst hki
        rw [slice_set_getD_self scratch i acc (by omega)]; exact ⟨hacc, vacc⟩
      · rw [slice_set_getD_ne scratch i acc k (Ne.symm hki)]; exact hpref k (by omega)
    obtain ⟨sc', acc', heq, hlen', cacc', vacc', hpref'⟩ :=
      ih (core.num.Usize.wrapping_add i 1#usize) sc1 acc1
        (by omega) hsc1_len cacc1
        (by rw [hi1, Finset.prod_range_succ, ← vacc, vacc1])
        (by rw [hi1]; exact hpref1)
    refine ⟨sc', acc', ?_, hlen', cacc', vacc', hpref'⟩
    simp only [hi, ↓reduceIte,
      slice_upd_k scratch i acc (by omega), slice_idx_k vals i i.val rfl (by omega),
      eacc1, lift, bind_ok]
    exact heq

private theorem batch_inv_loop1_correct
    (vals0 scratch : Slice koala_bear.quintic.Quintic) (n : Usize)
    (hn0 : n.val = vals0.val.length) (hsc : scratch.val.length = n.val)
    (hvals0 : ∀ k < n.val, Canon5 (vals0.val.getD k default))
    (hpref : ∀ k < n.val, Canon5 (scratch.val.getD k default) ∧
      absF5 (scratch.val.getD k default) = ∏ j ∈ Finset.range k, absF5 (vals0.val.getD j default)) :
    ∀ (j : Usize) (vals : Slice koala_bear.quintic.Quintic) (inv : koala_bear.quintic.Quintic),
      j.val ≤ n.val → vals.val.length = n.val →
      (∀ k < j.val, vals.val.getD k default = vals0.val.getD k default) →
      (∀ k, j.val ≤ k → k < n.val →
        Canon5 (vals.val.getD k default) ∧
        absF5 (vals0.val.getD k default) * absF5 (vals.val.getD k default) = 1) →
      Canon5 inv →
      (∏ k ∈ Finset.range j.val, absF5 (vals0.val.getD k default)) * absF5 inv = 1 →
      ∃ vals',
        koala_bear.quintic.Quintic.batch_inv_loop1 vals scratch inv j = .ok vals' ∧
        vals'.val.length = n.val ∧
        (∀ k < n.val, Canon5 (vals'.val.getD k default) ∧
          absF5 (vals0.val.getD k default) * absF5 (vals'.val.getD k default) = 1) := by
  have haux : ∀ (m : ℕ) (j : Usize) (vals : Slice koala_bear.quintic.Quintic)
      (inv : koala_bear.quintic.Quintic),
      j.val = m → j.val ≤ n.val → vals.val.length = n.val →
      (∀ k < j.val, vals.val.getD k default = vals0.val.getD k default) →
      (∀ k, j.val ≤ k → k < n.val →
        Canon5 (vals.val.getD k default) ∧
        absF5 (vals0.val.getD k default) * absF5 (vals.val.getD k default) = 1) →
      Canon5 inv →
      (∏ k ∈ Finset.range j.val, absF5 (vals0.val.getD k default)) * absF5 inv = 1 →
      ∃ vals',
        koala_bear.quintic.Quintic.batch_inv_loop1 vals scratch inv j = .ok vals' ∧
        vals'.val.length = n.val ∧
        (∀ k < n.val, Canon5 (vals'.val.getD k default) ∧
          absF5 (vals0.val.getD k default) * absF5 (vals'.val.getD k default) = 1) := by
    intro m
    induction m with
    | zero =>
      intro j vals inv hj _ hlen _ hdone _ _
      rw [batch_inv_loop1_step]
      unfold koala_bear.quintic.Quintic.batch_inv_loop1.body
      have hnj : ¬(j > 0#usize) := by change ¬(j.val > 0); omega
      refine ⟨vals, ?_, hlen, fun k hk => hdone k (by omega) hk⟩
      simp only [hnj, ↓reduceIte, bind_ok]
    | succ m ih =>
      intro j vals inv hj hjn hlen hlo hhi hinv vinv
      rw [batch_inv_loop1_step]
      unfold koala_bear.quintic.Quintic.batch_inv_loop1.body
      have hj0 : j > 0#usize := by change j.val > 0; omega
      let j1 := core.num.Usize.wrapping_sub j 1#usize
      have hj1 : j1.val = m := by
        have h := sub_usize_val (a := j) (b := 1#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega)
        simpa [j1, hj] using h
      have hcur_eq : vals.val.getD m default = vals0.val.getD m default := hlo m (by omega)
      have hcur_c : Canon5 (vals.val.getD m default) := by rw [hcur_eq]; exact hvals0 m (by omega)
      obtain ⟨csc, vsc⟩ := hpref m (by omega)
      obtain ⟨q1, eq1, cq1, vq1⟩ := mul_correct (scratch.val.getD m default) inv csc hinv
      obtain ⟨inv1, einv1, cinv1, vinv1⟩ := mul_correct inv (vals.val.getD m default) hinv hcur_c
      let vals1 := vals.set j1 q1
      have hv1_len : vals1.val.length = n.val := by simp [vals1, Slice.set, hlen]
      have hprod_split :
          (∏ k ∈ Finset.range (m + 1), absF5 (vals0.val.getD k default)) =
          (∏ k ∈ Finset.range m, absF5 (vals0.val.getD k default)) * absF5 (vals0.val.getD m default) :=
        Finset.prod_range_succ _ m
      rw [hj, hprod_split] at vinv
      have hq1_inv : absF5 (vals0.val.getD m default) * absF5 q1 = 1 := by
        rw [vq1, vsc]; linear_combination vinv
      have hinv1_prod : (∏ k ∈ Finset.range m, absF5 (vals0.val.getD k default)) * absF5 inv1 = 1 := by
        rw [vinv1, hcur_eq]; linear_combination vinv
      obtain ⟨vals', heq, hlen', hdone'⟩ :=
        ih j1 vals1 inv1 hj1 (by omega) hv1_len
          (fun k hk => by
            rw [slice_set_getD_ne vals j1 q1 k (by omega)]; exact hlo k (by omega))
          (fun k hk1 hk2 => by
            by_cases hkm : k = m
            · subst hkm
              have hget : vals1.val.getD k default = q1 := by
                have h := slice_set_getD_self vals j1 q1 (by omega)
                rwa [hj1] at h
              rw [hget]; exact ⟨cq1, hq1_inv⟩
            · rw [slice_set_getD_ne vals j1 q1 k (by omega)]; exact hhi k (by omega) hk2)
          cinv1 (by rw [hj1]; exact hinv1_prod)
      refine ⟨vals', ?_, hlen', hdone'⟩
      simp only [hj0, ↓reduceIte, lift, bind_ok]
      rw [slice_idx_k vals j1 m hj1 (by omega), bind_ok,
        slice_idx_k scratch j1 m hj1 (by omega), bind_ok, eq1, bind_ok,
        slice_upd_k vals j1 q1 (by omega), bind_ok, einv1, bind_ok, bind_ok]
      exact heq
  intro j vals inv hjn hlen hlo hhi hinv vinv
  exact haux j.val j vals inv rfl hjn hlen hlo hhi hinv vinv

theorem batch_inv_correct (vals scratch : Slice koala_bear.quintic.Quintic)
    (hvals : ∀ k < vals.val.length, Canon5 (vals.val.getD k default)) :
    (vals.val.length = 0 → koala_bear.quintic.Quintic.batch_inv vals scratch = .ok (true, vals, scratch)) ∧
    (vals.val.length > 0 → scratch.val.length < vals.val.length →
      koala_bear.quintic.Quintic.batch_inv vals scratch = .ok (false, vals, scratch)) ∧
    (vals.val.length > 0 → vals.val.length ≤ scratch.val.length →
      ((∃ k < vals.val.length, absF5 (vals.val.getD k default) = 0) →
        ∃ sc', koala_bear.quintic.Quintic.batch_inv vals scratch = .ok (false, vals, sc')) ∧
      ((∀ k < vals.val.length, absF5 (vals.val.getD k default) ≠ 0) →
        ∃ vals' sc', koala_bear.quintic.Quintic.batch_inv vals scratch = .ok (true, vals', sc') ∧
          vals'.val.length = vals.val.length ∧
          (∀ k < vals.val.length, Canon5 (vals'.val.getD k default) ∧
            absF5 (vals.val.getD k default) * absF5 (vals'.val.getD k default) = 1))) := by
  have hlen_zero : Slice.len vals = 0#usize ↔ vals.val.length = 0 := by
    constructor
    · intro h; have := congrArg UScalar.val h; simpa [Slice.len_val, Slice.length] using this
    · intro h; apply UScalar.val_eq_imp; simpa [Slice.len_val, Slice.length] using h
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    unfold koala_bear.quintic.Quintic.batch_inv
    simp [hlen_zero.mpr h0]
  · intro hpos hlt
    unfold koala_bear.quintic.Quintic.batch_inv
    have hne : Slice.len vals ≠ 0#usize := fun h => by have := hlen_zero.mp h; omega
    have hsc_lt : Slice.len scratch < Slice.len vals := by
      change (Slice.len scratch).val < (Slice.len vals).val
      simpa [Slice.len_val, Slice.length] using hlt
    simp [hne, hsc_lt]
  · intro hpos hle
    have hne : Slice.len vals ≠ 0#usize := fun h => by have := hlen_zero.mp h; omega
    have hsc_ge : ¬(Slice.len scratch < Slice.len vals) := by
      change ¬((Slice.len scratch).val < (Slice.len vals).val)
      simpa [Slice.len_val, Slice.length] using hle
    let n := Slice.len vals
    have hn_val : n.val = vals.val.length := by simp [n, Slice.len_val, Slice.length]
    let sc0 : Slice koala_bear.quintic.Quintic := Slice.from (scratch.val.slice 0 n.val) (by scalar_tac)
    have hsc0_len : sc0.val.length = n.val := by
      simp [sc0, List.slice]; omega
    have him : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice koala_bear.quintic.Quintic) scratch { «end» := n } =
        .ok (sc0, fun o => Slice.from (List.setSlice! scratch.val 0 o.val) (by scalar_tac)) := by
      have hle' : n.val ≤ scratch.length := by simpa [Slice.length, hn_val] using hle
      simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
        UScalar.le_equiv, Slice.length] at hle' ⊢
      simp [hle', sc0]
    obtain ⟨sc2, acc, el0, hsc2_len, cacc, vacc, hpref⟩ :=
      batch_inv_loop0_correct vals n hn_val (by simpa [hn_val] using hvals)
        n.val 0#usize sc0 koala_bear.quintic.Quintic.ONE (by simp) hsc0_len one_correct.1
        (by simp [one_correct.2]) (fun k hk => by simp at hk)
    obtain ⟨hinv0, hinv1⟩ := inv_f_correct acc cacc
    constructor
    · rintro ⟨k, hk, hzk⟩
      have hacc0 : absF5 acc = 0 := by
        rw [vacc, hn_val]
        exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) hzk
      refine ⟨Slice.from (List.setSlice! scratch.val 0 sc2.val) (by scalar_tac), ?_⟩
      unfold koala_bear.quintic.Quintic.batch_inv
      simp only [hne, hsc_ge, ↓reduceIte]
      refine ok_bind him (ok_bind el0 (ok_bind (hinv0 hacc0) rfl))
    · intro hnz
      have hacc_ne : absF5 acc ≠ 0 := by
        rw [vacc, hn_val]
        exact Finset.prod_ne_zero_iff.mpr (fun k hk => hnz k (Finset.mem_range.mp hk))
      obtain ⟨iv, eiv, civ, viv⟩ := hinv1 hacc_ne
      obtain ⟨vals', el1, hv'_len, hdone⟩ :=
        batch_inv_loop1_correct vals sc2 n hn_val hsc2_len (by simpa [hn_val] using hvals) hpref
          n vals iv le_rfl hn_val.symm (fun _ _ => rfl) (fun _ h1 h2 => by omega)
          civ (by rw [← vacc]; exact viv)
      refine ⟨vals', Slice.from (List.setSlice! scratch.val 0 sc2.val) (by scalar_tac), ?_,
        by rw [hv'_len, hn_val], by simpa [hn_val] using hdone⟩
      unfold koala_bear.quintic.Quintic.batch_inv
      simp only [hne, hsc_ge, ↓reduceIte]
      refine ok_bind him (ok_bind el0 (ok_bind eiv (ok_bind el1 rfl)))

private theorem batch_inv_into_loop1_step
    (xs out : Slice koala_bear.quintic.Quintic) (inv : koala_bear.quintic.Quintic) (j : Usize) :
    koala_bear.quintic.Quintic.batch_inv_into_loop1 xs out inv j =
      (do let r ← koala_bear.quintic.Quintic.batch_inv_into_loop1.body xs out inv j
          match r with
          | .cont (out1, inv1, j1) =>
            koala_bear.quintic.Quintic.batch_inv_into_loop1 xs out1 inv1 j1
          | .done res => ok res) := by
  unfold koala_bear.quintic.Quintic.batch_inv_into_loop1; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

theorem batch_inv_into_correct (xs out : Slice koala_bear.quintic.Quintic)
    (hxs : ∀ k < xs.val.length, Canon5 (xs.val.getD k default)) :
    (out.val.length ≠ xs.val.length →
      koala_bear.quintic.Quintic.batch_inv_into xs out = .ok (false, out)) ∧
    (out.val.length = xs.val.length → xs.val.length = 0 →
      koala_bear.quintic.Quintic.batch_inv_into xs out = .ok (true, out)) ∧
    (out.val.length = xs.val.length → xs.val.length > 0 →
      ((∃ k < xs.val.length, absF5 (xs.val.getD k default) = 0) →
        ∃ out', koala_bear.quintic.Quintic.batch_inv_into xs out = .ok (false, out')) ∧
      ((∀ k < xs.val.length, absF5 (xs.val.getD k default) ≠ 0) →
        ∃ out', koala_bear.quintic.Quintic.batch_inv_into xs out = .ok (true, out') ∧
          out'.val.length = xs.val.length ∧
          (∀ k < xs.val.length, Canon5 (out'.val.getD k default) ∧
            absF5 (xs.val.getD k default) * absF5 (out'.val.getD k default) = 1))) := by
  have hlen_zero : Slice.len xs = 0#usize ↔ xs.val.length = 0 := by
    constructor
    · intro h; have := congrArg UScalar.val h; simpa [Slice.len_val, Slice.length] using this
    · intro h; apply UScalar.val_eq_imp; simpa [Slice.len_val, Slice.length] using h
  refine ⟨?_, ?_, ?_⟩
  · intro hne_len
    have hne : (Slice.len out != Slice.len xs) = true := by
      apply bne_iff_ne.mpr
      intro h; apply hne_len; have := congrArg UScalar.val h; simpa [Slice.len_val, Slice.length] using this
    unfold koala_bear.quintic.Quintic.batch_inv_into
    simp [hne]
  · intro heq_len h0
    have heq : ¬((Slice.len out != Slice.len xs) = true) := by
      intro h
      exact bne_iff_ne.mp h (by apply UScalar.val_eq_imp; simpa [Slice.len_val, Slice.length] using heq_len)
    unfold koala_bear.quintic.Quintic.batch_inv_into
    simp only [heq, Bool.false_eq_true, ↓reduceIte]
    simp only [hlen_zero.mpr h0, ↓reduceIte]
  · intro heq_len hpos
    have heq : ¬((Slice.len out != Slice.len xs) = true) := by
      intro h
      exact bne_iff_ne.mp h (by apply UScalar.val_eq_imp; simpa [Slice.len_val, Slice.length] using heq_len)
    have hne0 : Slice.len xs ≠ 0#usize := fun h => by have := hlen_zero.mp h; omega
    let n := Slice.len xs
    have hn_val : n.val = xs.val.length := by simp [n, Slice.len_val, Slice.length]
    have hloop0_eq :
        koala_bear.quintic.Quintic.batch_inv_into_loop0 xs out n koala_bear.quintic.Quintic.ONE 0#usize =
        koala_bear.quintic.Quintic.batch_inv_loop0 xs n out koala_bear.quintic.Quintic.ONE 0#usize := rfl
    obtain ⟨out1, acc, el0, hout1_len, cacc, vacc, hpref⟩ :=
      batch_inv_loop0_correct xs n hn_val (by simpa [hn_val] using hxs)
        n.val 0#usize out koala_bear.quintic.Quintic.ONE (by simp) (by omega) one_correct.1
        (by simp [one_correct.2]) (fun k hk => by simp at hk)
    rw [← hloop0_eq] at el0
    obtain ⟨hinv0, hinv1⟩ := inv_f_correct acc cacc
    constructor
    · rintro ⟨k, hk, hzk⟩
      have hacc0 : absF5 acc = 0 := by
        rw [vacc, hn_val]
        exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) hzk
      refine ⟨out1, ?_⟩
      unfold koala_bear.quintic.Quintic.batch_inv_into
      simp only [heq, hne0, ↓reduceIte]
      refine ok_bind el0 (ok_bind (hinv0 hacc0) rfl)
    · intro hnz
      have hacc_ne : absF5 acc ≠ 0 := by
        rw [vacc, hn_val]
        exact Finset.prod_ne_zero_iff.mpr (fun k hk => hnz k (Finset.mem_range.mp hk))
      obtain ⟨iv, eiv, civ, viv⟩ := hinv1 hacc_ne
      have hloop1 : ∀ (m : ℕ) (j : Usize) (os : Slice koala_bear.quintic.Quintic) (inv : koala_bear.quintic.Quintic),
          j.val = m → j.val ≤ n.val → os.val.length = n.val →
          (∀ k < j.val, Canon5 (os.val.getD k default) ∧
            absF5 (os.val.getD k default) = ∏ r ∈ Finset.range k, absF5 (xs.val.getD r default)) →
          (∀ k, j.val ≤ k → k < n.val → Canon5 (os.val.getD k default) ∧
            absF5 (xs.val.getD k default) * absF5 (os.val.getD k default) = 1) →
          Canon5 inv →
          (∏ k ∈ Finset.range j.val, absF5 (xs.val.getD k default)) * absF5 inv = 1 →
          ∃ os', koala_bear.quintic.Quintic.batch_inv_into_loop1 xs os inv j = .ok os' ∧
            os'.val.length = n.val ∧
            (∀ k < n.val, Canon5 (os'.val.getD k default) ∧
              absF5 (xs.val.getD k default) * absF5 (os'.val.getD k default) = 1) := by
        intro m
        induction m with
        | zero =>
          intro j os inv hj _ hlen _ hdone _ _
          rw [batch_inv_into_loop1_step]
          unfold koala_bear.quintic.Quintic.batch_inv_into_loop1.body
          have hnj : ¬(j > 0#usize) := by change ¬(j.val > 0); omega
          refine ⟨os, ?_, hlen, fun k hk => hdone k (by omega) hk⟩
          simp only [hnj, ↓reduceIte, bind_ok]
        | succ m ih =>
          intro j os inv hj hjn hlen hlo hhi hinv vinv
          rw [batch_inv_into_loop1_step]
          unfold koala_bear.quintic.Quintic.batch_inv_into_loop1.body
          have hj0 : j > 0#usize := by change j.val > 0; omega
          let j1 := core.num.Usize.wrapping_sub j 1#usize
          have hj1 : j1.val = m := by
            have h := sub_usize_val (a := j) (b := 1#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega)
            simpa [j1, hj] using h
          obtain ⟨csc, vsc⟩ := hlo m (by omega)
          obtain ⟨q1, eq1, cq1, vq1⟩ := mul_correct (os.val.getD m default) inv csc hinv
          obtain ⟨inv1, einv1, cinv1, vinv1⟩ := mul_correct inv (xs.val.getD m default) hinv (hxs m (by omega))
          let os1 := os.set j1 q1
          have hos1_len : os1.val.length = n.val := by simp [os1, Slice.set, hlen]
          have hprod_split :
              (∏ k ∈ Finset.range (m + 1), absF5 (xs.val.getD k default)) =
              (∏ k ∈ Finset.range m, absF5 (xs.val.getD k default)) * absF5 (xs.val.getD m default) :=
            Finset.prod_range_succ _ m
          rw [hj, hprod_split] at vinv
          have hq1_inv : absF5 (xs.val.getD m default) * absF5 q1 = 1 := by
            rw [vq1, vsc]; linear_combination vinv
          have hinv1_prod : (∏ k ∈ Finset.range m, absF5 (xs.val.getD k default)) * absF5 inv1 = 1 := by
            rw [vinv1]; linear_combination vinv
          obtain ⟨os', heq', hlen', hdone'⟩ :=
            ih j1 os1 inv1 hj1 (by omega) hos1_len
              (fun k hk => by rw [slice_set_getD_ne os j1 q1 k (by omega)]; exact hlo k (by omega))
              (fun k hk1 hk2 => by
                by_cases hkm : k = m
                · subst hkm
                  have hget : os1.val.getD k default = q1 := by
                    have h := slice_set_getD_self os j1 q1 (by omega)
                    rwa [hj1] at h
                  rw [hget]; exact ⟨cq1, hq1_inv⟩
                · rw [slice_set_getD_ne os j1 q1 k (by omega)]; exact hhi k (by omega) hk2)
              cinv1 (by rw [hj1]; exact hinv1_prod)
          refine ⟨os', ?_, hlen', hdone'⟩
          simp only [hj0, ↓reduceIte, lift, bind_ok]
          rw [slice_idx_k os j1 m hj1 (by omega), bind_ok, eq1, bind_ok,
            slice_upd_k os j1 q1 (by omega), bind_ok,
            slice_idx_k xs j1 m hj1 (by omega), bind_ok, einv1, bind_ok, bind_ok]
          exact heq'
      obtain ⟨out2, el1, hout2_len, hdone⟩ :=
        hloop1 n.val n out1 iv rfl le_rfl hout1_len hpref (fun _ h1 h2 => by omega)
          civ (by rw [← vacc]; exact viv)
      refine ⟨out2, ?_, by rw [hout2_len, hn_val], by simpa [hn_val] using hdone⟩
      unfold koala_bear.quintic.Quintic.batch_inv_into
      simp only [heq, hne0, ↓reduceIte]
      refine ok_bind el0 (ok_bind eiv (ok_bind el1 rfl))

/-! ## `eval_poly` -/

private theorem eval_poly_loop_step
    (coeffs : Slice koala_bear.quintic.Quintic) (px : koala_bear.quintic.Prepared)
    (acc : koala_bear.quintic.Quintic) (i : Usize) :
    koala_bear.quintic.Quintic.eval_poly_loop coeffs px acc i =
      (do let r ← koala_bear.quintic.Quintic.eval_poly_loop.body coeffs px acc i
          match r with
          | .cont (acc1, i1) =>
            koala_bear.quintic.Quintic.eval_poly_loop coeffs px acc1 i1
          | .done res => ok res) := by
  unfold koala_bear.quintic.Quintic.eval_poly_loop; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

theorem eval_poly_correct (coeffs : Slice koala_bear.quintic.Quintic) (x : koala_bear.quintic.Quintic)
    (hc : ∀ k < coeffs.val.length, Canon5 (coeffs.val.getD k default)) (hx : Canon5 x) :
    ∃ z, koala_bear.quintic.Quintic.eval_poly coeffs x = .ok z ∧ Canon5 z ∧
      absF5 z = ∑ k ∈ Finset.range coeffs.val.length, absF5 (coeffs.val.getD k default) * absF5 x ^ k := by
  obtain ⟨px, epx, vpx, cpx⟩ := prepared_new_correct x hx
  have hloop : ∀ (m : ℕ) (i : Usize) (acc : koala_bear.quintic.Quintic),
      i.val = m → i.val ≤ coeffs.val.length → Canon5 acc →
      ∃ z, koala_bear.quintic.Quintic.eval_poly_loop coeffs px acc i = .ok z ∧ Canon5 z ∧
        absF5 z = absF5 acc * absF5 x ^ m +
          ∑ k ∈ Finset.range m, absF5 (coeffs.val.getD k default) * absF5 x ^ k := by
    intro m
    induction m with
    | zero =>
      intro i acc hi _ hacc
      rw [eval_poly_loop_step]
      unfold koala_bear.quintic.Quintic.eval_poly_loop.body
      have hni : ¬(i > 0#usize) := by change ¬(i.val > 0); omega
      refine ⟨acc, ?_, hacc, by simp⟩
      simp only [hni, ↓reduceIte, bind_ok]
    | succ m ih =>
      intro i acc hi hilen hacc
      rw [eval_poly_loop_step]
      unfold koala_bear.quintic.Quintic.eval_poly_loop.body
      have hi0 : i > 0#usize := by change i.val > 0; omega
      let i1 := core.num.Usize.wrapping_sub i 1#usize
      have hi1 : i1.val = m := by
        have h := sub_usize_val (a := i) (b := 1#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega)
        simpa [i1, hi] using h
      obtain ⟨acc1, eacc1, cacc1, vacc1⟩ :=
        prepared_mul_add_correct px acc (coeffs.val.getD m default) cpx hacc (hc m (by omega))
      obtain ⟨z, ez, cz, vz⟩ := ih i1 acc1 hi1 (by omega) cacc1
      refine ⟨z, ?_, cz, ?_⟩
      · simp only [hi0, ↓reduceIte, lift, bind_ok]
        rw [slice_idx_k coeffs i1 m hi1 (by omega), bind_ok, eacc1, bind_ok, bind_ok]
        exact ez
      · rw [vz, vacc1, vpx, Finset.sum_range_succ, pow_succ]; ring
  obtain ⟨z, ez, cz, vz⟩ :=
    hloop coeffs.val.length (Slice.len coeffs) koala_bear.quintic.Quintic.ZERO
      (by simp [Slice.len_val, Slice.length]) le_rfl zero_correct.1
  refine ⟨z, ?_, cz, ?_⟩
  · unfold koala_bear.quintic.Quintic.eval_poly
    simp only [epx, ez, bind_ok]
  · rw [vz, zero_correct.2, zero_mul, zero_add]

/-! ## `baseP` and byte encoding (`from_le_bytes`, `write_le_bytes`, `to_le_bytes`) -/

def baseP (x : koala_bear.quintic.Quintic) : ℕ :=
  (q5Limb x 0).val + (q5Limb x 1).val * p + (q5Limb x 2).val * p ^ 2 +
    (q5Limb x 3).val * p ^ 3 + (q5Limb x 4).val * p ^ 4

theorem baseP_lt {x : koala_bear.quintic.Quintic} (hx : Canon5 x) : baseP x < p ^ 5 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hx
  unfold baseP
  have h1' : (q5Limb x 1).val ≤ p - 1 := by omega
  have h2' : (q5Limb x 2).val ≤ p - 1 := by omega
  have h3' : (q5Limb x 3).val ≤ p - 1 := by omega
  have h4' : (q5Limb x 4).val ≤ p - 1 := by omega
  have m1 := Nat.mul_le_mul_right p h1'
  have m2 := Nat.mul_le_mul_right (p ^ 2) h2'
  have m3 := Nat.mul_le_mul_right (p ^ 3) h3'
  have m4 := Nat.mul_le_mul_right (p ^ 4) h4'
  have hsum : (p - 1) + (p - 1) * p + (p - 1) * p ^ 2 + (p - 1) * p ^ 3 + (p - 1) * p ^ 4 < p ^ 5 := by
    decide
  omega

theorem baseP_zero_eq : baseP koala_bear.quintic.Quintic.ZERO = 0 := by
  unfold baseP koala_bear.quintic.Quintic.ZERO q5Limb; decide

theorem baseP_ne_zero_absF5 {x : koala_bear.quintic.Quintic} (hx : Canon5 x) (h : baseP x ≠ 0) :
    absF5 x ≠ 0 := by
  intro hz
  have h0 : eval5 ((q5Limb x 0).val : F) ((q5Limb x 1).val : F) ((q5Limb x 2).val : F)
      ((q5Limb x 3).val : F) ((q5Limb x 4).val : F) = eval5 0 0 0 0 0 := by
    simpa [absF5, eval5] using hz
  obtain ⟨e0, e1, e2, e3, e4⟩ := eval5_inj h0
  obtain ⟨h0p, h1p, h2p, h3p, h4p⟩ := hx
  have z0 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp e0) h0p
  have z1 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp e1) h1p
  have z2 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp e2) h2p
  have z3 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp e3) h3p
  have z4 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp e4) h4p
  apply h; unfold baseP; rw [z0, z1, z2, z3, z4]; decide

theorem u32_bytes_roundtrip (x : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x :=
  UScalar.eq_of_val_eq (by rw [u32_from_le_val, u32_to_le_val])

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

theorem list_setSlice!_eq {α : Type} (l s : List α) (k : ℕ) (hk : k + s.length ≤ l.length) :
    l.setSlice! k s = l.take k ++ s ++ l.drop (k + s.length) := by
  unfold List.setSlice!
  dsimp only
  have hmin : min s.length (l.length - k) = s.length := Nat.min_eq_left (by omega)
  rw [hmin, List.take_length]

theorem from_le_bytes_correct (b : Slice U8) :
    koala_bear.quintic.Quintic.from_le_bytes b = .ok (
      if b.val.length = 20 then
        let l := fun k => core.num.U32.from_le_bytes (Array.make 4#usize
          [b.val.getD (4 * k) default, b.val.getD (4 * k + 1) default,
           b.val.getD (4 * k + 2) default, b.val.getD (4 * k + 3) default])
        if (l 0).val < p ∧ (l 1).val < p ∧ (l 2).val < p ∧ (l 3).val < p ∧ (l 4).val < p then
          some (Array.make 5#usize [l 0, l 1, l 2, l 3, l 4])
        else none
      else none) := by
  unfold koala_bear.quintic.Quintic.from_le_bytes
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
      lift, bind_ok, from_limbs_correct, Canon5, q5Limb, Array.make_val,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rfl
  · simp [hne, hlen]

theorem write_le_bytes_correct (x : koala_bear.quintic.Quintic) (out : Array U8 20#usize) :
    ∃ bs : Array U8 20#usize, koala_bear.quintic.Quintic.write_le_bytes x out = .ok bs ∧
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
  let out1 := bk0 (Array.to_slice b0)
  obtain ⟨sl1, bk1, him1, hc1, hv1⟩ := array_index_mut_copy_range out1 b1 4#usize 8#usize (by decide) (by decide) (by decide)
  let out2 := bk1 (Array.to_slice b1)
  obtain ⟨sl2, bk2, him2, hc2, hv2⟩ := array_index_mut_copy_range out2 b2 8#usize 12#usize (by decide) (by decide) (by decide)
  let out3 := bk2 (Array.to_slice b2)
  obtain ⟨sl3, bk3, him3, hc3, hv3⟩ := array_index_mut_copy_range out3 b3 12#usize 16#usize (by decide) (by decide) (by decide)
  let out4 := bk3 (Array.to_slice b3)
  obtain ⟨sl4, bk4, him4, hc4, hv4⟩ := array_index_mut_copy_range out4 b4 16#usize 20#usize (by decide) (by decide) (by decide)
  refine ⟨bk4 (Array.to_slice b4), ?_, ?_⟩
  · unfold koala_bear.quintic.Quintic.write_le_bytes
    refine ok_bind him0 (ok_bind (q5_idx0 x) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind hc0 ?_))))
    refine ok_bind him1 (ok_bind (q5_idx1 x) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind hc1 ?_))))
    refine ok_bind him2 (ok_bind (q5_idx2 x) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind hc2 ?_))))
    refine ok_bind him3 (ok_bind (q5_idx3 x) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind hc3 ?_))))
    refine ok_bind him4 (ok_bind (q5_idx4 x) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind hc4 rfl))))
  · have hb0 : b0.val.length = 4 := b0.property
    have hb1 : b1.val.length = 4 := b1.property
    have hb2 : b2.val.length = 4 := b2.property
    have hb3 : b3.val.length = 4 := b3.property
    have hb4 : b4.val.length = 4 := b4.property
    have h0 : out1.val = b0.val ++ List.drop 4 out.val := by
      dsimp only [out1]; rw [hv0]; simp only [UScalar.ofNatCore_val_eq]
      rw [list_setSlice!_eq _ _ 0 (by rw [out.property, hb0]; decide)]; simp [hb0]
    have h1 : out2.val = (b0.val ++ b1.val) ++ List.drop 8 out.val := by
      dsimp only [out2]; rw [hv1]; simp only [UScalar.ofNatCore_val_eq]
      rw [list_setSlice!_eq _ _ 4 (by rw [out1.property, hb1]; decide), h0, hb1]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop,
        List.append_assoc]
      simp [hb0]
    have h2 : out3.val = (b0.val ++ b1.val ++ b2.val) ++ List.drop 12 out.val := by
      dsimp only [out3]; rw [hv2]; simp only [UScalar.ofNatCore_val_eq]
      rw [list_setSlice!_eq _ _ 8 (by rw [out2.property, hb2]; decide), h1, hb2]
      have hlen8 : (b0.val ++ b1.val).length = 8 := by simp [hb0, hb1]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop,
        List.append_assoc]
      simp [hlen8]
    have h3 : out4.val = (b0.val ++ b1.val ++ b2.val ++ b3.val) ++ List.drop 16 out.val := by
      dsimp only [out4]; rw [hv3]; simp only [UScalar.ofNatCore_val_eq]
      rw [list_setSlice!_eq _ _ 12 (by rw [out3.property, hb3]; decide), h2, hb3]
      have hlen12 : (b0.val ++ b1.val ++ b2.val).length = 12 := by simp [hb0, hb1, hb2]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop,
        List.append_assoc]
      simp [hlen12]
    rw [hv4]; simp only [UScalar.ofNatCore_val_eq]
    rw [list_setSlice!_eq _ _ 16 (by rw [out4.property, hb4]; decide), h3, hb4]
    have hlen16 : (b0.val ++ b1.val ++ b2.val ++ b3.val).length = 16 := by simp [hb0, hb1, hb2, hb3]
    have hdrop20 : List.drop 20 out.val = [] := List.drop_eq_nil_of_le (by rw [out.property]; decide)
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop]
    have h20 : 16 + (16 + 4 - (b0.val ++ b1.val ++ b2.val ++ b3.val).length) = 20 := by omega
    rw [h20, hdrop20, List.append_nil]

theorem to_le_bytes_correct (x : koala_bear.quintic.Quintic) :
    ∃ bs : Array U8 20#usize, koala_bear.quintic.Quintic.to_le_bytes x = .ok bs ∧
      bs.val = (core.num.U32.to_le_bytes (q5Limb x 0)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 1)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 2)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 3)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 4)).val :=
  write_le_bytes_correct x (Array.repeat 20#usize 0#u8)

theorem bytes_roundtrip (x : koala_bear.quintic.Quintic) (hx : Canon5 x) :
    ∃ bs : Array U8 20#usize, koala_bear.quintic.Quintic.to_le_bytes x = .ok bs ∧
      koala_bear.quintic.Quintic.from_le_bytes (Array.to_slice bs) = .ok (some x) := by
  obtain ⟨bs, ebs, vbs⟩ := to_le_bytes_correct x
  refine ⟨bs, ebs, ?_⟩
  rw [from_le_bytes_correct]
  have hlen : (Array.to_slice bs).val.length = 20 := by simp [Array.to_slice, bs.property]
  simp only [hlen, ↓reduceIte]
  set b0 := core.num.U32.to_le_bytes (q5Limb x 0)
  set b1 := core.num.U32.to_le_bytes (q5Limb x 1)
  set b2 := core.num.U32.to_le_bytes (q5Limb x 2)
  set b3 := core.num.U32.to_le_bytes (q5Limb x 3)
  set b4 := core.num.U32.to_le_bytes (q5Limb x 4)
  have hchunk : ∀ k < 5,
      core.num.U32.from_le_bytes (Array.make 4#usize
        [(Array.to_slice bs).val.getD (4 * k) default, (Array.to_slice bs).val.getD (4 * k + 1) default,
         (Array.to_slice bs).val.getD (4 * k + 2) default, (Array.to_slice bs).val.getD (4 * k + 3) default]) =
        q5Limb x k := by
    intro k hk
    have ha : Array.make 4#usize
        [(Array.to_slice bs).val.getD (4 * k) default, (Array.to_slice bs).val.getD (4 * k + 1) default,
         (Array.to_slice bs).val.getD (4 * k + 2) default, (Array.to_slice bs).val.getD (4 * k + 3) default] =
        core.num.U32.to_le_bytes (q5Limb x k) := by
      apply Aeneas.Std.Array.ext
      have he : (Array.to_slice bs).val = b0.val ++ b1.val ++ b2.val ++ b3.val ++ b4.val := by
        simpa [Array.to_slice] using vbs
      have e4 : ∀ (u : Array U8 4#usize), u.val =
          [u.val.getD 0 default, u.val.getD 1 default, u.val.getD 2 default, u.val.getD 3 default] :=
        fun u => len4 u.val default u.property
      have hb : (Array.to_slice bs).val =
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
    hchunk 4 (by decide)]
  simp only [h0, h1, h2, h3, h4, and_self, ↓reduceIte]
  exact congrArg (fun a => Result.ok (some a)) (expand_five x)

/-! ## Samplers (`ordinary_sample_f`, `gamma_sample_f`) -/

private def limbsVal (u : Array U32 8#usize) : ℕ :=
  ∑ k ∈ Finset.range 8, (u.val.getD k default).val * (2 ^ 32) ^ k

private theorem limbsVal_lt (u : Array U32 8#usize) : limbsVal u < 2 ^ 256 := by
  unfold limbsVal
  have hlt : ∀ k ∈ Finset.range 8, (u.val.getD k default).val ≤ 2 ^ 32 - 1 := fun k _ => by
    have := (u.val.getD k default).hBounds; rw [numBits32] at this; omega
  have hle : ∑ k ∈ Finset.range 8, (u.val.getD k default).val * (2 ^ 32) ^ k ≤
      ∑ k ∈ Finset.range 8, (2 ^ 32 - 1) * (2 ^ 32) ^ k :=
    Finset.sum_le_sum (fun k hk => Nat.mul_le_mul_right _ (hlt k hk))
  have htop : ∑ k ∈ Finset.range 8, (2 ^ 32 - 1) * (2 ^ 32) ^ k < 2 ^ 256 := by decide
  omega

private theorem leVal_len32 (l : List U8) (hl : l.length = 32) :
    leVal l = ∑ k ∈ Finset.range 8,
      leVal [l.getD (4 * k) default, l.getD (4 * k + 1) default,
             l.getD (4 * k + 2) default, l.getD (4 * k + 3) default] * (2 ^ 32) ^ k := by
  have hexpand : ∀ n (xs : List U8), xs.length = 4 * n →
      leVal xs = ∑ k ∈ Finset.range n,
        leVal [xs.getD (4 * k) default, xs.getD (4 * k + 1) default,
               xs.getD (4 * k + 2) default, xs.getD (4 * k + 3) default] * (2 ^ 32) ^ k := by
    intro n
    induction n with
    | zero => intro xs hlen; cases xs with | nil => simp [leVal] | cons _ _ => simp at hlen
    | succ n ih =>
      intro xs hlen
      rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hlen; omega
      · simp at hlen; omega
      simp only [List.length_cons] at hlen
      have hrest : leVal rest = ∑ k ∈ Finset.range n,
          leVal [rest.getD (4 * k) default, rest.getD (4 * k + 1) default,
                 rest.getD (4 * k + 2) default, rest.getD (4 * k + 3) default] * (2 ^ 32) ^ k :=
        ih rest (by omega)
      have hcons : leVal (b0 :: b1 :: b2 :: b3 :: rest) =
          leVal [b0, b1, b2, b3] + 2 ^ 32 * leVal rest := by
        simp [leVal]; ring
      rw [hcons, hrest, Finset.sum_range_succ', Finset.mul_sum]
      have htail : ∑ k ∈ Finset.range n,
            leVal [(b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (k + 1)) default,
                   (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (k + 1) + 1) default,
                   (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (k + 1) + 2) default,
                   (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (k + 1) + 3) default] * (2 ^ 32) ^ (k + 1) =
          ∑ k ∈ Finset.range n,
            2 ^ 32 * (leVal [rest.getD (4 * k) default, rest.getD (4 * k + 1) default,
                             rest.getD (4 * k + 2) default, rest.getD (4 * k + 3) default] * (2 ^ 32) ^ k) := by
        apply Finset.sum_congr rfl; intro k _
        have hg : ∀ j, (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (k + 1) + j) default =
            rest.getD (4 * k + j) default := fun j => by
          rw [show 4 * (k + 1) + j = (4 * k + j) + 4 by omega]; rfl
        rw [show 4 * (k + 1) = 4 * (k + 1) + 0 by omega, hg 0, hg 1, hg 2, hg 3, Nat.add_zero, pow_succ]
        ring
      rw [htail]; simp [add_comm]
  exact hexpand 8 l hl

private theorem block_to_u32_limbs_correct (block : Array U8 32#usize) :
    ∃ u : Array U32 8#usize, koala_bear.quintic.block_to_u32_limbs block = .ok u ∧
      limbsVal u = leVal block.val := by
  let w := fun k => core.num.U32.from_le_bytes (Array.make 4#usize
    [block.val.getD (4 * k) default, block.val.getD (4 * k + 1) default,
     block.val.getD (4 * k + 2) default, block.val.getD (4 * k + 3) default])
  let u : Array U32 8#usize := Array.make 8#usize [w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7]
  refine ⟨u, ?_, ?_⟩
  · unfold koala_bear.quintic.block_to_u32_limbs
    simp only [
      idxD block 0#usize (by decide), idxD block 1#usize (by decide),
      idxD block 2#usize (by decide), idxD block 3#usize (by decide),
      idxD block 4#usize (by decide), idxD block 5#usize (by decide),
      idxD block 6#usize (by decide), idxD block 7#usize (by decide),
      idxD block 8#usize (by decide), idxD block 9#usize (by decide),
      idxD block 10#usize (by decide), idxD block 11#usize (by decide),
      idxD block 12#usize (by decide), idxD block 13#usize (by decide),
      idxD block 14#usize (by decide), idxD block 15#usize (by decide),
      idxD block 16#usize (by decide), idxD block 17#usize (by decide),
      idxD block 18#usize (by decide), idxD block 19#usize (by decide),
      idxD block 20#usize (by decide), idxD block 21#usize (by decide),
      idxD block 22#usize (by decide), idxD block 23#usize (by decide),
      idxD block 24#usize (by decide), idxD block 25#usize (by decide),
      idxD block 26#usize (by decide), idxD block 27#usize (by decide),
      idxD block 28#usize (by decide), idxD block 29#usize (by decide),
      idxD block 30#usize (by decide), idxD block 31#usize (by decide),
      UScalar.ofNatCore_val_eq, lift, bind_ok]
    rfl
  · rw [leVal_len32 block.val block.property]
    unfold limbsVal
    apply Finset.sum_congr rfl
    intro k hk; rw [Finset.mem_range] at hk
    have hu : u.val.getD k default = w k := by
      interval_cases k <;> rfl
    rw [hu, u32_from_le_val]; rfl

private theorem div_mod_p_limbs_loop_step
    (u : Array U32 8#usize) (rem : U64) (k : Usize) :
    koala_bear.quintic.div_mod_p_limbs_loop u rem k =
      (do let r ← koala_bear.quintic.div_mod_p_limbs_loop.body u rem k
          match r with
          | .cont (u1, rem1, k1) => koala_bear.quintic.div_mod_p_limbs_loop u1 rem1 k1
          | .done res => ok res) := by
  unfold koala_bear.quintic.div_mod_p_limbs_loop; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem div_mod_p_limbs_loop_correct :
    ∀ (m : ℕ) (k : Usize) (u : Array U32 8#usize) (rem : U64),
      k.val = m → m ≤ 8 → rem.val < p →
      ∃ q rem',
        koala_bear.quintic.div_mod_p_limbs_loop u rem k = .ok (q, rem') ∧
        rem'.val < p ∧
        (∀ j, m ≤ j → j < 8 → q.val.getD j default = u.val.getD j default) ∧
        (∑ j ∈ Finset.range m, (q.val.getD j default).val * (2 ^ 32) ^ j) * p + rem'.val =
          rem.val * (2 ^ 32) ^ m + ∑ j ∈ Finset.range m, (u.val.getD j default).val * (2 ^ 32) ^ j := by
  intro m
  induction m with
  | zero =>
    intro k u rem hk _ hrem
    rw [div_mod_p_limbs_loop_step]
    unfold koala_bear.quintic.div_mod_p_limbs_loop.body
    have hnk : ¬(k > 0#usize) := by change ¬(k.val > 0); omega
    refine ⟨u, rem, ?_, hrem, fun _ _ _ => rfl, by simp⟩
    simp only [hnk, ↓reduceIte, bind_ok]
  | succ m ih =>
    intro k u rem hk hm8 hrem
    rw [div_mod_p_limbs_loop_step]
    unfold koala_bear.quintic.div_mod_p_limbs_loop.body
    have hk0 : k > 0#usize := by change k.val > 0; omega
    let k1 := core.num.Usize.wrapping_sub k 1#usize
    have hk1 : k1.val = m := by
      have h := sub_usize_val (a := k) (b := 1#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega)
      simpa [k1, hk] using h
    have hshl : (Std.U64.wrapping_shl rem 32#u32).val = rem.val * 2 ^ 32 := by
      change (rem.bv <<< (32 % 64)).toNat = rem.val * 2 ^ 32
      rw [BitVec.toNat_shiftLeft, show 32 % 64 = 32 by decide]
      have hlt : rem.val * 2 ^ 32 < 2 ^ 64 := by simp only [p, KoalaBear.pKB] at hrem; omega
      rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt hlt
    let um := u.val.getD m default
    have hum_lt : um.val < 2 ^ 32 := by have := um.hBounds; rw [numBits32] at this; exact this
    let cur := core.num.U64.wrapping_add (Std.U64.wrapping_shl rem 32#u32) (UScalar.cast .U64 um)
    have hcur_val : cur.val = rem.val * 2 ^ 32 + um.val := by
      rw [core.num.U64.wrapping_add_val_eq, hshl, UScalar.cast_val_eq, size64, numBits64]
      rw [Nat.mod_eq_of_lt (by omega : um.val < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by simp only [p, KoalaBear.pKB] at hrem; omega)
    have hdiv_ok : (cur / koala_bear.quintic.P_U64 : Result U64) = Result.ok (udiv cur koala_bear.quintic.P_U64) :=
      divPQ cur
    have hrem_ok : (cur % koala_bear.quintic.P_U64 : Result U64) = Result.ok (umod cur koala_bear.quintic.P_U64) :=
      remPQ cur
    have hq_val : (udiv cur koala_bear.quintic.P_U64).val = cur.val / p := by
      rw [udiv_val, P_U64_val]
    have hq_lt : cur.val / p < 2 ^ 32 := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < p)]
      have h1 : rem.val + 1 ≤ p := by omega
      have h2 : (rem.val + 1) * 2 ^ 32 ≤ p * 2 ^ 32 := Nat.mul_le_mul_right _ h1
      omega
    let qm : U32 := UScalar.cast .U32 (udiv cur koala_bear.quintic.P_U64)
    have hqm_val : qm.val = cur.val / p := by
      rw [UScalar.cast_val_eq, hq_val, numBits32]; exact Nat.mod_eq_of_lt hq_lt
    let rem1 := umod cur koala_bear.quintic.P_U64
    have hrem1_val : rem1.val = cur.val % p := by rw [umod_val, P_U64_val]
    have hrem1_lt : rem1.val < p := by rw [hrem1_val]; exact Nat.mod_lt _ (by decide)
    let u1 := u.set k1 qm
    have hupd : Array.update u k1 qm = .ok u1 := array_upd_k u k1 qm (by simp [hk1]; omega)
    obtain ⟨q, rem', heq, hrem'_lt, hhi, hsum⟩ := ih k1 u1 rem1 hk1 (by omega) hrem1_lt
    have hqm_eq : q.val.getD m default = qm := by
      rw [hhi m le_rfl (by omega), ← hk1]
      exact array_set_getD_self u k1 qm (by simp [hk1]; omega)
    have hlo_u : ∀ j < m, u1.val.getD j default = u.val.getD j default := fun j hj =>
      array_set_getD_ne u k1 qm j (by omega)
    refine ⟨q, rem', ?_, hrem'_lt, ?_, ?_⟩
    · have hbody : koala_bear.quintic.div_mod_p_limbs_loop.body u rem k = .ok (.cont (u1, rem1, k1)) := by
        unfold koala_bear.quintic.div_mod_p_limbs_loop.body
        simp only [hk0, ↓reduceIte]
        have hidx : Array.index_usize u k1 = .ok um := by
          have h := idxD u k1 (by simp [hk1]; omega)
          simpa [um, hk1] using h
        refine ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) ?_)
        refine ok_bind hidx (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) ?_))
        exact ok_bind hdiv_ok (ok_bind (rfl : lift _ = .ok _) (ok_bind hupd (ok_bind hrem_ok rfl)))
      exact ok_bind hbody heq
    · intro j hj1 hj2
      rw [hhi j (by omega) hj2]
      exact array_set_getD_ne u k1 qm j (by omega)
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hqm_eq, add_mul, add_assoc]
      have hu1_sum : ∑ j ∈ Finset.range m, (u1.val.getD j default).val * (2 ^ 32) ^ j =
          ∑ j ∈ Finset.range m, (u.val.getD j default).val * (2 ^ 32) ^ j :=
        Finset.sum_congr rfl (fun j hj => by rw [hlo_u j (Finset.mem_range.mp hj)])
      rw [hu1_sum] at hsum
      have hdm : qm.val * p + rem1.val = rem.val * 2 ^ 32 + um.val := by
        rw [hqm_val, hrem1_val, ← hcur_val]; rw [mul_comm]; exact Nat.div_add_mod cur.val p
      have hstep : (qm.val * (2 ^ 32) ^ m) * p + rem1.val * (2 ^ 32) ^ m =
          rem.val * (2 ^ 32) ^ (m + 1) + um.val * (2 ^ 32) ^ m := by
        calc (qm.val * (2 ^ 32) ^ m) * p + rem1.val * (2 ^ 32) ^ m
            = (qm.val * p + rem1.val) * (2 ^ 32) ^ m := by ring
          _ = (rem.val * 2 ^ 32 + um.val) * (2 ^ 32) ^ m := by rw [hdm]
          _ = rem.val * (2 ^ 32) ^ (m + 1) + um.val * (2 ^ 32) ^ m := by rw [pow_succ]; ring
      dsimp only [um] at hstep
      linarith

private theorem div_mod_p_limbs_correct (u : Array U32 8#usize) :
    ∃ (rem : U32) (q : Array U32 8#usize),
      koala_bear.quintic.div_mod_p_limbs u = .ok (rem, q) ∧
      rem.val < p ∧ rem.val = limbsVal u % p ∧ limbsVal q = limbsVal u / p := by
  obtain ⟨q, rem64, el, hrem_lt, _, hsum⟩ :=
    div_mod_p_limbs_loop_correct 8 8#usize u 0#u64 rfl le_rfl (by decide)
  simp only [UScalar.ofNatCore_val_eq, Nat.zero_mul, zero_add] at hsum
  have hcast : (UScalar.cast .U32 rem64).val = rem64.val := by
    rw [UScalar.cast_val_eq, numBits32]
    exact Nat.mod_eq_of_lt (by simp only [p, KoalaBear.pKB] at hrem_lt; omega)
  refine ⟨UScalar.cast .U32 rem64, q, ?_, by rw [hcast]; exact hrem_lt, ?_, ?_⟩
  · unfold koala_bear.quintic.div_mod_p_limbs; rw [el, bind_ok]; simp [lift]
  · rw [hcast]; unfold limbsVal
    have hmod := congrArg (· % p) hsum
    simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt] using hmod
  · unfold limbsVal
    have hdiv := congrArg (· / p) hsum
    rw [mul_comm _ p, Nat.mul_add_div (by decide : 0 < p), Nat.div_eq_of_lt hrem_lt, Nat.add_zero] at hdiv
    exact hdiv

theorem ordinary_sample_f_correct (block : Array U8 32#usize) :
    ∃ z, koala_bear.quintic.ordinary_sample_f block = .ok z ∧ Canon5 z ∧
      baseP z = leVal block.val % p ^ 5 := by
  obtain ⟨u0, eu0, vu0⟩ := block_to_u32_limbs_correct block
  obtain ⟨d0, u1, ed0, hd0, vd0, vu1⟩ := div_mod_p_limbs_correct u0
  obtain ⟨d1, u2, ed1, hd1, vd1, vu2⟩ := div_mod_p_limbs_correct u1
  obtain ⟨d2, u3, ed2, hd2, vd2, vu3⟩ := div_mod_p_limbs_correct u2
  obtain ⟨d3, u4, ed3, hd3, vd3, vu4⟩ := div_mod_p_limbs_correct u3
  obtain ⟨d4, u5, ed4, hd4, vd4, vu5⟩ := div_mod_p_limbs_correct u4
  refine ⟨five d0 d1 d2 d3 d4, ?_, ⟨hd0, hd1, hd2, hd3, hd4⟩, ?_⟩
  · unfold koala_bear.quintic.ordinary_sample_f
    refine ok_bind eu0 (ok_bind ed0 (ok_bind ed1 (ok_bind ed2 (ok_bind ed3 (ok_bind ed4 rfl)))))
  · unfold baseP
    simp only [q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
    have e0 : limbsVal u0 = d0.val + p * limbsVal u1 := by rw [vd0, vu1, Nat.mod_add_div]
    have e1 : limbsVal u1 = d1.val + p * limbsVal u2 := by rw [vd1, vu2, Nat.mod_add_div]
    have e2 : limbsVal u2 = d2.val + p * limbsVal u3 := by rw [vd2, vu3, Nat.mod_add_div]
    have e3 : limbsVal u3 = d3.val + p * limbsVal u4 := by rw [vd3, vu4, Nat.mod_add_div]
    have e4 : limbsVal u4 = d4.val + p * limbsVal u5 := by rw [vd4, vu5, Nat.mod_add_div]
    have hall : leVal block.val =
        (d0.val + d1.val * p + d2.val * p ^ 2 + d3.val * p ^ 3 + d4.val * p ^ 4) +
        p ^ 5 * limbsVal u5 := by
      rw [← vu0, e0, e1, e2, e3, e4]
      ring
    have hlt : d0.val + d1.val * p + d2.val * p ^ 2 + d3.val * p ^ 3 + d4.val * p ^ 4 < p ^ 5 :=
      baseP_lt (x := five d0 d1 d2 d3 d4) ⟨hd0, hd1, hd2, hd3, hd4⟩
    rw [hall, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem gamma_loop0_step
    (lo hi : Array U64 5#usize) (out : Array U32 5#usize) (c : U64) (i : Usize) :
    koala_bear.quintic.gamma_sample_f_loop0 lo hi out c i =
      (do let r ← koala_bear.quintic.gamma_sample_f_loop0.body lo hi out c i
          match r with
          | .cont (out1, c1, i1) => koala_bear.quintic.gamma_sample_f_loop0 lo hi out1 c1 i1
          | .done res => ok res) := by
  unfold koala_bear.quintic.gamma_sample_f_loop0; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem gamma_loop1_step
    (out : Array U32 5#usize) (c : U64) (i : Usize) :
    koala_bear.quintic.gamma_sample_f_loop1 out c i =
      (do let r ← koala_bear.quintic.gamma_sample_f_loop1.body out c i
          match r with
          | .cont (out1, c1, i1) => koala_bear.quintic.gamma_sample_f_loop1 out1 c1 i1
          | .done res => ok res) := by
  unfold koala_bear.quintic.gamma_sample_f_loop1; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem gamma_loop0_correct (lo hi : Array U64 5#usize)
    (hlo : ∀ k < 5, (q5Limb lo k).val < p) (hhi : ∀ k < 5, (q5Limb hi k).val < p) :
    ∀ (m : ℕ) (i : Usize) (out : Array U32 5#usize) (c : U64),
      i.val + m = 5 → c.val ≤ 2 →
      (∀ k < i.val, (q5Limb out k).val < p) →
      ∃ out' c',
        koala_bear.quintic.gamma_sample_f_loop0 lo hi out c i = .ok (out', c') ∧
        Canon5 out' ∧ c'.val ≤ 2 ∧
        (∀ k < i.val, q5Limb out' k = q5Limb out k) ∧
        (∑ k ∈ Finset.range m, (q5Limb out' (i.val + k)).val * p ^ k) + c'.val * p ^ m =
          c.val + ∑ k ∈ Finset.range m, ((q5Limb lo (i.val + k)).val + (q5Limb hi (i.val + k)).val) * p ^ k := by
  intro m
  induction m with
  | zero =>
    intro i out c him hc hout
    rw [gamma_loop0_step]
    unfold koala_bear.quintic.gamma_sample_f_loop0.body
    have hni : ¬(i < 5#usize) := by change ¬(i.val < 5); omega
    refine ⟨out, c, ?_, (canon5_forall out).mpr (fun k hk => hout k (by omega)), hc,
      fun _ _ => rfl, by simp⟩
    simp only [hni, ↓reduceIte, bind_ok]
  | succ m ih =>
    intro i out c him hc hout
    rw [gamma_loop0_step]
    unfold koala_bear.quintic.gamma_sample_f_loop0.body
    have hi5 : i < 5#usize := by change i.val < 5; omega
    have hloi := hlo i.val (by omega)
    have hhii := hhi i.val (by omega)
    let s := core.num.U64.wrapping_add
      (core.num.U64.wrapping_add (q5Limb lo i.val) (q5Limb hi i.val)) c
    have hs_val : s.val = (q5Limb lo i.val).val + (q5Limb hi i.val).val + c.val := by
      have h1 : (core.num.U64.wrapping_add (q5Limb lo i.val) (q5Limb hi i.val)).val =
          (q5Limb lo i.val).val + (q5Limb hi i.val).val := by
        rw [core.num.U64.wrapping_add_val_eq, size64]
        exact Nat.mod_eq_of_lt (by simp only [p, KoalaBear.pKB] at *; omega)
      rw [core.num.U64.wrapping_add_val_eq, size64, h1]
      exact Nat.mod_eq_of_lt (by simp only [p, KoalaBear.pKB] at *; omega)
    have h2p : (core.num.U64.wrapping_mul 2#u64 koala_bear.quintic.P_U64).val = 2 * p := by
      rw [core.num.U64.wrapping_mul_val_eq, size64, UScalar.ofNatCore_val_eq, P_U64_val]
      exact Nat.mod_eq_of_lt (by decide)
    have hstep : ∃ (di : U32) (c1 : U64),
        (if s ≥ core.num.U64.wrapping_mul 2#u64 koala_bear.quintic.P_U64 then
          do
            let i5 ← lift (core.num.U64.wrapping_mul 2#u64 koala_bear.quintic.P_U64)
            let i6 ← lift (core.num.U64.wrapping_sub s i5)
            let i7 ← lift (UScalar.cast .U32 i6)
            let a ← Array.update out i i7
            ok (a, 2#u64)
        else if s ≥ koala_bear.quintic.P_U64 then
          do
            let i5 ← lift (core.num.U64.wrapping_sub s koala_bear.quintic.P_U64)
            let i6 ← lift (UScalar.cast .U32 i5)
            let a ← Array.update out i i6
            ok (a, 1#u64)
        else
          do
            let i5 ← lift (UScalar.cast .U32 s)
            let a ← Array.update out i i5
            ok (a, 0#u64)) = .ok (out.set i di, c1) ∧
        di.val < p ∧ c1.val ≤ 2 ∧ di.val + c1.val * p = s.val := by
      have hupd : ∀ v : U32, Array.update out i v = .ok (out.set i v) := fun v =>
        array_upd_k out i v (by simp; omega)
      by_cases hge2 : s ≥ core.num.U64.wrapping_mul 2#u64 koala_bear.quintic.P_U64
      · have hs2 : 2 * p ≤ s.val := by
          have : (core.num.U64.wrapping_mul 2#u64 koala_bear.quintic.P_U64).val ≤ s.val := hge2
          omega
        let sub2 := core.num.U64.wrapping_sub s (core.num.U64.wrapping_mul 2#u64 koala_bear.quintic.P_U64)
        have hsub2 : sub2.val = s.val - 2 * p := by
          rw [sub_u64_val (by omega), h2p]
        have hdi : (UScalar.cast .U32 sub2).val = s.val - 2 * p := by
          rw [UScalar.cast_val_eq, hsub2, numBits32]
          exact Nat.mod_eq_of_lt (by simp only [p, KoalaBear.pKB] at *; omega)
        refine ⟨UScalar.cast .U32 sub2, 2#u64, ?_, by simp only [p, KoalaBear.pKB] at *; omega, by decide, ?_⟩
        · simp only [hge2, ↓reduceIte, lift, Bind.bind, bind_ok, hupd]; rfl
        · rw [hdi, UScalar.ofNatCore_val_eq]; omega
      · by_cases hge1 : s ≥ koala_bear.quintic.P_U64
        · have hs2 : s.val < 2 * p := by
            have : ¬((core.num.U64.wrapping_mul 2#u64 koala_bear.quintic.P_U64).val ≤ s.val) := hge2
            omega
          have hs1 : p ≤ s.val := by
            have : koala_bear.quintic.P_U64.val ≤ s.val := hge1
            rw [P_U64_val] at this; exact this
          let sub1 := core.num.U64.wrapping_sub s koala_bear.quintic.P_U64
          have hsub1 : sub1.val = s.val - p := by
            rw [sub_u64_val (by rw [P_U64_val]; exact hs1), P_U64_val]
          have hdi : (UScalar.cast .U32 sub1).val = s.val - p := by
            rw [UScalar.cast_val_eq, hsub1, numBits32]
            exact Nat.mod_eq_of_lt (by simp only [p, KoalaBear.pKB] at *; omega)
          refine ⟨UScalar.cast .U32 sub1, 1#u64, ?_, by omega, by decide, ?_⟩
          · simp only [hge2, hge1, ↓reduceIte, lift, Bind.bind, bind_ok, hupd]; rfl
          · rw [hdi, UScalar.ofNatCore_val_eq]; omega
        · have hs1 : s.val < p := by
            have : ¬(koala_bear.quintic.P_U64.val ≤ s.val) := hge1
            rw [P_U64_val] at this; omega
          have hdi : (UScalar.cast .U32 s).val = s.val := by
            rw [UScalar.cast_val_eq, numBits32]
            exact Nat.mod_eq_of_lt (by simp only [p, KoalaBear.pKB] at *; omega)
          refine ⟨UScalar.cast .U32 s, 0#u64, ?_, by omega, by decide, ?_⟩
          · simp only [hge2, hge1, ↓reduceIte, lift, Bind.bind, bind_ok, hupd]
          · rw [hdi, UScalar.ofNatCore_val_eq]; omega
    obtain ⟨di, c1, estep, hdi_lt, hc1_le, hdi_eq⟩ := hstep
    let out1 := out.set i di
    let i1 := core.num.Usize.wrapping_add i 1#usize
    have hi1 : i1.val = i.val + 1 := by
      have h := add_usize_val (a := i) (b := 1#usize)
        (by have := (5#usize).hBounds; simp only [UScalar.ofNatCore_val_eq] at *; omega)
      simpa [i1] using h
    have hout1 : ∀ k < i1.val, (q5Limb out1 k).val < p := by
      intro k hk
      by_cases hki : k = i.val
      · subst hki
        unfold q5Limb; rw [array_set_getD_self out i di (by simp; omega)]; exact hdi_lt
      · unfold q5Limb; rw [array_set_getD_ne out i di k (Ne.symm hki)]; exact hout k (by omega)
    obtain ⟨out', c', el, cout', hc', hkeep, hsum⟩ :=
      ih i1 out1 c1 (by omega) hc1_le hout1
    have houti : q5Limb out' i.val = di := by
      rw [hkeep i.val (by omega)]
      unfold q5Limb; exact array_set_getD_self out i di (by simp; omega)
    refine ⟨out', c', ?_, cout', hc', ?_, ?_⟩
    · have hbody : koala_bear.quintic.gamma_sample_f_loop0.body lo hi out c i = .ok (.cont (out1, c1, i1)) := by
        unfold koala_bear.quintic.gamma_sample_f_loop0.body
        simp only [hi5, ↓reduceIte]
        refine ok_bind (idxD lo i (by omega)) (ok_bind (idxD hi i (by omega)) ?_)
        refine ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) ?_))
        exact ok_bind estep (ok_bind (rfl : lift _ = .ok _) rfl)
      exact ok_bind hbody el
    · intro k hk
      rw [hkeep k (by omega)]
      unfold q5Limb; exact array_set_getD_ne out i di k (by omega)
    · rw [Finset.sum_range_succ', Finset.sum_range_succ', Nat.add_zero, pow_zero, mul_one, mul_one, houti]
      have hshift1 : ∑ k ∈ Finset.range m, (q5Limb out' (i.val + (k + 1))).val * p ^ (k + 1) =
          p * ∑ k ∈ Finset.range m, (q5Limb out' (i1.val + k)).val * p ^ k := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
        rw [hi1, show i.val + (k + 1) = i.val + 1 + k by omega, pow_succ]; ring
      have hshift2 : ∑ k ∈ Finset.range m,
            ((q5Limb lo (i.val + (k + 1))).val + (q5Limb hi (i.val + (k + 1))).val) * p ^ (k + 1) =
          p * ∑ k ∈ Finset.range m,
            ((q5Limb lo (i1.val + k)).val + (q5Limb hi (i1.val + k)).val) * p ^ k := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
        rw [hi1, show i.val + (k + 1) = i.val + 1 + k by omega, pow_succ]; ring
      rw [hshift1, hshift2, pow_succ]
      nlinarith

private theorem gamma_loop1_correct :
    ∀ (m : ℕ) (i : Usize) (out : Array U32 5#usize) (c : U64),
      i.val + m = 5 → Canon5 out → c.val ≤ 1 →
      (∑ k ∈ Finset.range m, (q5Limb out (i.val + k)).val * p ^ k) + c.val < p ^ m →
      ∃ out',
        koala_bear.quintic.gamma_sample_f_loop1 out c i = .ok out' ∧
        Canon5 out' ∧
        (∀ k < i.val, q5Limb out' k = q5Limb out k) ∧
        (∑ k ∈ Finset.range m, (q5Limb out' (i.val + k)).val * p ^ k) =
          (∑ k ∈ Finset.range m, (q5Limb out (i.val + k)).val * p ^ k) + c.val := by
  intro m
  induction m with
  | zero =>
    intro i out c him hout hc hlt
    rw [gamma_loop1_step]
    unfold koala_bear.quintic.gamma_sample_f_loop1.body
    have hni : ¬(i < 5#usize) := by change ¬(i.val < 5); omega
    have hc0 : c.val = 0 := by simp at hlt; omega
    refine ⟨out, ?_, hout, fun _ _ => rfl, by simp [hc0]⟩
    simp only [hni, ↓reduceIte, bind_ok]
  | succ m ih =>
    intro i out c him hout hc hlt
    rw [gamma_loop1_step]
    unfold koala_bear.quintic.gamma_sample_f_loop1.body
    have hi5 : i < 5#usize := by change i.val < 5; omega
    by_cases hc0 : c > 0#u64
    · have hc1 : c.val = 1 := by have : c.val > 0 := hc0; omega
      have houti : (q5Limb out i.val).val < p := (canon5_forall out).mp hout i.val (by omega)
      let s := core.num.U64.wrapping_add (UScalar.cast .U64 (q5Limb out i.val)) c
      have hs_val : s.val = (q5Limb out i.val).val + c.val := by
        rw [core.num.U64.wrapping_add_val_eq, size64, UScalar.cast_val_eq, numBits64]
        rw [Nat.mod_eq_of_lt (by simp only [p, KoalaBear.pKB] at *; omega : (q5Limb out i.val).val < 2 ^ 64)]
        exact Nat.mod_eq_of_lt (by simp only [p, KoalaBear.pKB] at *; omega)
      have hupd : ∀ v : U32, Array.update out i v = .ok (out.set i v) := fun v =>
        array_upd_k out i v (by simp; omega)
      have hstep : ∃ (di : U32) (c1 : U64),
          (if s ≥ koala_bear.quintic.P_U64 then
            do
              let i3 ← lift (core.num.U64.wrapping_sub s koala_bear.quintic.P_U64)
              let i4 ← lift (UScalar.cast .U32 i3)
              let a ← Array.update out i i4
              ok (a, 1#u64)
          else
            do
              let i3 ← lift (UScalar.cast .U32 s)
              let a ← Array.update out i i3
              ok (a, 0#u64)) = .ok (out.set i di, c1) ∧
          di.val < p ∧ c1.val ≤ 1 ∧ di.val + c1.val * p = s.val := by
        by_cases hge : s ≥ koala_bear.quintic.P_U64
        · have hsp : s.val = p := by
            have : koala_bear.quintic.P_U64.val ≤ s.val := hge
            rw [P_U64_val] at this; omega
          let sub := core.num.U64.wrapping_sub s koala_bear.quintic.P_U64
          have hsub : sub.val = 0 := by rw [sub_u64_val (by rw [P_U64_val]; omega), P_U64_val, hsp]; simp
          have hdi : (UScalar.cast .U32 sub).val = 0 := by rw [UScalar.cast_val_eq, hsub]; simp
          refine ⟨UScalar.cast .U32 sub, 1#u64, ?_, by rw [hdi]; decide, by decide, ?_⟩
          · simp only [hge, ↓reduceIte, lift, Bind.bind, bind_ok, hupd]; rfl
          · rw [hdi, UScalar.ofNatCore_val_eq]; omega
        · have hsp : s.val < p := by
            have : ¬(koala_bear.quintic.P_U64.val ≤ s.val) := hge
            rw [P_U64_val] at this; omega
          have hdi : (UScalar.cast .U32 s).val = s.val := by
            rw [UScalar.cast_val_eq, numBits32]
            exact Nat.mod_eq_of_lt (by simp only [p, KoalaBear.pKB] at *; omega)
          refine ⟨UScalar.cast .U32 s, 0#u64, ?_, by omega, by decide, ?_⟩
          · simp only [hge, ↓reduceIte, lift, Bind.bind, bind_ok, hupd]
          · rw [hdi, UScalar.ofNatCore_val_eq]; omega
      obtain ⟨di, c1, estep, hdi_lt, hc1_le, hdi_eq⟩ := hstep
      let out1 := out.set i di
      let i1 := core.num.Usize.wrapping_add i 1#usize
      have hi1 : i1.val = i.val + 1 := by
        have h := add_usize_val (a := i) (b := 1#usize)
          (by have := (5#usize).hBounds; simp only [UScalar.ofNatCore_val_eq] at *; omega)
        simpa [i1] using h
      have cout1 : Canon5 out1 := (canon5_forall out1).mpr fun k hk => by
        by_cases hki : k = i.val
        · subst hki
          unfold q5Limb; rw [array_set_getD_self out i di (by simp; omega)]; exact hdi_lt
        · unfold q5Limb; rw [array_set_getD_ne out i di k (Ne.symm hki)]; exact (canon5_forall out).mp hout k hk
      have hout1_hi : ∀ k < m, q5Limb out1 (i1.val + k) = q5Limb out (i.val + (k + 1)) := fun k _ => by
        rw [show i1.val + k = i.val + (k + 1) by omega]
        unfold q5Limb; exact array_set_getD_ne out i di (i.val + (k + 1)) (by omega)
      have hsum_split : ∑ k ∈ Finset.range (m + 1), (q5Limb out (i.val + k)).val * p ^ k =
          (q5Limb out i.val).val + p * ∑ k ∈ Finset.range m, (q5Limb out1 (i1.val + k)).val * p ^ k := by
        rw [Finset.sum_range_succ', Nat.add_zero, pow_zero, mul_one, Finset.mul_sum]
        rw [add_comm]; congr 1
        apply Finset.sum_congr rfl; intro k hk
        rw [hout1_hi k (Finset.mem_range.mp hk), pow_succ]; ring
      have hlt_next : (∑ k ∈ Finset.range m, (q5Limb out1 (i1.val + k)).val * p ^ k) + c1.val < p ^ m := by
        have hp_pos : 0 < p := by decide
        have : p * ((∑ k ∈ Finset.range m, (q5Limb out1 (i1.val + k)).val * p ^ k) + c1.val) < p * p ^ m := by
          rw [pow_succ] at hlt; nlinarith
        exact Nat.lt_of_mul_lt_mul_left this
      obtain ⟨out', el, cout', hkeep, hsum⟩ := ih i1 out1 c1 (by omega) cout1 hc1_le hlt_next
      have houti' : q5Limb out' i.val = di := by
        rw [hkeep i.val (by omega)]
        unfold q5Limb; exact array_set_getD_self out i di (by simp; omega)
      refine ⟨out', ?_, cout', ?_, ?_⟩
      · have hbody : koala_bear.quintic.gamma_sample_f_loop1.body out c i = .ok (.cont (out1, c1, i1)) := by
          unfold koala_bear.quintic.gamma_sample_f_loop1.body
          simp only [hi5, hc0, ↓reduceIte]
          refine ok_bind (idxD out i (by omega)) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) ?_))
          exact ok_bind estep (ok_bind (rfl : lift _ = .ok _) rfl)
        exact ok_bind hbody el
      · intro k hk
        rw [hkeep k (by omega)]
        unfold q5Limb; exact array_set_getD_ne out i di k (by omega)
      · rw [Finset.sum_range_succ', Nat.add_zero, pow_zero, mul_one, houti', hsum_split]
        have hshift : ∑ k ∈ Finset.range m, (q5Limb out' (i.val + (k + 1))).val * p ^ (k + 1) =
            p * ∑ k ∈ Finset.range m, (q5Limb out' (i1.val + k)).val * p ^ k := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
          rw [hi1, show i.val + (k + 1) = i.val + 1 + k by omega, pow_succ]; ring
        rw [hshift, hsum]; nlinarith
    · have hc_zero : c.val = 0 := by change ¬(c.val > 0) at hc0; omega
      refine ⟨out, ?_, hout, fun _ _ => rfl, by simp [hc_zero]⟩
      simp only [hi5, hc0, ↓reduceIte, bind_ok]

theorem gamma_sample_f_correct (block : Array U8 32#usize) :
    ∃ z, koala_bear.quintic.gamma_sample_f block = .ok z ∧ Canon5 z ∧
      baseP z = leVal block.val % (p ^ 5 - 1) + 1 ∧ absF5 z ≠ 0 := by
  obtain ⟨u0, eu0, vu0⟩ := block_to_u32_limbs_correct block
  obtain ⟨d0, u1, ed0, hd0, vd0, vu1⟩ := div_mod_p_limbs_correct u0
  obtain ⟨d1, u2, ed1, hd1, vd1, vu2⟩ := div_mod_p_limbs_correct u1
  obtain ⟨d2, u3, ed2, hd2, vd2, vu3⟩ := div_mod_p_limbs_correct u2
  obtain ⟨d3, u4, ed3, hd3, vd3, vu4⟩ := div_mod_p_limbs_correct u3
  obtain ⟨d4, u5, ed4, hd4, vd4, vu5⟩ := div_mod_p_limbs_correct u4
  obtain ⟨d5, u6, ed5, hd5, vd5, vu6⟩ := div_mod_p_limbs_correct u5
  obtain ⟨d6, u7, ed6, hd6, vd6, vu7⟩ := div_mod_p_limbs_correct u6
  obtain ⟨d7, u8, ed7, hd7, vd7, vu8⟩ := div_mod_p_limbs_correct u7
  have hu0_lt : limbsVal u0 < 2 ^ 256 := limbsVal_lt u0
  have hu8_val : limbsVal u8 = limbsVal u0 / p ^ 8 := by
    rw [vu8, vu7, vu6, vu5, vu4, vu3, vu2, vu1]
    simp only [Nat.div_div_eq_div_mul]; congr 1
  have hu8_lt_p : limbsVal u8 < p := by
    rw [hu8_val, Nat.div_lt_iff_lt_mul (by decide : 0 < p ^ 8)]
    have h256 : 2 ^ 256 < p * p ^ 8 := by decide
    omega
  have hu8_0 : (u8.val.getD 0 default).val = limbsVal u8 := by
    have hsum : limbsVal u8 = (u8.val.getD 0 default).val +
        ∑ k ∈ Finset.range 7, (u8.val.getD (k + 1) default).val * (2 ^ 32) ^ (k + 1) := by
      unfold limbsVal; rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
    have hrest0 : ∑ k ∈ Finset.range 7, (u8.val.getD (k + 1) default).val * (2 ^ 32) ^ (k + 1) = 0 := by
      by_contra hne
      have hpos : 0 < ∑ k ∈ Finset.range 7, (u8.val.getD (k + 1) default).val * (2 ^ 32) ^ (k + 1) :=
        Nat.pos_of_ne_zero hne
      have hdvd : 2 ^ 32 ∣ ∑ k ∈ Finset.range 7, (u8.val.getD (k + 1) default).val * (2 ^ 32) ^ (k + 1) := by
        apply Finset.dvd_sum; intro k _; rw [pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      have hge : 2 ^ 32 ≤ ∑ k ∈ Finset.range 7, (u8.val.getD (k + 1) default).val * (2 ^ 32) ^ (k + 1) :=
        Nat.le_of_dvd hpos hdvd
      have hp32 : p < 2 ^ 32 := by decide
      omega
    omega
  let d8 := u8.val.getD 0 default
  have hd8 : d8.val < p := by rw [hu8_0]; exact hu8_lt_p
  have e0 : limbsVal u0 = d0.val + p * limbsVal u1 := by rw [vd0, vu1, Nat.mod_add_div]
  have e1 : limbsVal u1 = d1.val + p * limbsVal u2 := by rw [vd1, vu2, Nat.mod_add_div]
  have e2 : limbsVal u2 = d2.val + p * limbsVal u3 := by rw [vd2, vu3, Nat.mod_add_div]
  have e3 : limbsVal u3 = d3.val + p * limbsVal u4 := by rw [vd3, vu4, Nat.mod_add_div]
  have e4 : limbsVal u4 = d4.val + p * limbsVal u5 := by rw [vd4, vu5, Nat.mod_add_div]
  have e5 : limbsVal u5 = d5.val + p * limbsVal u6 := by rw [vd5, vu6, Nat.mod_add_div]
  have e6 : limbsVal u6 = d6.val + p * limbsVal u7 := by rw [vd6, vu7, Nat.mod_add_div]
  have e7 : limbsVal u7 = d7.val + p * d8.val := by rw [vd7, hu8_0, vu8, Nat.mod_add_div]
  let loVal := d0.val + d1.val * p + d2.val * p ^ 2 + d3.val * p ^ 3 + d4.val * p ^ 4
  let hiVal := d5.val + d6.val * p + d7.val * p ^ 2 + d8.val * p ^ 3
  have hdecomp : leVal block.val = loVal + hiVal * p ^ 5 := by
    rw [← vu0, e0, e1, e2, e3, e4, e5, e6, e7]; dsimp only [loVal, hiVal]; ring
  have hlo_lt : loVal < p ^ 5 := baseP_lt (x := five d0 d1 d2 d3 d4) ⟨hd0, hd1, hd2, hd3, hd4⟩
  have hhi_lt : hiVal < p ^ 4 := by
    have h0 : d5.val ≤ p - 1 := by omega
    have h1 : d6.val ≤ p - 1 := by omega
    have h2 : d7.val ≤ p - 1 := by omega
    have h3 : d8.val ≤ p - 1 := by omega
    have m1 := Nat.mul_le_mul_right p h1
    have m2 := Nat.mul_le_mul_right (p ^ 2) h2
    have m3 := Nat.mul_le_mul_right (p ^ 3) h3
    have htop : (p - 1) + (p - 1) * p + (p - 1) * p ^ 2 + (p - 1) * p ^ 3 < p ^ 4 := by decide
    dsimp only [hiVal]; omega
  let loArr : Array U64 5#usize := five (UScalar.cast .U64 d0) (UScalar.cast .U64 d1)
    (UScalar.cast .U64 d2) (UScalar.cast .U64 d3) (UScalar.cast .U64 d4)
  let hiArr : Array U64 5#usize := five (UScalar.cast .U64 d5) (UScalar.cast .U64 d6)
    (UScalar.cast .U64 d7) (UScalar.cast .U64 d8) 0#u64
  have hcast64 : ∀ u : U32, (UScalar.cast .U64 u).val = u.val := fun u => by
    rw [UScalar.cast_val_eq, numBits64]
    have := u.hBounds; rw [numBits32] at this; exact Nat.mod_eq_of_lt (by omega)
  have hlo_c : ∀ k < 5, (q5Limb loArr k).val < p := by
    intro k hk; interval_cases k <;> simp [loArr, q5_limb_five0, q5_limb_five1, q5_limb_five2,
      q5_limb_five3, q5_limb_five4, hcast64] <;> assumption
  have hhi_c : ∀ k < 5, (q5Limb hiArr k).val < p := by
    intro k hk; interval_cases k <;> simp [hiArr, q5_limb_five0, q5_limb_five1, q5_limb_five2,
      q5_limb_five3, q5_limb_five4, hcast64]
    · exact hd5
    · exact hd6
    · exact hd7
    · exact hd8
  obtain ⟨out1, c, el0, cout1, hc_le, _, hsum0⟩ :=
    gamma_loop0_correct loArr hiArr hlo_c hhi_c 5 0#usize (Array.repeat 5#usize 0#u32) 1#u64
      rfl (by decide) (fun k hk => by simp at hk)
  have hsum_baseP : ∀ o : Array U32 5#usize,
      ∑ k ∈ Finset.range 5, (q5Limb o (0 + k)).val * p ^ k = baseP o := fun o => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [baseP, pow_zero, pow_one]
  have hsum_lohi :
      ∑ k ∈ Finset.range 5, ((q5Limb loArr (0 + k)).val + (q5Limb hiArr (0 + k)).val) * p ^ k =
      loVal + hiVal := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.zero_add, loArr, hiArr, q5_limb_five0, q5_limb_five1, q5_limb_five2,
      q5_limb_five3, q5_limb_five4, hcast64, UScalar.ofNatCore_val_eq, Nat.add_zero, pow_zero,
      pow_one, mul_one]
    dsimp only [loVal, hiVal]; ring
  simp only [UScalar.ofNatCore_val_eq] at hsum0
  rw [hsum_baseP, hsum_lohi] at hsum0
  have hp4_lt : p ^ 4 < p ^ 5 - 1 := by decide
  have hc_lt2 : c.val ≤ 1 := by
    by_contra h2
    have hge2 : c.val ≥ 2 := by omega
    have : 2 * p ^ 5 ≤ c.val * p ^ 5 := Nat.mul_le_mul_right _ hge2
    omega
  have hmod_eq : leVal block.val % (p ^ 5 - 1) = (loVal + hiVal) % (p ^ 5 - 1) := by
    have h1 : leVal block.val = (loVal + hiVal) + hiVal * (p ^ 5 - 1) := by
      have hp5 : 1 ≤ p ^ 5 := by decide
      rw [hdecomp, Nat.mul_sub_left_distrib, mul_one]
      have : hiVal ≤ hiVal * p ^ 5 := Nat.le_mul_of_pos_right _ (by decide)
      omega
    rw [h1, Nat.add_mul_mod_self_right]
  have hgamma_eval : koala_bear.quintic.gamma_sample_f block =
      if c > 0#u64 then
        do let out2' ← koala_bear.quintic.gamma_sample_f_loop1 out1 c 0#usize; ok out2'
      else ok out1 := by
    unfold koala_bear.quintic.gamma_sample_f
    refine ok_bind eu0 ?_
    refine ok_bind ed0 (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind ed1 (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind ed2 (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind ed3 (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind ed4 (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind ed5 (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind ed6 (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind ed7 (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind (idxD u8 0#usize (by decide)) (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind el0 rfl
  by_cases hc_pos : c > 0#u64
  · have hc1 : c.val = 1 := by have : c.val > 0 := hc_pos; omega
    have hbase1_lt : baseP out1 + 1 < p ^ 5 := by
      rw [hc1, one_mul] at hsum0; omega
    obtain ⟨out2, el1, cout2, _, hsum1⟩ :=
      gamma_loop1_correct 5 0#usize out1 c rfl cout1 hc_lt2
        (by simpa only [UScalar.ofNatCore_val_eq, hsum_baseP, hc1] using hbase1_lt)
    simp only [UScalar.ofNatCore_val_eq] at hsum1
    rw [hsum_baseP, hsum_baseP, hc1] at hsum1
    have hbase2_eq : baseP out2 = leVal block.val % (p ^ 5 - 1) + 1 := by
      rw [hmod_eq, hsum1]
      have hdecomp2 : loVal + hiVal = baseP out1 + (p ^ 5 - 1) := by
        rw [hc1, one_mul] at hsum0; simp only [p, KoalaBear.pKB] at hsum0 ⊢; omega
      have hlt_m : baseP out1 < p ^ 5 - 1 := by omega
      rw [hdecomp2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_m]
    refine ⟨out2, ?_, cout2, hbase2_eq, baseP_ne_zero_absF5 cout2 (by rw [hbase2_eq]; exact Nat.succ_ne_zero _)⟩
    rw [hgamma_eval]; simp only [hc_pos, ↓reduceIte, el1, Bind.bind, bind_ok]
  · have hc0 : c.val = 0 := by change ¬(c.val > 0) at hc_pos; omega
    have hbase1_eq : baseP out1 = leVal block.val % (p ^ 5 - 1) + 1 := by
      rw [hc0, zero_mul, Nat.add_zero] at hsum0
      have hlt_m : loVal + hiVal < p ^ 5 - 1 := by
        have := baseP_lt cout1; omega
      rw [hmod_eq, Nat.mod_eq_of_lt hlt_m]; omega
    refine ⟨out1, ?_, cout1, hbase1_eq, baseP_ne_zero_absF5 cout1 (by rw [hbase1_eq]; exact Nat.succ_ne_zero _)⟩
    rw [hgamma_eval]; simp only [hc_pos, ↓reduceIte]

#print axioms kb_quintic_irreducible
#print axioms card_f5
#print axioms fold_u64_correct
#print axioms red1_correct
#print axioms red_u64_correct
#print axioms zero_correct
#print axioms one_correct
#print axioms from_base_correct
#print axioms from_limbs_correct
#print axioms to_limbs_correct
#print axioms from_le_bytes_correct
#print axioms to_le_bytes_correct
#print axioms write_le_bytes_correct
#print axioms bytes_roundtrip
#print axioms add_correct
#print axioms sub_correct
#print axioms neg_correct
#print axioms double_correct
#print axioms mul_base_correct
#print axioms add_base_correct
#print axioms mul_raw_correct
#print axioms mul_lazy_correct
#print axioms mul_double_correct
#print axioms mul_correct
#print axioms mul_add_correct
#print axioms square_correct
#print axioms pow5_correct
#print axioms pow_correct
#print axioms frobenius_correct
#print axioms frobenius2_correct
#print axioms try_inv_correct
#print axioms dot_base_correct
#print axioms dot_product_correct
#print axioms batch_inv_correct
#print axioms batch_inv_into_correct
#print axioms eval_poly_correct
#print axioms prepared_new_correct
#print axioms prepared_mul_add_correct
#print axioms prepared_mul_correct
#print axioms pack_base4_correct
#print axioms dense_dot_new_correct
#print axioms dense_dot_push_correct
#print axioms dense_dot_finish_correct
#print axioms scalar_dot_new_correct
#print axioms scalar_dot_push_correct
#print axioms scalar_dot_finish_correct
#print axioms base_dot_correct
#print axioms sum_products3_prepared_correct
#print axioms sum_products2_correct
#print axioms sum_products3_correct
#print axioms sum_products4_correct
#print axioms frob_apply_correct
#print axioms frob1_correct
#print axioms frob2_correct
#print axioms inv_f_correct
#print axioms ordinary_sample_f_correct
#print axioms gamma_sample_f_correct

end SolmathFields.Correct.KoalaBearQuintic
