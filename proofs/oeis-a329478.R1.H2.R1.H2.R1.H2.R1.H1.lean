import OMAReductions.R_oeis_a329478_R1_H2_R1_H2_R1_H2_R1

/-!
Kernel-checked algebraic certificate for `oeis-a329478.R1.H2.R1.H2.R1.H2.R1.H1` over `Z[1/30][k]/(P8)[X]`.
-/

namespace OMA.P_oeis_a329478_R1_H2_R1_H2_R1_H2_R1_H1

open Polynomial OMA.R_oeis_a329478_R1_H2_R1_H2_R1_H2_R1

private lemma cancel_of_inv {R : Type*} [CommRing R] {c u x y : R}
    (hcu : c * u = 1) (h : c * x = c * y) : x = y := by
  linear_combination u * h - (x - y) * hcu

private lemma inv_pow {R : Type*} [CommRing R] {c u : R} (h : c * u = 1) (n : ℕ) :
    c ^ n * u ^ n = 1 := by
  rw [← mul_pow, h, one_pow]

private lemma inv_mul {R : Type*} [CommRing R] {c1 u1 c2 u2 : R}
    (h1 : c1 * u1 = 1) (h2 : c2 * u2 = 1) : (c1 * c2) * (u1 * u2) = 1 := by
  linear_combination c2 * u2 * h1 + h2

private structure R8 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  deriving DecidableEq

private def zero8 : R8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
private def ofInt8 (z : ℤ) : R8 := ⟨z, 0, 0, 0, 0, 0, 0, 0⟩

private def add8 (a b : R8) : R8 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3,
   a.c4 + b.c4, a.c5 + b.c5, a.c6 + b.c6, a.c7 + b.c7⟩

private def neg8 (a : R8) : R8 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6, -a.c7⟩

private def sub8 (a b : R8) : R8 := add8 a (neg8 b)

private def scale8 (s : ℤ) (a : R8) : R8 :=
  ⟨s * a.c0, s * a.c1, s * a.c2, s * a.c3, s * a.c4, s * a.c5, s * a.c6, s * a.c7⟩

private def mulK8 (a : R8) : R8 :=
  ⟨-a.c7, a.c0 + a.c7, a.c1 - 7 * a.c7, a.c2 - 7 * a.c7,
   a.c3, a.c4 + 7 * a.c7, a.c5 - 7 * a.c7, a.c6 - a.c7⟩

private def mul8 (a b : R8) : R8 :=
  let r := scale8 a.c7 b
  let r := add8 (scale8 a.c6 b) (mulK8 r)
  let r := add8 (scale8 a.c5 b) (mulK8 r)
  let r := add8 (scale8 a.c4 b) (mulK8 r)
  let r := add8 (scale8 a.c3 b) (mulK8 r)
  let r := add8 (scale8 a.c2 b) (mulK8 r)
  let r := add8 (scale8 a.c1 b) (mulK8 r)
  add8 (scale8 a.c0 b) (mulK8 r)

private def eval8 {O : Type*} [CommRing O] (k : O) (a : R8) : O :=
  (a.c0 : O) + (a.c1 : O) * k + (a.c2 : O) * k ^ 2 + (a.c3 : O) * k ^ 3 +
  (a.c4 : O) * k ^ 4 + (a.c5 : O) * k ^ 5 + (a.c6 : O) * k ^ 6 + (a.c7 : O) * k ^ 7

private lemma eval8_zero8 {O : Type*} [CommRing O] (k : O) : eval8 k zero8 = 0 := by
  simp only [eval8, zero8, Int.cast_zero, zero_mul, add_zero]

private lemma eval8_ofInt8 {O : Type*} [CommRing O] (k : O) (z : ℤ) :
    eval8 k (ofInt8 z) = (z : O) := by
  simp only [eval8, ofInt8, Int.cast_zero, zero_mul, add_zero]

private lemma eval8_add8 {O : Type*} [CommRing O] (k : O) (a b : R8) :
    eval8 k (add8 a b) = eval8 k a + eval8 k b := by
  simp only [eval8, add8, Int.cast_add]; ring

private lemma eval8_neg8 {O : Type*} [CommRing O] (k : O) (a : R8) :
    eval8 k (neg8 a) = -(eval8 k a) := by
  simp only [eval8, neg8, Int.cast_neg]; ring

private lemma eval8_sub8 {O : Type*} [CommRing O] (k : O) (a b : R8) :
    eval8 k (sub8 a b) = eval8 k a - eval8 k b := by
  rw [sub8, eval8_add8, eval8_neg8, sub_eq_add_neg]

private lemma eval8_scale8 {O : Type*} [CommRing O] (k : O) (s : ℤ) (a : R8) :
    eval8 k (scale8 s a) = (s : O) * eval8 k a := by
  simp only [eval8, scale8, Int.cast_mul]; ring

private lemma eval8_mulK8 {O : Type*} [CommRing O] {k : O}
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0) (a : R8) :
    eval8 k (mulK8 a) = k * eval8 k a := by
  simp only [eval8, mulK8, Int.cast_neg, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  linear_combination -((a.c7 : O)) * hk

private lemma eval8_mul8 {O : Type*} [CommRing O] {k : O}
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0) (a b : R8) :
    eval8 k (mul8 a b) = eval8 k a * eval8 k b := by
  simp only [mul8, eval8_add8, eval8_scale8, eval8_mulK8 hk]
  dsimp only [eval8]
  ring

private noncomputable def evalX {O : Type*} [CommRing O] (k : O) : List R8 → O[X]
  | [] => 0
  | a :: ps => C (eval8 k a) + X * evalX k ps

private def addX : List R8 → List R8 → List R8
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => add8 a b :: addX ps qs

private def negX : List R8 → List R8
  | [] => []
  | a :: ps => neg8 a :: negX ps

private def subX (p q : List R8) : List R8 := addX p (negX q)

private def scale8X (s : R8) : List R8 → List R8
  | [] => []
  | a :: ps => mul8 s a :: scale8X s ps

private def scaleIntX (s : ℤ) : List R8 → List R8
  | [] => []
  | a :: ps => scale8 s a :: scaleIntX s ps

private def mulX : List R8 → List R8 → List R8
  | [], _ => []
  | a :: ps, q => addX (scale8X a q) (zero8 :: mulX ps q)

private def derivX : List R8 → List R8
  | [] => []
  | [_] => []
  | _ :: b :: ps => addX (b :: ps) (zero8 :: derivX (b :: ps))

private def get8 : List R8 → ℕ → R8
  | [], _ => zero8
  | a :: _, 0 => a
  | _ :: ps, i + 1 => get8 ps i

private def isZeroX : List R8 → Bool
  | [] => true
  | a :: ps => decide (a = zero8) && isZeroX ps

private lemma evalX_addX {O : Type*} [CommRing O] (k : O) :
    ∀ p q : List R8, evalX k (addX p q) = evalX k p + evalX k q
  | [], q => by simp [addX, evalX]
  | a :: ps, [] => by simp [addX, evalX]
  | a :: ps, b :: qs => by
    simp only [addX, evalX, eval8_add8, map_add, evalX_addX k ps qs]; ring

private lemma evalX_negX {O : Type*} [CommRing O] (k : O) :
    ∀ p : List R8, evalX k (negX p) = -(evalX k p)
  | [] => by simp [negX, evalX]
  | a :: ps => by
    simp only [negX, evalX, eval8_neg8, map_neg, evalX_negX k ps]; ring

private lemma evalX_subX {O : Type*} [CommRing O] (k : O) (p q : List R8) :
    evalX k (subX p q) = evalX k p - evalX k q := by
  rw [subX, evalX_addX, evalX_negX, sub_eq_add_neg]

private lemma evalX_scale8X {O : Type*} [CommRing O] {k : O}
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (s : R8) : ∀ p : List R8, evalX k (scale8X s p) = C (eval8 k s) * evalX k p
  | [] => by simp [scale8X, evalX]
  | a :: ps => by
    simp only [scale8X, evalX, eval8_mul8 hk, map_mul, evalX_scale8X hk s ps]; ring

private lemma evalX_scaleIntX {O : Type*} [CommRing O] (k : O) (s : ℤ) :
    ∀ p : List R8, evalX k (scaleIntX s p) = (s : O[X]) * evalX k p
  | [] => by simp [scaleIntX, evalX]
  | a :: ps => by
    simp only [scaleIntX, evalX, eval8_scale8, map_mul, map_intCast,
      evalX_scaleIntX k s ps]; ring

private lemma evalX_mulX {O : Type*} [CommRing O] {k : O}
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0) :
    ∀ p q : List R8, evalX k (mulX p q) = evalX k p * evalX k q
  | [], _ => by simp [mulX, evalX]
  | a :: ps, q => by
    simp only [mulX, evalX_addX, evalX_scale8X hk, evalX, eval8_zero8, map_zero, zero_add,
      evalX_mulX hk ps q]; ring

private lemma evalX_derivX {O : Type*} [CommRing O] (k : O) :
    ∀ p : List R8, derivative (evalX k p) = evalX k (derivX p)
  | [] => by simp [evalX, derivX]
  | [_] => by simp [evalX, derivX]
  | a :: b :: ps => by
    change derivative (C (eval8 k a) + X * evalX k (b :: ps)) =
      evalX k (addX (b :: ps) (zero8 :: derivX (b :: ps)))
    rw [derivative_add, derivative_C, zero_add, derivative_mul, derivative_X, one_mul,
      evalX_derivX k (b :: ps), evalX_addX]
    change evalX k (b :: ps) + X * evalX k (derivX (b :: ps)) =
      evalX k (b :: ps) + (C (eval8 k zero8) + X * evalX k (derivX (b :: ps)))
    rw [eval8_zero8, map_zero, zero_add]

private lemma evalX_eq_zero_of_isZeroX {O : Type*} [CommRing O] (k : O) :
    ∀ p : List R8, isZeroX p = true → evalX k p = 0
  | [], _ => rfl
  | a :: ps, h => by
    simp only [isZeroX, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [evalX, h.1, eval8_zero8, map_zero, zero_add,
      evalX_eq_zero_of_isZeroX k ps h.2, mul_zero]

private lemma evalX_eq_of_sub_zero {O : Type*} [CommRing O] (k : O) (p q : List R8)
    (h : isZeroX (subX p q) = true) : evalX k p = evalX k q := by
  have hz := evalX_eq_zero_of_isZeroX k (subX p q) h
  rw [evalX_subX] at hz
  exact sub_eq_zero.mp hz

private lemma natDegree_evalX_le {O : Type*} [CommRing O] (k : O) :
    ∀ p : List R8, (evalX k p).natDegree ≤ p.length - 1
  | [] => by simp [evalX]
  | [a] => by simp [evalX]
  | a :: b :: ps => by
    have ih := natDegree_evalX_le k (b :: ps)
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    change (C (eval8 k a) + X * evalX k (b :: ps)).natDegree ≤ ps.length + 1
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C _).le.trans (Nat.zero_le _)
    · exact (natDegree_mul_le).trans (by have := natDegree_X_le (R := O); omega)

private lemma coeff_evalX {O : Type*} [CommRing O] (k : O) :
    ∀ (p : List R8) (i : ℕ), (evalX k p).coeff i = eval8 k (get8 p i)
  | [], _ => by simp [evalX, get8, eval8_zero8]
  | a :: _, 0 => by simp [evalX, get8]
  | _ :: ps, i + 1 => by
    rw [evalX, get8, coeff_add, coeff_C, if_neg (Nat.succ_ne_zero i), zero_add, coeff_X_mul]
    exact coeff_evalX k ps i

private def gtR8 : R8 := ⟨2, 23, 26, -15, -15, 21, 4, 3⟩
private def aR8 : R8 := ⟨65, -60, 475, 350, -730, 439, 26, 67⟩
private def bR8 : R8 := ⟨-17, 52, -192, 208, -107, 18, -12, 2⟩
private def NR8 : List R8 :=
  [⟨178560, -344875, 1480385, 139565, -1157970, 809715, 78145, 125195⟩,
  ⟨113328, -407392, 1499152, -2056320, 1318480, -364896, 93424, -49344⟩,
  ⟨-78112, 88192, -474816, -795520, 1222880, -664576, -20224, -100608⟩,
  ⟨-13824, 9472, -122112, -48640, 143360, -93952, -7424, -14336⟩,
  ⟨-4352, -5888, -6656, 3840, 3840, -5376, -1024, -768⟩]
private def DenR8 : List R8 :=
  [⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨-85, 260, -960, 1040, -535, 90, -60, 10⟩,
  ⟨-12, 72, 68, -600, 600, -236, 16, -36⟩,
  ⟨80, 0, 0, 0, 0, 0, 0, 0⟩]
private def WpR8 : List R8 := subX (mulX (derivX NR8) DenR8) (mulX NR8 (derivX DenR8))
private def FR8 : List R8 := [zero8, scale8 2 bR8, aR8, ofInt8 32]

private def UR8 : List R8 :=
  [⟨160275, -3855220, 7655565, 11179130, -4548190, -24071155, -5803770, -2702075⟩,
  ⟨24797864, 151178504, 145726016, 204404320, 360679920, 443747752, 111009592, 41125168⟩,
  ⟨-78412067, -102002158, -1843896591, -3344930250, -2460655070, 102817499, -23429324, 89563337⟩]
private def VR8 : List R8 :=
  [⟨136260, -2649140, -1597560, 869000, 660400, -4295620, -896820, -521480⟩,
  ⟨-13585950, 14469640, -2847330, -56118660, -81932820, 4521310, -2600060, 2925550⟩,
  ⟨-29317464, 118313636, -148666556, -493152960, -415549160, 190493448, 30076188, 35083252⟩,
  ⟨-33966677, 54111422, -490194761, -881212870, -465766610, 439972189, 93419756, 66459807⟩]
private def bInvR8 : R8 := ⟨-3711, -5814, -6763, -5610, -5470, 287, -132, 181⟩
private def discInvR8 : R8 := ⟨-7008, 30753, 31946, -3840, -29680, 28421, 4134, 4138⟩

private lemma check_D1 :
    isZeroX (subX
      (scaleIntX 200 (mulX FR8 (mulX WpR8 WpR8)))
      (scale8X (mul8 gtR8 gtR8) (mulX DenR8
        (addX (addX (mulX (mulX NR8 NR8) NR8)
          (scaleIntX 8 (scale8X aR8 (mulX (mulX NR8 NR8) DenR8))))
          (scaleIntX 4096 (scale8X bR8 (mulX NR8 (mulX DenR8 DenR8)))))))) = true := by
  decide +kernel

private lemma check_Bez :
    isZeroX (subX
      (addX (mulX UR8 NR8) (scaleIntX 256 (mulX VR8 DenR8)))
      [ofInt8 20480000]) = true := by
  decide +kernel

private lemma check_scalars :
    mul8 (get8 NR8 4) (mul8 gtR8 gtR8) = ofInt8 512000 ∧
    get8 DenR8 3 = ofInt8 80 ∧
    mul8 bR8 bInvR8 = ofInt8 3200 ∧
    mul8 (sub8 (mul8 aR8 aR8) (scale8 256 bR8)) discInvR8 = ofInt8 409600 := by
  decide +kernel

private theorem proof_main : OMA.R_oeis_a329478_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro O _ k gt a b N Den Wp hk h30 hgt ha hb hN hDen hWp
  obtain ⟨u30, hu30⟩ := h30.exists_left_inv
  let u2 : O := 15 * u30
  let u5 : O := 6 * u30
  have hu2 : (2 : O) * u2 = 1 := by dsimp only [u2]; linear_combination hu30
  have hu5 : (5 : O) * u5 = 1 := by dsimp only [u5]; linear_combination hu30
  have hgt_e : (5 : O) * gt = eval8 k gtR8 := by
    rw [hgt]; simp only [eval8, gtR8, Int.cast_neg, Int.cast_ofNat]; ring
  have ha_e : (32 : O) * a = eval8 k aR8 := by
    have h : (32 : O) * a = 65 - 60 * k + 475 * k ^ 2 + 350 * k ^ 3 - 730 * k ^ 4 + 439 * k ^ 5 + 26 * k ^ 6 + 67 * k ^ 7 := by linear_combination ha
    rw [h]; simp only [eval8, aR8, Int.cast_neg, Int.cast_ofNat]; ring
  have hb_e : (16 : O) * b = eval8 k bR8 := by
    have h : (16 : O) * b = -(17) + 52 * k - 192 * k ^ 2 + 208 * k ^ 3 - 107 * k ^ 4 + 18 * k ^ 5 - 12 * k ^ 6 + 2 * k ^ 7 := by linear_combination hb
    rw [h]; simp only [eval8, bR8, Int.cast_neg, Int.cast_ofNat]; ring
  have hN_e : (20480 : O[X]) * N = evalX k NR8 := by
    have hN' := b12g_bridge_N k N hN
    have h20 : (20480 : O[X]) = 2 ^ 12 * 5 := by ring
    rw [h20, hN']
    simp only [evalX, eval8, NR8, Int.cast_neg, Int.cast_ofNat, map_add, map_mul, map_pow, map_neg, map_ofNat]
    ring
  have hDen_e : (80 : O[X]) * Den = evalX k DenR8 := by
    have hDen' := b12g_bridge_Den k Den hDen
    have h80 : (80 : O[X]) = 2 ^ 4 * 5 := by ring
    rw [h80, hDen']
    simp only [evalX, eval8, DenR8, Int.cast_zero, Int.cast_neg, Int.cast_ofNat, map_add, map_mul, map_pow, map_neg, map_ofNat, map_zero]
    ring
  have hN_eq : N = C (u2 ^ 12 * u5) * evalX k NR8 := by
    have hi : (20480 : O) * (u2 ^ 12 * u5) = 1 := by
      have h := inv_mul (inv_pow hu2 12) hu5; linear_combination h
    have hC : (20480 : O[X]) * C (u2 ^ 12 * u5) = 1 := by
      rw [show (20480 : O[X]) = C (20480 : O) by simp only [map_ofNat], ← map_mul, hi, map_one]
    apply cancel_of_inv hC
    rw [hN_e, ← mul_assoc, hC, one_mul]
  have hDen_eq : Den = C (u2 ^ 4 * u5) * evalX k DenR8 := by
    have hi : (80 : O) * (u2 ^ 4 * u5) = 1 := by
      have h := inv_mul (inv_pow hu2 4) hu5; linear_combination h
    have hC : (80 : O[X]) * C (u2 ^ 4 * u5) = 1 := by
      rw [show (80 : O[X]) = C (80 : O) by simp only [map_ofNat], ← map_mul, hi, map_one]
    apply cancel_of_inv hC
    rw [hDen_e, ← mul_assoc, hC, one_mul]
  have hNd_eq : derivative N = C (u2 ^ 12 * u5) * evalX k (derivX NR8) := by
    rw [hN_eq, derivative_mul, derivative_C, zero_mul, zero_add, evalX_derivX]
  have hDd_eq : derivative Den = C (u2 ^ 4 * u5) * evalX k (derivX DenR8) := by
    rw [hDen_eq, derivative_mul, derivative_C, zero_mul, zero_add, evalX_derivX]
  have hWp_eq : Wp = C (u2 ^ 16 * u5 ^ 2) * evalX k WpR8 := by
    rw [hWp, hNd_eq, hDd_eq, hDen_eq, hN_eq]
    simp only [WpR8, evalX_subX, evalX_mulX hk, map_mul, map_pow]
    ring
  have hWp_e : (1638400 : O[X]) * Wp = evalX k WpR8 := by
    have hi : (1638400 : O) * (u2 ^ 16 * u5 ^ 2) = 1 := by
      have h := inv_mul (inv_pow hu2 16) (inv_pow hu5 2); linear_combination h
    have hC : (1638400 : O[X]) * C (u2 ^ 16 * u5 ^ 2) = 1 := by
      rw [show (1638400 : O[X]) = C (1638400 : O) by simp only [map_ofNat], ← map_mul, hi, map_one]
    rw [hWp_eq, ← mul_assoc, hC, one_mul]
  have hF_e : (32 : O[X]) * (X ^ 3 + C a * X ^ 2 + C b * X) = evalX k FR8 := by
    simp only [FR8, evalX, eval8_zero8, eval8_scale8, eval8_ofInt8, Int.cast_ofNat]
    rw [← ha_e, ← hb_e]
    simp only [map_zero, map_mul, map_ofNat, zero_add, mul_zero, add_zero]
    ring

  have hD1 : (X ^ 3 + C a * X ^ 2 + C b * X) * Wp ^ 2 =
      C (gt ^ 2) * Den * (N ^ 3 + C a * N ^ 2 * Den + C b * N * Den ^ 2) := by
    have hi : ((2 : O) ^ 40 * (5 : O) ^ 6) * (u2 ^ 40 * u5 ^ 6) = 1 :=
      inv_mul (inv_pow hu2 40) (inv_pow hu5 6)
    have hC : C ((2 : O) ^ 40 * (5 : O) ^ 6) * C (u2 ^ 40 * u5 ^ 6) = (1 : O[X]) := by
      rw [← map_mul, hi, map_one]
    apply cancel_of_inv hC
    have hEq := evalX_eq_of_sub_zero k _ _ check_D1
    simp only [evalX_scaleIntX, evalX_scale8X hk, evalX_addX, evalX_mulX hk, eval8_mul8 hk,
      ← hF_e, ← hWp_e, ← hgt_e, ← hDen_e, ← hN_e, ← ha_e, ← hb_e] at hEq
    simp only [map_mul, map_pow, map_ofNat, Int.cast_ofNat] at hEq ⊢
    linear_combination hEq
  let U : O[X] := C (u2 ^ 3 * u5 ^ 3) * evalX k UR8
  let V : O[X] := C (u2 ^ 3 * u5 ^ 3) * evalX k VR8
  have hBez : U * N + V * Den = 1 := by
    have hi : (20480000 : O) * (u2 ^ 15 * u5 ^ 4) = 1 := by
      have h := inv_mul (inv_pow hu2 15) (inv_pow hu5 4); linear_combination h
    have hC : C (20480000 : O) * C (u2 ^ 15 * u5 ^ 4) = (1 : O[X]) := by
      rw [← map_mul, hi, map_one]
    have hiUV : (1000 : O) * (u2 ^ 3 * u5 ^ 3) = 1 := by
      have h := (inv_mul (inv_pow hu2 3) (inv_pow hu5 3)); linear_combination h
    have hCUV : (1000 : O[X]) * C (u2 ^ 3 * u5 ^ 3) = 1 := by
      rw [show (1000 : O[X]) = C (1000 : O) by simp only [map_ofNat], ← map_mul, hiUV, map_one]
    have hU_e : (1000 : O[X]) * U = evalX k UR8 := by
      dsimp only [U]; rw [← mul_assoc, hCUV, one_mul]
    have hV_e : (1000 : O[X]) * V = evalX k VR8 := by
      dsimp only [V]; rw [← mul_assoc, hCUV, one_mul]
    apply cancel_of_inv hC
    have hEq := evalX_eq_of_sub_zero k _ _ check_Bez
    simp only [evalX_addX, evalX_mulX hk, evalX_scaleIntX, evalX, eval8_ofInt8,
      ← hU_e, ← hV_e, ← hN_e, ← hDen_e, mul_zero, add_zero] at hEq
    simp only [map_ofNat, Int.cast_ofNat] at hEq ⊢
    linear_combination hEq
  have hNdeg : N.natDegree ≤ 4 := by
    rw [hN_eq]
    exact (natDegree_C_mul_le _ _).trans (natDegree_evalX_le k NR8)
  have hNlc : N.coeff 4 * gt ^ 2 = 1 := by
    have hi : (512000 : O) * (u2 ^ 12 * u5 ^ 3) = 1 := by
      have h := inv_mul (inv_pow hu2 12) (inv_pow hu5 3); linear_combination h
    apply cancel_of_inv hi
    have h4 : (20480 : O) * N.coeff 4 = eval8 k (get8 NR8 4) := by
      have hc := congrArg (fun p : O[X] => p.coeff 4) hN_e
      rw [show (20480 : O[X]) = C (20480 : O) by simp only [map_ofNat], coeff_C_mul, coeff_evalX] at hc
      exact hc
    have hs := congrArg (eval8 k) check_scalars.1
    rw [eval8_mul8 hk, eval8_mul8 hk, eval8_ofInt8, ← h4, ← hgt_e] at hs
    simp only [Int.cast_ofNat] at hs
    linear_combination hs
  have hDendeg : Den.natDegree ≤ 3 := by
    rw [hDen_eq]
    exact (natDegree_C_mul_le _ _).trans (natDegree_evalX_le k DenR8)
  have hDenlc : Den.coeff 3 = 1 := by
    have hi : (80 : O) * (u2 ^ 4 * u5) = 1 := by
      have h := inv_mul (inv_pow hu2 4) hu5; linear_combination h
    apply cancel_of_inv hi
    have h3 : (80 : O) * Den.coeff 3 = eval8 k (get8 DenR8 3) := by
      have hc := congrArg (fun p : O[X] => p.coeff 3) hDen_e
      rw [show (80 : O[X]) = C (80 : O) by simp only [map_ofNat], coeff_C_mul, coeff_evalX] at hc
      exact hc
    have hs := congrArg (eval8 k) check_scalars.2.1
    rw [eval8_ofInt8, ← h3] at hs
    simp only [Int.cast_ofNat] at hs
    linear_combination hs
  have hWpdeg : Wp.natDegree ≤ 6 := by
    rw [hWp_eq]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_evalX_le k WpR8).trans (by decide))
  have hb_unit : IsUnit b := by
    refine IsUnit.of_mul_eq_one ((u2 ^ 3 * u5 ^ 2) * eval8 k bInvR8) ?_
    have hi : (3200 : O) * (u2 ^ 7 * u5 ^ 2) = 1 := by
      have h := inv_mul (inv_pow hu2 7) (inv_pow hu5 2); linear_combination h
    have hib : (200 : O) * (u2 ^ 3 * u5 ^ 2) = 1 := by
      have h := (inv_mul (inv_pow hu2 3) (inv_pow hu5 2)); linear_combination h
    apply cancel_of_inv hi
    have hs := congrArg (eval8 k) check_scalars.2.2.1
    rw [eval8_mul8 hk, eval8_ofInt8, ← hb_e] at hs
    simp only [Int.cast_ofNat] at hs
    linear_combination hs + ((16 : O) * b * eval8 k bInvR8) * hib
  have hdisc_unit : IsUnit (a ^ 2 - 4 * b) := by
    refine IsUnit.of_mul_eq_one ((u2 ^ 4 * u5 ^ 2) * eval8 k discInvR8) ?_
    have hi : (409600 : O) * (u2 ^ 14 * u5 ^ 2) = 1 := by
      have h := inv_mul (inv_pow hu2 14) (inv_pow hu5 2); linear_combination h
    have hid : (400 : O) * (u2 ^ 4 * u5 ^ 2) = 1 := by
      have h := (inv_mul (inv_pow hu2 4) (inv_pow hu5 2)); linear_combination h
    apply cancel_of_inv hi
    have hs := congrArg (eval8 k) check_scalars.2.2.2
    rw [eval8_mul8 hk, eval8_sub8, eval8_mul8 hk, eval8_scale8, eval8_ofInt8, ← ha_e, ← hb_e] at hs
    simp only [Int.cast_ofNat] at hs
    linear_combination hs + ((1024 : O) * (a ^ 2 - 4 * b) * eval8 k discInvR8) * hid
  exact ⟨hD1, ⟨U, V, hBez⟩, hNdeg, hNlc, hDendeg, hDenlc, hWpdeg, hb_unit, hdisc_unit⟩

end OMA.P_oeis_a329478_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a329478_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_oeis_a329478_R1_H2_R1_H2_R1_H2_R1_H1.proof_main
