import OMAStatements.S_oeis_a103885
import Mathlib

namespace OMA.P_oeis_a103885

open Polynomial Matrix
open scoped BigOperators

/-! ### Part 1: Power-series identities and the 2×2 transfer matrix -/

noncomputable def F : PowerSeries ℤ :=
  (1 + PowerSeries.X) * PowerSeries.mk 1

noncomputable def c (k n : ℕ) : ℤ :=
  PowerSeries.coeff k (F ^ n)

lemma a_eq_c (n : ℕ) : OMA.S_oeis_a103885.a n = c (2 * n) n := rfl

lemma coeff_zero_X_mul (f : PowerSeries ℤ) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  simp [PowerSeries.coeff_mul]

lemma one_sub_X_mul_mk_one :
    (1 - PowerSeries.X) * (PowerSeries.mk 1 : PowerSeries ℤ) = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, Pi.one_apply]
  cases k with
  | zero =>
    simp [coeff_zero_X_mul]
  | succ k =>
    simp [PowerSeries.coeff_succ_X_mul]

lemma one_sub_X_mul_F : (1 - PowerSeries.X) * F = 1 + PowerSeries.X := by
  unfold F
  rw [← mul_assoc, mul_comm (1 - PowerSeries.X) (1 + PowerSeries.X), mul_assoc,
    one_sub_X_mul_mk_one, mul_one]

lemma c_step (k n : ℕ) :
    c (k + 1) (n + 1) - c k (n + 1) = c (k + 1) n + c k n := by
  have h : (1 - PowerSeries.X) * F ^ (n + 1) = (1 + PowerSeries.X) * F ^ n := by
    rw [pow_succ', ← mul_assoc, one_sub_X_mul_F]
  have hk := congr_arg (PowerSeries.coeff (k + 1)) h
  simp only [sub_mul, add_mul, one_mul, map_sub, map_add, PowerSeries.coeff_succ_X_mul] at hk
  exact hk

/-- Formal derivative on `PowerSeries ℤ`. -/
noncomputable def D (f : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk (fun k => ((k + 1 : ℕ) : ℤ) * PowerSeries.coeff (k + 1) f)

lemma coeff_D (k : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff k (D f) = ((k + 1 : ℕ) : ℤ) * PowerSeries.coeff (k + 1) f := by
  simp [D]

lemma D_one : D 1 = 0 := by
  ext k
  simp [coeff_D]

lemma D_X : D PowerSeries.X = 1 := by
  ext k
  cases k with
  | zero => simp [coeff_D]
  | succ k => simp [coeff_D, PowerSeries.coeff_X]

lemma D_add (f g : PowerSeries ℤ) : D (f + g) = D f + D g := by
  ext k
  simp [coeff_D, mul_add]

lemma D_sub (f g : PowerSeries ℤ) : D (f - g) = D f - D g := by
  ext k
  simp [coeff_D, mul_sub]

lemma D_mul (f g : PowerSeries ℤ) : D (f * g) = D f * g + f * D g := by
  ext k
  rw [coeff_D, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (D f) * PowerSeries.coeff j g),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j (D g))]
  rw [Finset.mul_sum]
  have hL :
      ∑ i ∈ Finset.range (k + 2),
          ((k + 1 : ℕ) : ℤ) * (PowerSeries.coeff i f * PowerSeries.coeff (k + 1 - i) g) =
        ∑ i ∈ Finset.range (k + 2),
          (((i : ℤ) * PowerSeries.coeff i f) * PowerSeries.coeff (k + 1 - i) g +
           PowerSeries.coeff i f * (((k + 1 - i : ℕ) : ℤ) * PowerSeries.coeff (k + 1 - i) g)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsumZ : ((k + 1 : ℕ) : ℤ) = (i : ℤ) + ((k + 1 - i : ℕ) : ℤ) := by
      exact_mod_cast (Nat.add_sub_of_le hik).symm
    rw [hsumZ]
    ring
  rw [hL, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, coeff_D, Nat.succ_sub_succ_eq_sub]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero, coeff_D]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : k + 1 - i = (k - i) + 1 := by omega
    rw [hsub]

lemma one_sub_X_sq_mul_D_F :
    (1 - PowerSeries.X ^ 2) * D F = 2 * F := by
  have h0 : D ((1 - PowerSeries.X) * F) = D (1 + PowerSeries.X) :=
    congr_arg D one_sub_X_mul_F
  rw [D_mul, D_sub, D_add, D_one, D_X, zero_sub, zero_add, neg_one_mul] at h0
  have h1 : (1 + PowerSeries.X) * (-F + (1 - PowerSeries.X) * D F) = 1 + PowerSeries.X := by
    rw [h0, mul_one]
  have h2 : (1 + (PowerSeries.X : PowerSeries ℤ)) * (1 - PowerSeries.X) =
      1 - PowerSeries.X ^ 2 := by ring
  have h3 : -(1 + PowerSeries.X) * F + (1 - PowerSeries.X ^ 2) * D F = (1 - PowerSeries.X) * F := by
    calc -(1 + PowerSeries.X) * F + (1 - PowerSeries.X ^ 2) * D F
        = (1 + PowerSeries.X) * (-F + (1 - PowerSeries.X) * D F) := by rw [← h2]; ring
      _ = 1 + PowerSeries.X := h1
      _ = (1 - PowerSeries.X) * F := one_sub_X_mul_F.symm
  calc (1 - PowerSeries.X ^ 2) * D F
      = (1 - PowerSeries.X) * F + (1 + PowerSeries.X) * F := by
          linear_combination h3
    _ = 2 * F := by ring

lemma one_sub_X_sq_mul_D_F_pow (n : ℕ) :
    (1 - PowerSeries.X ^ 2) * D (F ^ n) = PowerSeries.C (2 * (n : ℤ)) * F ^ n := by
  induction n with
  | zero =>
    simp [D_one]
  | succ n ih =>
    rw [pow_succ' F n, D_mul, mul_add]
    have h1 : (1 - PowerSeries.X ^ 2) * (D F * F ^ n) = PowerSeries.C (2 : ℤ) * (F * F ^ n) := by
      rw [← mul_assoc, one_sub_X_sq_mul_D_F]
      have hC2 : PowerSeries.C (2 : ℤ) = (2 : PowerSeries ℤ) := by simp
      rw [hC2]; ring
    have h2 : (1 - PowerSeries.X ^ 2) * (F * D (F ^ n)) =
        PowerSeries.C (2 * (n : ℤ)) * (F * F ^ n) := by
      rw [mul_left_comm, ih]
      ring
    rw [h1, h2, ← add_mul, ← map_add]
    congr 2
    push_cast
    ring

lemma coeff_X_sq_mul (k : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff (k + 2) (PowerSeries.X ^ 2 * f) = PowerSeries.coeff k f := by
  rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]

lemma c_diff (k n : ℕ) :
    ((k + 2 : ℤ) * c (k + 2) n - (k : ℤ) * c k n) = (2 * (n : ℤ)) * c (k + 1) n := by
  have h := congr_arg (PowerSeries.coeff (k + 1)) (one_sub_X_sq_mul_D_F_pow n)
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_C_mul] at h
  have hX2 : PowerSeries.coeff (k + 1) (PowerSeries.X ^ 2 * D (F ^ n)) =
      if k = 0 then 0 else PowerSeries.coeff (k - 1) (D (F ^ n)) := by
    cases k with
    | zero =>
      rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, coeff_zero_X_mul]
      rfl
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact coeff_X_sq_mul k (D (F ^ n))
  rw [hX2, coeff_D] at h
  cases k with
  | zero =>
    simp only [↓reduceIte, sub_zero, Nat.cast_zero, zero_mul] at h ⊢
    change ((2 : ℕ) : ℤ) * c 2 n = (2 * (n : ℤ)) * c 1 n at h
    push_cast at h ⊢
    linear_combination h
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_D] at h
    change ((k + 3 : ℕ) : ℤ) * c (k + 3) n - ((k + 1 : ℕ) : ℤ) * c (k + 1) n =
      (2 * (n : ℤ)) * c (k + 2) n at h
    push_cast at h ⊢
    linear_combination h

lemma c_zero_zero : c 0 0 = 1 := by
  simp [c]

lemma c_one_one : c 1 1 = 2 := by
  have h0 : c 0 1 = 1 := by
    simp [c, F, PowerSeries.coeff_mul]
  have h1 := congr_arg (PowerSeries.coeff 0) (one_sub_X_sq_mul_D_F_pow 1)
  rw [sub_mul, one_mul, map_sub, sq, mul_assoc, coeff_zero_X_mul, sub_zero, coeff_D,
    PowerSeries.coeff_C_mul] at h1
  simp only [Nat.cast_one, mul_one, zero_add, one_mul] at h1
  change c 1 1 = 2 * c 0 1 at h1
  linarith

lemma c_two_one : c 2 1 = 2 := by
  have h := c_diff 0 1
  rw [c_one_one] at h
  simp only [Nat.cast_zero, zero_add, zero_mul, sub_zero, Nat.cast_one, mul_one] at h
  linarith

lemma step_c_A (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℚ) * (n + 1) * (2 * n + 1)) * (c (2 * n + 2) (n + 1) : ℚ) =
      (16 * (n : ℚ) ^ 3 + 17 * n ^ 2 + 4 * n) * (c (2 * n) n : ℚ) +
        (2 * (n : ℚ) - 1) * (5 * n ^ 2 + 5 * n + 1) * (c (2 * n - 1) n : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h10 : (c (2 * (m + 1)) (m + 2) : ℚ) - (c (2 * m + 1) (m + 2) : ℚ) =
      (c (2 * (m + 1)) (m + 1) : ℚ) + (c (2 * m + 1) (m + 1) : ℚ) := by
    exact_mod_cast c_step (2 * m + 1) (m + 1)
  have h11 : (c (2 * m + 3) (m + 2) : ℚ) - (c (2 * (m + 1)) (m + 2) : ℚ) =
      (c (2 * m + 3) (m + 1) : ℚ) + (c (2 * (m + 1)) (m + 1) : ℚ) := by
    exact_mod_cast c_step (2 * m + 2) (m + 1)
  have h201 : ((2 * (m : ℚ) + 3) * (c (2 * m + 3) (m + 1) : ℚ) -
      (2 * (m : ℚ) + 1) * (c (2 * m + 1) (m + 1) : ℚ)) =
      (2 * ((m : ℚ) + 1)) * (c (2 * (m + 1)) (m + 1) : ℚ) := by
    have h : (((2 * m + 1 : ℕ) : ℚ) + 2) * (c (2 * m + 3) (m + 1) : ℚ) -
        ((2 * m + 1 : ℕ) : ℚ) * (c (2 * m + 1) (m + 1) : ℚ) =
        (2 * ((m + 1 : ℕ) : ℚ)) * (c (2 * (m + 1)) (m + 1) : ℚ) := by
      exact_mod_cast c_diff (2 * m + 1) (m + 1)
    push_cast at h; linear_combination h
  have h211 : ((2 * (m : ℚ) + 3) * (c (2 * m + 3) (m + 2) : ℚ) -
      (2 * (m : ℚ) + 1) * (c (2 * m + 1) (m + 2) : ℚ)) =
      (2 * ((m : ℚ) + 2)) * (c (2 * (m + 1)) (m + 2) : ℚ) := by
    have h : (((2 * m + 1 : ℕ) : ℚ) + 2) * (c (2 * m + 3) (m + 2) : ℚ) -
        ((2 * m + 1 : ℕ) : ℚ) * (c (2 * m + 1) (m + 2) : ℚ) =
        (2 * ((m + 2 : ℕ) : ℚ)) * (c (2 * (m + 1)) (m + 2) : ℚ) := by
      exact_mod_cast c_diff (2 * m + 1) (m + 2)
    push_cast at h; linear_combination h
  have h212 : ((2 * (m : ℚ) + 4) * (c (2 * m + 4) (m + 2) : ℚ) -
      (2 * (m : ℚ) + 2) * (c (2 * (m + 1)) (m + 2) : ℚ)) =
      (2 * ((m : ℚ) + 2)) * (c (2 * m + 3) (m + 2) : ℚ) := by
    have h : (((2 * m + 2 : ℕ) : ℚ) + 2) * (c (2 * m + 4) (m + 2) : ℚ) -
        ((2 * m + 2 : ℕ) : ℚ) * (c (2 * (m + 1)) (m + 2) : ℚ) =
        (2 * ((m + 2 : ℕ) : ℚ)) * (c (2 * m + 3) (m + 2) : ℚ) := by
      exact_mod_cast c_diff (2 * m + 2) (m + 2)
    push_cast at h; linear_combination h
  have hsub1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hadd2 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
  rw [hsub1, hadd2]
  push_cast
  linear_combination
    ((2 * (m : ℚ) + 1) * (2 * m + 3) ^ 2 / 2) * h10 +
    ((2 * m + 3) * (6 * (m + 1) ^ 2 + 6 * (m + 1) + 1) / 2) * h11 +
    ((6 * (m + 1) ^ 2 + 6 * (m + 1) + 1) / 2) * h201 -
    ((2 * m + 3) ^ 2 / 2) * h211 +
    ((m + 1) * (2 * m + 3) / 2) * h212

lemma step_c_V (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℚ) * (2 * n + 1)) * (c (2 * n + 1) (n + 1) : ℚ) =
      (10 * (n : ℚ) ^ 2 + 4 * n) * (c (2 * n) n : ℚ) +
        (6 * (n : ℚ) ^ 2 - n - 1) * (c (2 * n - 1) n : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h10 : (c (2 * (m + 1)) (m + 2) : ℚ) - (c (2 * m + 1) (m + 2) : ℚ) =
      (c (2 * (m + 1)) (m + 1) : ℚ) + (c (2 * m + 1) (m + 1) : ℚ) := by
    exact_mod_cast c_step (2 * m + 1) (m + 1)
  have h11 : (c (2 * m + 3) (m + 2) : ℚ) - (c (2 * (m + 1)) (m + 2) : ℚ) =
      (c (2 * m + 3) (m + 1) : ℚ) + (c (2 * (m + 1)) (m + 1) : ℚ) := by
    exact_mod_cast c_step (2 * m + 2) (m + 1)
  have h201 : ((2 * (m : ℚ) + 3) * (c (2 * m + 3) (m + 1) : ℚ) -
      (2 * (m : ℚ) + 1) * (c (2 * m + 1) (m + 1) : ℚ)) =
      (2 * ((m : ℚ) + 1)) * (c (2 * (m + 1)) (m + 1) : ℚ) := by
    have h : (((2 * m + 1 : ℕ) : ℚ) + 2) * (c (2 * m + 3) (m + 1) : ℚ) -
        ((2 * m + 1 : ℕ) : ℚ) * (c (2 * m + 1) (m + 1) : ℚ) =
        (2 * ((m + 1 : ℕ) : ℚ)) * (c (2 * (m + 1)) (m + 1) : ℚ) := by
      exact_mod_cast c_diff (2 * m + 1) (m + 1)
    push_cast at h; linear_combination h
  have h211 : ((2 * (m : ℚ) + 3) * (c (2 * m + 3) (m + 2) : ℚ) -
      (2 * (m : ℚ) + 1) * (c (2 * m + 1) (m + 2) : ℚ)) =
      (2 * ((m : ℚ) + 2)) * (c (2 * (m + 1)) (m + 2) : ℚ) := by
    have h : (((2 * m + 1 : ℕ) : ℚ) + 2) * (c (2 * m + 3) (m + 2) : ℚ) -
        ((2 * m + 1 : ℕ) : ℚ) * (c (2 * m + 1) (m + 2) : ℚ) =
        (2 * ((m + 2 : ℕ) : ℚ)) * (c (2 * (m + 1)) (m + 2) : ℚ) := by
      exact_mod_cast c_diff (2 * m + 1) (m + 2)
    push_cast at h; linear_combination h
  have hsub1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hadd1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
  rw [hsub1, hadd1]
  push_cast
  linear_combination
    ((2 * (m : ℚ) + 1) * (2 * m + 3) / 2) * h10 +
    ((2 * m + 3) * (4 * (m + 1) + 1) / 2) * h11 +
    ((4 * (m + 1) + 1) / 2) * h201 -
    ((2 * m + 3) / 2) * h211

/-! ### Part 2: 2×2 matrix algebra and product identities -/

def U {R : Type*} [CommRing R] (y : R) : Matrix (Fin 2) (Fin 2) R :=
  !![11 * y ^ 2 + 2 * y - 1, 5 * y ^ 2 - 1;
     25 * y ^ 2 - 1, 11 * y ^ 2 - 2 * y - 1]

def J {R : Type*} [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![-1, 0; 0, 1]

def adj2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

def det2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : R :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

lemma J_mul_J {R : Type*} [CommRing R] : (J : Matrix (Fin 2) (Fin 2) R) * J = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J]

lemma adj2_one {R : Type*} [CommRing R] : adj2 (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj2]

lemma adj2_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    adj2 (A * B) = adj2 B * adj2 A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma adj2_mul_self {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    adj2 M * M = det2 M • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj2, det2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma det2_one {R : Type*} [CommRing R] : det2 (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  simp [det2]

lemma det2_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    det2 (A * B) = det2 A * det2 B := by
  simp [det2, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma det2_U {R : Type*} [CommRing R] (y : R) :
    det2 (U y) = -4 * (y - 1) * y * y * (y + 1) := by
  simp [det2, U]
  ring

lemma J_U_J {R : Type*} [CommRing R] (y : R) :
    J * U y * J = adj2 (U (-y)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, U, adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def Mseq {R : Type*} [CommRing R] (a : R) : ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => 1
  | k + 1 => U (a + 2 * (k : R)) * Mseq a k

def Mprod {R : Type*} [CommRing R] (m : ℕ) (w : R) : Matrix (Fin 2) (Fin 2) R :=
  Mseq (w - (m : R) + 1) m

lemma Mseq_add {R : Type*} [CommRing R] (a : R) (k l : ℕ) :
    Mseq a (k + l) = Mseq (a + 2 * (k : R)) l * Mseq a k := by
  induction l with
  | zero => simp [Mseq]
  | succ l ih =>
    rw [← Nat.add_assoc, Mseq, Mseq, ih, mul_assoc]
    congr 2
    push_cast
    ring

lemma Mseq_succ_right {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    Mseq (a + 2) k * U a = Mseq a (k + 1) := by
  have h := Mseq_add a 1 k
  rw [Nat.add_comm 1 k] at h
  simpa [Mseq] using h.symm

lemma Mseq_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) (k : ℕ) :
    (Mseq a k).map φ = Mseq (φ a) k := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Mseq]
  | succ k ih =>
    rw [Mseq, Mseq, Matrix.map_mul, ih]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, map_ofNat]

lemma Mprod_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m : ℕ) (w : R) :
    (Mprod m w).map φ = Mprod m (φ w) := by
  unfold Mprod
  rw [Mseq_map]
  simp

lemma J_Mseq_J {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    J * Mseq a k * J = adj2 (Mseq (2 - a - 2 * (k : R)) k) := by
  induction k with
  | zero =>
    simp [Mseq, J_mul_J, adj2_one]
  | succ k ih =>
    calc J * Mseq a (k + 1) * J
        = (J * U (a + 2 * (k : R)) * J) * (J * Mseq a k * J) := by
            simp only [Mseq, mul_assoc]
            rw [← mul_assoc J J, J_mul_J, one_mul]
      _ = adj2 (U (-(a + 2 * (k : R)))) * adj2 (Mseq (2 - a - 2 * (k : R)) k) := by
            rw [J_U_J, ih]
      _ = adj2 (Mseq (2 - a - 2 * (k : R)) k * U (-(a + 2 * (k : R)))) := by
            rw [adj2_mul]
      _ = adj2 (Mseq (2 - a - 2 * ((k + 1 : ℕ) : R)) (k + 1)) := by
            have h1 : (2 - a - 2 * (k : R)) = (-(a + 2 * (k : R))) + 2 := by ring
            have h2 : -(a + 2 * (k : R)) = 2 - a - 2 * ((k + 1 : ℕ) : R) := by push_cast; ring
            rw [h1, Mseq_succ_right, h2]

lemma J_Mprod_J {R : Type*} [CommRing R] (m : ℕ) (w : R) :
    J * Mprod m w * J = adj2 (Mprod m (-w)) := by
  unfold Mprod
  rw [J_Mseq_J]
  congr 2
  ring

lemma Mprod_neg_01 {R : Type*} [CommRing R] (m : ℕ) (w : R) :
    Mprod m (-w) 0 1 = Mprod m w 0 1 := by
  have h := congr_fun (congr_fun (J_Mprod_J m w) 0) 1
  simp [J, adj2, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h
  exact h.symm

lemma Mprod_two_mul {R : Type*} [CommRing R] (m : ℕ) (z : R) :
    Mprod (2 * m) (2 * (m : R) * z) =
      Mprod m (2 * (m : R) * (z + 1) - (m : R)) * Mprod m (2 * (m : R) * z - (m : R)) := by
  unfold Mprod
  rw [show (2 * m : ℕ) = m + m from two_mul m, Mseq_add]
  congr 2 <;> push_cast <;> ring

/-! ### Part 3: Vector recurrence along `a` and `u` -/

noncomputable def u : ℕ → ℚ
  | 0 => -1
  | n + 1 => (c (2 * (n + 1)) (n + 1) : ℚ) +
      ((2 * ((n + 1 : ℕ) : ℚ) - 1) / ((n + 1 : ℕ) : ℚ)) * (c (2 * n + 1) (n + 1) : ℚ)

noncomputable def vec (n : ℕ) : Fin 2 → ℚ :=
  ![(c (2 * n) n : ℚ), u n]

lemma step_vec (n : ℕ) :
    ((2 * (n : ℚ) + 1) * (2 * (n : ℚ) + 2)) • vec (n + 1) =
      ((1 / 2 : ℚ) • (U (2 * (n : ℚ) + 1) *ᵥ vec n)) := by
  cases n with
  | zero =>
    ext i
    fin_cases i <;>
      simp [vec, u, U, Matrix.mulVec, dotProduct, Fin.sum_univ_two, c_zero_zero, c_one_one, c_two_one] <;>
      norm_num
  | succ k =>
    have hn : 1 ≤ k + 1 := Nat.succ_pos k
    have hA := step_c_A (k + 1) hn
    have hV := step_c_V (k + 1) hn
    have hkn : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hkn1 : ((k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hadd1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    have hadd2 : 2 * (k + 1) + 2 = 2 * (k + 2) := by omega
    rw [hsub, hadd2] at hA
    rw [hsub, hadd1] at hV
    ext i
    have hdiv1 : ((k + 1 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hkn
    have hdiv2 : ((k + 2 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hkn1
    fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
      simp [vec, u, U, div_eq_mul_inv]
      apply mul_left_cancel₀ hkn
      have hc2 : 2 * (k + 1 + 1) = 2 * (k + 2) := by omega
      rw [hc2]
      push_cast at hA hdiv1 ⊢
      linear_combination 2 * hA -
        ((1 / 2 : ℚ) * (5 * (2 * ((k : ℚ) + 1) + 1) ^ 2 - 1) * (2 * ((k : ℚ) + 1) - 1) *
          (c (2 * k + 1) (k + 1) : ℚ)) * hdiv1
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
      simp [vec, u, U, div_eq_mul_inv]
      apply mul_left_cancel₀ hkn
      have hc2 : 2 * (k + 1 + 1) = 2 * (k + 2) := by omega
      have h2k3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      rw [hc2, h2k3]
      push_cast at hA hV hdiv1 hdiv2 ⊢
      have hk2 : (k : ℚ) + 1 + 1 = (k : ℚ) + 2 := by ring
      simp only [hk2]
      linear_combination 2 * hA + 2 * (2 * ((k : ℚ) + 1) + 1) * hV +
        (2 * ((k : ℚ) + 1) * (2 * ((k : ℚ) + 1) + 1) * (2 * ((k : ℚ) + 2) - 1) *
          (c (2 * k + 3) (k + 2) : ℚ)) * hdiv2 -
        ((1 / 2 : ℚ) * (11 * (2 * ((k : ℚ) + 1) + 1) ^ 2 - 2 * (2 * ((k : ℚ) + 1) + 1) - 1) *
          (2 * ((k : ℚ) + 1) - 1) * (c (2 * k + 1) (k + 1) : ℚ)) * hdiv1

lemma prod_Icc_two_mul (x : ℚ) (m : ℕ) :
    ∏ j ∈ Finset.range m, ((x + 2 * (j : ℚ) + 1) * (x + 2 * (j : ℚ) + 2)) =
      ∏ k ∈ Finset.Icc 1 (2 * m), (x + (k : ℚ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have hsplit : Finset.Icc 1 (2 * (m + 1)) =
        insert (2 * m + 2) (insert (2 * m + 1) (Finset.Icc 1 (2 * m))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.prod_insert, Finset.prod_insert]
    · push_cast; ring
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

lemma mstep_vec (n0 k : ℕ) :
    (∏ j ∈ Finset.range k, ((2 * ((n0 + j : ℕ) : ℚ) + 1) * (2 * ((n0 + j : ℕ) : ℚ) + 2))) •
        vec (n0 + k) =
      ((1 / 2 : ℚ) ^ k) • (Mseq (2 * (n0 : ℚ) + 1) k *ᵥ vec n0) := by
  induction k with
  | zero =>
    simp [Mseq]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← Nat.add_assoc, mul_smul, step_vec (n0 + k)]
    rw [smul_comm, ← Matrix.mulVec_smul, ih, Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec]
    rw [pow_succ', Mseq]
    congr 2
    push_cast
    ring

lemma det2_Mseq_shift (a : ℚ) (m : ℕ) :
    det2 (Mseq (a + 1) m) =
      (-4 : ℚ) ^ m *
        (∏ j ∈ Finset.range m, ((a + 2 * (j : ℚ) + 1) * (a + 2 * (j : ℚ) + 2))) *
        (∏ j ∈ Finset.range m, ((a + 2 * (j : ℚ)) * (a + 2 * (j : ℚ) + 1))) := by
  induction m with
  | zero =>
    simp [Mseq, det2_one]
  | succ m ih =>
    rw [Mseq, det2_mul, det2_U, ih, Finset.prod_range_succ, Finset.prod_range_succ, pow_succ]
    ring

lemma prod_Icc_sub (x : ℚ) (m : ℕ) :
    ∏ j ∈ Finset.range m, ((x - 2 * (m : ℚ) + 2 * (j : ℚ)) * (x - 2 * (m : ℚ) + 2 * (j : ℚ) + 1)) =
      ∏ k ∈ Finset.Icc 1 (2 * m), (x - (k : ℚ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hshift :
        ∏ j ∈ Finset.range (m + 1),
            ((x - 2 * ((m + 1 : ℕ) : ℚ) + 2 * (j : ℚ)) *
              (x - 2 * ((m + 1 : ℕ) : ℚ) + 2 * (j : ℚ) + 1)) =
          ((x - 2 * (m : ℚ) - 2) * (x - 2 * (m : ℚ) - 1)) *
            ∏ j ∈ Finset.range m,
              ((x - 2 * (m : ℚ) + 2 * (j : ℚ)) * (x - 2 * (m : ℚ) + 2 * (j : ℚ) + 1)) := by
      rw [Finset.prod_range_succ']
      rw [mul_comm]
      congr 1
      · push_cast; ring
      · refine Finset.prod_congr rfl fun j _ => ?_
        push_cast; ring
    rw [hshift, ih]
    have hsplit : Finset.Icc 1 (2 * (m + 1)) =
        insert (2 * m + 2) (insert (2 * m + 1) (Finset.Icc 1 (2 * m))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.prod_insert, Finset.prod_insert]
    · push_cast; ring
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

/-! ### Part 4: Polynomials `R_poly`, `P_poly`, `Q_poly`, degrees, and symmetry -/

noncomputable def R_poly (m : ℕ) : Polynomial ℚ :=
  Mprod m Polynomial.X 0 1

lemma eval_R_poly (m : ℕ) (r : ℚ) :
    (R_poly m).eval r = Mprod m r 0 1 := by
  unfold R_poly
  have h := congr_fun (congr_fun (Mprod_map (Polynomial.evalRingHom r) m Polynomial.X) 0) 1
  simpa using h

lemma aeval_R_poly {S : Type*} [CommRing S] [Algebra ℚ S] (m : ℕ) (z : S) :
    Polynomial.aeval z (R_poly m) = Mprod m z 0 1 := by
  unfold R_poly
  let φ : Polynomial ℚ →+* S := (Polynomial.aeval z).toRingHom
  have h := congr_fun (congr_fun (Mprod_map φ m Polynomial.X) 0) 1
  simpa [φ] using h

lemma R_poly_even (m : ℕ) : (R_poly m).comp (-Polynomial.X) = R_poly m := by
  unfold R_poly
  let φ : Polynomial ℚ →+* Polynomial ℚ := Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)
  have h := congr_fun (congr_fun (Mprod_map φ m Polynomial.X) 0) 1
  have hφX : φ Polynomial.X = -Polynomial.X := by simp [φ]
  rw [hφX] at h
  have hneg := Mprod_neg_01 m (Polynomial.X : Polynomial ℚ)
  have hcomp : φ (Mprod m Polynomial.X 0 1) = (Mprod m Polynomial.X 0 1).comp (-Polynomial.X) := rfl
  rw [← hcomp]
  simpa using h.trans hneg

lemma natDegree_add_of_pos_leadingCoeff {p q : Polynomial ℚ} {d : ℕ}
    (hp : p.natDegree = d) (hq : q.natDegree = d)
    (hpL : 0 < p.leadingCoeff) (hqL : 0 < q.leadingCoeff) :
    (p + q).natDegree = d ∧ 0 < (p + q).leadingCoeff := by
  have hcoeff : (p + q).coeff d = p.leadingCoeff + q.leadingCoeff := by
    rw [Polynomial.coeff_add,
      show p.coeff d = p.leadingCoeff by rw [← hp, Polynomial.coeff_natDegree],
      show q.coeff d = q.leadingCoeff by rw [← hq, Polynomial.coeff_natDegree]]
  have hpos : 0 < (p + q).coeff d := by linarith
  have hle : (p + q).natDegree ≤ d := by
    calc (p + q).natDegree ≤ max p.natDegree q.natDegree := Polynomial.natDegree_add_le p q
      _ = d := by rw [hp, hq, max_self]
  have hge : d ≤ (p + q).natDegree := Polynomial.le_natDegree_of_ne_zero (ne_of_gt hpos)
  have hdeg : (p + q).natDegree = d := le_antisymm hle hge
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg]
  exact hpos

lemma natDegree_U_shift (a : ℚ) (i j : Fin 2) :
    (U (Polynomial.X + C a) i j).natDegree = 2 ∧
      0 < (U (Polynomial.X + C a) i j).leadingCoeff := by
  have hquad : ∀ c2 c1 c0 : ℚ, 0 < c2 →
      let p : Polynomial ℚ := C c2 * X ^ 2 + C c1 * X + C c0
      p.natDegree = 2 ∧ 0 < p.leadingCoeff := by
    intro c2 c1 c0 hc2
    dsimp only
    have hc2ne : c2 ≠ 0 := ne_of_gt hc2
    have hdeg : (C c2 * X ^ 2 + C c1 * X + C c0).natDegree = 2 := by
      compute_degree!
    refine ⟨hdeg, ?_⟩
    rw [Polynomial.leadingCoeff, hdeg]
    simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    exact hc2
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · have heq : U (X + C a) 0 0 =
        C (11 : ℚ) * X ^ 2 + C (22 * a + 2) * X + C (11 * a ^ 2 + 2 * a - 1) := by
      simp [U, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]; ring
    rw [heq]; exact hquad 11 (22 * a + 2) (11 * a ^ 2 + 2 * a - 1) (by norm_num)
  · have heq : U (X + C a) 0 1 =
        C (5 : ℚ) * X ^ 2 + C (10 * a) * X + C (5 * a ^ 2 - 1) := by
      simp [U, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]; ring
    rw [heq]; exact hquad 5 (10 * a) (5 * a ^ 2 - 1) (by norm_num)
  · have heq : U (X + C a) 1 0 =
        C (25 : ℚ) * X ^ 2 + C (50 * a) * X + C (25 * a ^ 2 - 1) := by
      simp [U, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]; ring
    rw [heq]; exact hquad 25 (50 * a) (25 * a ^ 2 - 1) (by norm_num)
  · have heq : U (X + C a) 1 1 =
        C (11 : ℚ) * X ^ 2 + C (22 * a - 2) * X + C (11 * a ^ 2 - 2 * a - 1) := by
      simp [U, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]; ring
    rw [heq]; exact hquad 11 (22 * a - 2) (11 * a ^ 2 - 2 * a - 1) (by norm_num)

lemma natDegree_Mseq_shift (a : ℚ) (k : ℕ) (hk : 1 ≤ k) :
    ∀ i j : Fin 2, (Mseq (Polynomial.X + C a) k i j).natDegree = 2 * k ∧
      0 < (Mseq (Polynomial.X + C a) k i j).leadingCoeff := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro i j
    simpa [Mseq] using natDegree_U_shift a i j
  | succ k hk ih =>
    intro i j
    rw [Mseq, Matrix.mul_apply, Fin.sum_univ_two]
    have hshift : (Polynomial.X + C a) + 2 * (k : Polynomial ℚ) =
        Polynomial.X + C (a + 2 * (k : ℚ)) := by
      simp only [map_add, map_mul, map_ofNat, map_natCast]
      ring
    rw [hshift]
    have hmul : ∀ r : Fin 2,
        ((U (X + C (a + 2 * (k : ℚ))) i r) * (Mseq (X + C a) k r j)).natDegree = 2 * (k + 1) ∧
          0 < ((U (X + C (a + 2 * (k : ℚ))) i r) * (Mseq (X + C a) k r j)).leadingCoeff := by
      intro r
      obtain ⟨hd1, hl1⟩ := natDegree_U_shift (a + 2 * (k : ℚ)) i r
      obtain ⟨hd2, hl2⟩ := ih r j
      have hne1 : U (X + C (a + 2 * (k : ℚ))) i r ≠ 0 := by
        intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hl1; exact lt_irrefl 0 hl1
      have hne2 : Mseq (X + C a) k r j ≠ 0 := by
        intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hl2; exact lt_irrefl 0 hl2
      refine ⟨?_, ?_⟩
      · rw [Polynomial.natDegree_mul hne1 hne2, hd1, hd2]; omega
      · rw [Polynomial.leadingCoeff_mul]; exact mul_pos hl1 hl2
    obtain ⟨hd0, hl0⟩ := hmul 0
    obtain ⟨hd1, hl1⟩ := hmul 1
    exact natDegree_add_of_pos_leadingCoeff hd0 hd1 hl0 hl1

lemma natDegree_R_poly (m : ℕ) (hm : 1 ≤ m) :
    (R_poly m).natDegree = 2 * m ∧ 0 < (R_poly m).leadingCoeff := by
  unfold R_poly Mprod
  have harg : (Polynomial.X : Polynomial ℚ) - (m : Polynomial ℚ) + 1 =
      Polynomial.X + C (1 - (m : ℚ)) := by
    simp only [map_sub, map_one, map_natCast]
    ring
  rw [harg]
  exact natDegree_Mseq_shift (1 - (m : ℚ)) m hm 0 1

noncomputable def P_poly (m : ℕ) : Polynomial ℚ :=
  (R_poly m).comp (C (2 * (m : ℚ)) * X - C (m : ℚ))

noncomputable def E_poly (m : ℕ) : Polynomial ℚ :=
  C ((1 / 2 : ℚ) ^ m) * (R_poly (2 * m)).comp (C (2 * (m : ℚ)) * X)

noncomputable def Q_poly (m : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (2 * m + 1), C ((E_poly m).coeff (2 * k)) * X ^ k

lemma P_poly_symm (m : ℕ) : P_poly m = (P_poly m).comp (1 - X) := by
  unfold P_poly
  rw [Polynomial.comp_assoc]
  have hlin : (C (2 * (m : ℚ)) * X - C (m : ℚ)).comp (1 - X) =
      (-X).comp (C (2 * (m : ℚ)) * X - C (m : ℚ)) := by
    simp [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, map_ofNat]
    ring
  rw [hlin, ← Polynomial.comp_assoc, R_poly_even]

lemma natDegree_P_poly (m : ℕ) (hm : 1 ≤ m) : (P_poly m).natDegree = 2 * m := by
  unfold P_poly
  rw [Polynomial.natDegree_comp, (natDegree_R_poly m hm).1]
  have h2m : (2 * (m : ℚ)) ≠ 0 := by positivity
  have hdeg1 : (C (2 * (m : ℚ)) * X - C (m : ℚ)).natDegree = 1 := by
    compute_degree!
    omega
  rw [hdeg1, mul_one]

lemma E_poly_even (m : ℕ) : (E_poly m).comp (-X) = E_poly m := by
  unfold E_poly
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc]
  have hlin : (C (2 * (m : ℚ)) * X).comp (-X) = (-X).comp (C (2 * (m : ℚ)) * X) := by
    simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
  rw [hlin, ← Polynomial.comp_assoc, R_poly_even]

lemma coeff_comp_neg_X_aux (p : Polynomial ℚ) (d : ℕ) :
    (p.comp (-X)).coeff d = (-1 : ℚ) ^ d * p.coeff d := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    have hneg : (-X : Polynomial ℚ) ^ n = C ((-1 : ℚ) ^ n) * X ^ n := by
      rw [neg_eq_neg_one_mul, mul_pow]
      simp
    rw [hneg, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

lemma E_poly_odd_coeff (m k : ℕ) : (E_poly m).coeff (2 * k + 1) = 0 := by
  have h := congr_arg (fun p => p.coeff (2 * k + 1)) (E_poly_even m)
  rw [coeff_comp_neg_X_aux] at h
  have hpow : (-1 : ℚ) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [hpow, neg_one_mul] at h
  linarith

lemma natDegree_E_poly (m : ℕ) (hm : 1 ≤ m) : (E_poly m).natDegree = 4 * m := by
  unfold E_poly
  have hc : ((1 / 2 : ℚ) ^ m) ≠ 0 := by positivity
  rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_comp]
  have h2m : 1 ≤ 2 * m := by omega
  rw [(natDegree_R_poly (2 * m) h2m).1]
  have h2mq : (2 * (m : ℚ)) ≠ 0 := by positivity
  rw [Polynomial.natDegree_C_mul_X _ h2mq]
  omega

lemma Q_poly_comp_X_sq (m : ℕ) (hm : 1 ≤ m) : (Q_poly m).comp (X ^ 2) = E_poly m := by
  ext d
  rw [Q_poly, Polynomial.sum_comp]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow]
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k]
    by_cases hk : k < 2 * m + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk
        have : 2 * k ≠ 2 * b := by omega
        simp [this]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk) hnot
    · have hzero : (E_poly m).coeff (2 * k) = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [natDegree_E_poly m hm]
        omega
      rw [hzero]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hb' : b < 2 * m + 1 := Finset.mem_range.mp hb
      have : 2 * k ≠ 2 * b := by omega
      simp [this]
  · rw [E_poly_odd_coeff]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : 2 * k + 1 ≠ 2 * b := by omega
    simp [this]

lemma natDegree_Q_poly (m : ℕ) (hm : 1 ≤ m) : (Q_poly m).natDegree = 2 * m := by
  have hcomp := Q_poly_comp_X_sq m hm
  have hdeg := congr_arg Polynomial.natDegree hcomp
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, natDegree_E_poly m hm] at hdeg
  omega

/-! ### Part 5: Proof of the main recurrence for all `m ≥ 1`, `n ≥ 1` -/

lemma recurrence_holds (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (hn : 1 ≤ n) :
    (∏ k ∈ Finset.Icc 1 (2 * m), ((2 * (m : ℚ) * (n : ℚ)) + k)) *
        (P_poly m).eval (n : ℚ) * (OMA.S_oeis_a103885.b m (n + 1) : ℚ) +
      (-1 : ℚ) ^ m *
        (∏ k ∈ Finset.Icc 1 (2 * m), ((2 * (m : ℚ) * (n : ℚ)) - k)) *
        (P_poly m).eval (-(n : ℚ)) * (OMA.S_oeis_a103885.b m (n - 1) : ℚ) =
      (Q_poly m).eval ((n : ℚ) ^ 2) * (OMA.S_oeis_a103885.b m n : ℚ) := by
  -- Shorthand for the two m-step matrices: T1 = Mprod m (2m(n+1)-m), T0 = Mprod m (2mn-m)
  set T1 : Matrix (Fin 2) (Fin 2) ℚ := Mprod m (2 * (m : ℚ) * ((n : ℚ) + 1) - (m : ℚ))
  set T0 : Matrix (Fin 2) (Fin 2) ℚ := Mprod m (2 * (m : ℚ) * (n : ℚ) - (m : ℚ))
  set prodPlus : ℚ := ∏ k ∈ Finset.Icc 1 (2 * m), ((2 * (m : ℚ) * (n : ℚ)) + k)
  set prodMinus : ℚ := ∏ k ∈ Finset.Icc 1 (2 * m), ((2 * (m : ℚ) * (n : ℚ)) - k)
  set prodPrev : ℚ := ∏ k ∈ Finset.Icc 1 (2 * m), ((2 * (m : ℚ) * ((n - 1 : ℕ) : ℚ)) + k)
  -- Relate P_poly evals to T0 0 1 and T1 0 1
  have hPn : (P_poly m).eval (n : ℚ) = T0 0 1 := by
    unfold P_poly
    rw [Polynomial.eval_comp, eval_R_poly]
    simp [T0]
  have hPneg : (P_poly m).eval (-(n : ℚ)) = T1 0 1 := by
    have hsym := congr_arg (Polynomial.eval (-(n : ℚ))) (P_poly_symm m)
    rw [hsym]
    unfold P_poly
    rw [Polynomial.eval_comp, Polynomial.eval_comp, eval_R_poly]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, sub_neg_eq_add, T1]
    congr 2
    ring
  -- Relate Q_poly eval (n^2) to (T1 * T0) 0 1
  have hQn2 : (Q_poly m).eval ((n : ℚ) ^ 2) = ((1 / 2 : ℚ) ^ m) * ((T1 * T0) 0 1) := by
    have hq := congr_arg (Polynomial.eval (n : ℚ)) (Q_poly_comp_X_sq m hm)
    rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X] at hq
    rw [hq]
    unfold E_poly
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, eval_R_poly]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [Mprod_two_mul]
  -- Forward m-step from m*n to m*(n+1)
  have hfwd_vec := mstep_vec (m * n) m
  have hfwd_prod :
      ∏ j ∈ Finset.range m,
          ((2 * ((m * n + j : ℕ) : ℚ) + 1) * (2 * ((m * n + j : ℕ) : ℚ) + 2)) = prodPlus := by
    dsimp only [prodPlus]
    rw [← prod_Icc_two_mul (2 * (m : ℚ) * (n : ℚ)) m]
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hfwd_mat : Mseq (2 * ((m * n : ℕ) : ℚ) + 1) m = T1 := by
    unfold T1 Mprod
    congr 1
    push_cast; ring
  have hfwd0 : prodPlus * (c (2 * (m * (n + 1))) (m * (n + 1)) : ℚ) =
      ((1 / 2 : ℚ) ^ m) * (T1 0 0 * (c (2 * (m * n)) (m * n) : ℚ) + T1 0 1 * u (m * n)) := by
    have h0 := congr_fun hfwd_vec 0
    rw [hfwd_prod, hfwd_mat] at h0
    have hmn1 : m * n + m = m * (n + 1) := by ring
    rw [hmn1] at h0
    simpa [vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  -- Backward m-step from m*(n-1) to m*n
  have hbwd_vec := mstep_vec (m * (n - 1)) m
  have hbwd_prod :
      ∏ j ∈ Finset.range m,
          ((2 * ((m * (n - 1) + j : ℕ) : ℚ) + 1) * (2 * ((m * (n - 1) + j : ℕ) : ℚ) + 2)) =
        prodPrev := by
    dsimp only [prodPrev]
    rw [← prod_Icc_two_mul (2 * (m : ℚ) * ((n - 1 : ℕ) : ℚ)) m]
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hsub_cast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    exact Nat.cast_sub hn
  have hbwd_mat : Mseq (2 * ((m * (n - 1) : ℕ) : ℚ) + 1) m = T0 := by
    unfold T0 Mprod
    congr 1
    push_cast
    rw [hsub_cast]
    ring
  have hmn_back : m * (n - 1) + m = m * n := by
    calc m * (n - 1) + m = m * ((n - 1) + 1) := by ring
      _ = m * n := by rw [Nat.sub_add_cancel hn]
  rw [hbwd_prod, hbwd_mat, hmn_back] at hbwd_vec
  -- Multiply backward equation on the left by adj2 T0
  have hadj_vec : prodPrev • (adj2 T0 *ᵥ vec (m * n)) =
      (((1 / 2 : ℚ) ^ m) * det2 T0) • vec (m * (n - 1)) := by
    have h1 := congr_arg (fun v => adj2 T0 *ᵥ v) hbwd_vec
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, adj2_mul_self,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul] at h1
    exact h1
  -- Compute det2 T0
  have hdetT0 : det2 T0 = (-4 : ℚ) ^ m * prodPrev * prodMinus := by
    have hT0_eq : T0 = Mseq ((2 * (m : ℚ) * ((n - 1 : ℕ) : ℚ)) + 1) m := by
      unfold T0 Mprod
      congr 1
      rw [hsub_cast]
      ring
    rw [hT0_eq, det2_Mseq_shift, prod_Icc_two_mul]
    congr 1
    dsimp only [prodMinus]
    rw [← prod_Icc_sub (2 * (m : ℚ) * (n : ℚ)) m]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hsub_cast]; ring
  have hprodPrev_pos : 0 < prodPrev := by
    apply Finset.prod_pos
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    positivity
  have hprodPrev_ne : prodPrev ≠ 0 := ne_of_gt hprodPrev_pos
  -- Cancel prodPrev from 0-th coordinate of hadj_vec
  have hbwd0 : T0 1 1 * (c (2 * (m * n)) (m * n) : ℚ) - T0 0 1 * u (m * n) =
      (-1 : ℚ) ^ m * (2 : ℚ) ^ m * prodMinus * (c (2 * (m * (n - 1))) (m * (n - 1)) : ℚ) := by
    have h0s : prodPrev * (T0 1 1 * (c (2 * (m * n)) (m * n) : ℚ) - T0 0 1 * u (m * n)) =
        ((1 / 2 : ℚ) ^ m * ((-4 : ℚ) ^ m * prodPrev * prodMinus)) *
          (c (2 * (m * (n - 1))) (m * (n - 1)) : ℚ) := by
      have h0' := congr_fun hadj_vec 0
      rw [hdetT0] at h0'
      simp [vec, adj2] at h0'
      have hinv : (1 / 2 : ℚ) ^ m = ((2 : ℚ) ^ m)⁻¹ := by rw [one_div, inv_pow]
      rw [hinv]
      linarith
    have hpow : (1 / 2 : ℚ) ^ m * (-4 : ℚ) ^ m = (-1 : ℚ) ^ m * (2 : ℚ) ^ m := by
      rw [← mul_pow, ← mul_pow]
      norm_num
    have h0' : prodPrev * (T0 1 1 * (c (2 * (m * n)) (m * n) : ℚ) - T0 0 1 * u (m * n)) =
        prodPrev * ((-1 : ℚ) ^ m * (2 : ℚ) ^ m * prodMinus *
          (c (2 * (m * (n - 1))) (m * (n - 1)) : ℚ)) := by
      calc prodPrev * (T0 1 1 * (c (2 * (m * n)) (m * n) : ℚ) - T0 0 1 * u (m * n))
          = ((1 / 2 : ℚ) ^ m * ((-4 : ℚ) ^ m * prodPrev * prodMinus)) *
              (c (2 * (m * (n - 1))) (m * (n - 1)) : ℚ) := h0s
        _ = prodPrev * (((1 / 2 : ℚ) ^ m * (-4 : ℚ) ^ m) * prodMinus *
              (c (2 * (m * (n - 1))) (m * (n - 1)) : ℚ)) := by ring
        _ = prodPrev * ((-1 : ℚ) ^ m * (2 : ℚ) ^ m * prodMinus *
              (c (2 * (m * (n - 1))) (m * (n - 1)) : ℚ)) := by rw [hpow]
    exact mul_left_cancel₀ hprodPrev_ne h0'
  -- Eliminate u (m * n) between hfwd0 and hbwd0!
  rw [hPn, hPneg, hQn2]
  simp only [OMA.S_oeis_a103885.b, a_eq_c, Matrix.mul_apply, Fin.sum_univ_two]
  have h2m : (1 / 2 : ℚ) ^ m * (2 : ℚ) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination
    T0 0 1 * hfwd0 - ((1 / 2 : ℚ) ^ m * T1 0 1) * hbwd0 -
    ((-1 : ℚ) ^ m * prodMinus * T1 0 1 * (c (2 * (m * (n - 1))) (m * (n - 1)) : ℚ)) * h2m

/-! ### Part 6: Sign alternation of `R_poly m` at integers `-m, ..., m` and root locations -/

def PosMat (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ i j, 0 < M i j

def NegMat (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ i j, M i j < 0

def NonnegDiagPos (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ (∀ i, 0 < M i i)

lemma NonnegDiagPos_one : NonnegDiagPos (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> simp

lemma PosMat.toNonnegDiagPos {M : Matrix (Fin 2) (Fin 2) ℝ} (h : PosMat M) :
    NonnegDiagPos M :=
  ⟨fun i j => le_of_lt (h i j), fun i => h i i⟩

lemma PosMat.mul_nonnegDiagPos {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : PosMat A) (hB : NonnegDiagPos B) : PosMat (A * B) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases j
  · exact add_pos_of_pos_of_nonneg (mul_pos (hA i 0) (hB.2 0))
      (mul_nonneg (le_of_lt (hA i 1)) (hB.1 1 0))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt (hA i 0)) (hB.1 0 1))
      (mul_pos (hA i 1) (hB.2 1))

lemma NonnegDiagPos.mul_posMat {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : NonnegDiagPos A) (hB : PosMat B) : PosMat (A * B) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i
  · exact add_pos_of_pos_of_nonneg (mul_pos (hA.2 0) (hB 0 j))
      (mul_nonneg (hA.1 0 1) (le_of_lt (hB 1 j)))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (hA.1 1 0) (le_of_lt (hB 0 j)))
      (mul_pos (hA.2 1) (hB 1 j))

lemma NonnegDiagPos.mul {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : NonnegDiagPos A) (hB : NonnegDiagPos B) : NonnegDiagPos (A * B) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact add_nonneg (mul_nonneg (hA.1 i 0) (hB.1 0 j)) (mul_nonneg (hA.1 i 1) (hB.1 1 j))
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i
    · exact add_pos_of_pos_of_nonneg (mul_pos (hA.2 0) (hB.2 0))
        (mul_nonneg (hA.1 0 1) (hB.1 1 0))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (hA.1 1 0) (hB.1 0 1))
        (mul_pos (hA.2 1) (hB.2 1))

lemma NegMat.mul_nonnegDiagPos {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : NegMat A) (hB : NonnegDiagPos B) : NegMat (A * B) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases j
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos (hA i 0) (hB.2 0))
      (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hA i 1)) (hB.1 1 0))
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hA i 0)) (hB.1 0 1))
      (mul_neg_of_neg_of_pos (hA i 1) (hB.2 1))

lemma NonnegDiagPos.mul_negMat {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : NonnegDiagPos A) (hB : NegMat B) : NegMat (A * B) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (hA.2 0) (hB 0 j))
      (mul_nonpos_of_nonneg_of_nonpos (hA.1 0 1) (le_of_lt (hB 1 j)))
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (hA.1 1 0) (le_of_lt (hB 0 j)))
      (mul_neg_of_pos_of_neg (hA.2 1) (hB 1 j))

lemma U_posMat_of_abs_ge_one {y : ℝ} (hy : 1 ≤ |y|) : PosMat (U y) := by
  have hy2 : 1 ≤ y ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg y]
  have habs : y ≤ y ^ 2 ∧ -y ≤ y ^ 2 := by
    rcases le_or_gt 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hy
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [abs_of_neg h0] at hy
      exact ⟨by nlinarith, by nlinarith⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [U] <;> nlinarith

lemma U_zero_negMat : NegMat (U (0 : ℝ)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [U]

lemma Mseq_nonnegDiagPos_of_ne_zero (a : ℤ) (k : ℕ)
    (h : ∀ j < k, a + 2 * (j : ℤ) ≠ 0) :
    NonnegDiagPos (Mseq (a : ℝ) k) := by
  induction k with
  | zero => exact NonnegDiagPos_one
  | succ k ih =>
    rw [Mseq]
    have hlast : a + 2 * (k : ℤ) ≠ 0 := h k (Nat.lt_succ_self k)
    have habs : (1 : ℝ) ≤ |(a : ℝ) + 2 * (k : ℝ)| := by
      have hint : (1 : ℤ) ≤ |a + 2 * (k : ℤ)| := Int.one_le_abs hlast
      exact_mod_cast hint
    exact (U_posMat_of_abs_ge_one habs).toNonnegDiagPos.mul
      (ih (fun j hj => h j (Nat.lt_succ_of_lt hj)))

lemma Mseq_posMat_of_ne_zero (a : ℤ) (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ j < k, a + 2 * (j : ℤ) ≠ 0) :
    PosMat (Mseq (a : ℝ) k) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Mseq]
  have hlast : a + 2 * (k' : ℤ) ≠ 0 := h k' (Nat.lt_succ_self k')
  have habs : (1 : ℝ) ≤ |(a : ℝ) + 2 * (k' : ℝ)| := by
    have hint : (1 : ℤ) ≤ |a + 2 * (k' : ℤ)| := Int.one_le_abs hlast
    exact_mod_cast hint
  exact (U_posMat_of_abs_ge_one habs).mul_nonnegDiagPos
    (Mseq_nonnegDiagPos_of_ne_zero a k' (fun j hj => h j (Nat.lt_succ_of_lt hj)))

lemma R_poly_pos_at_even (m k : ℕ) (hm : 1 ≤ m) (heven : Even k) :
    0 < Polynomial.aeval ((k : ℝ) - (m : ℝ)) (R_poly m) := by
  rw [aeval_R_poly]
  unfold Mprod
  have harg : ((k : ℝ) - (m : ℝ)) - (m : ℝ) + 1 = (((k : ℤ) - 2 * (m : ℤ) + 1 : ℤ) : ℝ) := by
    push_cast; ring
  rw [harg]
  have hpos : PosMat (Mseq (((k : ℤ) - 2 * (m : ℤ) + 1 : ℤ) : ℝ) m) := by
    apply Mseq_posMat_of_ne_zero _ m hm
    intro j _
    obtain ⟨t, rfl⟩ := heven
    omega
  exact hpos 0 1

lemma R_poly_neg_at_odd (m k : ℕ) (hkm : k < 2 * m) (hodd : Odd k) :
    Polynomial.aeval ((k : ℝ) - (m : ℝ)) (R_poly m) < 0 := by
  rw [aeval_R_poly]
  unfold Mprod
  obtain ⟨t, rfl⟩ := hodd
  have ht : t < m := by omega
  set a : ℤ := (2 * t + 1 : ℤ) - 2 * (m : ℤ) + 1
  have harg : (((2 * t + 1 : ℕ) : ℝ) - (m : ℝ)) - (m : ℝ) + 1 = (a : ℝ) := by
    simp only [a]; push_cast; ring
  rw [harg]
  set j0 : ℕ := m - 1 - t
  have hsplit : m = (j0 + 1) + t := by omega
  rw [hsplit, Mseq_add, Mseq]
  have ha0 : (a : ℝ) + 2 * (j0 : ℝ) = 0 := by
    simp only [a, j0]
    have hle : t ≤ m - 1 := by omega
    have h1 : ((m - 1 - t : ℕ) : ℝ) = (m : ℝ) - 1 - (t : ℝ) := by
      have hm1 : 1 ≤ m := by omega
      rw [Nat.cast_sub hle, Nat.cast_sub hm1]
      norm_num
    rw [h1]; push_cast; ring
  have hright : NonnegDiagPos (Mseq (a : ℝ) j0) := by
    apply Mseq_nonnegDiagPos_of_ne_zero
    intro j hj
    simp only [a, j0] at *
    omega
  have hleft : NonnegDiagPos (Mseq ((a : ℝ) + 2 * ((j0 + 1 : ℕ) : ℝ)) t) := by
    have hcast : (a : ℝ) + 2 * ((j0 + 1 : ℕ) : ℝ) = ((a + 2 * ((j0 + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [hcast]
    apply Mseq_nonnegDiagPos_of_ne_zero
    intro j hj
    simp only [a, j0] at *
    omega
  rw [ha0]
  have hneg : NegMat (Mseq ((a : ℝ) + 2 * ((j0 + 1 : ℕ) : ℝ)) t * (U 0 * Mseq (a : ℝ) j0)) :=
    hleft.mul_negMat (U_zero_negMat.mul_nonnegDiagPos hright)
  exact hneg 0 1

lemma R_poly_has_root_in_interval (m k : ℕ) (hm : 1 ≤ m) (hk : k < 2 * m) :
    ∃ r : ℝ, (k : ℝ) - (m : ℝ) < r ∧ r < ((k + 1 : ℕ) : ℝ) - (m : ℝ) ∧
      Polynomial.aeval r (R_poly m) = 0 := by
  set f : ℝ → ℝ := fun r => Polynomial.aeval r (R_poly m)
  have hcont : ContinuousOn f (Set.Icc ((k : ℝ) - (m : ℝ)) (((k + 1 : ℕ) : ℝ) - (m : ℝ))) := by
    have : f = fun r => ((R_poly m).map (algebraMap ℚ ℝ)).eval r := by
      ext r; simp [f, Polynomial.aeval_def, Polynomial.eval_map]
    rw [this]
    exact ((R_poly m).map (algebraMap ℚ ℝ)).continuous.continuousOn
  have hle : (k : ℝ) - (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - (m : ℝ) := by push_cast; linarith
  rcases Nat.even_or_odd k with heven | hodd
  · have hfa : 0 < f ((k : ℝ) - (m : ℝ)) := R_poly_pos_at_even m k hm heven
    have hodd1 : Odd (k + 1) := Even.add_one heven
    have hfb : f (((k + 1 : ℕ) : ℝ) - (m : ℝ)) < 0 := by
      by_cases hlt : k + 1 < 2 * m
      · exact R_poly_neg_at_odd m (k + 1) hlt hodd1
      · exfalso
        obtain ⟨t, rfl⟩ := heven
        omega
    have h0 : (0 : ℝ) ∈ Set.Ioo (f (((k + 1 : ℕ) : ℝ) - (m : ℝ))) (f ((k : ℝ) - (m : ℝ))) :=
      ⟨hfb, hfa⟩
    obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo' hle hcont h0
    exact ⟨r, hr.1, hr.2, hfr⟩
  · have hfa : f ((k : ℝ) - (m : ℝ)) < 0 := R_poly_neg_at_odd m k hk hodd
    have heven1 : Even (k + 1) := Odd.add_one hodd
    have hfb : 0 < f (((k + 1 : ℕ) : ℝ) - (m : ℝ)) := R_poly_pos_at_even m (k + 1) hm heven1
    have h0 : (0 : ℝ) ∈ Set.Ioo (f ((k : ℝ) - (m : ℝ))) (f (((k + 1 : ℕ) : ℝ) - (m : ℝ))) :=
      ⟨hfa, hfb⟩
    obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo hle hcont h0
    exact ⟨r, hr.1, hr.2, hfr⟩

lemma R_poly_roots_real_in_Ioo (m : ℕ) (hm : 1 ≤ m) (z : ℂ)
    (hz : Polynomial.aeval z (R_poly m) = 0) :
    z.im = 0 ∧ -(m : ℝ) < z.re ∧ z.re < (m : ℝ) := by
  have hex : ∀ k : Fin (2 * m), ∃ r : ℝ,
      (k.1 : ℝ) - (m : ℝ) < r ∧ r < ((k.1 + 1 : ℕ) : ℝ) - (m : ℝ) ∧
        Polynomial.aeval r (R_poly m) = 0 :=
    fun k => R_poly_has_root_in_interval m k.1 hm k.2
  choose r hr_lo hr_hi hr_root using hex
  have hr_inj : Function.Injective (fun k : Fin (2 * m) => (r k : ℂ)) := by
    intro k1 k2 heq
    have hreq : r k1 = r k2 := Complex.ofReal_injective heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h1 : r k1 < ((k1.1 + 1 : ℕ) : ℝ) - (m : ℝ) := hr_hi k1
      have h2 : (k2.1 : ℝ) - (m : ℝ) < r k2 := hr_lo k2
      have h3 : ((k1.1 + 1 : ℕ) : ℝ) ≤ (k2.1 : ℝ) := by exact_mod_cast hlt
      linarith
    · have h1 : r k2 < ((k2.1 + 1 : ℕ) : ℝ) - (m : ℝ) := hr_hi k2
      have h2 : (k1.1 : ℝ) - (m : ℝ) < r k1 := hr_lo k1
      have h3 : ((k2.1 + 1 : ℕ) : ℝ) ≤ (k1.1 : ℝ) := by exact_mod_cast hlt
      linarith
  set S : Finset ℂ := Finset.univ.image (fun k : Fin (2 * m) => (r k : ℂ))
  have hScard : S.card = 2 * m := by
    rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin]
  set pC : Polynomial ℂ := (R_poly m).map (algebraMap ℚ ℂ)
  have hpC_ne : pC ≠ 0 := by
    intro h0
    have hdeg := (natDegree_R_poly m hm).2
    have hR0 : R_poly m = 0 := by
      exact (Polynomial.map_eq_zero_iff (RingHom.injective (algebraMap ℚ ℂ))).mp h0
    rw [hR0, Polynomial.leadingCoeff_zero] at hdeg
    exact lt_irrefl 0 hdeg
  have hpC_deg : pC.natDegree = 2 * m := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ ℂ)),
      (natDegree_R_poly m hm).1]
  have hS_sub : S ⊆ pC.roots.toFinset := by
    intro w hw
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpC_ne, Polynomial.IsRoot.def]
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    have hmap : pC.eval (r k : ℂ) = ((Polynomial.aeval (r k) (R_poly m) : ℝ) : ℂ) := by
      have h1 : pC.eval (r k : ℂ) = Polynomial.aeval (r k : ℂ) (R_poly m) := by
        simp [pC, Polynomial.aeval_def, Polynomial.eval_map]
      rw [h1, ← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply]
    rw [hmap, hr_root k, Complex.ofReal_zero]
  have hcard_le : pC.roots.toFinset.card ≤ S.card := by
    calc pC.roots.toFinset.card
        ≤ pC.roots.card := Multiset.toFinset_card_le pC.roots
      _ ≤ pC.natDegree := Polynomial.card_roots' pC
      _ = S.card := by rw [hpC_deg, hScard]
  have hEq : S = pC.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub hcard_le
  have hz_mem : z ∈ S := by
    rw [hEq, Multiset.mem_toFinset, Polynomial.mem_roots hpC_ne, Polynomial.IsRoot.def]
    simpa [pC, Polynomial.aeval_def, Polynomial.eval_map] using hz
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz_mem
  refine ⟨Complex.ofReal_im (r k), ?_, ?_⟩
  · rw [Complex.ofReal_re]
    have h0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
    linarith [hr_lo k]
  · rw [Complex.ofReal_re]
    have hle : ((k.1 + 1 : ℕ) : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast k.2
    linarith [hr_hi k]

end OMA.P_oeis_a103885

theorem OMA.solution : type_of% @OMA.S_oeis_a103885.main := by
  intro m hm
  refine ⟨OMA.P_oeis_a103885.P_poly m, OMA.P_oeis_a103885.Q_poly m,
    OMA.P_oeis_a103885.natDegree_P_poly m hm,
    OMA.P_oeis_a103885.natDegree_Q_poly m hm,
    fun n hn => OMA.P_oeis_a103885.recurrence_holds m hm n hn,
    OMA.P_oeis_a103885.P_poly_symm m, ?_, ?_⟩
  · intro z hz
    have hR : Polynomial.aeval ((2 * (m : ℂ)) * z - (m : ℂ)) (OMA.P_oeis_a103885.R_poly m) = 0 := by
      unfold OMA.P_oeis_a103885.P_poly at hz
      rw [Polynomial.aeval_comp] at hz
      simpa using hz
    obtain ⟨him, hlo, hhi⟩ := OMA.P_oeis_a103885.R_poly_roots_real_in_Ioo m hm _ hR
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have him' : 2 * (m : ℝ) * z.im = 0 := by
      simpa [Complex.sub_im, Complex.mul_im] using him
    have hre' : ((2 * (m : ℂ)) * z - (m : ℂ)).re = 2 * (m : ℝ) * z.re - (m : ℝ) := by
      simp [Complex.sub_re, Complex.mul_re]
    rw [hre'] at hlo hhi
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
  · intro z hz
    have hE : Polynomial.aeval z (OMA.P_oeis_a103885.E_poly m) = 0 := by
      rw [← OMA.P_oeis_a103885.Q_poly_comp_X_sq m hm, Polynomial.aeval_comp]
      simpa using hz
    have hR : Polynomial.aeval ((2 * (m : ℂ)) * z) (OMA.P_oeis_a103885.R_poly (2 * m)) = 0 := by
      unfold OMA.P_oeis_a103885.E_poly at hE
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_comp] at hE
      have hc : (algebraMap ℚ ℂ) ((1 / 2 : ℚ) ^ m) ≠ 0 := by
        rw [map_pow]
        have : (algebraMap ℚ ℂ) (1 / 2 : ℚ) = (1 / 2 : ℂ) := by norm_num
        rw [this]
        exact pow_ne_zero m (by norm_num)
      have h0 := (mul_eq_zero.mp hE).resolve_left hc
      simpa using h0
    have h2m : 1 ≤ 2 * m := by omega
    obtain ⟨him, hlo, hhi⟩ := OMA.P_oeis_a103885.R_poly_roots_real_in_Ioo (2 * m) h2m _ hR
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have him' : 2 * (m : ℝ) * z.im = 0 := by
      simpa [Complex.mul_im] using him
    have hre' : ((2 * (m : ℂ)) * z).re = 2 * (m : ℝ) * z.re := by
      simp [Complex.mul_re]
    rw [hre'] at hlo hhi
    push_cast at hlo hhi
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
