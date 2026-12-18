import OMAStatements.S_mo_85863

/-! Reduction by @bigdegenenergy. -/

namespace OMA.R_mo_85863_R3

open Polynomial
open OMA.S_mo_85863 (U qbinom qPoch)

/-- The first size with a signed Pochhammer contribution, together with the smaller sizes. -/
def H1 : Prop :=
  ∀ n k i : ℕ, n ≤ 2 → 0 ≤ (U n k k).coeff i

/-- The complementary sizes, where additional signed terms may occur. -/
def H2 : Prop :=
  ∀ n k i : ℕ, 3 ≤ n → 0 ≤ (U n k k).coeff i

theorem main : H1 → H2 → type_of% @OMA.S_mo_85863.main := by
  intro small large n k i
  by_cases hn : n ≤ 2
  · exact small n k i hn
  · exact large n k i (by omega)

private theorem coeff_add_nonneg {p r : ℤ[X]}
    (hp : ∀ i, 0 ≤ p.coeff i) (hr : ∀ i, 0 ≤ r.coeff i) (i : ℕ) :
    0 ≤ (p + r).coeff i := by
  rw [coeff_add]
  exact add_nonneg (hp i) (hr i)

private theorem coeff_mul_nonneg {p r : ℤ[X]}
    (hp : ∀ i, 0 ≤ p.coeff i) (hr : ∀ i, 0 ≤ r.coeff i) (i : ℕ) :
    0 ≤ (p * r).coeff i := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hp a.1) (hr a.2)

private theorem coeff_power_nonneg (d i : ℕ) : 0 ≤ ((X : ℤ[X]) ^ d).coeff i := by
  rw [coeff_X_pow]
  split_ifs <;> norm_num

private theorem qbinom_nonneg (a b i : ℕ) : 0 ≤ (qbinom a b).coeff i := by
  induction a generalizing b i with
  | zero =>
    cases b with
    | zero => rw [qbinom, coeff_one]; split_ifs <;> norm_num
    | succ b => simp [qbinom]
  | succ a ih =>
    cases b with
    | zero => rw [qbinom, coeff_one]; split_ifs <;> norm_num
    | succ b =>
      rw [qbinom]
      exact coeff_add_nonneg (ih b) (coeff_mul_nonneg (coeff_power_nonneg _) (ih (b + 1))) i

private theorem qbinom_vanish (a b : ℕ) (h : a < b) : qbinom a b = 0 := by
  induction a generalizing b with
  | zero => cases b with
    | zero => omega
    | succ b => rw [qbinom]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b => rw [qbinom, ih b (by omega), ih (b + 1) (by omega), mul_zero, add_zero]

private theorem qbinom_diag (a : ℕ) : qbinom a a = 1 := by
  induction a with
  | zero => rw [qbinom]
  | succ a ih => rw [qbinom, ih, qbinom_vanish a (a + 1) (by omega), mul_zero, add_zero]

private theorem qbinom_lower_zero (a : ℕ) : qbinom a 0 = 1 := by rw [qbinom]

private theorem qbinom_one_sum (a : ℕ) :
    qbinom a 1 = ∑ r ∈ Finset.range a, (X : ℤ[X]) ^ r := by
  induction a with
  | zero => simp [qbinom]
  | succ a ih =>
    rw [qbinom, qbinom_lower_zero, ih, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ, ← Finset.sum_mul]
    ring

private theorem qbinom_near_diag (k : ℕ) :
    qbinom (k + 1) k = ∑ r ∈ Finset.range (k + 1), (X : ℤ[X]) ^ r := by
  induction k with
  | zero => simp [qbinom]
  | succ k ih =>
    rw [qbinom, ih, qbinom_diag, mul_one,
      Finset.sum_range_succ (fun r => (X : ℤ[X]) ^ r) (k + 1)]

private theorem coeff_geom (a i : ℕ) :
    (∑ r ∈ Finset.range a, (X : ℤ[X]) ^ r).coeff i = if i < a then 1 else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]

private theorem qPoch_zero : qPoch 0 = 1 := by
  simp [qPoch]

private theorem qPoch_one : qPoch 1 = 1 - X := by
  simp [qPoch]

private theorem U_zero (k : ℕ) : U 0 k k = 1 := by
  simp [U, qbinom_diag, qbinom_lower_zero, qPoch_zero]

private theorem U_one (k : ℕ) :
    U 1 k k = qbinom (k + 1) k + X ^ (1 + 2 * k) * qbinom (2 * k + 1) 1 := by
  simp only [U, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [qbinom_lower_zero, qbinom_vanish 0 1 (by decide), qPoch_zero, qPoch_one,
    qbinom_diag]
  -- Normalize the natural-number arguments of the two summands.
  rw [show 1 + k = k + 1 by omega,
    show k + k = 2 * k by omega,
    show 1 + 2 * k = 2 * k + 1 by omega]

private theorem U_two_raw (k : ℕ) :
    U 2 k k = qbinom (k + 2) k +
      X ^ (1 + 2 * k) * qbinom (k + 1) k *
        (qbinom (2 * k + 3) 1 + X ^ (1 + 2 * k) * qbinom (k + 1) 1 * (1 - X)) +
      X ^ (4 + 4 * k) * qbinom (2 * k + 2) 2 := by
  simp only [U, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [qbinom_lower_zero, qbinom_vanish 0 1 (by decide), qbinom_vanish 0 2 (by decide),
    qPoch_zero, qPoch_one, qbinom_diag]
  rw [show 2 + k = k + 2 by omega,
    show 1 + k = k + 1 by omega,
    show k + k = 2 * k by omega,
    show 3 + 2 * k = 2 * k + 3 by omega,
    show 4 + 2 * k - 2 = 2 * k + 2 by omega,
    show 2 * k * 2 = 4 * k by omega]

private theorem U_two_cancel (k : ℕ) :
    U 2 k k = qbinom (k + 2) k +
      X ^ (1 + 2 * k) * qbinom (k + 1) k * qbinom (2 * k + 3) 1 +
      X ^ (2 + 4 * k) * qbinom (k + 1) k +
      (X ^ (4 + 4 * k) * qbinom (2 * k + 2) 2 - X ^ (3 + 5 * k) * qbinom (k + 1) k) := by
  have htel : qbinom (k + 1) 1 * (1 - X) = 1 - X ^ (k + 1) := by
    rw [qbinom_one_sum, geom_sum_mul_neg]
  rw [U_two_raw, mul_assoc (X ^ (1 + 2 * k)) (qbinom (k + 1) 1) (1 - X), htel]
  have h₁ : ((X : ℤ[X]) ^ (2 + 4 * k)) = X ^ (1 + 2 * k) * X ^ (1 + 2 * k) := by
    rw [← pow_add]; congr 1; omega
  have h₂ : ((X : ℤ[X]) ^ (3 + 5 * k)) = X ^ (1 + 2 * k) * X ^ (1 + 2 * k) * X ^ (k + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [h₁, h₂]
  ring

private theorem shifted_geom (d a i : ℕ) :
    ((X : ℤ[X]) ^ d * (∑ r ∈ Finset.range a, (X : ℤ[X]) ^ r)).coeff i =
      if d ≤ i ∧ i < d + a then 1 else 0 := by
  rw [mul_comm, coeff_mul_X_pow', coeff_geom]
  by_cases hd : d ≤ i
  · have h : i - d < a ↔ i < d + a := by omega
    simp [hd, h]
  · simp [hd]

/-- The negative shifted geometric block is covered by the first q-Pascal summand. -/
private theorem shifted_domination (k i : ℕ) (hk : 1 ≤ k) :
    ((X : ℤ[X]) ^ (3 + 5 * k) * qbinom (k + 1) k).coeff i ≤
      ((X : ℤ[X]) ^ (4 + 4 * k) * qbinom (2 * k + 2) 2).coeff i := by
  have hPascal : qbinom (2 * k + 2) 2 =
      qbinom (2 * k + 1) 1 + X ^ 2 * qbinom (2 * k + 1) 2 := by rw [qbinom]
  rw [hPascal, mul_add, coeff_add, qbinom_near_diag, qbinom_one_sum, shifted_geom, shifted_geom]
  have hExtra := coeff_mul_nonneg (coeff_power_nonneg (4 + 4 * k))
    (coeff_mul_nonneg (coeff_power_nonneg 2) (qbinom_nonneg (2 * k + 1) 2)) i
  split_ifs <;> omega

/-- The small-size hypothesis follows from a single coefficientwise cancellation at size two. -/
theorem small_sizes : H1 := by
  intro n k i hn
  interval_cases n
  · rw [U_zero, coeff_one]
    split_ifs <;> norm_num
  · rw [U_one]
    exact coeff_add_nonneg (qbinom_nonneg _ _)
      (coeff_mul_nonneg (coeff_power_nonneg _) (qbinom_nonneg _ _)) i
  · by_cases hk : k = 0
    · subst k
      have h : U 2 0 0 = 1 + X + X ^ 2 + X ^ 2 + X ^ 4 := by
        rw [U_two_raw]
        norm_num [qbinom]
        ring
      rw [h]
      simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow]
      split_ifs <;> norm_num
    · rw [U_two_cancel]
      refine coeff_add_nonneg (coeff_add_nonneg (coeff_add_nonneg (qbinom_nonneg _ _)
        (coeff_mul_nonneg (coeff_mul_nonneg (coeff_power_nonneg _) (qbinom_nonneg _ _))
          (qbinom_nonneg _ _))) (coeff_mul_nonneg (coeff_power_nonneg _) (qbinom_nonneg _ _))) ?_ i
      intro j
      rw [coeff_sub]
      exact sub_nonneg.mpr (shifted_domination k j (by omega))

end OMA.R_mo_85863_R3
