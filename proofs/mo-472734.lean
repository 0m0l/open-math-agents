import OMAStatements.S_mo_472734
import Mathlib

/-!
Minkowski's bound in Mathlib reads |d| ≥ X^2 with X = n^n/n! (π/4)^r2. Since 2 r2 ≤ n and
π/4 ≤ 1, the target bound n^n/n! (π/4)^(n/2) is at most X. Finally X ≤ |d|: either X ≤ 1 ≤ |d|
(the discriminant is a nonzero integer) or X ≤ X^2 ≤ |d|.
-/

open NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_472734.main := by
  intro K _ _
  have h := NumberField.abs_discr_ge' K
  rw [Int.cast_abs] at h
  have hD : (1 : ℝ) ≤ |((NumberField.discr K : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K)
  have h2 : 2 * InfinitePlace.nrComplexPlaces K ≤ Module.finrank ℚ K := by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank K]
    exact Nat.le_add_left _ _
  generalize InfinitePlace.nrComplexPlaces K = r at h h2
  generalize Module.finrank ℚ K = n at h h2 ⊢
  generalize |((NumberField.discr K : ℤ) : ℝ)| = D at h hD ⊢
  have hp0 : 0 < Real.pi / 4 := by positivity
  have hp1 : Real.pi / 4 ≤ 1 := by linarith [Real.pi_le_four]
  have hexp : (Real.pi / 4) ^ ((n : ℝ) / 2) ≤ (Real.pi / 4) ^ r := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hp0 hp1
    have : (2 * r : ℝ) ≤ n := by exact_mod_cast h2
    linarith
  have hM : 0 ≤ (n : ℝ) ^ n / (n.factorial : ℝ) := by positivity
  have hX0 : 0 ≤ (n : ℝ) ^ n / (n.factorial : ℝ) * (Real.pi / 4) ^ r := by positivity
  have hsq : ((n : ℝ) ^ n / (n.factorial : ℝ) * (Real.pi / 4) ^ r) ^ 2 =
      (n : ℝ) ^ (2 * n) / ((4 / Real.pi) ^ (2 * r) * (n.factorial : ℝ) ^ 2) := by
    ring_nf
    simp only [inv_inv, one_div]
  have hle : (n : ℝ) ^ n / (n.factorial : ℝ) * (Real.pi / 4) ^ ((n : ℝ) / 2) ≤
      (n : ℝ) ^ n / (n.factorial : ℝ) * (Real.pi / 4) ^ r :=
    mul_le_mul_of_nonneg_left hexp hM
  rw [← hsq] at h
  rcases le_or_gt ((n : ℝ) ^ n / (n.factorial : ℝ) * (Real.pi / 4) ^ r) 1 with h1 | h1
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left h1.le hX0]
