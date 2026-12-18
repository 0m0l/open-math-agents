import OMAReductions.R_mo_164253_R1
import Mathlib

open scoped BigOperators

open OMA.S_mo_164253 in
theorem OMA.solution : OMA.R_mo_164253_R1.H1 := by
  unfold OMA.R_mo_164253_R1.H1
  intro α β hα hβ f ⟨C, hC, hpoint⟩ ⟨D, hD, hinterval⟩
  have hdiag (j : ℕ) : ‖f j‖ ≤ D * ((j : ℝ) + 1) ^ β := by
    simpa using hinterval j j
  have hamp (j : ℕ) : ‖f j‖ ≤ (C + D) * ((j : ℝ) + 1) ^ min α β := by
    rcases le_total α β with hab | hba
    · rw [min_eq_left hab]
      exact (hpoint j).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · rw [min_eq_right hba]
      exact (hdiag j).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  refine ⟨4 * (C + D) ^ 2, by positivity, ?_⟩
  intro n _
  let t := min α β
  have ht : 0 ≤ t := le_min hα.le hβ.le
  let M := (C + D) * ((n : ℝ) + 1) ^ t
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMn (i : ℕ) (hi : i ≤ n) : ‖f i‖ ≤ M :=
    (hamp i).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hi) ht) (by linarith))
  have hconv (m : ℕ) (hm : m ≤ n) : ‖convolution f m‖ ≤ ((n : ℝ) + 1) * M ^ 2 := by
    unfold convolution
    calc
      _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, ‖f p.1 * f p.2‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal m, M ^ 2 := by
        apply Finset.sum_le_sum
        intro p hp
        have heq := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [norm_mul, pow_two]
        exact mul_le_mul (hMn p.1 (by omega)) (hMn p.2 (by omega)) (norm_nonneg _) hM
      _ = ((m : ℝ) + 1) * M ^ 2 := by simp
      _ ≤ ((n : ℝ) + 1) * M ^ 2 := by gcongr
  calc
    ‖secondDifference f n‖ ≤ ‖convolution f (n - 2)‖ +
        2 * ‖convolution f (n - 1)‖ + ‖convolution f n‖ := by
      unfold secondDifference
      grw [norm_add_le, norm_sub_le]
      simp [norm_mul]
    _ ≤ 4 * (((n : ℝ) + 1) * M ^ 2) := by
      linarith [hconv (n - 2) (Nat.sub_le ..), hconv (n - 1) (Nat.sub_le ..), hconv n le_rfl]
    _ = _ := by
      change _ = 4 * (C + D) ^ 2 * ((n : ℝ) + 1) ^ (2 * t + 1)
      rw [show 2 * t + 1 = t + t + 1 by ring, Real.rpow_add_one (by positivity),
        Real.rpow_add (by positivity)]
      dsimp [M]
      ring
