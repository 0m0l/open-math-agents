import OMAStatements.S_mo_231742
import Mathlib
open Filter MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231742.main) := by
  intro h
  have l (x : ℝ) : 0 < (1 + x ^ 2)⁻¹ ∧ (1 + x ^ 2)⁻¹ ≤ 1 := ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith)⟩
  have t (x : ℝ) (hx : x ≠ 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (l x).1.le (inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (by positivity)))
  have := h (fun k x => (1 + x ^ 2)⁻¹ ^ k) (fun k => by fun_prop (disch := intro; positivity)) fun φ hs hc => by
    simpa using tendsto_integral_of_dominated_convergence (F := fun k x => (1 + x ^ 2)⁻¹ ^ k * φ x) (f := 0) (fun x => ‖φ x‖) (fun k => (Continuous.aestronglyMeasurable (by fun_prop (disch := intro; positivity))))
      (hs.continuous.integrable_of_hasCompactSupport hc).norm
      (fun k => ae_of_all _ fun x => by rw [norm_mul, norm_pow, Real.norm_of_nonneg (l x).1.le]; exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (l x).1.le (l x).2))
      ((by simp [ae_iff] : ∀ᵐ x : ℝ, x ≠ 0).mono fun x hx => by simpa using (t x hx).mul_const (φ x))
  have := tendsto_nhds_unique this (by simpa using (t 1 one_ne_zero).sub_const 1)
  norm_num at this
