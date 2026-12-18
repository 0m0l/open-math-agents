import OMAStatements.S_mo_267607
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_267607.main := by
  intro lam
  refine ⟨⟨fun h => ?_, fun h x y => ?_⟩, fun h M => ?_⟩
  · have h1 := h 1 1
    unfold OMA.S_mo_267607.V at h1
    linarith
  · unfold OMA.S_mo_267607.V
    nlinarith [sq_nonneg (x^2 - y^2), mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  · have hl : 0 < lam - 2 := by linarith
    obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, 1 ≤ t ∧ |M| + 1 ≤ (lam - 2) * t :=
      ⟨max 1 ((|M| + 1) / (lam - 2)), le_max_left _ _, by
        have h3 : (|M| + 1) / (lam - 2) ≤ max 1 ((|M| + 1) / (lam - 2)) := le_max_right _ _
        rw [div_le_iff₀ hl] at h3
        linarith⟩
    refine ⟨t, t, ?_⟩
    unfold OMA.S_mo_267607.V
    have ht4 : t ≤ t ^ 4 := by
      have h5 : (1:ℝ) ≤ t ^ 3 := one_le_pow₀ ht1
      nlinarith
    have hM : -|M| ≤ M := neg_abs_le M
    nlinarith [mul_le_mul_of_nonneg_left ht4 hl.le]
