import OMAStatements.S_mo_333531
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_333531.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ x
    refine ⟨?_, ?_⟩
    · have := (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq
      convert this using 1
      · ext y
        simp
      · ext y
        simp [two_smul]
    · constructor
      · intro h
        have h2 := congrArg (fun f : E →L[ℝ] ℝ => f x) h
        simp at h2
        exact h2
      · rintro rfl
        simp
  · intro M E _ _ _ _ μ μ' p h
    have h1 : HasFDerivAt (fun q => ‖μ q‖ ^ 2) ((2 : ℝ) • (innerSL ℝ (μ p)).comp μ') p := by
      have := h.norm_sq
      convert this using 1
      rw [two_smul, two_smul]
    refine ⟨h1, fun h0 => ?_⟩
    rw [h1.fderiv, h0]
    simp
