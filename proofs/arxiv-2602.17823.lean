import OMAStatements.S_arxiv_2602_17823
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_17823.main := by
  intro n K c h D _ _ _ _ hD hh hle x κ r hκ hr
  have hcont : Continuous (fun q : ℝ => D (x + q • κ) κ) := by
    have h1 : Continuous (fun q : ℝ => D (x + q • κ)) :=
      hD.comp (continuous_const.add (continuous_id.smul continuous_const))
    exact h1.clm_apply continuous_const
  have hderiv : ∀ q ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun q : ℝ => h (x + q • κ)) (D (x + q • κ) κ) q := by
    intro q _
    have hl : HasDerivAt (fun q : ℝ => x + q • κ) κ q := by
      simpa using ((hasDerivAt_id q).smul_const κ).const_add x
    exact (hh (x + q • κ)).comp_hasDerivAt q hl
  have hftc : (∫ q in (0 : ℝ)..r, D (x + q • κ) κ) = h (x + r • κ) - h (x + (0:ℝ) • κ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable _ _)
  have hsub : (∫ q in (0 : ℝ)..r, (D (x + q • κ) κ - c κ))
      = (∫ q in (0 : ℝ)..r, D (x + q • κ) κ) - r * c κ := by
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
      intervalIntegrable_const]
    simp
  refine ⟨?_, ?_⟩
  · rw [hsub, hftc]
    simp
  · have h0 : 0 ≤ ∫ q in (0:ℝ)..r, -(D (x + q • κ) κ - c κ) :=
      intervalIntegral.integral_nonneg_of_forall hr (fun q => by linarith [hle (x + q • κ) κ hκ])
    rw [intervalIntegral.integral_neg] at h0
    linarith
