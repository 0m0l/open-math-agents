import OMAStatements.S_mo_203977
import Mathlib

-- Problem: mo-203977
-- Upstream: https://mathoverflow.net/questions/203977
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_203977.main := by
  intro Γ X E _ _ _ _ μ hμ
  refine ⟨fun g => Lp.compMeasurePreserving _ (hμ g⁻¹),
    fun g f => Lp.coeFn_compMeasurePreserving f (hμ g⁻¹),
    fun g f => Lp.norm_compMeasurePreserving f (hμ g⁻¹),
    fun g => Lp.isometry_compMeasurePreserving (hμ g⁻¹), ?_, ?_⟩
  · intro f
    apply Lp.ext
    simpa [Function.comp_def] using Lp.coeFn_compMeasurePreserving f (hμ (1 : Γ)⁻¹)
  · intro g h f
    rw [← Lp.compMeasurePreserving_comp_apply]
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving f (hμ (g * h)⁻¹)).trans
      (by simpa only [Function.comp_def, mul_inv_rev, mul_smul] using
        (Lp.coeFn_compMeasurePreserving f ((hμ h⁻¹).comp (hμ g⁻¹))).symm)
