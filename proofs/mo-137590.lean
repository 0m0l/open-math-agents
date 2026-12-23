import OMAStatements.S_mo_137590
import Mathlib
open MeasureTheory
open scoped Interval Matrix Matrix.Norms.Elementwise
open OMA.S_mo_137590
 theorem OMA.solution : type_of% @OMA.S_mo_137590.main := by
  intro p q u hu hg
  have hc : Continuous (coeff u) := by
    have hi : Continuous (fun s => (u s)⁻¹) := by
      simp only [Matrix.inv_def, (hg _).2, inv_one, one_smul]
      fun_prop
    have hd := hu.continuous_fderiv (by simp)
    unfold coeff
    fun_prop
  refine ⟨?_, ?_, ?_⟩
  · unfold H
    have hs : Continuous (Function.uncurry (fun z : P => fun r : ℝ => coeff u (r,z))) :=
      hc.comp (continuous_snd.prodMk continuous_fst)
    have hh : Continuous (fun p : P × ℝ => ∫ r in (0:ℝ)..p.2, coeff u (r,p.1)) := by
      first
      | exact intervalIntegral.continuous_parametric_primitive hs
      | exact intervalIntegral.continuous_parametric_primitive_of_continuous hs
    exact hh.comp (continuous_snd.prodMk continuous_fst)
  · intro t z
    have hz : Continuous (fun r : ℝ => coeff u (r,z)) := hc.comp (continuous_id.prodMk continuous_const)
    exact intervalIntegral.integral_hasDerivAt_right (hz.intervalIntegrable 0 t) (hz.stronglyMeasurableAtFilter _ _) hz.continuousAt
  · simp [F, H]
