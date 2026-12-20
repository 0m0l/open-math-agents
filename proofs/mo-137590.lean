import OMAStatements.S_mo_137590
import Mathlib

open OMA.S_mo_137590 MeasureTheory
open scoped Interval Matrix Matrix.Norms.Elementwise

theorem OMA.solution : type_of% @OMA.S_mo_137590.main := by
  intro p q u hu hJ
  have hinv : ∀ s, (u s)⁻¹ = (u s).adjugate := by
    intro s
    rw [Matrix.inv_def, (hJ s).2]
    simp
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hA : ∀ v : V, Continuous (fun s => (u s)⁻¹ * fderiv ℝ u s v) := by
    intro v
    simp_rw [hinv]
    exact (hu.continuous.matrix_adjugate).matrix_mul (hfd.clm_apply continuous_const)
  have hcoeff : Continuous (coeff u) := by
    unfold coeff
    have ha := hA (1, 0, 0)
    have hb := hA (0, 1, 0)
    have hc := hA (0, 0, 1)
    refine Continuous.matrix_trace ?_
    refine (((((ha.matrix_mul hb).matrix_mul hc).add ((hb.matrix_mul hc).matrix_mul ha)).add
      ((hc.matrix_mul ha).matrix_mul hb)).sub ((ha.matrix_mul hc).matrix_mul hb)).sub
      ((hb.matrix_mul ha).matrix_mul hc) |>.sub ((hc.matrix_mul hb).matrix_mul ha)
  refine ⟨?_, ?_, ?_⟩
  · unfold H
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (s : V) (r : ℝ) => coeff u (r, s.2))
      (hcoeff.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))) continuous_fst
  · intro t z
    unfold H
    exact ((hcoeff.comp (continuous_id.prodMk continuous_const)).integral_hasStrictDerivAt 0 t).hasDerivAt
  · simp [F, H]
