import OMAStatements.S_mo_448933

open OMA.S_mo_448933

namespace OMA.P_mo_448933

open MeasureTheory
open scoped ENNReal

theorem map_wd {Z A : Type} [MeasurableSpace Z] [MeasurableSpace A]
    (μ : Measure Z) (T : Z → A) (hT : Measurable T) (L : A → ℝ≥0∞) (hL : Measurable L) :
    (μ.withDensity (L ∘ T)).map T = (μ.map T).withDensity L := by
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
    setLIntegral_map hs hL hT]
  rfl

end OMA.P_mo_448933

theorem OMA.solution : type_of% @OMA.S_mo_448933.main := by
  intro Z A D _ _ μ _ T hT m t u w L hL h0 hinf ν
  have key : ν.map T = posterior (μ.map T) L := by
    show ((∫⁻ x, (L ∘ T) x ∂μ)⁻¹ • μ.withDensity (L ∘ T)).map T = _
    rw [MeasureTheory.Measure.map_smul, OMA.P_mo_448933.map_wd μ T hT L hL]
    unfold posterior
    rw [MeasureTheory.lintegral_map hL hT]
    rfl
  refine ⟨?_, key, ?_, ?_⟩
  · simp only [ν, posterior, MeasureTheory.Measure.smul_apply, smul_eq_mul,
      MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ]
    exact ENNReal.inv_mul_cancel h0 hinf
  · intro Y _ F hF
    rw [← key, MeasureTheory.Measure.map_map hF hT]
  · intro v hv
    have : (w ∘ observe v t ∘ T) = L ∘ T := by
      funext z
      show w (observe v t (T z)) = w (observe u t (T z))
      congr 1
      funext j
      exact hv z j
    rw [this]
