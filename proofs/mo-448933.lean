import OMAStatements.S_mo_448933

namespace OMA.P_mo_448933
open MeasureTheory OMA.S_mo_448933
open scoped ENNReal

lemma map_post {Z A : Type} [MeasurableSpace Z] [MeasurableSpace A] (μ : Measure Z)
    (T : Z → A) (hT : Measurable T) (L : A → ℝ≥0∞) (hL : Measurable L) :
    (posterior μ (L ∘ T)).map T = posterior (μ.map T) L := by
  ext s hs
  rw [Measure.map_apply hT hs]
  simp only [posterior, Measure.smul_apply, smul_eq_mul]
  rw [withDensity_apply _ (hT hs), withDensity_apply _ hs, setLIntegral_map hs hL hT,
    lintegral_map hL hT]
  rfl

end OMA.P_mo_448933

open MeasureTheory OMA.S_mo_448933 in
/-- The posterior is a normalized density; pushing forward commutes with reweighting by a likelihood factoring through `T`, and the likelihood only sees sensor values. -/
theorem OMA.solution : type_of% @OMA.S_mo_448933.main := by
  intro Z A D _ _ μ _ T hT m t u w L hL h0 hinf ν
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ν, posterior, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact ENNReal.inv_mul_cancel h0 hinf
  · exact OMA.P_mo_448933.map_post μ T hT L hL
  · intro Y _ F hF
    rw [← OMA.P_mo_448933.map_post μ T hT L hL, Measure.map_map hF hT]
  · intro v hv
    have : (w ∘ observe v t ∘ T) = L ∘ T := by
      funext z
      simp only [Function.comp, L]
      congr 1
      funext j
      exact hv z j
    rw [this]
