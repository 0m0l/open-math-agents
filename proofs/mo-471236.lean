import OMAStatements.S_mo_471236
open MeasureTheory Set Filter
open scoped BoundedContinuousFunction
theorem OMA.solution : type_of% @OMA.S_mo_471236.main := by
  intro X Y Z _ _ _ _ _ _ _ _ _ ν ρ _ _ F hF g hg hc hFg
  dsimp only
  have hs (y : Y) : Measurable (fun z : Z => g (y,z)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  have hsec {A : Set X} (hA : MeasurableSet A) (y : Y) :
      (ρ.map (fun z => g (y,z))) A = ρ (Prod.mk y ⁻¹' (g ⁻¹' A)) := Measure.map_apply (hs y) hA
  refine ⟨?_,?_,?_,?_⟩
  · rw [Measure.map_map hF hg]
    have he : F ∘ g = Prod.fst := funext (fun p => hFg p.1 p.2)
    simp [he,Measure.map_fst_prod]
  · intro A hA
    simp only [hsec hA]
    exact ⟨measurable_measure_prodMk_left (hg hA),
      (Measure.map_apply hg hA).trans (Measure.prod_apply (hg hA))⟩
  · intro y
    rw [Measure.map_apply (hs y) (hF (measurableSet_singleton y))]
    have he : (fun z => g (y,z)) ⁻¹' (F ⁻¹' {y}) = univ := by ext z; simp [hFg]
    simp [he]
  · intro f
    have he (y : Y) : (∫ x, f x ∂ρ.map (fun z => g (y,z))) = ∫ z, f (g (y,z)) ∂ρ :=
      integral_map (hs y).aemeasurable f.continuous.aestronglyMeasurable
    simp only [he]
    apply continuous_of_dominated (bound := fun _ => ‖f‖)
    · exact fun y => (f.continuous.measurable.comp (hs y)).aestronglyMeasurable
    · exact fun y => Eventually.of_forall fun z => f.norm_coe_le_norm _
    · exact integrable_const _
    · exact Eventually.of_forall fun z => f.continuous.comp (hc z)
