import OMAStatements.S_mo_484813

open OMA.S_mo_484813 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_484813.main := by
  intro X Y _ _ μ _ T S π hS hπ hcomm
  have hfactor : Function.Semiconj π T S := fun x => congrFun hcomm x
  have hmap : MeasurePreserving π μ (μ.map π) := ⟨hπ, rfl⟩
  exact ⟨fun hT => ⟨Measure.isProbabilityMeasure_map hπ.aemeasurable,
    hmap.of_semiconj hT hfactor hS⟩,
    fun hT => hmap.ergodic_of_ergodic_semiconj hT hS hfactor⟩
