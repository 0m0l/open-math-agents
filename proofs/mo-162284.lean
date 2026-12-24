import OMAStatements.S_mo_162284

open IntermediateField OMA.S_mo_162284

theorem OMA.solution : type_of% @OMA.S_mo_162284.main := by
  intro C _ _ _ p hp
  have criterion (x : C) :
      (∃ K : IntermediateField ℚ C, FiniteUnramifiedAt p K ∧ x ∈ K) ↔
        ¬ p ∣ elementDiscriminant x := by
    let := simpleNumberField x
    change _ ↔ ¬ p ∣ NumberField.discr ℚ⟮x⟯
    constructor
    · rintro ⟨K, ⟨hK, hunr⟩, hx⟩ hd
      let : NumberField K := hK
      let : Algebra ℚ⟮x⟯ K :=
        (IntermediateField.inclusion (IntermediateField.adjoin_simple_le_iff.mpr hx)).toAlgebra
      exact (NumberField.not_dvd_discr_iff_isUnramifiedIn K (NumberField.RingOfIntegers K)
        hp).mpr hunr (dvd_trans hd (NumberField.discr_dvd_discr ℚ⟮x⟯ K))
    · intro h
      exact ⟨ℚ⟮x⟯, ⟨inferInstance,
        (NumberField.not_dvd_discr_iff_isUnramifiedIn ℚ⟮x⟯
          (NumberField.RingOfIntegers ℚ⟮x⟯) hp).mp h⟩, mem_adjoin_simple_self ℚ x⟩
  refine ⟨Set.ext criterion, le_antisymm ?_ ?_⟩
  · refine sSup_le fun K hK x hx ↦ ?_
    exact subset_adjoin ℚ _ ((criterion x).mp ⟨K, hK, hx⟩)
  · apply adjoin_le_iff.mpr
    intro x hx
    obtain ⟨K, hK, hxK⟩ := (criterion x).mpr hx
    exact (le_sSup hK : K ≤ _) hxK
