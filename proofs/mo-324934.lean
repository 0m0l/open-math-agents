import OMAStatements.S_mo_324934

open OMA.S_mo_324934

private lemma isSigmaCompact_of_countable {P : Type} [TopologicalSpace P] {A : Set P}
    (hA : A.Countable) : OMA.S_mo_324934.IsSigmaCompact A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => ∅, fun _ => isCompact_empty, ?_⟩
    simp
  · obtain ⟨g, hg⟩ := hA.exists_eq_range hne
    refine ⟨fun n => {g n}, fun _ => isCompact_singleton, ?_⟩
    rw [hg]
    ext x
    simp [Set.mem_iUnion, Set.mem_range]

theorem OMA.solution : type_of% @OMA.S_mo_324934.main := by
  intro X
  refine ⟨?_, ?_, ?_⟩
  · intro hX P _ _ f _ hfinj A hA
    have hpre : (f ⁻¹' X).Countable := hX.preimage hfinj
    have hAcount : A.Countable := hpre.mono hA
    refine ⟨A, isSigmaCompact_of_countable hAcount, Set.inter_eq_left.mpr hA⟩
  · intro hU P hP A hA
    exact hU P Subtype.val continuous_subtype_val Subtype.val_injective A hA
  · intro hS A hA
    have hP : PolishSpace (Set.univ : Set ℝ) := isOpen_univ.polishSpace
    have hA' : (Subtype.val ⁻¹' A : Set (Set.univ : Set ℝ)) ⊆ Subtype.val ⁻¹' X :=
      Set.preimage_mono hA
    obtain ⟨C, ⟨K, hKc, rfl⟩, hC⟩ := hS Set.univ hP (Subtype.val ⁻¹' A) hA'
    refine ⟨Subtype.val '' (⋃ n, K n), ⟨fun n => Subtype.val '' K n, ?_, ?_⟩, ?_⟩
    · intro n
      exact (hKc n).image continuous_subtype_val
    · exact Set.image_iUnion
    · ext x
      constructor
      · rintro ⟨⟨⟨y, hy⟩, hmem, rfl⟩, hxX⟩
        have : (⟨y, hy⟩ : (Set.univ : Set ℝ)) ∈ (⋃ n, K n) ∩ Subtype.val ⁻¹' X := ⟨hmem, hxX⟩
        rw [hC] at this
        exact this
      · intro hxA
        have hxU : (⟨x, Set.mem_univ x⟩ : (Set.univ : Set ℝ)) ∈ Subtype.val ⁻¹' A := hxA
        rw [← hC] at hxU
        exact ⟨⟨⟨x, Set.mem_univ x⟩, hxU.1, rfl⟩, hA hxA⟩
