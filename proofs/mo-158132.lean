import OMAStatements.S_mo_158132

open OMA.S_mo_158132

theorem OMA.solution : type_of% @OMA.S_mo_158132.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ _ Φ hΦ a b
    let S : Set X := {x | ∃ t ∈ Set.Icc a b, Φ (t, x) = x}
    have hclosed : IsClosed S := by
      haveI : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
      let K : Set (Set.Icc a b × X) := {p | Φ (p.1.1, p.2) = p.2}
      have hK : IsClosed K :=
        isClosed_eq
          (hΦ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
          continuous_snd
      have hEq : Prod.snd '' K = S := by
        ext x
        simp only [Set.mem_image, Prod.exists, Subtype.exists, Set.mem_setOf_eq, K, S]
        constructor
        · rintro ⟨t, ht, y, hEq, rfl⟩
          exact ⟨t, ht, hEq⟩
        · rintro ⟨t, ht, hEq⟩
          exact ⟨t, ht, x, hEq, rfl⟩
      rw [← hEq]
      exact isClosedMap_snd_of_compactSpace K hK
    refine ⟨hclosed, fun hdense x => ?_⟩
    have hcl : closure S = Set.univ := hdense.closure_eq
    rw [hclosed.closure_eq] at hcl
    change x ∈ S
    rw [hcl]
    trivial
  · exact Rat.denseRange_cast
  · exact (Set.countable_range _).measure_zero MeasureTheory.volume
