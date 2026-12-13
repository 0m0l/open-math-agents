import OMAStatements.S_mo_227779

open Set OMA.S_mo_227779

private theorem compactRealization (cells : Finset (ℝ × ℝ)) :
    IsCompact (realization cells) := by
  classical
  induction cells using Finset.induction_on with
  | empty => simpa [realization] using (isCompact_empty : IsCompact (∅ : Set ℝ))
  | insert p cells _ ih =>
      have h : realization (insert p cells) = Icc p.1 p.2 ∪ realization cells := by
        ext x
        simp only [realization, mem_iUnion, Finset.mem_coe, Finset.mem_insert, mem_union]
        constructor
        · rintro ⟨q, hq, hx⟩
          rcases hq with rfl | hq
          · exact Or.inl hx
          · exact Or.inr ⟨q, hq, hx⟩
        · rintro (hx | ⟨q, hq, hx⟩)
          · exact ⟨p, Or.inl rfl, hx⟩
          · exact ⟨q, Or.inr hq, hx⟩
      rw [h]
      exact isCompact_Icc.union ih

theorem OMA.solution : type_of% @OMA.S_mo_227779.main := by
  refine ⟨Ioo (0 : ℝ) 1, isOpen_Ioo, ⟨1 / 2, by norm_num⟩,
    fun _ hx => ⟨hx.1.le, hx.2.le⟩, ?_⟩
  intro subdivision subcomplex _ _ hr
  obtain ⟨r, hcont, hmaps, hsub, hfix⟩ := hr
  have hrange : range r = Ioo (0 : ℝ) 1 := by
    refine Subset.antisymm hmaps ?_
    intro x hx
    exact ⟨⟨x, hsub hx⟩, hfix ⟨x, hsub hx⟩ hx⟩
  letI : CompactSpace (realization subcomplex) :=
    isCompact_iff_compactSpace.mp (compactRealization subcomplex)
  have hclosed : IsClosed (Ioo (0 : ℝ) 1) := by
    rw [← hrange]
    exact (isCompact_range hcont).isClosed
  have heq := hclosed.closure_eq
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at heq
  have hz : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  rw [heq] at hz
  exact (lt_irrefl 0) hz.1
