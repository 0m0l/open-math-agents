import OMAStatements.S_mo_290294

open CategoryTheory Set OMA.S_mo_290294

private theorem thirdSubsetWithExtra {α β : Type*} (g : α → β) (A B : Set α)
    (heq : g '' A = g '' B) (x : α) (hx : x ∈ A) (hxb : x ∉ B) :
    ∃ C : Set α, C ≠ A ∧ C ≠ B ∧ g '' C = g '' A := by
  classical
  by_cases h : B ⊆ A
  · have hxImage : g x ∈ g '' B := heq ▸ mem_image_of_mem g hx
    obtain ⟨y, hy, hg⟩ := hxImage
    have hxy : x ≠ y := fun e => hxb (e.symm ▸ hy)
    have hyNot : y ∉ A \ {y} := by simp
    refine ⟨A \ {y}, fun e => hyNot (e.symm ▸ h hy), fun e => hyNot (e.symm ▸ hy), ?_⟩
    apply Subset.antisymm (image_mono sdiff_subset)
    rintro _ ⟨z, hz, rfl⟩
    by_cases he : z = y
    · subst z
      exact ⟨x, by simp [hx, hxy], hg.symm⟩
    · exact ⟨z, by simp [hz, he], rfl⟩
  · refine ⟨A ∪ B, ?_, ?_, ?_⟩
    · intro e
      apply h
      intro y hy
      have hy' : y ∈ A ∪ B := Or.inr hy
      rwa [e] at hy'
    · intro e
      exact hxb (e ▸ (show x ∈ A ∪ B from Or.inl hx))
    · rw [image_union, heq, union_self]

theorem OMA.solution : type_of% @OMA.S_mo_290294.main := by
  intro T G e X Y f a b hab heq
  let E : T.obj X ≃ Set (G.obj X) := (e.app X).toEquiv
  let D : T.obj Y ≃ Set (G.obj Y) := (e.app Y).toEquiv
  let g : G.obj X → G.obj Y := fun z => G.map f z
  have naturality (z : T.obj X) : D (T.map f z) = g '' E z :=
    congrArg (fun q : T.obj X ⟶ (G ⋙ powerset).obj Y => q z) (e.hom.naturality f)
  have hsets : E a ≠ E b := fun h => hab (E.injective h)
  have himage : g '' E a = g '' E b := by
    rw [← naturality a, ← naturality b, heq]
  have hex : ∃ C : Set (G.obj X), C ≠ E a ∧ C ≠ E b ∧ g '' C = g '' E a := by
    by_cases h : E a ⊆ E b
    · have h' : ¬ E b ⊆ E a := fun h' => hsets (Subset.antisymm h h')
      obtain ⟨x, hx, hxa⟩ := not_subset.1 h'
      obtain ⟨C, hCb, hCa, hC⟩ := thirdSubsetWithExtra g _ _ himage.symm x hx hxa
      exact ⟨C, hCa, hCb, hC.trans himage.symm⟩
    · obtain ⟨x, hx, hxb⟩ := not_subset.1 h
      exact thirdSubsetWithExtra g _ _ himage x hx hxb
  obtain ⟨C, hCa, hCb, hC⟩ := hex
  refine ⟨E.symm C, ?_, ?_, D.injective ?_⟩
  · intro h
    apply hCa
    simpa only [Equiv.apply_symm_apply] using congrArg E h
  · intro h
    apply hCb
    simpa only [Equiv.apply_symm_apply] using congrArg E h
  · simpa only [naturality, Equiv.apply_symm_apply] using hC
