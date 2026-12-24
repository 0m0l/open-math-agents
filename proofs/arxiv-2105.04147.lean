import OMAStatements.S_arxiv_2105_04147

open OMA.S_arxiv_2105_04147

private lemma disjoint_addBit_false_true (s t : Set (List Bool)) :
    Disjoint (addBit false s) (addBit true t) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩
  cases h

private lemma addBit_mono {b : Bool} {s t : Set (List Bool)} (h : s ⊆ t) :
    addBit b s ⊆ addBit b t :=
  Set.image_mono h

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04147.main := by
  intro ℓ F _ i hi
  clear hi
  induction i with
  | zero =>
    dsimp [partialWeights]
    split_ifs <;> simp [Set.disjoint_left]
  | succ j ih =>
    rcases ih with ⟨_, _, hab⟩
    dsimp [partialWeights] at hab ⊢
    refine ⟨disjoint_addBit_false_true _ _, disjoint_addBit_false_true _ _, ?_⟩
    by_cases h1 : sameClass (F (j + 1)).1 (F j).1 <;>
    by_cases h2 : sameClass (F (j + 1)).2 (F j).2 <;>
    simp only [h1, h2, ↓reduceIte]
    · exact hab.elim (fun h => Or.inl (addBit_mono h)) (fun h => Or.inr (addBit_mono h))
    · exact Or.inl (addBit_mono Set.subset_union_left)
    · exact Or.inr (addBit_mono Set.subset_union_left)
    · rcases hab with h | h
      · exact Or.inr (addBit_mono (Set.union_subset_union_left _ h))
      · exact Or.inl (addBit_mono (Set.union_subset_union_left _ h))
