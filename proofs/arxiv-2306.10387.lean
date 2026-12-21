import OMAStatements.S_arxiv_2306_10387

open OMA.S_arxiv_2306_10387 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2306_10387.main) := by
  intro h
  let F : Finset (Finset (Fin 2)) := {∅, {(0 : Fin 2)}}
  have a : Base 1 2 = {(0 : Fin 2)} := by decide
  have d : F.card = 2 := by decide
  have b : ∀ X ∈ F, X ∩ Base 1 2 = X := by
    intro X hx
    simp [F] at hx
    rcases hx with rfl | rfl <;> simp [a]
  have f : External 1 4 F := by
    refine ⟨∅, Finset.disjoint_empty_left _, ?_, ?_, ?_⟩
    · rintro ⟨H, hsub, hH, _⟩
      have i := Finset.card_le_card hsub
      omega
    · intro X _ hx hxF
      exfalso
      apply hxF
      obtain hX | hX := Finset.subset_singleton_iff.mp (by simpa [a] using hx) <;> simp [F, hX]
    · intro X hx Y hy he
      rwa [b X hx, b Y hy] at he
  have e := (h 1 4 (by decide)).2 2 (by decide) F f
  omega
