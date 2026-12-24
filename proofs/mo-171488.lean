import OMAStatements.S_mo_171488

theorem OMA.solution : type_of% @OMA.S_mo_171488.main := by
  intro S Y _ _ A B ha hb hc f g hf hg he
  classical
  have hA : Set.EqOn (fun x => if x ∈ A then f x else g x) f A := by
    intro x hx
    simp [hx]
  have hB : Set.EqOn (fun x => if x ∈ A then f x else g x) g B := by
    intro x hx
    by_cases h : x ∈ A
    · simp only [h, if_true]
      exact he ⟨h, hx⟩
    · simp [h]
  refine ⟨fun x => if x ∈ A then f x else g x, ⟨?_, hA, hB⟩, ?_⟩
  · rw [← continuousOn_univ, ← hc]
    exact ContinuousOn.union_of_isClosed (hf.congr hA) (hg.congr hB) ha hb
  · rintro k ⟨-, hkA, hkB⟩
    funext x
    have hx : x ∈ A ∪ B := hc ▸ Set.mem_univ x
    rcases hx with hx | hx
    · rw [hkA hx]; exact (hA hx).symm
    · rw [hkB hx]; exact (hB hx).symm
