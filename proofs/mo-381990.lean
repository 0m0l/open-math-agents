import OMAStatements.S_mo_381990

open OMA.S_mo_381990

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381990.main) := by
  intro h
  let T : Tree 1 1 := ⟨0, id, fun _ => 0, fun _ => true⟩
  have hv : valid T := by
    constructor
    · rfl
    · intro v
      exact Subsingleton.elim _ _
  have hu : ∀ j, uses T j ≤ 1 := by
    intro j
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hl : leafCount T = 1 := by
    decide
  have he (v : Fin 1) : entry T v = 0 := by
    ext j
    have hv' : v = T.root := Subsingleton.elim _ _
    simp [entry, up, hv']
  have hd : dimension T = 0 := by
    unfold dimension
    have hs : Submodule.span ℚ {f : Fin 1 → ℚ | ∃ v, leaf T v ∧ f = entry T v} = ⊥ := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro f ⟨v, hv', rfl⟩
        rw [he]
        exact Submodule.zero_mem _
      · exact bot_le
    rw [hs]
    simp
  obtain ⟨P, hp, _, hb⟩ := h 1 1 1 T (by decide) hv hu
  have hn : P = [] := by
    cases P with
    | nil => rfl
    | cons p ps =>
      exfalso
      obtain ⟨hi, _, i, j, hij, _⟩ := hp p (by simp)
      have hh : i.castSucc = j.castSucc := hi (Subsingleton.elim _ _)
      exact hij (Fin.ext (congrArg (fun x : Fin (p.length+1) => x.val) hh))
  simp [hl, hd, hn] at hb
