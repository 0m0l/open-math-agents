import OMAStatements.S_mo_435850

-- Shorter proof by @MMexicann using the constant zero recurrence.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-435850.lean#L3-L11 (via LTS Wiki)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435850.main) := by
  intro h
  obtain ⟨_, _, _, ⟨_, t⟩, e⟩ :=
    h 1 (fun _ => 1) (fun _ => 0) (by decide) (.inl rfl) (by simp) 2 (by decide)
  exact (by decide : ¬ Nat.ModEq 2 0 1) (e 0 1 t t)
