import OMAStatements.S_mo_292928

-- J <= Ann(Ann(J)) always (J * Ann(J) = 0); for t in Ann(Ann(J)) apply the hypothesis to I = (t).
-- This is the argument given in a comment on the question.
theorem OMA.solution : type_of% @OMA.S_mo_292928.main := fun _ _ J =>
  ⟨fun h => le_antisymm (fun t _ => h _ ⟨t, rfl⟩ (by simpa) (by simp))
    (Submodule.le_annihilator_iff.2 J.mul_annihilator), fun h _ _ => (h ▸ ·)⟩
