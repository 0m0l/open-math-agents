import OMAStatements.S_mo_485048

open OMA.S_mo_485048

-- Take alpha = omega, compare R = (fun a b => a ≠ b) with R = ⊥: they agree on the diagonal, so the
-- atom valuations at a constant assignment coincide (funext plus cases), contradicting the iff.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485048.main) := fun ⟨_, _, _, _, _, H⟩ =>
  have := Ordinal.isPrincipal_add_omega0
  let ⟨_, _, h⟩ := (H _ this ⊥).2 fun F => ((H _ this (· ≠ ·)).1 ⟨⟨0, by simp⟩, ⟨1, by simp⟩, by simp⟩ F).imp fun _ h => by convert h using 1; ext a; cases a <;> simp [Atom.val]
  h
