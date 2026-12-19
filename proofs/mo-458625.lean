import OMAStatements.S_mo_458625
open OMA.S_mo_458625

-- One witness c = z u⁻¹ y (norm 1 by multiplicativity) handles both sign cases.
theorem OMA.solution : type_of% @OMA.S_mo_458625.main := by
  intro x y u z K h
  refine ⟨fun ⟨a,b,c,hf,hg,e⟩ v => by rw [hf,hg,e]; simp [rot, mul_assoc, ← Quaternion.normSq_eq_zero, b.2], fun hk => ⟨x, y, ⟨z*u.1⁻¹*y, by simp [z.2,u.2,y.2]⟩, rfl, ?_, ?_⟩⟩ <;> funext v <;> cases h <;> simp [rot, *, mul_assoc, ← Quaternion.normSq_eq_zero, u.2]
