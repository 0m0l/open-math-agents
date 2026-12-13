import OMAStatements.S_mo_212694

-- Coherence: equal or orthogonal in the phase space; simp and grind discharge every field and both conditions.
theorem OMA.solution : type_of% @OMA.S_mo_212694.main := fun _ _ p =>
  ⟨fun _ => ⟨fun x y => x = y ∨ x.1 * y.1 ∈ p, by simp, by grind⟩, by grind⟩
