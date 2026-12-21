import OMAStatements.S_mo_337009

theorem OMA.solution : type_of% @OMA.S_mo_337009.main := by
  intro G H _ _ f g hg hf x y
  obtain ⟨a, rfl⟩ := hf (show x ∈ g.ker from hg x)
  obtain ⟨b, rfl⟩ := hf (show y ∈ g.ker from hg y)
  rw [← map_mul, mul_comm a b, map_mul]
