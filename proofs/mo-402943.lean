import OMAStatements.S_mo_402943

-- Constant field v and the shifted shear v + (x - p) composed with (i+1): no D i (u i) depends on its own coordinate, so simp kills every PDE term.
theorem OMA.solution : type_of% @OMA.S_mo_402943.main := by
  intro μ p v
  refine ⟨fun _ => v, fun z => v + (z.2 - p) ∘ (· + 1), ?_, ?_, fun h => by simpa using congrFun h (0, p + 1)⟩ <;> exact ⟨by fun_prop, by simp [OMA.S_mo_402943.D]⟩
