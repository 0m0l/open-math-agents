import OMAStatements.S_mo_235757

-- Shift identity s via field_simp, then each part is one simp/norm_num call using s as a pre-rewrite.
open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_235757.main := fun h hh => by
  have s (u : ℂ) : exp (h * (u + 2 * Real.pi * I / (2 * h))) = -exp (h * u) := by
    field_simp [mul_add, show h ≠ 0 by simpa using hh 0]; simp [exp_add]
  refine ⟨by ring, s, fun _ _ _ u => by simp [add_right_comm u, s], fun r _ S t => ⟨fun m u hm => by simpa [↓s, mul_sub, mul_add, exp_sub, exp_add] using t m u hm, ?_⟩⟩
  have := t 2 (-2) two_pos
  norm_num [↓s, ↓← exp_int_mul, mul_comm h] at this ⊢
  exact this
