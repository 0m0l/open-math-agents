import OMAStatements.S_mo_285482
open OMA.S_mo_285482
-- Same Cramer point; every goal is split into coordinates and closed by simp plus grind (whose ring solver
-- does the linear combinations and the division by the nonzero minor).
theorem OMA.solution : type_of% @OMA.S_mo_285482.main := by
  refine ⟨⟨![1,0,0], ![0,1,0], by simp [minor]⟩, fun a b h => ⟨(a 1*b 2-a 2*b 1)/minor a b, (a 2*b 0-a 0*b 2)/minor a b, fun x hx => ⟨fun _ => ⟨x 2, fun h2 => hx ?_, ?_⟩, fun ⟨t, ht, e⟩ => ⟨0, .inl ?_⟩⟩⟩⟩ <;> (try subst e) <;> (try ext i; fin_cases i) <;> simp [form, minor, bad] at * <;> grind
