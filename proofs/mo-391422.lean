import OMAStatements.S_mo_391422

-- Term-mode: F is conjugation by a, continuity by fun_prop; the commutation and
-- conjugation identities are closed by simp with mul_assoc and the hypotheses.
theorem OMA.solution : type_of% @OMA.S_mo_391422.main := fun Γ G _ _ _ _ _ H ρ hρ =>
  ⟨fun a => ⟨fun γ => ⟨_, a.2 γ⟩, by fun_prop⟩, fun _ _ => rfl,
   fun f ⟨a, ha⟩ => ⟨⟨a, fun γ => ha γ ▸ (f.1 γ).2⟩, by ext; simp [ha]⟩,
   fun a b => ⟨fun ⟨h, e⟩ => ⟨h, (h * a.1)⁻¹ * b, fun γ => by simp [mul_assoc, mul_inv_eq_iff_eq_mul.1 (Subtype.ext_iff.1 (e γ))], by group⟩,
     fun ⟨h, c, hc, hb⟩ => ⟨h, fun γ => Subtype.ext (by simp [hb, mul_assoc, Commute.left_comm (hc γ)])⟩⟩⟩
