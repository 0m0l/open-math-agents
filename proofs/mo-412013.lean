import OMAStatements.S_mo_412013

open OMA.S_mo_412013

-- c = S(e,...,e) for a unit vector e; for x ≠ 0 move e to x/‖x‖ and use homogeneity S.map_smul_univ in one simpa.
theorem OMA.solution : type_of% @OMA.S_mo_412013.main := fun G _ ρ h S _ inv => by
  obtain ⟨e, he⟩ := exists_norm_eq V one_pos.le
  use S fun _ => e
  intro x
  obtain rfl | hx := eq_or_ne x 0
  · simp; exact S.map_zero
  obtain ⟨g, hg⟩ := h e (‖x‖⁻¹ • x) he (by simp [norm_smul, hx])
  simpa [smul_smul, hx, ← pow_mul, mul_comm, hg ▸ inv g fun _ => e] using S.map_smul_univ (fun _ => ‖x‖) (fun _ => ‖x‖⁻¹ • x)
