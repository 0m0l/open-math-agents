import OMAStatements.S_mo_376722

/-!
Source: https://mathoverflow.net/questions/376722
Credit: @Kay0k1

Faithful flatness issue in the completion question: at any prime, localization detects vanishing of a finitely generated module exactly when a single element outside the prime annihilates it. Finite generating family formulation; no general equivariant K-theory claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_376722.main := by
  intro R M _ _ _ P hp s
  classical
  constructor
  · induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨1, hp.one_notMem, by simp⟩
    | @insert x s _ ih =>
      intro h
      obtain ⟨a, ha, ax⟩ := h x (by simp)
      obtain ⟨b, hb, bs⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
      refine ⟨a*b, fun e => (hp.mem_or_mem e).elim ha hb, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [mul_comm, mul_smul, ax, smul_zero]
      · rw [mul_smul, bs y hy, smul_zero]
  · rintro ⟨a, ha, h⟩ x hx
    exact ⟨a, ha, h x hx⟩
