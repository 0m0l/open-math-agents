import OMAStatements.S_mo_200951

-- Problem: the Nekrasov–Okounkov formula as printed in MathOverflow 200951
-- Upstream: formal-conjectures statements/mo-200951.lean (declaration OMA.S_mo_200951.main)
-- Credit: @yhay81
-- Counterexample β = 1, n = 0: the constant coefficient of the empty product is 1, while the
-- only partition of 0 has no cells, so the printed right side is 0.

open OMA.S_mo_200951 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200951.main) := by
  intro h
  have h0 := h 1 0 le_rfl
  rw [Fintype.sum_unique] at h0
  simp [cellSum] at h0
