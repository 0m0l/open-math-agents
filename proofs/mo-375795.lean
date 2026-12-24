import OMAStatements.S_mo_375795

-- Problem: mo-375795
-- Upstream: formal-conjectures statements/mo-375795.lean (declaration OMA.S_mo_375795.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. per triple, at least two black <-> pairwise ORs and at most one black <-> pairwise NANDs (finite check on Bool).
-/

theorem OMA.solution : type_of% @OMA.S_mo_375795.main := by
  intro V M W
  have k1 : ∀ x y z : Bool, 2 ≤ x.toNat + y.toNat + z.toNat ↔
      ((x || y) = true ∧ (x || z) = true ∧ (y || z) = true) := by decide
  have k2 : ∀ x y z : Bool, x.toNat + y.toNat + z.toNat ≤ 1 ↔
      ((!x || !y) = true ∧ (!x || !z) = true ∧ (!y || !z) = true) := by decide
  simp only [OMA.S_mo_375795.feasible, OMA.S_mo_375795.cnf, OMA.S_mo_375795.blackCount, k1, k2]
