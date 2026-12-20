import OMAStatements.S_mo_375795

open OMA.S_mo_375795

theorem OMA.solution : type_of% @OMA.S_mo_375795.main := by
  have positive (x y z : Bool) :
      2 ≤ x.toNat + y.toNat + z.toNat ↔
        (x || y) = true ∧ (x || z) = true ∧ (y || z) = true := by
    cases x <;> cases y <;> cases z <;> decide
  have negative (x y z : Bool) :
      x.toNat + y.toNat + z.toNat ≤ 1 ↔
        (!x || !y) = true ∧ (!x || !z) = true ∧ (!y || !z) = true := by
    cases x <;> cases y <;> cases z <;> decide
  intro V M W
  apply exists_congr
  intro b
  simp only [feasible, cnf, blackCount, positive, negative]
