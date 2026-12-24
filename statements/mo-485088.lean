import Mathlib

namespace OMA.S_mo_485088

/-- The Burnside group `B(d, n)`: the quotient of the free group on `d` generators
by the normal closure of all `n`-th powers. -/
abbrev BurnsideGroup (d n : ℕ) :=
  FreeGroup (Fin d) ⧸ Subgroup.normalClosure {g : FreeGroup (Fin d) | ∃ x, g = x ^ n}

/-- The solvable Burnside group `B(d, n, m)`: the quotient of `B(d, n)`
by its `m`-th derived subgroup. -/
abbrev SolvableBurnsideGroup (d n m : ℕ) :=
  BurnsideGroup d n ⧸ derivedSeries (BurnsideGroup d n) m

/-- For the simplest nontrivial cases `n = 2` and `n = 3`, the rank-2 metabelian
Burnside groups `B(2, 2, 2)` and `B(2, 3, 2)` have orders `4` and `27`, respectively. -/
theorem main :
    Nat.card (SolvableBurnsideGroup 2 2 2) = 4 ∧
    Nat.card (SolvableBurnsideGroup 2 3 2) = 27 := by
  sorry

end OMA.S_mo_485088
