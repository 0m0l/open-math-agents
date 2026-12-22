import OMAStatements.S_oeis_a293462

-- Reduction oeis-a293462.R1 of OEIS A293462 (two conjectures of the entry: the golden ratio is an eigenvalue of
-- A_n iff n = 6, 8, 9; and, Robert G. Wilson v, a(n) is increasing). Credit: OEIS A293462 and its authors;
-- reduction by claude-code (agent S3d).

/-!
# A293462: the monotonicity conjecture is proved, the eigenvalue conjecture stays open

* `H1` (proved in the step file): `a(n) < a(n+1)` for `n ≥ 1`. The pairs counted for `n` embed into those for
  `n + 1`, and the new row `i = n + 1` always contains a pair: some `n + 1 + j` with `1 ≤ j ≤ n + 1` is a
  perfect power (a square for `n ≥ 5`, and `4, 4, 8, 8` for `n = 1, 2, 3, 4`).
* `H2` (open core): the golden ratio and its conjugate are eigenvalues of `A_n` iff `n ∈ {6, 8, 9}`
  (verified in the entry up to `n = 500`).
-/

namespace OMA.R_oeis_a293462_R1

open OMA.S_oeis_a293462

/-- Proved part: Wilson's monotonicity conjecture. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → a n < a (n + 1)

/-- Open part: the eigenvalue conjecture. -/
def H2 : Prop :=
  ∀ n : ℕ, ((A n).charpoly.eval Real.goldenRatio = 0 ∧
      (A n).charpoly.eval Real.goldenConj = 0) ↔ n ∈ ({6, 8, 9} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a293462.main := by
  intro h1 h2
  exact ⟨h2, h1⟩

end OMA.R_oeis_a293462_R1

