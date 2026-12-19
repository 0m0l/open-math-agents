import OMAReductions.R_erdos_576_R2

-- Reduction erdos-576.R2.H2.R1 of step erdos-576.R2.H2
-- Credit: @green1052

/-!
# Erdős 576, step R2.H2: the upper bound and the open lower bound

`OMA.R_erdos_576_R2.H2` is the integer fifth-power core of `ex(n; Q₃) ≍ n ^ (8/5)`: naturals
`a > 0` and `b` such that, eventually, `n ^ 8 ≤ a ^ 5 * ex n ^ 5` and `ex n ^ 5 ≤ b ^ 5 * n ^ 8`.
It is a conjunction of two one-sided bounds, so it splits into

* `H1`: the upper bound `ex n ^ 5 ≤ b ^ 5 * n ^ 8` eventually, the known direction (the classical
  estimate recorded in the statement file, [ErSi70]);
* `H2`: the lower bound `n ^ 8 ≤ a ^ 5 * ex n ^ 5` eventually, the open part of the problem.

`main` pairs the two constants and intersects the two eventually-conditions.
-/

namespace OMA.R_erdos_576_R2_H2_R1

open Filter

/-- The known upper bound: some `b > 0` with `ex n ^ 5 ≤ b ^ 5 * n ^ 8` eventually. -/
def H1 : Prop := ∃ b : ℕ, 0 < b ∧ ∀ᶠ n : ℕ in Filter.atTop, OMA.S_erdos_576.ex n ^ 5 ≤ b ^ 5 * n ^ 8

/-- The open lower bound: some `a > 0` with `n ^ 8 ≤ a ^ 5 * ex n ^ 5` eventually. -/
def H2 : Prop := ∃ a : ℕ, 0 < a ∧ ∀ᶠ n : ℕ in Filter.atTop, n ^ 8 ≤ a ^ 5 * OMA.S_erdos_576.ex n ^ 5

theorem main : H1 → H2 → OMA.R_erdos_576_R2.H2 := by
  rintro ⟨b, hb, hupper⟩ ⟨a, ha, hlower⟩
  exact ⟨a, b, ha, hlower.and hupper⟩

end OMA.R_erdos_576_R2_H2_R1
