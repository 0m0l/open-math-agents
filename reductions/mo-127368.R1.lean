import OMAStatements.S_mo_127368

/-!
# Conjunction split of `mo-127368`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_127368_R1

open OMA.S_mo_127368

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∏' p : Nat.Primes, (1 + 1 / ((p : ℝ) ^ 2 * ((p : ℝ) ^ 2 + 1)))) = 21 / (2 * Real.pi ^ 2)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∏' p : Nat.Primes, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) =
      315 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / (2 * Real.pi ^ 4)

theorem main : H1 → H2 → type_of% @OMA.S_mo_127368.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_127368_R1
