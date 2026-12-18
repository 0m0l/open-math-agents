import OMAStatements.S_mo_120027

/-!
# Conjunction split of `mo-120027`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_120027_R1

open OMA.S_mo_120027

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ (n m d : ℕ), 0 < n → 0 < m → FeasibleOutdegree n m d →
      d * (2 * m - 1) < m * n)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ (n m : ℕ), 0 < n → 3 ≤ m → Odd m →
      IsGreatest {d : ℕ | FeasibleOutdegree n m d} (n / 2))

theorem main : H1 → H2 → type_of% @OMA.S_mo_120027.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_120027_R1
