import OMAStatements.S_erdos_112

/-!
# Conjunction split of `erdos-112`

The target `main` is a conjunction of 3 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_erdos_112_R1

open OMA.S_erdos_112

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → Forces n m (k n m))

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ n m : ℕ, 2 ≤ n → 1 ≤ m →
      (2 * n - 3) * k n m ≤ 2 ^ (m - 1) * (n - 1) ^ m + n - 2)

/-- The third conjunct of `main`. -/
def H3 : Prop :=
  (∀ n : ℕ, 1 ≤ n → k n 3 ≤ n ^ 2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_112.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_erdos_112_R1
