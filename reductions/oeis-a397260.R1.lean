import OMAStatements.S_oeis_a397260

/-!
# Reduction of OEIS A397260

The target is a **five-fold conjunction** of independent "this family is a record" claims:

  `(∀ k, IsRecord (8·10^k − 2)) ∧ (∀ k, IsRecord (16·10^k − 4)) ∧ (∀ k, 1 ≤ k → IsRecord (10^k − 4))
     ∧ (∀ k, 1 ≤ k → IsRecord (6·10^k − 12)) ∧ (∀ k, 4 < k → IsRecord (10^k − 2))`

Each conjunct asserts that a *different* exponential family consists of records. Establishing records for one family
gives no information about another (the numbers are disjoint families and the record property is a global comparison
against all smaller integers), so the five claims are independent. Splitting them yields four separately attackable
statements — with the first two combined, since they share the same unguarded form — and `main` regroups them.
-/

namespace OMA.R_oeis_a397260_R1

open OMA.S_oeis_a397260

/-- The two unguarded families. -/
def H1 : Prop := (∀ k : ℕ, IsRecord (8 * 10 ^ k - 2)) ∧ (∀ k : ℕ, IsRecord (16 * 10 ^ k - 4))

/-- The `10^k − 4` family. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → IsRecord (10 ^ k - 4)

/-- The `6·10^k − 12` family. -/
def H3 : Prop := ∀ k : ℕ, 1 ≤ k → IsRecord (6 * 10 ^ k - 12)

/-- The `10^k − 2` family, guarded by `4 < k`. -/
def H4 : Prop := ∀ k : ℕ, 4 < k → IsRecord (10 ^ k - 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a397260.main := by
  intro h1 h2 h3 h4
  obtain ⟨p1, p2⟩ := h1
  exact ⟨p1, p2, h2, h3, h4⟩

end OMA.R_oeis_a397260_R1
