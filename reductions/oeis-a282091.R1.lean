import OMAStatements.S_oeis_a282091

namespace OMA.R_oeis_a282091_R1

open OMA.S_oeis_a282091

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < a n)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, ∃ x y z w : ℕ, x ≤ y ∧ y ≤ z ∧ (∃ c : ℤ, (x : ℤ) + (y : ℤ) - (z : ℤ) = c ^ 3) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282091.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a282091_R1
