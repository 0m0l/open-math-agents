import OMAStatements.S_oeis_a343772

-- Reduction oeis-a343772.R1 of A343772: Minimal absolute value of negative discriminants of number fields of degree n.
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a343772_R1

open OMA.S_oeis_a343772

/-- The comparisons for degrees congruent to 0 or 1 modulo 4. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n % 4 = 0 ∨ n % 4 = 1) → b n < a n

/-- The comparisons for degrees congruent to 2 or 3 modulo 4. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n % 4 = 2 ∨ n % 4 = 3) → a n < b n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343772.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a343772_R1
