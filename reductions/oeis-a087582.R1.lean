import OMAStatements.S_oeis_a087582

namespace OMA.R_oeis_a087582_R1

open OMA.S_oeis_a087582

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ p : ℕ, a m < p ∧ p.Prime ∧ IsPalindrome10 (p - a m) ∧ (p - a m) ∉ diffs (seqList m))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ d : ℕ, Even d → IsPalindrome10 d → ∃ m : ℕ, 1 ≤ m ∧ a (m + 1) - a m = d)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087582.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a087582_R1
