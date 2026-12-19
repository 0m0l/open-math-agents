import OMAStatements.S_oeis_a351228

-- Reduction oeis-a351228.R1 of A351228: Numbers k for which A003415(k) >= A276086(k) — equality only at k = 6
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is a single universal equivalence with one exceptional value. The two halves need
-- different arguments, so they are separated here: below 100 the equivalence is a finite
-- verification on the two computable functions, above 100 it is the open statement that the two
-- functions never agree.

namespace OMA.R_oeis_a351228_R1

open OMA.S_oeis_a351228

/-- Finite verification: among the first 100 values the arithmetic derivative and the primorial
base exp-function agree only at `k = 6`. -/
def H1 : Prop := ∀ k : ℕ, k ≤ 100 → (ad k = A276086 k ↔ k = 6)

/-- The tail: above 100 the two functions never agree. -/
def H2 : Prop := ∀ k : ℕ, 100 < k → ad k ≠ A276086 k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351228.main := by
  intro h1 h2 k
  by_cases hk : k ≤ 100
  · exact h1 k hk
  · have hk' : 100 < k := by omega
    have hne : k ≠ 6 := by omega
    exact ⟨fun he => absurd he (h2 k hk'), fun h6 => absurd h6 hne⟩

end OMA.R_oeis_a351228_R1
