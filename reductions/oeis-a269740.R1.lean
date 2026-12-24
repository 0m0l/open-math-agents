import OMAStatements.S_oeis_a269740

/-!
Formalize the equivalence to Polignac's conjecture credited to Chai Wah Wu
in the source. At each occurrence of a gap d the greedy rule takes the
smallest remaining integer in the corresponding digit-sum class. The
first gap from zero contributes a single extra occurrence of 2.
-/

namespace OMA.R_oeis_a269740_R1
open OMA.S_oeis_a269740

/-- Each positive digit sum has infinitely many representatives. -/
def H1 : Prop := ∀ d : ℕ, 0 < d → Set.Infinite {m : ℕ | 0 < m ∧ digitSum m = d}

/-- Both implications, including necessity of all the even gaps. -/
def H2 : Prop := (∀ d : ℕ, 0 < d → Set.Infinite {m : ℕ | 0 < m ∧ digitSum m = d}) →
    ((∀ d : ℕ, 0 < d → Even d → Set.Infinite {n : ℕ | p (n + 1) - p n = d}) ↔
    (∃ f : ℕ → ℕ, (∀ k : ℕ, 1 ≤ k → 1 ≤ f k ∧ a (f k) = evenDigitSum k) ∧
      Set.BijOn f {k : ℕ | 1 ≤ k} {n : ℕ | 1 ≤ n ∧ n ≠ 2}))

/-- Polignac's conjecture in terms of consecutive primes.
The single artificial gap before the first prime does not affect infinitude. -/
def H3 : Prop := ∀ d : ℕ, 0 < d → Even d → Set.Infinite {n : ℕ | p (n + 1) - p n = d}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a269740.main := by
  intro digits iffGap gaps
  exact (iffGap digits).mp gaps

end OMA.R_oeis_a269740_R1
