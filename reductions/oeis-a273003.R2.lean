import OMAStatements.S_oeis_a273003

/-!
# A273003: the descending-digit Fibonacci numbers, split by the parity of the index

The finite range n <= 355 is checked inside this file. The two hypotheses are the
even-index and the odd-index tails of the remaining claim, which need different
arguments (doubling identities for F(2k), addition identities for F(2k+1)).
-/

namespace OMA.R_oeis_a273003_R2

open OMA.S_oeis_a273003

/-- No Fibonacci number of even index above 355 has its decimal digits in descending order. -/
def H1 : Prop :=
  ∀ n : ℕ, 355 < n → Even n → ¬ IsDescendingDigits (Nat.fib n)

/-- No Fibonacci number of odd index above 355 has its decimal digits in descending order. -/
def H2 : Prop :=
  ∀ n : ℕ, 355 < n → Odd n → ¬ IsDescendingDigits (Nat.fib n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273003.main := by
  intro h1 h2
  constructor
  · refine ⟨16, ?_, ?_⟩
    · decide
    · simp only [IsDescendingDigits]
      decide
  · intro y hy
    obtain ⟨n, rfl, hd⟩ := hy
    have hfin : ∀ m ≤ 355, IsDescendingDigits (Nat.fib m) → Nat.fib m ≤ 987 := by
      intro m hm
      simp only [IsDescendingDigits, Nat.fib_eq_fastFib]
      interval_cases m <;> decide
    by_cases hm : n ≤ 355
    · exact hfin n hm hd
    · have hm' : 355 < n := not_le.mp hm
      rcases Nat.even_or_odd n with he | ho
      · exact absurd hd (h1 n hm' he)
      · exact absurd hd (h2 n hm' ho)

end OMA.R_oeis_a273003_R2
