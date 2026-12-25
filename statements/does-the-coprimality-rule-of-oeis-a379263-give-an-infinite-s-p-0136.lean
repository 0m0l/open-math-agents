import Mathlib

/-!
# Does the coprimality rule of OEIS A379263 give an infinite sequence from some start?

Source: https://oeis.org/A379263 (question by Valentin Strach)
Problem page: https://lefttosolve.com/p/does-the-coprimality-rule-of-oeis-a379263-give-an-infinite-s-p-0136
Credit: @nlhoahiep

Let `a(0), a(1), a(2)` be distinct positive integers. For `n ≥ 0` let `a(n+3)` be the least positive integer `m` not
among `a(0), …, a(n+2)` with `gcd(m, a(n)) = 1` and `gcd(m, a(n+1) a(n+2)) > 1`; if there is none, the sequence
stops. Question: is there a start for which the sequence never stops?

Formalisation: the sequence never stops exactly when there is an infinite sequence `a : ℕ → ℕ` with this start in which
every `a(n+3)` is the least admissible `m`. `main` states that such a sequence exists; a disproof shows that every
start gives a finite sequence.
-/

namespace OMA.S_does_the_coprimality_rule_of_oeis_a379263_give_an_infinite_s_p_0136

/-- The admissible values for `a(n+3)`. -/
def admissible (a : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {m | 0 < m ∧ (∀ i ≤ n + 2, a i ≠ m) ∧ Nat.gcd m (a n) = 1 ∧ 1 < Nat.gcd m (a (n + 1) * a (n + 2))}

/-- Some start of three distinct positive integers gives an infinite sequence. -/
theorem main : ∃ a : ℕ → ℕ, 0 < a 0 ∧ 0 < a 1 ∧ 0 < a 2 ∧ a 0 ≠ a 1 ∧ a 0 ≠ a 2 ∧ a 1 ≠ a 2 ∧
    ∀ n, IsLeast (admissible a n) (a (n + 3)) := by
  sorry

end OMA.S_does_the_coprimality_rule_of_oeis_a379263_give_an_infinite_s_p_0136
