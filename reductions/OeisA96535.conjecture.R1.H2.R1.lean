import OMAReductions.R_OeisA96535_conjecture_R1

-- Reduction OeisA96535.conjecture.R1.H2.R1 of step OeisA96535.conjecture.R1.H2
-- Credit: @green1052

/-!
# A096535: infinitely often = at least once + recurrence

The recurrence is `a 0 = a 1 = 1`, `a (n + 2) = (a (n + 1) + a n) % (n + 2)`; the step is the open
tail of the conjecture that every value recurs after every index: for `k > 20` or `N > 20000`
there is `i > N` with `a i = k`.

Saying that a value recurs infinitely often has two independent ingredients, and they are separated
here.

* `H1` (coverage, open): every value `k > 20` is taken at least once. Nothing is known: the
  recurrence produces a pseudo-random residue below the index, and the value `0` occurs only `9`
  times in the first two million terms, so even the frequency of a single value is not understood.
* `H2` (recurrence, open): in the tail range, a value that is taken once is taken after every
  index. This is the purely recursive part of the claim: no coverage, only return.
* `H3` (finite): every `k ≤ 20` is taken at least once. A check of the first `466` terms: the
  first occurrences of `0, …, 20` are at indices `2, 3, 5, 6, 465, 7, 16, 208, 37, 17, 11, 58,
  40, 35, 84, 18, 45, 29, 395, 30, 68`.

`main` combines them: for `k > 20` the value is covered by `H1` and returns by `H2`; for `k ≤ 20`
and `N > 20000` the value is covered by `H3` and returns by `H2`. No hypothesis mentions the
target, another hypothesis or `main`.
-/

namespace OMA.R_OeisA96535_conjecture_R1_H2_R1

/-- Coverage: every value above `20` is taken at least once. -/
def H1 : Prop := ∀ k : ℕ, 20 < k → ∃ i : ℕ, OeisA96535.a i = k

/-- Recurrence: in the tail range, a value that is taken once is taken after every index. -/
def H2 : Prop :=
  ∀ k N : ℕ, (20 < k ∨ 20000 < N) → (∃ i : ℕ, OeisA96535.a i = k) → ∃ i : ℕ, N < i ∧ OeisA96535.a i = k

/-- Finite check: every `k ≤ 20` is taken at least once. -/
def H3 : Prop := ∀ k : ℕ, k ≤ 20 → ∃ i : ℕ, OeisA96535.a i = k

theorem main : H1 → H2 → H3 → OMA.R_OeisA96535_conjecture_R1.H2 := by
  intro h1 h2 h3 k N hkN
  by_cases hk : 20 < k
  · exact h2 k N (Or.inl hk) (h1 k hk)
  · exact h2 k N hkN (h3 k (Nat.not_lt.mp hk))

end OMA.R_OeisA96535_conjecture_R1_H2_R1
