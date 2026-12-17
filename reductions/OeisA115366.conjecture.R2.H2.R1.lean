import OMAReductions.R_OeisA115366_conjecture_R2

-- Reduction OeisA115366.conjecture.R2.H2.R1 of step OeisA115366.conjecture.R2.H2
-- Credit: @green1052

/-!
# A115366: the integer core is four eventual claims

`a n` counts the `k` in `[1, 10^n]` with `k ^ 2 + 3 * k + 1` prime and `π'` is `Nat.primeCounting'`.
The step is the conjunction of four claims that eventually hold together. They are separated here
because they have nothing to do with each other:

* `H1` (elementary): `0 < π'(10 ^ n)`. True for every `n ≥ 1`, so this leaf is a finite check.
* `H2` (upper window, known): `100 * a n ≤ 178 * π'(10 ^ n)`. An upper-bound sieve for the quadratic
  `k ^ 2 + 3 * k + 1` (its singular series is about `3.55`, and the density of primes in the values is
  half of that of the integers up to `10 ^ n`), so this half is a classical sieve upper bound.
* `H3` (lower window, open): `177 * π'(10 ^ n) ≤ 100 * a n`. Needs primes represented by a quadratic in
  the right quantity: Bateman-Horn level.
* `H4` (Cauchy bound, open): the cross-multiplied ratio `a n / π'(10 ^ n)` is Cauchy.

`main` takes the largest of the four thresholds. No hypothesis mentions the target, another
hypothesis or `main`.
-/

namespace OMA.R_OeisA115366_conjecture_R2_H2_R1

open OeisA115366

/-- Elementary half: from some index on, `0 < π'(10 ^ n)`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, 0 < Nat.primeCounting' (10 ^ n)

/-- Upper window: from some index on, `100 * a n ≤ 178 * π'(10 ^ n)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, 100 * OeisA115366.a n ≤ 178 * Nat.primeCounting' (10 ^ n)

/-- Lower window: from some index on, `177 * π'(10 ^ n) ≤ 100 * a n`. -/
def H3 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, 177 * Nat.primeCounting' (10 ^ n) ≤ 100 * OeisA115366.a n

/-- Cauchy bound for the cross-multiplied ratio `a n / π'(10 ^ n)`. -/
def H4 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    (k : ℤ) * |(OeisA115366.a m : ℤ) * Nat.primeCounting' (10 ^ n) -
      (OeisA115366.a n : ℤ) * Nat.primeCounting' (10 ^ m)| ≤
      (Nat.primeCounting' (10 ^ m) : ℤ) * Nat.primeCounting' (10 ^ n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA115366_conjecture_R2.H2 := by
  intro h1 h2 h3 h4 k hk
  obtain ⟨N₁, h₁⟩ := h1 k hk
  obtain ⟨N₂, h₂⟩ := h2 k hk
  obtain ⟨N₃, h₃⟩ := h3 k hk
  obtain ⟨N₄, h₄⟩ := h4 k hk
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun m hm n hn => ?_⟩
  have keys : ∀ x : ℕ, max (max N₁ N₂) (max N₃ N₄) ≤ x → N₁ ≤ x ∧ N₂ ≤ x ∧ N₃ ≤ x ∧ N₄ ≤ x := by
    intro x hx
    have h12 : max N₁ N₂ ≤ x := le_trans (le_max_left _ _) hx
    have h34 : max N₃ N₄ ≤ x := le_trans (le_max_right _ _) hx
    exact ⟨le_trans (le_max_left _ _) h12, le_trans (le_max_right _ _) h12,
      le_trans (le_max_left _ _) h34, le_trans (le_max_right _ _) h34⟩
  obtain ⟨hm1, hm2, hm3, hm4⟩ := keys m hm
  obtain ⟨hn1, hn2, hn3, hn4⟩ := keys n hn
  exact ⟨h₁ m hm1 n hn1, h₃ m hm3 n hn3, h₂ m hm2 n hn2, h₄ m hm4 n hn4⟩

end OMA.R_OeisA115366_conjecture_R2_H2_R1
