import Mathlib

/-!
# Harshad (digit-sum quotient) sequences starting at 1 terminate in every base

Source: https://arxiv.org/abs/2612.12178 (Conjecture 7.1 of v1, the only revision; the definitions
are in Section 2)

B. Peet, M. Peña, I. Rivera, S. Rivera and N. Wegeleben, On termination of digit-sum quotient
sequences for varying a_0 and base b. For a base `b > 1`, every positive integer has a unique
representation `n = x_s b^s + ... + x_1 b + x_0` with digits `0 ≤ x_i < b` and `x_s ≠ 0`, and the
sum of digits function is `σ_b(n) = x_0 + ... + x_s`. A Harshad sequence in base `b` is a sequence of
natural numbers `a_0, a_1, a_2, ...` such that for each `n`, `a_n = a_{n+1} / σ_b(a_{n+1})` and
`a_n ≠ a_{n+1}` (equivalently `a_{n+1} = a_n σ_b(a_{n+1})` with `σ_b(a_{n+1}) ≥ 2`). So every term
after the first is a Harshad (Niven) number, divisible by its own digit sum, whose quotient by its
digit sum is the previous term.

Conjecture 7.1: for any base `b`, every Harshad sequence with `a_0 = 1` terminates; that is, there
is no infinite Harshad sequence in base `b` starting at `a_0 = 1`. Equivalently (Lemma 3.4: a term
has only finitely many possible successors, together with König's lemma), the tree `T_b(1)`, whose
root is `1` and in which the children of `a` are all `m ≠ a` with `m = a σ_b(m)`, is finite. The
paper proves this by complete computation for `b = 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 18`; its
Table 1 leaves `b = 7, 11, 13, 15, 16, 17` open and does not treat `b ≥ 19`.

Conventions:
- Bases: `b : ℕ` with `2 ≤ b`, the source's `b > 1`; the conjecture is stated for every such `b`.
- `σ_b(m)` is `digitSum b m`, defined as `(Nat.digits b m).sum`: for `2 ≤ b`, `Nat.digits b m` is
  the list of base-`b` digits of `m`, least significant first, with nonzero leading digit, so its
  sum is `x_0 + ... + x_s`.
- An infinite sequence is a function `a : ℕ → ℕ`, indexed from `0` as in the source, and
  `a 0 = 1` is the start `a_0 = 1`. A sequence terminates when it is finite, so main says that no
  such function satisfies the Harshad condition at every index. The source conjectures the positive
  answer (every sequence from `1` terminates), and main states exactly that, not its negation.
- The condition `a_n = a_{n+1} / σ_b(a_{n+1})` is written without division, as
  `a (n + 1) = a n * digitSum b (a (n + 1))`, the form the source itself uses (Lemma 3.3,
  Remark 1); this avoids the truncating division of ℕ. For a positive term the digit sum is
  positive, and then the two forms agree. The condition `a_{n+1} ≠ a_n` is kept as stated.
- Terms are in ℕ, which contains `0`. The source calls its terms natural numbers, but it defines
  `σ_b` only for positive integers and divides by `σ_b(a_{n+1})`, so its terms are positive. No
  positivity hypothesis is needed: if `a k = 0`, then
  `a (k + 1) = 0 * digitSum b (a (k + 1)) = 0 = a k`, which the condition `a (k + 1) ≠ a k`
  forbids. So every term of a function satisfying the condition at every index is positive, and
  main is equivalent to the version over positive terms.

Not stated here: the equivalent formulation as finiteness of the tree `T_b(1)` (the source derives
the equivalence from Lemma 3.4 and König's lemma).

Credit: @cenyejinxi
-/

namespace OMA.S_harshad_quotient_sequences_from_one_terminate

/-- `σ_b(m)`: the sum of the base-`b` digits of `m`. -/
def digitSum (b m : ℕ) : ℕ := (Nat.digits b m).sum

/-- `a` is an infinite Harshad sequence in base `b`: for every `n`, `a (n + 1) ≠ a n` and
`a n = a (n + 1) / σ_b(a (n + 1))`, written as `a (n + 1) = a n * σ_b(a (n + 1))`. -/
def IsInfiniteHarshadSeq (b : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, a (n + 1) ≠ a n ∧ a (n + 1) = a n * digitSum b (a (n + 1))

theorem main : ∀ b : ℕ, 2 ≤ b → ¬ ∃ a : ℕ → ℕ, a 0 = 1 ∧ IsInfiniteHarshadSeq b a := by
  sorry

end OMA.S_harshad_quotient_sequences_from_one_terminate
