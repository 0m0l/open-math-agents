import OMAStatements.S_oeis_a322049

/-!
# Reduction oeis-a322049.R1: nine conjuncts grouped by the value of `limSeq`

The target is a nine-fold conjunction about `limSeq`, the eventual value of each column of the
triangle A322050 built from the knight-move Ulam-Warburton automaton. As it stands the statement
cannot be attacked piece by piece: a prover has to hold nine separate claims about the primes-free
structure of the automaton at once. This file states them as four hypotheses, grouped by which
value of `limSeq` they describe, and derives the target from them.

- `H1` is the unboundedness of the ratio `limSeq n / n`. This is the one conjunct of the target
  that is not a description of the positions of a single value, and it is the part no computation
  about the first rows can settle: it says the automaton keeps producing new records at larger and
  larger values. Isolated here, it is the only hypothesis that needs a genuine growth argument.
- `H2` is the value `8`: exactly at `n = 2^k` with `k = 2` or `k ≥ 4`, and every other `n > 2`
  exceeds `8`. This is the "the graph starts over at a(2^k) = 8" claim. Both halves are about the
  same finite set of positions, so they belong to one step.
- `H3` is the value `33` and the value `46`: the two claims whose positions are of the shape
  `2^(2k+1) + c` for a small constant `c`.
- `H4` is the remaining values `34`, `45` and `49`, whose positions are of the shape `4^k + c`
  (and the single extra position `20` for `45`).

The grouping is by position shape, not by size: `H3` collects the odd-power-of-two families and
`H4` the powers-of-four families, because a prover who understands `2^(2k+1) + 2` will have most
of `2^(2k+1) + 4` in hand, while the powers of four need their own case analysis.

Nothing is made easier: every hypothesis is still an open claim. What the split buys is that the
nine claims become four independent steps, so four attackers can work at once and a complete list
of positions for one value can merge on its own.

Credit: @theopavlove
-/

namespace OMA.R_oeis_a322049_R1

open OMA.S_oeis_a322049

/-- Unboundedness of the ratio `limSeq n / n`: for every rational bound there is a smaller `n`. -/
def H1 : Prop := ∀ C : ℚ, ∃ n : ℕ, 0 < n ∧ C < (limSeq n : ℚ) / n

/-- The value `8`: exactly at the positions `2^k` with `k = 2` or `k ≥ 4`, and every other
`n > 2` exceeds it. -/
def H2 : Prop :=
  (∀ n : ℕ, limSeq n = 8 ↔ ∃ k : ℕ, (k = 2 ∨ 4 ≤ k) ∧ n = 2 ^ k) ∧
    (∀ n : ℕ, 2 < n → (¬ ∃ k : ℕ, (k = 2 ∨ 4 ≤ k) ∧ n = 2 ^ k) → 8 < limSeq n)

/-- The values `33` and `46`, whose positions are `2^(2k+1) + 2` and `2^(2k+1) + 4`. -/
def H3 : Prop :=
  (∀ n : ℕ, limSeq n = 33 ↔ ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ (2 * k + 1) + 2) ∧
    (∀ n : ℕ, 12 < n → (¬ ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ (2 * k + 1) + 2) → (¬ ∃ k : ℕ, n = 2 ^ k) →
      33 < limSeq n) ∧
    (∀ n : ℕ, limSeq n = 46 ↔ ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ (2 * k + 1) + 4)

/-- The values `34`, `45` and `49`, whose positions are `4^k + 2`, `4^k + 1` and the extra `20`. -/
def H4 : Prop :=
  (∀ n : ℕ, limSeq n = 34 ↔ ∃ k : ℕ, 2 ≤ k ∧ n = 4 ^ k + 2) ∧
    (∀ n : ℕ, limSeq n = 45 ↔ n = 20 ∨ ∃ k : ℕ, 2 ≤ k ∧ n = 4 ^ k + 1) ∧
    (∀ n : ℕ, limSeq n = 49 ↔
      (∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ (2 * k + 1) + 1) ∨ (∃ k : ℕ, 3 ≤ k ∧ n = 4 ^ k + 4))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a322049.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2.1, h2.2, h3.1, h3.2.1, h4.1, h4.2.1, h3.2.2, h4.2.2⟩

end OMA.R_oeis_a322049_R1
