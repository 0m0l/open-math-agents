import OMAReductions.R_OeisA71532_conjecture2_R1

-- Reduction OeisA71532.conjecture2.R1.H2.R1 of step OeisA71532.conjecture2.R1.H2
-- Credit: @green1052

/-!
# A071532 (conjecture 2): the integer core splits into positivity and growth

The step is the conjunction of two independent eventual claims about `a n = - ∑ (-1) ^ ⌊(3/2)^k⌋`
(the signed count of odd digits in the parity sequence of `(3/2)^k`).

* `H1` (positivity): `a n > 0` for all large `n`. The original question of the source, whether
  `a n > 0` for `n > 2`, is false (`a 331523 = -1`), so this half asks that the negative values
  stop at some point. Nothing is known: the sign pattern of the parity sequence is the
  Mahler type problem behind the sequence.
* `H2` (growth): `(n : ℤ) < (a n) ^ 2` for all large `n`, with no sign condition. With `H1` this is
  `a n > √n` (the bridge `OMA.R_OeisA71532_conjecture2_R1.H1`), while alone it only says that `a n`
  leaves the window `[-√n, √n]`.

Neither hypothesis mentions the target, the other one or `main`; `main` takes the larger of the two
thresholds.
-/

namespace OMA.R_OeisA71532_conjecture2_R1_H2_R1

/-- Eventual positivity: from some index on, `a n > 0`. -/
def H1 : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < OeisA71532.a n

/-- Eventual growth: from some index on, `n < a n ^ 2`. -/
def H2 : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℤ) < OeisA71532.a n ^ 2

theorem main : H1 → H2 → OMA.R_OeisA71532_conjecture2_R1.H2 := by
  rintro ⟨N₁, h1⟩ ⟨N₂, h2⟩
  refine ⟨max N₁ N₂, fun n hn => ⟨h1 n (le_trans (le_max_left _ _) hn), h2 n (le_trans (le_max_right _ _) hn)⟩⟩

end OMA.R_OeisA71532_conjecture2_R1_H2_R1
