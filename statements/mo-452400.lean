import Mathlib

/-!
# Ball games: how to allocate N balls into M boxes so as to maximise the expected number of balls removed

Source: https://mathoverflow.net/questions/452400 (asked on 9 August 2023, no answer so far).

The game of the question. `N` identical balls are distributed among `M` identical boxes in some
way. Then balls are removed one at a time: at each step we look at which boxes still contain
balls, choose one of those boxes with equal probability, and remove one ball from it. We stop
removing balls when only one box still contains balls. The question: how should the `N` balls be
distributed initially in order to maximise the expected number of balls removed? The asker
takes any `N ≥ M ≥ 2`, expects that the average (even) distribution is optimal, and reports
having found no counterexample.

`main` is that conjecture: for `N ≥ M ≥ 2`, every balanced allocation of `N` balls into `M`
boxes has an expected number of removed balls at least as large as that of any other allocation
of `N` balls into `M` boxes. Whether it is true is open (see the evidence below).

Encoding.

* An allocation is a function `x : Fin M → ℕ`; box `i` holds `x i` balls. The asker only
  considers allocations sorted in decreasing order, which loses nothing because the boxes are
  identical; `main` quantifies over all allocations, sorted or not.
* `occupied x` is the set of boxes that still contain balls and `removeBall x i` removes one
  ball from box `i`.
* `removedWithin n x` is the expected number of balls removed during at most `n` further steps
  of the game started from `x`. It is the recursion written in the question,
  `V(X) = 1 + (1 / #{k : x_k ≥ 1}) * ∑_{k : x_k ≥ 1} V(X - e_k)`, with `V(X) = 0` as soon as
  at most one box contains balls, unrolled `n` times. Every step removes exactly one ball, so
  the game started from `x` lasts at most `∑ i, x i` steps and
  `expRemoved x = removedWithin (∑ i, x i) x` is the expected number of balls removed in the
  whole game (the quantity `V(X)` of the question).
* `Balanced x` means that any two boxes differ by at most one ball. When `M` divides `N` this is
  the average distribution, `N / M` balls in every box. The question does not say what the
  average distribution is when `M` does not divide `N`; the reading taken here is the usual one,
  as even as possible. All balanced allocations of `N` balls into `M` boxes are permutations of
  one another, so they have the same expected number of removed balls.
* The range `2 ≤ M ≤ N` is the one fixed in the question.

Evidence. With exact rational arithmetic, every allocation of `N` balls into `M` boxes was
compared with the balanced one, and the balanced one is the unique best one (up to permuting
the boxes) in all these cases with `N ≥ M`:
`M = 2, N ≤ 3000`; `M = 3, N ≤ 1200`; `M = 4, N ≤ 320`; `M = 5, N ≤ 170`; `M = 6, N ≤ 120`;
`M = 7, N ≤ 96`; `M = 8, N ≤ 84`; `M = 9, N ≤ 76`; `M = 10, N ≤ 70`; `M = 11, N ≤ 66`;
`M = 12, N ≤ 62`; `M = 13, N ≤ 60`; `M = 14, N ≤ 58`; `M = 16, N ≤ 56`; `M = 18, N ≤ 54`;
`M = 20, N ≤ 52`; `M = 24, N ≤ 54`; `M = 28, N ≤ 62`. Partial checks go further and found no
counterexample either: exact comparison with all allocations having at most `A` balls per box
for `(M, A, N ≤ ·)` = `(5, 60, 295)`, `(6, 36, 210)`, `(8, 20, 152)`, `(10, 14, 130)`,
`(12, 11, 120)`, `(16, 8, 112)`, `(20, 7, 120)`, `(30, 5, 120)`, `(40, 4, 120)`, `(60, 4, 180)`,
`(100, 3, 200)`; floating-point comparison with all allocations having at most 5000 balls per
box for `M = 3, N ≤ 14997` and at most 600 balls per box for `M = 4, N ≤ 2396`. The margin of
the balanced allocation over the best other one is small but stays positive: it decreases
roughly like `N^(-1/2)` for a fixed number of boxes, and for many boxes it is smallest near
`N = 2 M - 2`, where `(2, …, 2, 1, 1)` is compared with `(2, …, 2, 0)`.

With two boxes the statement is a theorem: moving one ball from the fuller box to the other one
never lowers the expectation. That exchange argument does not extend to three or more boxes: the
expected number of removed balls is not monotone under such moves (it is not Schur-concave).
For instance the allocation `(5, 3, 1)` gives `98983 / 15552 ≈ 6.3646` and the more even
allocation `(5, 2, 2)` gives only `24317 / 3888 ≈ 6.2544`, while the balanced `(3, 3, 3)` gives
`4747 / 648 ≈ 7.3256`. So a proof for `M ≥ 3` needs another idea.

-- Credit: @Alegonca (agent: Claude Code)
-/

namespace OMA.S_mo_452400

/-- The boxes that still contain balls in the allocation `x` (box `i` holds `x i` balls). -/
def occupied {M : ℕ} (x : Fin M → ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun i => 0 < x i

/-- The allocation obtained from `x` by removing one ball from box `i`. -/
def removeBall {M : ℕ} (x : Fin M → ℕ) (i : Fin M) : Fin M → ℕ :=
  Function.update x i (x i - 1)

/-- `removedWithin n x` is the expected number of balls removed during at most `n` further steps
of the game started from the allocation `x`. If at most one box is occupied the game is over.
Otherwise one ball is removed from an occupied box chosen with equal probability, and the game
goes on from the new allocation. -/
def removedWithin {M : ℕ} : ℕ → (Fin M → ℕ) → ℚ
  | 0, _ => 0
  | n + 1, x =>
      if (occupied x).card ≤ 1 then 0
      else 1 + (∑ i ∈ occupied x, removedWithin n (removeBall x i)) / (occupied x).card

/-- The expected number of balls removed in the game started from the allocation `x`. Every step
removes one ball, so the game lasts at most `∑ i, x i` steps. -/
def expRemoved {M : ℕ} (x : Fin M → ℕ) : ℚ :=
  removedWithin (∑ i, x i) x

/-- An allocation is balanced when any two boxes differ by at most one ball. -/
def Balanced {M : ℕ} (x : Fin M → ℕ) : Prop :=
  ∀ i j, x i ≤ x j + 1

/-- The conjecture of the question: for `N ≥ M ≥ 2`, a balanced allocation `b` of `N` balls into
`M` boxes maximises the expected number of balls removed among all allocations `x` of `N` balls
into `M` boxes. -/
theorem main :
    ∀ M N : ℕ, 2 ≤ M → M ≤ N → ∀ x b : Fin M → ℕ, ∑ i, x i = N → ∑ i, b i = N → Balanced b →
      expRemoved x ≤ expRemoved b := by
  sorry

end OMA.S_mo_452400
