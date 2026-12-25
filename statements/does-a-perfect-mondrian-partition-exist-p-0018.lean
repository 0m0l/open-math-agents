import Mathlib

/-!
# Does a perfect Mondrian partition exist?

Source: https://math.stackexchange.com/questions/5147870/does-a-perfect-mondrian-partition-exist (Ed Pegg Jr,
R. Nandakumar)
Problem page: https://lefttosolve.com/p/does-a-perfect-mondrian-partition-exist-p-0018
Credit: @nlhoahiep

Partition the `n × n` square into `r ≥ 2` rectangles with integer side lengths, no two of them congruent. The defect
is the area of the largest rectangle minus that of the smallest, and `M(n)` the least defect. Question: is there an
`n` with a perfect Mondrian partition, `M(n) = 0`, that is a partition into pairwise non-congruent rectangles of equal
area?

Formalisation: a rectangle is `(x, y, w, h)`, covering the unit cells `(i, j)` with `x ≤ i < x + w` and
`y ≤ j < y + h`, `w, h ≥ 1`. A partition of the square covers every cell of `[0, n)²` exactly once and stays inside
it. Two rectangles are congruent when their side lengths agree up to order. `main` states that a perfect partition
exists; a disproof shows `M(n) > 0` for every `n`.
-/

namespace OMA.S_does_a_perfect_mondrian_partition_exist_p_0018

/-- The cell `(i, j)` lies in the rectangle `(x, y, w, h)`. -/
def Covers (R : ℕ × ℕ × ℕ × ℕ) (i j : ℕ) : Prop :=
  R.1 ≤ i ∧ i < R.1 + R.2.2.1 ∧ R.2.1 ≤ j ∧ j < R.2.1 + R.2.2.2

/-- The rectangles `R k` partition the `n × n` square. -/
def IsPartition {r : ℕ} (n : ℕ) (R : Fin r → ℕ × ℕ × ℕ × ℕ) : Prop :=
  (∀ k, 1 ≤ (R k).2.2.1 ∧ 1 ≤ (R k).2.2.2 ∧ (R k).1 + (R k).2.2.1 ≤ n ∧ (R k).2.1 + (R k).2.2.2 ≤ n) ∧
    ∀ i j, i < n → j < n → ∃! k, Covers (R k) i j

/-- The rectangles `R k` and `R l` are congruent. -/
def Congruent (R S : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (R.2.2.1 = S.2.2.1 ∧ R.2.2.2 = S.2.2.2) ∨ (R.2.2.1 = S.2.2.2 ∧ R.2.2.2 = S.2.2.1)

/-- Some square has a perfect Mondrian partition. -/
theorem main : ∃ (n r : ℕ) (R : Fin r → ℕ × ℕ × ℕ × ℕ), 2 ≤ r ∧ IsPartition n R ∧
    (∀ k l, k ≠ l → ¬ Congruent (R k) (R l)) ∧
    ∀ k l, (R k).2.2.1 * (R k).2.2.2 = (R l).2.2.1 * (R l).2.2.2 := by
  sorry

end OMA.S_does_a_perfect_mondrian_partition_exist_p_0018
