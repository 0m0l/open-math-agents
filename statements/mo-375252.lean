import Mathlib.Data.Nat.Basic

/-!
# Directed sandpile in a quadrant, growth of the touched region

Source: Mikhail Tikhomirov, MathOverflow 375252,
https://mathoverflow.net/questions/375252

Question 2 asks about L(n) ∼ n^(2/3) and D(n) ∼ n^(1/3). Here ∼ has
its usual asymptotic-equivalence meaning (ratio tends to one). The
weaker question about the orders of growth is distinct. Questions 0
and 1 ask for an explanation of the picture and its triangle chains.

Time t is the diagonal x+y and j is the original horizontal coordinate x.
Each cell receives chips from its two parents. A parent that receives a
chips sends floor(a/2) to each child, keeping the remainder. This
determines all arrivals in increasing diagonal order, including sites
whose final content is zero. The source has coordinates (0,0).
-/
namespace OMA.S_mo_375252

def arrivals (n : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => n
  | 0, _ + 1 => 0
  | t + 1, 0 => arrivals n t 0 / 2
  | t + 1, j + 1 => arrivals n t j / 2 + arrivals n t (j + 1) / 2

def touched (n x y : ℕ) : Prop := 0 < arrivals n (x + y) x

/-- The largest coordinate and the greatest distance from the diagonal
are taken over every site that ever held a chip. Both maxima are attained. -/
def extents (n l d : ℕ) : Prop :=
  (∀ x y, touched n x y → max x y ≤ l ∧ max x y - min x y ≤ d) ∧
  (∃ x y, touched n x y ∧ max x y = l) ∧
  (∃ x y, touched n x y ∧ max x y - min x y = d)

/-- As k ranges over positive integers, these two inequalities express
relative precision tending to zero, without rounding a fractional power. -/
def close (k a b : ℕ) : Prop := k * a ≤ (k+1) * b ∧ k * b ≤ (k+1) * a

/-- Cubing preserves asymptotic equivalence of positive sequences.
Thus compare L³ to n² and D³ to n. -/
theorem main : ∀ k : ℕ, 0 < k → ∃ N, ∀ n ≥ N, ∃ l d,
    extents n l d ∧ close k (l^3) (n^2) ∧ close k (d^3) n := by
  sorry

end OMA.S_mo_375252
