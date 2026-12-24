import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi

/-!
# Chromatic number of rectangle Delaunay graphs: exp(Ω(√log n)) vs exp(O(log n/log log n))

Source: https://arxiv.org/abs/2612.09149
Problem: https://lefttosolve.com/cs/p/e-rect-delaunay-chromatic
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_e_rect_delaunay_chromatic

abbrev Point := ℝ × ℝ

def between (x y z : ℝ) : Prop := min x y ≤ z ∧ z ≤ max x y

def neighbours (P : Finset Point) (p q : P) : Prop :=
  p ≠ q ∧ ∀ r : P, between p.val.1 q.val.1 r.val.1 →
    between p.val.2 q.val.2 r.val.2 → r = p ∨ r = q

/-- The improved upper bound from the question. -/
theorem main : ∃ C k : ℝ, 0 < C ∧ 0 < k ∧ k < 1 ∧ ∀ P : Finset Point,
    ∃ m : ℕ, (m : ℝ) ≤ Real.exp (C * (Real.log ((P.card : ℝ) + 2)) ^ k) ∧
      ∃ f : P → Fin m, ∀ p q : P, neighbours P p q → f p ≠ f q := by
  sorry

end OMA.S_e_rect_delaunay_chromatic
