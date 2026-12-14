import Mathlib

namespace OMA.S_oeis_a179799

/-- Candidate positions published in A179799, in their one-based order. -/
def positions : List ℕ :=
  [2, 3, 5, 6, 8, 11, 13, 14, 23, 24, 35, 40, 42, 45, 50, 54, 62, 70,
    79, 85, 88, 89, 142, 152, 220, 345, 353, 364, 412, 416, 455, 627, 734,
    743, 911, 921, 1068, 1095, 1294, 1894, 2398, 2719, 2887, 3015, 3623,
    3814, 5837, 6226, 8603, 8669, 8971, 9987, 12683]

/-- The paired gaps use exponent 13, as in the displayed definition and the
A179798 values. The conjecture in A179799's comments uses exponent 11. -/
def recordGap (x : ℕ) : ℕ := x^13 - (Nat.sqrt (x^13))^2

theorem main :
    ∀ i x y : ℕ, 0 < i → ∀ z ∈ positions[i - 1]?,
      z ≤ x → 0 < x → (∀ k : ℕ, x ≠ k^2) → (∀ k : ℕ, y ≠ k^13) →
      y^2 < x^11 → recordGap z ≤ x^11 - y^2 := by
  sorry

end OMA.S_oeis_a179799
