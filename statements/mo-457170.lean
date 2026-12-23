import Mathlib

/-! # Notion of connected components for ℚₚ-points of algebraic variety
https://mathoverflow.net/questions/457170 -/

namespace OMA.S_mo_457170

/-- Trace on the rational points of the first member of the standard rational
cover associated to the two functions `f` and `g`. When they generate the
unit ideal, the two comparisons `|f| ≤ |g|` and `|g| ≤ |f|` define a standard
admissible rational cover on each affinoid of the analytic affine line. -/
def rationalTrace {p : ℕ} [Fact p.Prime] (f g : Polynomial ℚ_[p]) : Set ℚ_[p] :=
  {x | ‖f.eval x‖ ≤ ‖g.eval x‖}

/-- Already standard two-member rational covers from comaximal polynomial
pairs split every pair of distinct rational points of the connected affine
line. Any component notion using the proposed test must therefore have
infinitely many components on this example. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime],
    ConnectedSpace (PrimeSpectrum (Polynomial ℚ_[p])) ∧
    Infinite ℚ_[p] ∧
    ∀ x y : ℚ_[p], x ≠ y → ∃ f g : Polynomial ℚ_[p],
      IsCoprime f g ∧
      rationalTrace f g ∪ rationalTrace g f = Set.univ ∧
      Disjoint (rationalTrace f g) (rationalTrace g f) ∧
      x ∈ rationalTrace f g ∧ y ∈ rationalTrace g f := by sorry

end OMA.S_mo_457170
