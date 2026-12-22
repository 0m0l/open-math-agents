import Mathlib

namespace OMA.S_mo_447962

noncomputable def rootCountSet (k : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧
    (Polynomial.X ^ 2 + Polynomial.C p.2 * Polynomial.X + Polynomial.C p.1).roots.card = k}

theorem main :
    MeasureTheory.volume (rootCountSet 2) = ENNReal.ofReal (13 / 6) ∧
    MeasureTheory.volume (rootCountSet 0) = ENNReal.ofReal (11 / 6) ∧
    MeasureTheory.volume (rootCountSet 0) < MeasureTheory.volume (rootCountSet 2) := by
  sorry

end OMA.S_mo_447962
