import OMAReductions.R_OeisA228425_conjecture_5_R1_H2_R2

-- Reduction OeisA228425.conjecture_5.R1.H2.R2.H1.R1 of step OeisA228425.conjecture_5.R1.H2.R2.H1
-- Credit: @EN1AK

namespace OMA.R_OeisA228425_conjecture_5_R1_H2_R2_H1_R1

open OeisA228425

/-- The finite range, suitable for explicit witnesses and kernel primality checks. -/
def H1 : Prop := ∀ sides other : ℕ, 4 ≤ sides → (sides, other) ∈ sunPolygonalPairs →
  ∀ total : ℕ, 1 < total → total ≤ 120 →
    (∃ left right : ℕ, 0 < left ∧ 0 < right ∧ left + right = total ∧
      Nat.Prime (Nat.polygonalNumber sides left + Nat.polygonalNumber other right)) ∨
    ∃ left right small large : ℕ, 0 < left ∧ 0 < right ∧ left + right = total ∧
      small.Prime ∧ large.Prime ∧ small ≤ large ∧
      Nat.polygonalNumber sides left + Nat.polygonalNumber other right = small * large

/-- The remaining representation problem. -/
def H2 : Prop := ∀ sides other : ℕ, 4 ≤ sides → (sides, other) ∈ sunPolygonalPairs →
  ∀ total : ℕ, 1 < total → 120 < total →
    (∃ left right : ℕ, 0 < left ∧ 0 < right ∧ left + right = total ∧
      Nat.Prime (Nat.polygonalNumber sides left + Nat.polygonalNumber other right)) ∨
    ∃ left right small large : ℕ, 0 < left ∧ 0 < right ∧ left + right = total ∧
      small.Prime ∧ large.Prime ∧ small ≤ large ∧
      Nat.polygonalNumber sides left + Nat.polygonalNumber other right = small * large

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_5_R1_H2_R2.H1 := by
  intro finite large sides other hsides hpairs total htotal
  by_cases h : total ≤ 120
  · exact finite sides other hsides hpairs total htotal h
  · exact large sides other hsides hpairs total htotal (by omega)

end OMA.R_OeisA228425_conjecture_5_R1_H2_R2_H1_R1
