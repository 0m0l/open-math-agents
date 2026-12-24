import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R2_H1_R1
import Mathlib

open Erdos827 EuclideanGeometry Finset
open scoped Classical

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R2.H1.R1.H1.R1
--   of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R2.H1.R1.H1
-- Credit: @pageman

/-! # Erdős 827 Pair A: low/high share-2 witness split

For a 37-point general-position set X, count ordered pairs of distinct
triangles sharing exactly two points and having a common circumradius.
If that count is at most 9704, abstract fan counting (coverage of all
435897 five-sets by share-1/share-2 witnesses against the fan upper
bound) already yields a rainbow five-set, with no use of the four dense
pairs (child H1, proved). The remaining case, count at least 9705 with
all four dense-pair hypotheses retained, is child H2. -/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R2_H1_R1_H1_R1

/-- Low-share-2 branch: rainbow five-set from fan counting alone. -/
def H1 : Prop :=
  ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
    ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 2 ∧
        ∃ r : ℝ, OnCircleOfRadius p.1 r ∧ OnCircleOfRadius p.2 r)).card ≤ 9704 →
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- High-share-2 residual: full Pair A hypotheses retained. -/
def H2 : Prop :=
  ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
    ∀ Δ : Finset (ℝ² × ℝ), Δ.card = 4 →
    (∀ x ∈ Δ, x.1 ∈ X ∧ 13 ≤ (((X.erase x.1).powersetCard 2).filter
      (fun B => OnCircleOfRadius (insert x.1 B) x.2)).card) →
    (∃ x ∈ Δ, ∃ y ∈ Δ, x ≠ y ∧ x.1 = y.1) →
    9705 ≤ ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 2 ∧
        ∃ r : ℝ, OnCircleOfRadius p.1 r ∧ OnCircleOfRadius p.2 r)).card →
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 →
    OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R2_H1_R1.H1 := by
  intro h1 h2 X hX gp Δ hΔ hdense hex
  by_cases h : ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 2 ∧
        ∃ r : ℝ, OnCircleOfRadius p.1 r ∧ OnCircleOfRadius p.2 r)).card ≤ 9704
  · exact h1 X hX gp h
  · exact h2 X hX gp Δ hΔ hdense hex (by omega)

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R2_H1_R1_H1_R1
