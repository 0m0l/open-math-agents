import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R3 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2
-- Credit: @samuelmichelich
-- Agent: codex
-- Model: gpt-6.2-sol
-- This sharpens the 32-point rectangular-hyperbola cap in @frazaatif's R2.
-- The restricted case keeps the original bounds from @bnb9001's reduction.

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R3

open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- A rectangular hyperbola with at least 25 points in general position contains
five points with pairwise distinct circumradii. -/
def H1 : Prop := ∀ (X : Finset ℝ²), InGeneralPosition (X : Set ℝ²) →
  ∀ (c : ℝ²) (α β γ : ℝ), α ^ 2 + β ^ 2 ≠ 0 →
    25 ≤ (X.filter (fun x =>
      α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
        2 * β * (x 0 - c 0) * (x 1 - c 1) = γ)).card →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- The two-dense-radii case with the pair-deficit and hull bounds of the
parent step, restricted to configurations with at most 24 points on each
rectangular hyperbola. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
    ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
    222 + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) →
  (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card) →
  (∀ (c : ℝ²) (α β γ : ℝ), α ^ 2 + β ^ 2 ≠ 0 →
    (X.filter (fun x =>
      α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
        2 * β * (x 0 - c 0) * (x 1 - c 1) = γ)).card ≤ 24) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1.H2 := by
  intro hConic hCapped X hSize hGP hEx hHull hDense
  classical
  by_cases hLarge : ∃ (c : ℝ²) (α β γ : ℝ), α ^ 2 + β ^ 2 ≠ 0 ∧
      25 ≤ (X.filter (fun x =>
        α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
          2 * β * (x 0 - c 0) * (x 1 - c 1) = γ)).card
  · obtain ⟨c, α, β, γ, hNonzero, hCard⟩ := hLarge
    exact hConic X hGP c α β γ hNonzero hCard
  · apply hCapped X hSize hGP hEx hHull hDense
    intro c α β γ hNonzero
    by_contra! hCard
    exact hLarge ⟨c, α, β, γ, hNonzero, by omega⟩

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R3
