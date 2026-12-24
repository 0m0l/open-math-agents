import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of Erdos100.erdos_100.variants.strong.R1.H2.R1.H1.R1.H3 via
linear-density maximization:

* H1: From any distance-separated finite set with M * diam A < A.card (for M >= 32),
  extracting a subset B of card >= 2 maximizing B.card / diam B yields an extremal
  dense configuration satisfying non-collinearity, scale-invariant sub-ball density
  bounds, and minimum pairwise separation M < 8 * dist p q.
* H2: Impossibility of such an extremal linear-density configuration for some M >= 32.
-/

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1_H3_R1

open Erdos100
open scoped EuclideanGeometry

def H1 : Prop :=
  ∀ M : ℝ, 32 ≤ M → ∀ A : Finset ℝ²,
    2 ≤ A.card →
    Erdos100.DistancesSeparated A →
    M * Metric.diam (A : Set ℝ²) < (A.card : ℝ) →
    ∃ B ⊆ A,
      2 ≤ B.card ∧
      Erdos100.DistancesSeparated B ∧
      M * Metric.diam (B : Set ℝ²) < (B.card : ℝ) ∧
      ¬ Collinear ℝ (B : Set ℝ²) ∧
      (∀ B' ⊆ B, 2 ≤ B'.card →
        (B'.card : ℝ) * Metric.diam (B : Set ℝ²) ≤ (B.card : ℝ) * Metric.diam (B' : Set ℝ²)) ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → M < 8 * dist p q) ∧
      1 ≤ Metric.diam (B : Set ℝ²)

def H2 : Prop :=
  ∃ M : ℝ, 32 ≤ M ∧ ¬ ∃ B : Finset ℝ²,
    2 ≤ B.card ∧
    Erdos100.DistancesSeparated B ∧
    M * Metric.diam (B : Set ℝ²) < (B.card : ℝ) ∧
    ¬ Collinear ℝ (B : Set ℝ²) ∧
    (∀ B' ⊆ B, 2 ≤ B'.card →
      (B'.card : ℝ) * Metric.diam (B : Set ℝ²) ≤ (B.card : ℝ) * Metric.diam (B' : Set ℝ²)) ∧
    (∀ p ∈ B, ∀ q ∈ B, p ≠ q → M < 8 * dist p q) ∧
    1 ≤ Metric.diam (B : Set ℝ²)

theorem main :
    H1 → H2 → OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2
  obtain ⟨M, hM, hno⟩ := h2
  have hMpos : (0 : ℝ) < M := by linarith
  refine ⟨1 / (2 * M), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn A hcard hsep _ _ _
  by_contra hle
  push Not at hle
  have hn2 : 2 ≤ A.card := by omega
  have hlt : M * Metric.diam (A : Set ℝ²) < (A.card : ℝ) := by
    rw [hcard]
    have hmul : M * Metric.diam (A : Set ℝ²) ≤ M * ((1 / (2 * M)) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hle hMpos.le
    have heq : M * ((1 / (2 * M)) * (n : ℝ)) = (1 / 2 : ℝ) * (n : ℝ) := by
      field_simp
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    linarith
  obtain ⟨B, _, hB⟩ := h1 M hM A hn2 hsep hlt
  exact hno ⟨B, hB⟩

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1_H3_R1
