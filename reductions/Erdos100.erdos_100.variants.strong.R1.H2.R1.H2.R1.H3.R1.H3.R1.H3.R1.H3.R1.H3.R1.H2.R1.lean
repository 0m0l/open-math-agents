import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
Sub-reduction of the density core of the asymptotic strong form of Erdos Problem 100.

The core is split by the smallest distance of A, and one configuration is removed:

* H1: thin strip with a short transversal pair. If almost all points lie in a strip of width δ * n
  and two of them, at distance at most M, differ by at least η across the strip, then
  (1 - ε) * n ≤ diam A. It is unconditional: no other hypothesis of the core is used.
* H2: the core for sets that have a pair at distance at most M, for each fixed M. Such a pair already
  forces a linear bound with a constant that depends on M, so only the sharp constant is missing.
  By H1, short pairs of a thin strip may be assumed almost parallel to the strip.
* H3: the core for sparse sets, in which every distance exceeds some M that depends on C and ε.

H2 and H3 are special cases of the target, so no strength is added. Both are open.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1

open Erdos100
open scoped EuclideanGeometry

/-- Thin strip with a short transversal pair. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ε < 1 / 4 → ∀ M ≥ (1 : ℝ), ∀ η > (0 : ℝ), η ≤ 1 →
    ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
      A.card = n → Erdos100.DistancesSeparated A →
      ∀ e : ℝ², e 0 ^ 2 + e 1 ^ 2 = 1 → ∀ S ⊆ A, (1 - ε / 2) * n ≤ (S.card : ℝ) →
      (∀ p ∈ S, ∀ q ∈ S, |(p 0 - q 0) * e 0 + (p 1 - q 1) * e 1| ≤ δ * n) →
      ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ M → η ≤ |(v 0 - u 0) * e 0 + (v 1 - u 1) * e 1| →
      (1 - ε) * n ≤ Metric.diam (A : Set ℝ²)

/-- The core for sets with a pair at bounded distance. -/
def H2 : Prop :=
  ∀ C > (0 : ℝ), ∀ ε > (0 : ℝ), ε < 1 / 4 → ∀ M ≥ (1 : ℝ), ∀ δ > (0 : ℝ),
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
      let D := Metric.diam (A : Set ℝ²)
      let c := fun B : Finset ℝ² => {d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q}.ncard
      let w := fun e p q : ℝ² => |(p 0 - q 0) * e 0 + (p 1 - q 1) * e 1|
      let k := c A
      let t := √(ε * n)
      A.card = n → DistancesSeparated A → ¬ Collinear ℝ (A : Set ℝ²) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) → k < n - 1 →
      (k : ℝ) < (1 - ε) * n → (1 - 2 * ε) * n < D → (1 / 20 : ℝ) * √n < k →
      (∀ L ⊆ A, L.Nonempty → Collinear ℝ (L : Set ℝ²) → (L.card : ℝ) < (1 - ε) * n + 1) →
      (∀ e : ℝ², e 0 ^ 2 + e 1 ^ 2 = 1 → ∀ S ⊆ A, (1 - ε / 3) * n + 1 ≤ (S.card : ℝ) →
        ∃ p ∈ S, ∃ q ∈ S, √(ε / 3) < w e p q) →
      (k : ℝ) < D →
      (∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ dist u v = D ∧
        let b := fun (p : ℝ²) (R : ℝ) => (A.filter fun z => dist p z ≤ R).card
        (∀ r ≥ (0 : ℝ), (A.filter fun z => dist u z = r).card ≤ 2 * (⌊r⌋₊ + 1)) ∧
        (∀ R ≥ 0, b u R ≤ 2 * (⌊R⌋₊ + 1) ^ 2 ∧ b v R ≤ 2 * (⌊R⌋₊ + 1) ^ 2) ∧
        (∀ p ∈ A, ∀ R ≥ 0, b p R ≤ 4 * (⌊R⌋₊ + 1) ^ 2) ∧
        ε / 8 * (n : ℝ) ≤ ((A.filter fun z => 1 / 2 * √(ε / 3) < 
          |((z 0 - u 0) * -(v 1 - u 1) + (z 1 - u 1) * (v 0 - u 0)) / dist u v| ∧
          1 / 6 * t < dist u z ∧ 1 / 6 * t < dist v z).card : ℝ)) →
      (∀ B ⊆ A, ∀ R : ℝ, (∀ p ∈ B, ∀ q ∈ B, dist p q ≤ R) →
        27 * (⌊R⌋₊ + 1) ^ 2 < A.card → B.card < 3 * (⌊R⌋₊ + 1)) →
      (∀ e : ℝ², e 0 ^ 2 + e 1 ^ 2 = 1 → ∀ S ⊆ A, (1 - ε / 2) * n ≤ (S.card : ℝ) →
        (∃ p ∈ S, ∃ q ∈ S, t / 32 < w e p q) ∧
        ((∀ p ∈ S, ∀ q ∈ S, w e p q ≤ δ * n) →
          ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ M → w e v u < 1 / M)) →
      (∀ B ⊆ A, 2 ≤ B.card → (B.card : ℝ) ≤ C * (c B : ℝ) * Real.log B.card ∧
        (B.card : ℝ) ≤ C * Metric.diam (B : Set ℝ²) * Real.log B.card) →
      (∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ dist u v ≤ M) →
      (1 - ε) * n ≤ D

/-- The core for sparse sets: all distances exceed a constant M. -/
def H3 : Prop :=
  ∀ C > (0 : ℝ), ∀ ε > (0 : ℝ), ε < 1 / 4 → ∃ M ≥ (1 : ℝ),
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
      let D := Metric.diam (A : Set ℝ²)
      let c := fun B : Finset ℝ² => {d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q}.ncard
      let w := fun e p q : ℝ² => |(p 0 - q 0) * e 0 + (p 1 - q 1) * e 1|
      let k := c A
      let t := Real.sqrt (ε * n)
      A.card = n → DistancesSeparated A → ¬ Collinear ℝ (A : Set ℝ²) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) → k < n - 1 →
      (k : ℝ) < (1 - ε) * n → (1 - 2 * ε) * n < D → (1 / 20 : ℝ) * Real.sqrt n < k →
      (∀ L ⊆ A, L.Nonempty → Collinear ℝ (L : Set ℝ²) → (L.card : ℝ) < (1 - ε) * n + 1) →
      (∀ e : ℝ², e 0 ^ 2 + e 1 ^ 2 = 1 → ∀ S ⊆ A, (1 - ε / 3) * n + 1 ≤ (S.card : ℝ) →
        ∃ p ∈ S, ∃ q ∈ S, Real.sqrt (ε / 3) < w e p q) →
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 < dist p q) → (k : ℝ) < D →
      (∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ dist u v = D ∧
        let y := fun z : ℝ² =>
          ((z 0 - u 0) * -(v 1 - u 1) + (z 1 - u 1) * (v 0 - u 0)) / dist u v
        let b := fun (p : ℝ²) (R : ℝ) => (A.filter fun z => dist p z ≤ R).card
        (∀ r ≥ (0 : ℝ), (A.filter fun z => dist u z = r).card ≤ 2 * (⌊r⌋₊ + 1)) ∧
        (∀ R ≥ 0, b u R ≤ 2 * (⌊R⌋₊ + 1) ^ 2) ∧ (∀ R ≥ 0, b v R ≤ 2 * (⌊R⌋₊ + 1) ^ 2) ∧
        (∀ p ∈ A, ∀ R ≥ 0, b p R ≤ 4 * (⌊R⌋₊ + 1) ^ 2) ∧
        ε / 8 * (n : ℝ) ≤ ((A.filter fun z => 1 / 2 * Real.sqrt (ε / 3) < |y z| ∧
          1 / 6 * t < dist u z ∧ 1 / 6 * t < dist v z).card : ℝ)) →
      (∀ B ⊆ A, ∀ R : ℝ, (∀ p ∈ B, ∀ q ∈ B, dist p q ≤ R) →
        27 * (⌊R⌋₊ + 1) ^ 2 < A.card → B.card < 3 * (⌊R⌋₊ + 1)) →
      (∀ e : ℝ², e 0 ^ 2 + e 1 ^ 2 = 1 → ∀ S ⊆ A, (1 - ε / 2) * n ≤ (S.card : ℝ) →
        ∃ p ∈ S, ∃ q ∈ S, t / 32 < w e p q) →
      (∀ B ⊆ A, 2 ≤ B.card → (B.card : ℝ) ≤ C * (c B : ℝ) * Real.log B.card) →
      (∀ B ⊆ A, 2 ≤ B.card →
        (B.card : ℝ) ≤ C * Metric.diam (B : Set ℝ²) * Real.log B.card) →
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → M < dist u v) →
      (1 - ε) * n ≤ D

theorem main : H1 → H2 → H3 → OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 C hC ε hε hε4
  obtain ⟨M, hM, h3'⟩ := h3 C hC ε hε hε4
  have hM0 : (0 : ℝ) < M := by linarith
  obtain ⟨δ, hδ, h1'⟩ := h1 ε hε hε4 M hM (1 / M) (by positivity)
    (by rw [div_le_one hM0]; exact hM)
  filter_upwards [h1', h2 C hC ε hε hε4 M hM δ hδ, h3'] with n g1 g2 g3 A
  intro D k t hcard hsep a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  by_cases hfar : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → M < dist u v
  · exact g3 A hcard hsep a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 hfar
  · by_contra hD
    push Not at hfar
    obtain ⟨u₀, hu₀, v₀, hv₀, b1, b2, b3, b4, b5, b6, b7⟩ := a11
    refine hD (g2 A hcard hsep a1 a2 a3 a4 a5 a6 a7 a8 a10
      ⟨u₀, hu₀, v₀, hv₀, b1, b2, b3, fun R hR => ⟨b4 R hR, b5 R hR⟩, b6, b7⟩ a12
      (fun e he S hS hSc => ⟨a13 e he S hS hSc, ?_⟩)
      (fun B hB hB2 => ⟨a14 B hB hB2, a15 B hB hB2⟩) hfar)
    intro hw u hu v hv huv
    by_contra hη
    exact hD (g1 A hcard hsep e he S hS hSc hw u hu v hv huv (not_lt.mp hη))

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
