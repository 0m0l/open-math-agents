import OMAReductions.R_arxiv_2609_07551_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_arxiv_2609_07551
open Set Metric
open scoped ContDiff

namespace OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1

/-- The fourth directional derivative vanishes along products of a fixed direction
with any vector, uniformly on the ball. -/
def H1 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    IsOpen Ω → ContDiffOn ℝ ∞ B Ω → (∀ q ∈ Ω, CubicSymmetric (B q)) →
    MidpointInvariant Ω B → ∀ (p : Space d) (s : ℝ), 0 < s → ball p s ⊆ Ω →
    ∀ z : Space d, (∀ q ∈ ball p s, fderiv ℝ B q z = 0 ∧
      ∀ l w : Space d, (fderiv ℝ B q l) z w = 0) →
    ∀ y ∈ ball p s, ∀ v : Space d, ∀ q ∈ ball p s,
      let D := fun (F : Space d → ConnectionTensor d) (x : Space d) ↦ fderiv ℝ F x (B y z v)
      D (D (D (D B))) q = 0

/-- If a midpoint tensor is cubic along a fixed direction, it is constant in
that direction. -/
def H2 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    IsOpen Ω → ContDiffOn ℝ ∞ B Ω → (∀ q ∈ Ω, CubicSymmetric (B q)) →
    MidpointInvariant Ω B → ∀ (p : Space d) (s : ℝ), 0 < s → ball p s ⊆ Ω →
    ∀ w : Space d, (∀ q ∈ ball p s,
      let D := fun (F : Space d → ConnectionTensor d) (x : Space d) ↦ fderiv ℝ F x w
      D (D (D (D B))) q = 0) → ∀ q ∈ ball p s, fderiv ℝ B q w = 0

theorem main : H1 → H2 → OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1.H1 := by
  intro fourth constant d Ω B openΩ smooth sym midpoint p s positive inside z fixedZ y hy v
  exact constant d Ω B openΩ smooth sym midpoint p s positive inside (B y z v)
    (fourth d Ω B openΩ smooth sym midpoint p s positive inside z fixedZ y hy v)

end OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1
