import Mathlib

/-!
# Hamming balls and edge expansion in the hypercube

Source: https://mathoverflow.net/questions/108189
Credit: @romechenko

Volume is the sum of degrees in the induced subgraph, as in the question.
An edge crossing the cut is counted once. Among admissible Hamming balls
the largest radius minimizes the ratio. For large dimension even that
ratio is arbitrarily larger than the ratio of a coordinate half-cube.
-/

namespace OMA.S_mo_108189

open scoped BigOperators

abbrev Vertex (d : ℕ) := Fin d → Bool

def hamming {d : ℕ} (x y : Vertex d) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

def inducedVolume {d : ℕ} (S : Finset (Vertex d)) : ℕ :=
  ((S.product S).filter fun xy => hamming xy.1 xy.2 = 1).card

def boundaryEdges {d : ℕ} (S : Finset (Vertex d)) : ℕ :=
  ((S.product (Finset.univ \ S)).filter fun xy => hamming xy.1 xy.2 = 1).card

def IsAdmissible {d : ℕ} (S : Finset (Vertex d)) : Prop :=
  0 < inducedVolume S ∧
    2 * inducedVolume S ≤ inducedVolume (Finset.univ : Finset (Vertex d))

noncomputable def expansionRatio {d : ℕ} (S : Finset (Vertex d)) : ℝ :=
  (boundaryEdges S : ℝ) / inducedVolume S

def hammingBall {d : ℕ} (center : Vertex d) (r : ℕ) : Finset (Vertex d) :=
  Finset.univ.filter fun v => hamming center v ≤ r

def coordinateHalf (d : ℕ) : Finset (Vertex (d + 2)) :=
  Finset.univ.filter fun x => x 0 = false

theorem main :
    (∀ d : ℕ, IsAdmissible (coordinateHalf d) ∧
      expansionRatio (coordinateHalf d) = 1 / ((d : ℝ) + 1)) ∧
    (∀ (d : ℕ) (center : Vertex (d + 2)),
      let r₀ := (d + 2) / 2
      let B := hammingBall center r₀
      IsAdmissible B ∧
      expansionRatio B =
        ((d + 1).choose r₀ : ℝ) / (2 * (∑ j ∈ Finset.range r₀, ((d + 1).choose j : ℝ))) ∧
      (∀ r : ℕ, IsAdmissible (hammingBall center r) →
        expansionRatio B ≤ expansionRatio (hammingBall center r))) ∧
    (∀ C : ℝ, 0 < C → ∃ d : ℕ,
      ∀ (center : Vertex (d + 2)) (r : ℕ), IsAdmissible (hammingBall center r) →
        C * expansionRatio (coordinateHalf d) < expansionRatio (hammingBall center r)) := by
  sorry

end OMA.S_mo_108189
