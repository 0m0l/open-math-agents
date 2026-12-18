import Mathlib

/-!
# Measure of points with small neighborhood in convex bodies
Source: https://mathoverflow.net/questions/157597

The question asks for a non-negligible Gaussian acceptance threshold at scale on the
order of 1/n whose bad points have negligible mass uniformly in fat convex bodies.
There is a polynomial obstruction. At any positive scale σ at most 1 and threshold
γ between 0 and 1, a centrally symmetric fat convex body can have failure proportion at least
(σγ/32)²/4. At scale 1/n this is inverse-polynomial for any inverse-polynomial γ.

Coordinates are grouped into the planar rhombus coordinates and the remaining d
coordinates, for ambient dimension d+2. The inball uses the sum of squares of all
coordinates, hence the Euclidean ball. The noise is the independent product of
centered Gaussian coordinates of variance σ², following the description of the noise
in the question. Multiplying the failure proportion by the total Lebesgue measure
gives the inequality in the theorem. The same center witnesses symmetry and the
unit inball, so the construction also treats the suggested symmetric restriction.
There are no comments or answers on the question page.
-/

namespace OMA.S_mo_157597

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

abbrev Ambient (d : ℕ) := (ℝ × ℝ) × (Fin d → ℝ)

def euclideanSq {d : ℕ} (x : Ambient d) : ℝ :=
  x.1.1 ^ 2 + x.1.2 ^ 2 + ∑ i : Fin d, x.2 i ^ 2

noncomputable def noise (d : ℕ) (σ : ℝ≥0) : Measure (Ambient d) :=
  let g := gaussianReal 0 (σ ^ 2)
  (g.prod g).prod (Measure.pi fun _ : Fin d ↦ g)

noncomputable def localMass {d : ℕ} (σ : ℝ≥0) (K : Set (Ambient d))
    (y : Ambient d) : ℝ≥0∞ :=
  noise d σ {e | y + e ∈ K}

theorem main :
    ∀ (d : ℕ) (σ : ℝ≥0) (_ : 0 < σ) (_ : σ ≤ 1) (γ : ℝ) (_ : 0 < γ) (_ : γ ≤ 1),
      ∃ K : Set (Ambient d), IsCompact K ∧ Convex ℝ K ∧
        (∃ c : Ambient d, {x | euclideanSq (x - c) ≤ 1} ⊆ K ∧
          ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) ∧
        0 < volume K ∧ volume K < ∞ ∧
        ENNReal.ofReal ((((σ : ℝ) * γ / 32) ^ 2) / 4) * volume K ≤
          volume {y ∈ K | localMass σ K y < ENNReal.ofReal γ} := by
  sorry

end OMA.S_mo_157597
