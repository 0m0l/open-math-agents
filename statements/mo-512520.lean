import Mathlib

/-!
# Sectorial poles of quotients of sums of real powers

Source: https://mathoverflow.net/questions/512520

A connected component of the simultaneous logarithm cover records analytic
continuation of one chosen determination. The conclusion concerns that same
determination. A translated chart centered at the candidate pole gives the
local parameter. Rotating it lets us use the principal logarithm on a sector
symmetric about the positive real axis.
-/

namespace OMA.S_mo_512520

open Filter Set
open scoped BigOperators ContDiff Manifold Topology

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The coordinate expression of a function around a point of the surface. -/
noncomputable def inChart (f : X → ℂ) (x : X) : ℂ → ℂ :=
  f ∘ (chartAt ℂ x).symm

/-- The cover of the common regular nonzero locus by simultaneous logarithms. -/
def logCover {m : ℕ} (G : Fin m → X → ℂ) : Set (X × (Fin m → ℂ)) :=
  {b | ∀ j, AnalyticAt ℂ (inChart (G j) b.1) (chartAt ℂ b.1 b.1) ∧
    G j b.1 ≠ 0 ∧ Complex.exp (b.2 j) = G j b.1}

/-- A finite linear combination of monomials with real exponents. -/
noncomputable def powerSum {m k : ℕ} (c : Fin k → ℂ) (a : Fin k → Fin m → ℝ)
    (logs : Fin m → ℂ) : ℂ :=
  ∑ i, c i * ∏ j, Complex.exp ((a i j : ℂ) * logs j)

def sector (r angle : ℝ) : Set ℂ :=
  {z | 0 < ‖z‖ ∧ ‖z‖ < r ∧ |Complex.arg z| < angle}

/-- The inverse of a centered, rotated complex coordinate at the vertex. -/
noncomputable def fromLocalCoordinate (p : X) (θ : ℝ) (z : ℂ) : X :=
  (chartAt ℂ p).symm (chartAt ℂ p p + Complex.exp ((θ : ℂ) * Complex.I) * z)

theorem main : ∀ [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    [ConnectedSpace X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (m k l : ℕ) (G : Fin m → X → ℂ)
    (hMeromorphic : ∀ j x, MeromorphicAt (inChart (G j) x) (chartAt ℂ x x))
    (hNonzero : ∀ j, ∃ x, AnalyticAt ℂ (inChart (G j) x) (chartAt ℂ x x) ∧ G j x ≠ 0)
    (c : Fin k → ℂ) (a : Fin k → Fin m → ℝ)
    (d : Fin l → ℂ) (e : Fin l → Fin m → ℝ)
    (b : X × (Fin m → ℂ)) (hb : b ∈ logCover G)
    (hDenominator : powerSum d e b.2 ≠ 0)
    (hNonconstant : ∃ b' ∈ connectedComponentIn (logCover G) b,
      powerSum d e b'.2 ≠ 0 ∧
      powerSum c a b'.2 / powerSum d e b'.2 ≠ powerSum c a b.2 / powerSum d e b.2),
    ∃ (p : X) (θ r angle ν : ℝ) (logs : ℂ → Fin m → ℂ) (u : ℂ → ℂ) (C : ℂ),
      0 < r ∧ 0 < angle ∧ angle < Real.pi ∧ ν < 0 ∧ C ≠ 0 ∧
      MapsTo (fun z => chartAt ℂ p p + Complex.exp ((θ : ℂ) * Complex.I) * z)
        (Metric.ball (0 : ℂ) r) (chartAt ℂ p).target ∧
      (∀ j, AnalyticOnNhd ℂ (fun z => logs z j) (sector r angle)) ∧
      (∀ z ∈ sector r angle,
        (fromLocalCoordinate p θ z, logs z) ∈ connectedComponentIn (logCover G) b ∧
        powerSum d e (logs z) ≠ 0 ∧
        powerSum c a (logs z) / powerSum d e (logs z) =
          Complex.exp ((ν : ℂ) * Complex.log z) * u z) ∧
      Tendsto u (𝓝[sector r angle] 0) (𝓝 C) := by
  sorry

end OMA.S_mo_512520
