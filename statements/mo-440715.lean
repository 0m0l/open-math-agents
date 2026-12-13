import Mathlib

/-!
# Integral identity for critical points of the Ginzburg–Landau functional

For a classical planar Ginzburg–Landau critical point, the flux of the squared
modulus times the outward normal derivative of the phase is zero on the
boundary of each disk in the question. The Euler–Lagrange equation is written
with Mathlib's Laplacian on ℂ as a real Euclidean plane. The circle integral
uses the outward unit normal exp(iθ) and the arclength factor r.

The theorem proves local phase existence on the circle and identifies the
weighted directional derivative of any local amplitude–phase factorization
with the current Im(conj(v) Dv). It states the vanishing integral for any
selection of local phases along the circle. The current is defined throughout
the disk, including at all interior zeros.

The question cites Comte–Mironescu (1996), p. 203, for the identity.
See https://doi.org/10.3233/ASY-1996-13204 and
https://mathoverflow.net/questions/440715. Khavkine's answer at
https://mathoverflow.net/a/440734 gives the flux argument in phase variables.
-/

namespace OMA.S_mo_440715

open Filter
open scoped Topology Laplacian

noncomputable def unitNormal (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

noncomputable def current (v : ℂ → ℂ) (z e : ℂ) : ℝ :=
  (Complex.conjCLE (v z) * fderiv ℝ v z e).im

/-- A phase germ with amplitude equal to the modulus. -/
def IsLocalPhase (v : ℂ → ℂ) (z : ℂ) (φ : ℂ → ℝ) : Prop :=
  DifferentiableAt ℝ φ z ∧
    (v =ᶠ[𝓝 z] fun w => (‖v w‖ : ℂ) * Complex.exp ((φ w : ℂ) * Complex.I))

theorem main : ∀ (G : Set ℂ) (hG : IsOpen G)
    (hstar : ∃ a ∈ G, StarConvex ℝ a G)
    (v : ℂ → ℂ) (hv : ContDiffOn ℝ 2 v G)
    (ε : ℝ) (hε : 0 < ε)
    (hcrit : ∀ z ∈ G, Δ v z + (((1 - ‖v z‖ ^ 2) / ε ^ 2 : ℝ) : ℂ) * v z = 0)
    (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hdisk : Metric.closedBall c r ⊆ G)
    (hboundary : ∀ z ∈ Metric.sphere c r, (1 / 2 : ℝ) ≤ ‖v z‖),
    (∀ z ∈ Metric.sphere c r, ∃ φ, IsLocalPhase v z φ) ∧
    (∀ z ∈ G, ∀ ρ φ : ℂ → ℝ,
      DifferentiableAt ℝ ρ z → DifferentiableAt ℝ φ z →
      (v =ᶠ[𝓝 z] fun w => (ρ w : ℂ) * Complex.exp ((φ w : ℂ) * Complex.I)) →
      ∀ e : ℂ, current v z e = ρ z ^ 2 * fderiv ℝ φ z e) ∧
    (∀ φ : ℂ → ℂ → ℝ, (∀ z ∈ Metric.sphere c r, IsLocalPhase v z (φ z)) →
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        let z := c + (r : ℂ) * unitNormal θ
        r * ‖v z‖ ^ 2 * fderiv ℝ (φ z) z (unitNormal θ)) = 0) := by
  sorry

end OMA.S_mo_440715
