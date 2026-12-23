import Mathlib

/-!
# Upper bound on the bisectional curvature

Source: https://mathoverflow.net/questions/416934

Scope: the original question independently asks whether the unitary frames
for the entire evolving Kähler–Ricci flow lie in a compact family.
We use the Riemann sphere, represented by its two standard complex charts
with transition z ↦ 1/z. In complex dimension one the Hermitian metric is
specified by one positive coefficient in each chart. For a radial function
F(r), r = |z|², the coefficient of ∂∂̄F is (r F'(r))'.
The final claim is the noncompactness of the set of all unitary tangent
vectors at the affine point z = 0. This is a closed base fiber of the family
of frames, which therefore cannot be compact.
-/

namespace OMA.S_mo_416934

noncomputable section

def radial (t r : ℝ) : ℝ := 2 * (1 - t) / (1 + r) ^ 2

def metricCoefficient (t : ℝ) (z : ℂ) : ℝ :=
  radial t (Complex.normSq z)

/-- The Kähler Ricci coefficient of a radial Hermitian metric in complex dimension one. -/
def ricciCoefficient (t : ℝ) (z : ℂ) : ℝ :=
  -deriv (fun r : ℝ => r * deriv (fun s : ℝ => Real.log (radial t s)) r)
    (Complex.normSq z)

def unitFramesAtOrigin : Set ℂ :=
  {v | ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ metricCoefficient t 0 * Complex.normSq v = 1}

theorem main :
    CompactSpace (OnePoint ℂ) ∧
    (∀ z : ℂ, z ≠ 0 → HasDerivAt (fun w : ℂ => w⁻¹) (-(z ^ 2)⁻¹) z) ∧
    (∀ t : ℝ, ∀ z : ℂ, z ≠ 0 →
      metricCoefficient t z⁻¹ * Complex.normSq (-(z ^ 2)⁻¹) = metricCoefficient t z) ∧
    (∀ t : ℝ, 0 ≤ t → t < 1 → ∀ z : ℂ, 0 < metricCoefficient t z) ∧
    (∀ t : ℝ, 0 ≤ t → t < 1 → ∀ z : ℂ,
      HasDerivAt (fun s : ℝ => metricCoefficient s z) (-ricciCoefficient t z) t) ∧
    ¬ IsCompact unitFramesAtOrigin := by
  sorry

end

end OMA.S_mo_416934
