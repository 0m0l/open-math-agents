import Mathlib

/-!
A degree-one homogeneous family with a parameter-independent line of equilibria
and a transverse zero-Hopf crossing, as in Fausto Gozzi's question. On each
positive linear chart, the two angular coordinates evolve autonomously and the
radial coordinate satisfies a scalar linear equation. No nonzero periodic
orbit is isolated. Differentiability at the origin makes the field linear there
and everywhere else. The linearization may be taken at any point of the line.
Source: https://mathoverflow.net/questions/150245
Credit: @dzako. Question by Fausto Gozzi.
-/

namespace OMA.S_mo_150245

open Set Polynomial
abbrev Phase := Fin 3 → ℝ

def Homogeneous (F : Phase → Phase) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ x, F (r • x) = r • F x

def IntegralCurve (F : Phase → Phase) (γ : ℝ → Phase) : Prop :=
  ∀ t, HasDerivAt γ (F (γ t)) t


theorem main :
    ∀ (F : ℝ → Phase → Phase) (v e : Phase) (A : ℝ → Phase →L[ℝ] Phase)
      (μ ν : ℝ → ℝ) (d₀ : ℝ),
    (∀ d, Homogeneous (F d)) → v ≠ 0 →
    (∀ d x, F d x = 0 ↔ ∃ r : ℝ, x = r • v) → (∃ r : ℝ, e = r • v) →
    (∀ d, HasFDerivAt (F d) (A d) e) →
    (∀ d, (A d).toLinearMap.charpoly = X * ((X - C (μ d))^2 + C ((ν d)^2))) →
    μ d₀ = 0 → ν d₀ ≠ 0 → DifferentiableAt ℝ μ d₀ → deriv μ d₀ ≠ 0 →
    ∀ d : ℝ,
      (∀ (γ : ℝ → Phase), IntegralCurve (F d) γ → ∀ (l : Phase →L[ℝ] ℝ) (t : ℝ),
        0 < l (γ t) →
        let u := fun s : ℝ ↦ (l (γ s))⁻¹ • γ s
        l (u t) = 1 ∧ HasDerivAt u (F d (u t) - l (F d (u t)) • u t) t ∧
        HasDerivAt (fun s ↦ l (γ s)) (l (γ t) * l (F d (u t))) t) ∧
      (∀ (γ : ℝ → Phase), IntegralCurve (F d) γ → ∀ T : ℝ, 0 < T →
        Function.Periodic γ T → (∃ t, γ t ≠ 0) → ∀ ε > (0 : ℝ),
        ∃ η : ℝ → Phase, IntegralCurve (F d) η ∧ Function.Periodic η T ∧
        range η ≠ range γ ∧ ∀ t, ‖η t - γ t‖ < ε) ∧
      (DifferentiableAt ℝ (F d) 0 → ∀ x, F d x = fderiv ℝ (F d) 0 x) := by
  sorry

end OMA.S_mo_150245
