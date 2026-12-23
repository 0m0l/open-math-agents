import Mathlib
/-! # Asymptotic behaviour of an integral. How should I proceed?
https://mathoverflow.net/questions/372309 -/
namespace OMA.S_mo_372309
open MeasureTheory Set
open scoped ENNReal
noncomputable def scale (a b x : ℝ) := x ^ (-a) * (1-x) ^ (-b)
/-- Endpoint Feller integral in distance-to-endpoint coordinates; expand the scale difference
and take the monotone limit. Reflection interchanges the two exponents. -/
noncomputable def endpoint (a b o : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioo 0 (1/2:ℝ), ENNReal.ofReal (2 / (scale a b y * (o^2*y*(1-y)))) *
    ∫⁻ z in Ioo 0 y, ENNReal.ofReal (scale a b z)
theorem main : ∀ u i o : ℝ, o ≠ 0 → let a := 2*u/o^2; let b := 2*i/o^2;
    (endpoint a b o = ⊤ ↔ 1 ≤ a) ∧ (endpoint b a o = ⊤ ↔ 1 ≤ b) := by sorry
end OMA.S_mo_372309
