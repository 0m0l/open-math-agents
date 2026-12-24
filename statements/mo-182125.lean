import Mathlib
/-! # Mean and variance of a general multivariate skew normal distribution
https://mathoverflow.net/questions/182125 -/
namespace OMA.S_mo_182125
open MeasureTheory ProbabilityTheory
noncomputable section
abbrev V (p : ℕ) := Fin p → ℝ
def weight {p n : ℕ} (b : Fin p → Fin n) (a c : ℝ) (x : V p) : ℝ := ∏ i, (gaussianReal 0 1).real (Set.Iic (a + c * ∑ j, (if b j = i then x j else 0)))
def kernel {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (m x : V p) := Real.exp (-((x-m) ⬝ᵥ (Q.mulVec (x-m))) / 2)
def Z {p n : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (b : Fin p → Fin n) (a c : ℝ) (m : V p) := ∫ x, kernel Q m x * weight b a c x
theorem main : ∀ {p n : ℕ}, 0 < n → n < p → ∀ (b : Fin p → Fin n), Function.Surjective b → ∀ (Q : Matrix (Fin p) (Fin p) ℝ), Q.PosDef → ∀ (a c : ℝ) (m d : V p) (P : Measure (V p)), IsProbabilityMeasure P → (∀ f : V p → ℝ, (∫ x, f x ∂P) = (∫ x, f x * (kernel Q m x * weight b a c x)) / Z Q b a c m) → (∀ v, 0 < Z Q b a c v) → let u := Q.mulVec d; let X := fun x => u ⬝ᵥ x; let H := fun t : ℝ => Real.exp (t * X m + t^2 * X d / 2) * Z Q b a c (m + t • d) / Z Q b a c m; (∫ x, X x ∂P) = deriv H 0 ∧ (∫ x, (X x)^2 ∂P) - (∫ x, X x ∂P)^2 = iteratedDeriv 2 H 0 - (deriv H 0)^2 := by sorry
end
end OMA.S_mo_182125
