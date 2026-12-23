import Mathlib
/-! # Singular integral operator
https://mathoverflow.net/questions/355645

An improvement under an additional Hessian decay assumption, in the regime b < a,
using the singular-integral theorem given in the question.
-/
namespace OMA.S_mo_355645
open MeasureTheory Set Filter
open scoped Topology ContDiff
abbrev E := EuclideanSpace ℝ (Fin 3)
noncomputable def radius (x : E) := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
noncomputable def wt (s : ℝ) (x : E) := (1 + radius x) ^ s
def CZ (K : E → ℝ) : Prop := ContDiffOn ℝ ∞ K {0}ᶜ ∧
  (∀ (t : ℝ), 0 < t → ∀ x ≠ 0, K (t • x) = t ^ (-(3 : ℤ)) * K x) ∧
  (∀ u v : ℝ, 0 < u → u < v → (∫ y in {y : E | u < ‖y‖ ∧ ‖y‖ < v}, K y) = 0)
def Estimate (K f : E → ℝ) (s : ℝ) : Prop := ∃ C : ℝ, ∀ x : E, ∃ L : ℝ,
  Tendsto (fun ε : ℝ => ∫ y in {y : E | ε < ‖x-y‖}, K (x-y) * f y) (𝓝[>] 0) (𝓝 L) ∧ |L| ≤ C / wt s x
def GivenBound (K : E → ℝ) : Prop := ∀ (f : E → ℝ) (p q d A B : ℝ), ContDiff ℝ ∞ f →
  0 < p → p < 2 → 0 < q → q < 2 → d < min p q →
  (∀ x, |f x| ≤ A / wt p x) → (∀ x, ‖fderiv ℝ f x‖ ≤ B / wt q x) → Estimate K f d
theorem main : ∀ (K f : E → ℝ) (a b : ℝ), CZ K → GivenBound K →
    ContDiff ℝ ∞ f → 0 < b → b < a → a < 2 →
    (∀ x, |f x| ≤ 1 / wt a x) → (∀ x, ‖fderiv ℝ f x‖ ≤ 1 / wt b x) →
    (∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 1 / wt a x) → Estimate K f ((a+b)/2) := by sorry
end OMA.S_mo_355645
