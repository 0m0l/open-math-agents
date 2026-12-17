import Mathlib

/-!
# Analyticity of subanalytic fiber integrals

Source: https://mathoverflow.net/questions/294612 (MathOverflow question 294612)
Credit: @deepqntm
-/

namespace OMA.S_mo_294612

open MeasureTheory Set
open scoped ENNReal

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Locally a finite union of sets given by real analytic equations and strict inequalities. -/
def Semianalytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set E) : Prop :=
  ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
    ∃ (r : ℕ) (e p : Fin r → ℕ)
      (g : (i : Fin r) → Fin (e i) → E → ℝ)
      (h : (i : Fin r) → Fin (p i) → E → ℝ),
      (∀ i j, AnalyticOnNhd ℝ (g i j) U) ∧
      (∀ i j, AnalyticOnNhd ℝ (h i j) U) ∧
      ∀ y ∈ U, y ∈ A ↔ ∃ i : Fin r, (∀ j, g i j y = 0) ∧ (∀ j, 0 < h i j y)

/-- Locally the projection of a relatively compact semianalytic set. -/
def Subanalytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set E) : Prop :=
  ∀ x : E, ∃ (U : Set E) (k : ℕ) (B : Set (E × Euclidean k)),
    IsOpen U ∧ x ∈ U ∧ IsCompact (closure B) ∧ Semianalytic B ∧
    A ∩ U = Prod.fst '' B

/-- Is the fiber integral real analytic away from a subanalytic set of positive
codimension? Compactness makes each fiber closed and makes the restricted
integrand integrable. The empty exceptional set is allowed in dimension zero. -/
theorem main :
    ∀ (n m : ℕ) (A : Set (Euclidean n × Euclidean m))
      (F : Euclidean n × Euclidean m → ℝ),
      IsCompact A → Subanalytic A → AnalyticOnNhd ℝ F A →
      ∃ B : Set (Euclidean m), Subanalytic B ∧ (B = ∅ ∨ dimH B < (m : ℝ≥0∞)) ∧
        AnalyticOnNhd ℝ (fun y => ∫ x in {x | (x, y) ∈ A}, F (x, y)) Bᶜ := by
  sorry

end OMA.S_mo_294612
