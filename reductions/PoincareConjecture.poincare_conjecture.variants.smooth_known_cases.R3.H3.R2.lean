import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3

/-! Angular isotopy via the connected component of the orthogonal group in the space of
smooth homogeneous sphere maps. The parameter path only controls spatial derivatives. -/

-- Reduction PoincareConjecture.poincare_conjecture.variants.smooth_known_cases.R3.H3.R2 of step PoincareConjecture.poincare_conjecture.variants.smooth_known_cases.R3.H3
-- Credit: @para1lel

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R2

open Set
open scoped ContDiff unitInterval

/-- Component classification for the four dimensions with trivial homotopy sphere group. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ ({6,12,56,61} : Set ℕ) → ∀ t : (EuclideanSpace ℝ (Fin n)) ≃ₜ (EuclideanSpace ℝ (Fin n)),
    (∀ r : ℝ, 0 ≤ r → ∀ x, t (r • x) = r • t x) → (∀ x, ‖t x‖ = ‖x‖) →
    (∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ t u ∧ ContDiffAt ℝ ∞ t.symm u) →
    (¬∃ B : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n)), ∀ u, ‖u‖ = 1 → t u = ‖B u‖⁻¹ • B u) →
    ∃ (a : (EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n))) (T : I → (EuclideanSpace ℝ (Fin n)) ≃ₜ (EuclideanSpace ℝ (Fin n))), 
    ((∀ p (r : ℝ), 0 ≤ r → ∀ x, T p (r • x) = r • T p x) ∧
  (∀ p x, ‖T p x‖ = ‖x‖) ∧
  (∀ p x, x ≠ 0 → ContDiffAt ℝ ∞ (T p) x ∧ ContDiffAt ℝ ∞ (T p).symm x) ∧
  (∀ p u, ‖u‖ = 1 → ContinuousAt (fun z : I × (EuclideanSpace ℝ (Fin n)) => fderiv ℝ (T z.1) z.2) (p,u))) ∧
      (T 0).toEquiv = a.toEquiv ∧ T 1 = t

/-- Regularization is independent of the dimension and differentiates only in space. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ (T : I → (EuclideanSpace ℝ (Fin n)) ≃ₜ (EuclideanSpace ℝ (Fin n))) (a : (EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n))), 
    ((∀ p (r : ℝ), 0 ≤ r → ∀ x, T p (r • x) = r • T p x) ∧
  (∀ p x, ‖T p x‖ = ‖x‖) ∧
  (∀ p x, x ≠ 0 → ContDiffAt ℝ ∞ (T p) x ∧ ContDiffAt ℝ ∞ (T p).symm x) ∧
  (∀ p u, ‖u‖ = 1 → ContinuousAt (fun z : I × (EuclideanSpace ℝ (Fin n)) => fderiv ℝ (T z.1) z.2) (p,u))) →
    (T 0).toEquiv = a.toEquiv → ∃ (b : (EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n))) (A : ℝ → (EuclideanSpace ℝ (Fin n)) ≃ (EuclideanSpace ℝ (Fin n))),
      (∀ s (r : ℝ), 0 ≤ r → ∀ x, A s (r • x) = r • A s x) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ u, ‖u‖ = 1 → ‖A s u‖ = 1) ∧
      (∀ u, ‖u‖ = 1 → A 0 u = b u ∧ A 1 u = T 1 u) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ u, ‖u‖ = 1 →
        ContDiffAt ℝ ∞ (fun z : ℝ × (EuclideanSpace ℝ (Fin n)) => A z.1 z.2) (s,u) ∧
        ContDiffAt ℝ ∞ (fun z : ℝ × (EuclideanSpace ℝ (Fin n)) => (A z.1).symm z.2) (s,u))

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3.H3 := by
  intro classify regularize n hn _ t hh hnorm hs hlin
  obtain ⟨a, T, hT, h₀, rfl⟩ := classify n hn t hh hnorm hs hlin
  exact regularize n T a hT h₀

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R2
