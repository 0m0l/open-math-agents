import Mathlib

/-!
# Electric coercivity in the piezoelectric energy estimate

Benjamin Jurgelucks, Tom Lahmer, and Veronika Schulze,
*Existence, Uniqueness and Regularity of Piezoelectric Partial Differential Equations*,
equation (12).
https://arxiv.org/abs/1907.04555

The electric energy controls the squared Sobolev norm of the potential. Here `g`
is its gradient, `λ` is the positive spectral lower bound for the dielectric
matrix, and `C` is the squared-norm constant in the Poincaré inequality.
-/

open MeasureTheory Matrix

namespace OMA.S_arxiv_1907_04555

theorem main : ∀ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (ε : Matrix (Fin 3) (Fin 3) ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) (g : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ)
    (lam C : ℝ),
    0 < lam → 0 ≤ C → (ε - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef →
    IntegrableOn (fun x => u x ^ (2 : ℕ)) Ω →
    IntegrableOn (fun x => g x ⬝ᵥ g x) Ω →
    IntegrableOn (fun x => g x ⬝ᵥ (ε *ᵥ g x)) Ω →
    (∫ x in Ω, u x ^ (2 : ℕ)) ≤ C * (∫ x in Ω, g x ⬝ᵥ g x) →
    (lam / (1 + C)) * ((∫ x in Ω, u x ^ (2 : ℕ)) + (∫ x in Ω, g x ⬝ᵥ g x)) ≤
      ∫ x in Ω, g x ⬝ᵥ (ε *ᵥ g x) := by
  sorry

end OMA.S_arxiv_1907_04555
