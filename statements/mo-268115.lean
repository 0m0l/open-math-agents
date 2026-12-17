import Mathlib
/-! # When are solutions of the Schrödinger equation radial?
https://mathoverflow.net/questions/268115

We test the universal assertion on finite-dimensional Hilbert function spaces on ℝ. In orthonormal coordinates an injective linear realization J identifies the coordinate space with its image, equipped with the transported Hilbert structure. Positive semidefinite matrices represent precisely nonnegative self-adjoint operators. -/
namespace OMA.S_mo_268115
open scoped ComplexOrder
def Radial (f : ℝ → ℂ) : Prop := ∀ x y, |x| = |y| → f x = f y
theorem main : ∀ (n : ℕ) (J : (Fin n → ℂ) →ₗ[ℂ] (ℝ → ℂ)), Function.Injective J → ∀ (S : Matrix (Fin n) (Fin n) ℂ), S.PosSemidef → ∀ u, Radial (J u) → ∀ t : ℝ, Radial (J ((NormedSpace.exp (((t : ℂ) * Complex.I) • S)).mulVec u)) := by sorry
end OMA.S_mo_268115
