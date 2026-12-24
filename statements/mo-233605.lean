import Mathlib
/-! # How to visualize the dual objects of jets of functions?
https://mathoverflow.net/questions/233605

Coordinate-free algebra formulation: take A to be the complex algebra of smooth
functions, e p evaluation, and represent smooth vector fields by their derivations.
The algebraic jet at p is reduction modulo the (k+1)-st power of the
vanishing ideal. The resulting family of dual jets acts on functions with
values in A itself (thus smoothly in the smooth function algebra).
-/
namespace OMA.S_mo_233605
variable {A : Type*} [CommRing A] [Algebra ℂ A]
def van (e : A →ₐ[ℂ] ℂ) (k : ℕ) : Submodule ℂ A :=
  ((RingHom.ker e.toRingHom) ^ (k+1)).restrictScalars ℂ

def iter : List (Derivation ℂ A A) → A →ₗ[ℂ] A
  | [] => LinearMap.id
  | X :: xs => (iter xs).comp X.toLinearMap

theorem main : ∀ {P : Type*} (e : P → A →ₐ[ℂ] ℂ) (xs : List (Derivation ℂ A A)),
  ∃ L : (p : P) → (A ⧸ van (e p) xs.length) →ₗ[ℂ] ℂ,
    ∀ (f : A) (p : P), L p ((van (e p) xs.length).mkQ f) = e p (iter xs f) := by sorry
end OMA.S_mo_233605
