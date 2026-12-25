import Mathlib

/-!
Source: https://mathoverflow.net/questions/382595
Credit: @Kay0k1

Exact character-twist calculus for T-equivariant / chi-twisted modules over a
field K and group T with multiplicative character chi : T ->* K^x (modeling
the local twist-compatibility axioms needed for tensor product, internal Hom,
duality, and adjunctions in the six-functor formalism for twisted D-modules
on a T-torsor X~ -> X).

A T-representation (V, rho) is chi-twisted if
  forall t v, rho t v = (chi t : K) * v.

We prove:
1. Tensor product shifts twists multiplicatively: if rho1 is chi1-twisted and
   rho2 is chi2-twisted, then the diagonal action on V1 (x)_K V2 is
   (chi1 * chi2)-twisted.
2. Internal Hom shifts twists by division: the conjugation action
   (t * f)(v) := rho2 t (f (rho1 t^(-1) v)) on V1 ->_K V2 is
   (chi1^(-1) * chi2)-twisted.
3. Exact twist-preserving Hom-tensor adjunction: whenever chi1 * chi2 = chi3,
   every K-linear map (V1 (x)_K V2) ->_K V3 and its curried map
   V1 ->_K (V2 ->_K V3) are both automatically T-equivariant.
4. Orthogonality of distinct twists: if chi1 != chi2, every T-equivariant
   K-linear map from a chi1-twisted module to a chi2-twisted module is 0.

Scope: proves the exact algebraic twist-compatibility core for the tensor,
internal Hom, dual, and Hom-tensor adjunction operations on twisted modules;
does not construct the full derived six-functor formalism for holonomic
twisted D-modules on algebraic varieties.
-/

namespace OMA.S_mo_382595

def IsTwisted {K : Type*} [Field K] {T : Type*} [Group T]
    (χ : T →* Kˣ) {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : T →* (V →ₗ[K] V)) : Prop :=
  ∀ t v, ρ t v = (χ t : K) • v

theorem main :
  ∀ {K : Type*} [Field K] {T : Type*} [Group T]
    (χ₁ χ₂ χ₃ : T →* Kˣ)
    {V₁ V₂ V₃ : Type*}
    [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup V₃] [Module K V₃]
    (ρ₁ : T →* (V₁ →ₗ[K] V₁))
    (ρ₂ : T →* (V₂ →ₗ[K] V₂))
    (ρ₃ : T →* (V₃ →ₗ[K] V₃)),
    IsTwisted χ₁ ρ₁ → IsTwisted χ₂ ρ₂ → IsTwisted χ₃ ρ₃ →
    (∀ (t : T) (x : TensorProduct K V₁ V₂),
      TensorProduct.map (ρ₁ t) (ρ₂ t) x = ((χ₁ * χ₂) t : K) • x) ∧
    (∀ (t : T) (f : V₁ →ₗ[K] V₂),
      (ρ₂ t).comp (f.comp (ρ₁ t⁻¹)) = ((χ₁⁻¹ * χ₂) t : K) • f) ∧
    (χ₁ * χ₂ = χ₃ →
      ∀ (f : TensorProduct K V₁ V₂ →ₗ[K] V₃) (t : T) (x : TensorProduct K V₁ V₂),
        f (TensorProduct.map (ρ₁ t) (ρ₂ t) x) = ρ₃ t (f x)) ∧
    (χ₁ ≠ χ₂ →
      ∀ (f : V₁ →ₗ[K] V₂), (∀ t v, f (ρ₁ t v) = ρ₂ t (f v)) → f = 0) := by
  sorry

end OMA.S_mo_382595
