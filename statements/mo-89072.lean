import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Flat maps of monoids which are not localizations

Source: https://mathoverflow.net/questions/89072

Formalizes the existence of a monoid homomorphism `f : M →* N` such that:
1. `Nˣ = {1}` (no non-trivial units in `N`),
2. `f` is injective and not surjective,
3. the augmentation `ℤ[N] → ℤ` induces an isomorphism `ℤ[N] ⊗_{ℤ[M]} ℤ ≃ ℤ` of abelian groups,
4. `ℤ[N]` is flat as a `ℤ[M]`-module.

We ask for `M` to be a `CommMonoid` so that `ℤ[M]` is a `CommRing` and Mathlib's
`TensorProduct` and `Module.Flat` apply directly; any commutative witness also
satisfies the uncommutated existential question.
-/

namespace OMA.S_mo_89072

open scoped TensorProduct

/-- Augmentation ring homomorphism `ℤ[M] →+* ℤ` sending each monoid element to `1`. -/
noncomputable def augHom (M : Type) [Monoid M] : MonoidAlgebra ℤ M →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ M (1 : M →* ℤ)).toRingHom

/-- The `ℤ[M]`-linear map `ℤ[N] ⊗[ℤ[M]] ℤ → ℤ` induced by the augmentation on `ℤ[N]`. -/
noncomputable def augTensorMap {M N : Type} [CommMonoid M] [Monoid N] (f : M →* N) :
    letI : Module (MonoidAlgebra ℤ M) (MonoidAlgebra ℤ N) :=
      Module.compHom (MonoidAlgebra ℤ N) (MonoidAlgebra.mapDomainRingHom ℤ f)
    letI : Module (MonoidAlgebra ℤ M) ℤ :=
      Module.compHom ℤ (augHom M)
    (MonoidAlgebra ℤ N) ⊗[MonoidAlgebra ℤ M] ℤ →ₗ[MonoidAlgebra ℤ M] ℤ :=
  letI : Module (MonoidAlgebra ℤ M) (MonoidAlgebra ℤ N) :=
    Module.compHom (MonoidAlgebra ℤ N) (MonoidAlgebra.mapDomainRingHom ℤ f)
  letI : Module (MonoidAlgebra ℤ M) ℤ :=
    Module.compHom ℤ (augHom M)
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun z => augHom N x * z
          map_add' := fun z₁ z₂ => mul_add _ _ _
          map_smul' := fun r z => by
            change augHom N x * (augHom M r * z) = augHom M r * (augHom N x * z)
            ring }
      map_add' := fun x₁ x₂ => by
        ext z
        simp [map_add, add_mul]
      map_smul' := fun r x => by
        ext z
        change augHom N (MonoidAlgebra.mapDomainRingHom ℤ f r * x) * z =
          augHom M r * (augHom N x * z)
        rw [map_mul]
        have h : augHom N (MonoidAlgebra.mapDomainRingHom ℤ f r) = augHom M r := by
          induction r using MonoidAlgebra.induction_on with
          | of m => simp [augHom]
          | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
          | smul c p hp =>
            change augHom N (MonoidAlgebra.mapDomainRingHom ℤ f (c • p)) = augHom M (c • p)
            rw [Algebra.smul_def, map_mul, map_mul, map_mul, hp]
            simp [augHom]
        rw [h, mul_assoc] }

theorem main :
    ∃ (M N : Type) (mM : CommMonoid M) (mN : Monoid N),
      letI : CommMonoid M := mM
      letI : Monoid N := mN
      ∃ f : M →* N,
        (∀ u : Nˣ, u = 1) ∧
        Function.Injective f ∧
        ¬ Function.Surjective f ∧
        (letI : Module (MonoidAlgebra ℤ M) (MonoidAlgebra ℤ N) :=
          Module.compHom (MonoidAlgebra ℤ N) (MonoidAlgebra.mapDomainRingHom ℤ f)
         letI : Module (MonoidAlgebra ℤ M) ℤ :=
          Module.compHom ℤ (augHom M)
         Function.Bijective (augTensorMap f) ∧
         Module.Flat (MonoidAlgebra ℤ M) (MonoidAlgebra ℤ N)) := by
  sorry

end OMA.S_mo_89072
