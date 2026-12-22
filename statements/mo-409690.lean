import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Field.Rat
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Injectivity of ℚ/ℤ as a ℤ-module

Source: https://mathoverflow.net/questions/409690 (question body).

In discussing the exactness of the Pontryagin dual sequence in Poitou–Tate duality, the question
states that `ℚ/ℤ` is an injective `ℤ`-module, so applying `Hom_ℤ(-, ℚ/ℤ)` to an injective
homomorphism `A → B` yields a surjection `Hom_ℤ(B, ℚ/ℤ) → Hom_ℤ(A, ℚ/ℤ)`.
Here `ℚ/ℤ` is modeled as the quotient `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` with its canonical
`ℤ`-module structure, and injectivity is `Module.Injective ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))`
together with the resulting surjectivity of precomposition along any injective `ℤ`-linear map.

Credit: @yhay81

Not stated: exactness at the middle term of the Poitou–Tate dual sequence for infinite sets `S`.
-/

namespace OMA.S_mo_409690

/-- The quotient `ℚ/ℤ` is an injective `ℤ`-module, and precomposition along any injective
`ℤ`-linear map `f : A →ₗ[ℤ] B` induces a surjection `(B →ₗ[ℤ] ℚ/ℤ) → (A →ₗ[ℤ] ℚ/ℤ)`. -/
theorem main :
    Module.Injective ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ∧
    ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →ₗ[ℤ] B),
      Function.Injective f →
      Function.Surjective (fun g : B →ₗ[ℤ] (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) => g.comp f) := by
  sorry

end OMA.S_mo_409690
