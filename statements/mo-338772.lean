import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.RingTheory.Flat.Basic

/-!
# MathOverflow 338772: When is being flat a derived invariant?

Source: https://mathoverflow.net/questions/338772
Author: Mare (asked August 20, 2019)

For a commutative ring `k`, we say that flatness over `k` is a `k`-linear derived invariant
if whenever `A` and `B` are `k`-algebras whose unbounded derived categories of left modules
are `k`-linearly triangulated equivalent and `A` is flat over `k`, then `B` is also flat
over `k`. The question asks whether this holds if and only if `k` has no finitely generated
`k`-module of flat dimension equal to `1`.
-/

namespace OMA.S_mo_338772

open CategoryTheory
open scoped ModuleCat.Algebra

def DerivedEquivalent (k : Type) [CommRing k]
    (A : Type) [Ring A] [Algebra k A]
    (B : Type) [Ring B] [Algebra k B] : Prop :=
  ∀ [HasDerivedCategory.{1} (ModuleCat.{0} A)]
    [HasDerivedCategory.{1} (ModuleCat.{0} B)],
    ∃ (E : DerivedCategory (ModuleCat.{0} A) ≌ DerivedCategory (ModuleCat.{0} B))
      (_ : E.functor.CommShift ℤ),
      E.functor.IsTriangulated ∧ E.functor.Linear k

def IsFlatDerivedInvariant (k : Type) [CommRing k] : Prop :=
  ∀ (A : Type) [Ring A] [Algebra k A] (B : Type) [Ring B] [Algebra k B],
    Module.Flat k A → DerivedEquivalent k A B → Module.Flat k B

def HasFlatDimOne (k : Type) [CommRing k] (M : Type) [AddCommGroup M] [Module k M] : Prop :=
  ¬ Module.Flat k M ∧
    ∃ (F₁ : Type) (_ : AddCommGroup F₁) (_ : Module k F₁)
      (F₀ : Type) (_ : AddCommGroup F₀) (_ : Module k F₀)
      (ι : F₁ →ₗ[k] F₀) (π : F₀ →ₗ[k] M),
      Module.Flat k F₁ ∧ Module.Flat k F₀ ∧
        Function.Injective ι ∧ Function.Surjective π ∧
          LinearMap.range ι = LinearMap.ker π

theorem main :
    ∀ (k : Type) [CommRing k],
      IsFlatDerivedInvariant k ↔
        ∀ (M : Type) [AddCommGroup M] [Module k M] [Module.Finite k M], ¬ HasFlatDimOne k M := by
  sorry

end OMA.S_mo_338772
