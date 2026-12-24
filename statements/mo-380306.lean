import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Is the category of Yetter-Drinfeld modules abelian?

Source: https://mathoverflow.net/questions/380306

Let `k` be a field and `H` be a Hopf algebra over `k`. We formalize the category
`YetterDrinfeld k H` of left-left Yetter-Drinfeld modules over `H`, and state that
it is an abelian category.

A left-left Yetter-Drinfeld module over `H` is a `k`-vector space `M` equipped with:
* a left `H`-module structure compatible with its `k`-vector space structure,
* a left `H`-comodule structure `coaction : M →ₗ[k] H ⊗[k] M`,
* the Yetter-Drinfeld compatibility condition
  `∑ h₁ m₋₁ ⊗ (h₂ • m₀) = ∑ ((h₁ • m)₋₁ * h₂) ⊗ (h₁ • m)₀`
  for all `h ∈ H` and `m ∈ M`.
-/

namespace OMA.S_mo_380306

open scoped TensorProduct
open CategoryTheory Coalgebra

universe u v w

/-- The left `H`-action on `M` viewed as a `k`-linear map `H ⊗[k] M →ₗ[k] M`. -/
noncomputable def actionMap (k : Type u) (H : Type v) (M : Type w)
    [CommSemiring k] [Semiring H] [Algebra k H]
    [AddCommMonoid M] [Module k M] [Module H M] [IsScalarTower k H M] :
    H ⊗[k] M →ₗ[k] M :=
  TensorProduct.lift (Algebra.lsmul k k M).toLinearMap

/-- Left-hand side of the Yetter-Drinfeld compatibility condition:
`h ⊗ₜ m ↦ ∑ (h₁ * m₋₁) ⊗ₜ (h₂ • m₀)`. -/
noncomputable def ydLHS (k : Type u) (H : Type v) (M : Type w)
    [CommSemiring k] [Semiring H] [Bialgebra k H]
    [AddCommMonoid M] [Module k M] [Module H M] [IsScalarTower k H M]
    (coaction : M →ₗ[k] H ⊗[k] M) :
    H ⊗[k] M →ₗ[k] H ⊗[k] M :=
  TensorProduct.map (LinearMap.mul' k H) (actionMap k H M) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k H H H M).toLinearMap ∘ₗ
    TensorProduct.map (Coalgebra.comul (R := k)) coaction

/-- Right-hand side of the Yetter-Drinfeld compatibility condition:
`h ⊗ₜ m ↦ ∑ ((h₁ • m)₋₁ * h₂) ⊗ₜ (h₁ • m)₀`. -/
noncomputable def ydRHS (k : Type u) (H : Type v) (M : Type w)
    [CommSemiring k] [Semiring H] [Bialgebra k H]
    [AddCommMonoid M] [Module k M] [Module H M] [IsScalarTower k H M]
    (coaction : M →ₗ[k] H ⊗[k] M) :
    H ⊗[k] M →ₗ[k] H ⊗[k] M :=
  (LinearMap.mul' k H).rTensor M ∘ₗ
    (TensorProduct.assoc k H H M).symm.toLinearMap ∘ₗ
    (TensorProduct.comm k M H).toLinearMap.lTensor H ∘ₗ
    (TensorProduct.assoc k H M H).toLinearMap ∘ₗ
    coaction.rTensor H ∘ₗ
    (actionMap k H M).rTensor H ∘ₗ
    (TensorProduct.assoc k H M H).symm.toLinearMap ∘ₗ
    (TensorProduct.comm k H M).toLinearMap.lTensor H ∘ₗ
    (TensorProduct.assoc k H H M).toLinearMap ∘ₗ
    (Coalgebra.comul (R := k)).rTensor M

/-- A left-left Yetter-Drinfeld module over a Hopf algebra `H` over `k`. -/
structure YetterDrinfeld (k : Type u) (H : Type v)
    [Field k] [Ring H] [HopfAlgebra k H] where
  /-- The underlying vector space of the Yetter-Drinfeld module. -/
  carrier : Type w
  [isAddCommGroup : AddCommGroup carrier]
  [isModuleK : Module k carrier]
  [isModuleH : Module H carrier]
  [isScalarTower : IsScalarTower k H carrier]
  /-- The left `H`-coaction `M →ₗ[k] H ⊗[k] M`. -/
  coaction : carrier →ₗ[k] H ⊗[k] carrier
  /-- Coassociativity of the left `H`-coaction. -/
  coassoc_coaction :
    (TensorProduct.assoc k H H carrier).toLinearMap ∘ₗ
        (Coalgebra.comul (R := k)).rTensor carrier ∘ₗ coaction =
      coaction.lTensor H ∘ₗ coaction
  /-- Counitality of the left `H`-coaction. -/
  counit_coaction :
    (Coalgebra.counit (R := k)).rTensor carrier ∘ₗ coaction = TensorProduct.mk k k carrier 1
  /-- The Yetter-Drinfeld compatibility condition. -/
  yd_compat : ydLHS k H carrier coaction = ydRHS k H carrier coaction

namespace YetterDrinfeld

instance (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H] :
    CoeSort (YetterDrinfeld.{u, v, w} k H) (Type w) :=
  ⟨YetterDrinfeld.carrier⟩

instance {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    (M : YetterDrinfeld.{u, v, w} k H) : AddCommGroup M :=
  M.isAddCommGroup

instance {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    (M : YetterDrinfeld.{u, v, w} k H) : Module k M :=
  M.isModuleK

instance {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    (M : YetterDrinfeld.{u, v, w} k H) : Module H M :=
  M.isModuleH

instance {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    (M : YetterDrinfeld.{u, v, w} k H) : IsScalarTower k H M :=
  M.isScalarTower

/-- Morphisms of left-left Yetter-Drinfeld modules are `H`-linear and `H`-colinear maps. -/
structure Hom {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    (M N : YetterDrinfeld.{u, v, w} k H) where
  /-- The underlying `H`-linear map. -/
  toLinearMap : M →ₗ[H] N
  /-- Compatibility with the left `H`-coactions. -/
  comm_coaction :
    (toLinearMap.restrictScalars k).lTensor H ∘ₗ M.coaction =
      N.coaction ∘ₗ toLinearMap.restrictScalars k

instance (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H] :
    Category.{w} (YetterDrinfeld.{u, v, w} k H) where
  Hom M N := YetterDrinfeld.Hom M N
  id M := ⟨LinearMap.id, LinearMap.ext fun m => by simp⟩
  comp f g := ⟨g.toLinearMap.comp f.toLinearMap, LinearMap.ext fun m => by
    have hf := LinearMap.congr_fun f.comm_coaction m
    have hg := LinearMap.congr_fun g.comm_coaction (f.toLinearMap m)
    simpa [LinearMap.lTensor_comp] using
      (congrArg ((g.toLinearMap.restrictScalars k).lTensor H) hf).trans hg⟩
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc f g h := by rfl

end YetterDrinfeld

/-- Over any field `k` and any Hopf algebra `H` over `k`, the category of
Yetter-Drinfeld modules `YetterDrinfeld k H` is abelian. -/
theorem main :
    ∀ (k : Type u) [Field k] (H : Type v) [Ring H] [HopfAlgebra k H],
      Nonempty (CategoryTheory.Abelian (YetterDrinfeld.{u, v, w} k H)) := by
  sorry

end OMA.S_mo_380306
