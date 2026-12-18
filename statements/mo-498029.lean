import Mathlib

/-!
# Closure of Tannakian subcategories under subquotients

Source: https://mathoverflow.net/questions/498029

The question asks whether every Tannakian subcategory `T'` of a Tannakian category `T`
(in the sense of a strictly full abelian rigid tensor subcategory, without explicitly
assuming closure under subquotients) is necessarily closed under subquotients in `T`.

Here a neutral Tannakian category over a field `k` is a `k`-linear rigid abelian symmetric
monoidal category with `End (𝟙_ T) ≅ k` admitting an exact faithful `k`-linear symmetric
monoidal fiber functor `ω : T ⥤ FGModuleCat k`. A Tannakian subcategory `P : ObjectProperty T`
is a strictly full subcategory (closed under isomorphisms) containing zero and the monoidal
unit and closed under finite products, kernels, cokernels, tensor products, and left/right duals.
Closure under subquotients means that whenever `X` satisfies `P`, `i : S ⟶ X` is a
monomorphism, and `p : S ⟶ Q` is an epimorphism, `Q` also satisfies `P`.
-/

namespace OMA.S_mo_498029

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-- A category `T` over a field `k` is a neutral Tannakian category if it is a `k`-linear
rigid abelian symmetric monoidal category with `k ≃ End (𝟙_ T)` via scalar action and
admits an exact faithful `k`-linear symmetric monoidal fiber functor into `FGModuleCat k`. -/
def IsNeutralTannakian (k : Type) [Field k] (T : Type 1) [Category.{0} T]
    [Abelian T] [Linear k T] [MonoidalCategory T] [SymmetricCategory T]
    [MonoidalPreadditive T] [MonoidalLinear k T] [RigidCategory T] : Prop :=
  Function.Bijective (fun c : k => c • (𝟙 (𝟙_ T))) ∧
  ∃ (ω : T ⥤ FGModuleCat.{0} k) (_ : ω.Monoidal),
    Nonempty ω.Braided ∧ ω.Faithful ∧ ω.Linear k ∧
      PreservesFiniteLimits ω ∧ PreservesFiniteColimits ω

/-- A Tannakian subcategory of `T` (without assuming subquotient closure) is a strictly full
subcategory closed under zero, finite products, kernels, cokernels, tensor unit, tensor
products, and both left and right duals. -/
def IsTannakianSubcategory (T : Type 1) [Category.{0} T]
    [Abelian T] [MonoidalCategory T] [RigidCategory T]
    (P : ObjectProperty T) : Prop :=
  P.IsClosedUnderIsomorphisms ∧
  P.ContainsZero ∧
  P.IsClosedUnderFiniteProducts ∧
  P.IsClosedUnderKernels ∧
  P.IsClosedUnderCokernels ∧
  P.IsMonoidal ∧
  (∀ X : T, P X → P (Xᘁ)) ∧
  (∀ X : T, P X → P (ᘁX))

/-- Closure of an object property `P` under subquotients (quotients of subobjects). -/
def ClosedUnderSubquotients (T : Type 1) [Category.{0} T] (P : ObjectProperty T) : Prop :=
  ∀ ⦃X S Q : T⦄ (i : S ⟶ X) (p : S ⟶ Q), Mono i → Epi p → P X → P Q

/-- Universal statement of the question: is every Tannakian subcategory of a neutral
Tannakian category closed under subquotients? -/
theorem main :
    ∀ (k : Type) [Field k] (T : Type 1) [Category.{0} T]
      [Abelian T] [Linear k T] [MonoidalCategory T] [SymmetricCategory T]
      [MonoidalPreadditive T] [MonoidalLinear k T] [RigidCategory T],
      IsNeutralTannakian k T →
      ∀ (P : ObjectProperty T),
        IsTannakianSubcategory T P → ClosedUnderSubquotients T P := by
  sorry

end OMA.S_mo_498029
