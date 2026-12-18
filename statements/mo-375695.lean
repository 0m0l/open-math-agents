import Mathlib

/-!
Formalization of MathOverflow 375695:
"Direct proof that for $X$ an integral scheme with every valuation on $K(X)$ having unique center,
the same is true for all closed integral subschemes"
(https://mathoverflow.net/questions/375695)

Suppose $X$ is an integral scheme of finite type over a field $k$, and assume that every
valuation on $K(X)/k$ (i.e., every valuation subring of the function field $K(X)$ containing
the image of $k$) has a unique center on $X$. Then for every integral closed subscheme
$Z \subset X$, every valuation on $K(Z)/k$ has a unique center on $Z$.
-/

namespace OMA.S_mo_375695

open AlgebraicGeometry CategoryTheory

universe u

/-- Canonical localization map from the stalk `O_{X, x}` of an integral scheme `X` at `x`
to the function field `K(X) = O_{X, genericPoint X}`. -/
noncomputable def stalkToFunctionField (X : Scheme.{u}) [IsIntegral X] (x : X) :
    X.presheaf.stalk x →+* X.functionField :=
  (X.presheaf.stalkSpecializes (genericPoint_specializes x)).hom

/-- A point `x : X` is a center of a valuation subring `T` of `K(X)` if `T` dominates `O_{X, x}`,
meaning the canonical map `O_{X, x} →+* K(X)` lands in `T` and defines a local homomorphism
`O_{X, x} →+* T`. -/
def IsCenter (X : Scheme.{u}) [IsIntegral X] (T : ValuationSubring X.functionField)
    (x : X) : Prop :=
  ∃ h : ∀ a : X.presheaf.stalk x, stalkToFunctionField X x a ∈ T,
    IsLocalHom ((stalkToFunctionField X x).codRestrict T.toSubring h)

/-- A valuation subring `T` of `K(X)` is a valuation on `K(X)/k` if it contains the image of
`k` under the structure morphism `X ⟶ Spec k`. -/
def OverField {k : Type u} [Field k] (X : Scheme.{u}) [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of k)) (T : ValuationSubring X.functionField) : Prop :=
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  ∀ c : k,
    (X.germToFunctionField ⊤).hom
      ((f.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) ∈ T

/-- Main theorem (MO 375695): If `X` is an integral scheme of finite type over a field `k`
such that every valuation subring of `K(X)` over `k` has a unique center on `X`, then for any
integral closed subscheme `i : Z ⟶ X`, every valuation subring of `K(Z)` over `k` has a
unique center on `Z`. -/
theorem main :
    ∀ {k : Type u} [Field k] {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k))
      [IsIntegral X] [LocallyOfFiniteType fX] [QuasiCompact fX],
      (∀ T : ValuationSubring X.functionField, OverField X fX T → ∃! x : X, IsCenter X T x) →
      ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsIntegral Z] [IsClosedImmersion i]
        (R : ValuationSubring Z.functionField), OverField Z (i ≫ fX) R →
        ∃! z : Z, IsCenter Z R z := by sorry

end OMA.S_mo_375695
