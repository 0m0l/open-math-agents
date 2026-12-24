import Mathlib

/-!
# Gluing along a finite morphism

Source: https://mathoverflow.net/questions/258797

Given a dense open subvariety C₀ of a variety C and a finite morphism C₀ → D₀,
does there always exist a variety D containing D₀ as an open subvariety and a
finite morphism C → D whose restriction to C₀ agrees with C₀ → D₀?

The statement below is the universal extension question in the post. All varieties
are integral, separated schemes of finite type over the same field, and agreement
means commutativity of the square with the two open immersions.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_258797

def IsVariety {X S : Scheme.{0}} (p : X ⟶ S) : Prop :=
  IsIntegral X ∧ IsSeparated p ∧ LocallyOfFiniteType p ∧ QuasiCompact p

theorem main :
    ∀ (k : Type) [Field k] (C C₀ D₀ : Scheme.{0})
      (pC : C ⟶ Spec (.of k)) (pD₀ : D₀ ⟶ Spec (.of k)),
      IsVariety pC → IsVariety pD₀ →
      ∀ (i : C₀ ⟶ C) (f : C₀ ⟶ D₀),
        IsOpenImmersion i → DenseRange i → IsFinite f →
        f ≫ pD₀ = i ≫ pC →
        ∃ (D : Scheme.{0}) (pD : D ⟶ Spec (.of k)) (j : D₀ ⟶ D) (g : C ⟶ D),
          IsVariety pD ∧ IsOpenImmersion j ∧ IsFinite g ∧
            j ≫ pD = pD₀ ∧ g ≫ pD = pC ∧ i ≫ g = f ≫ j := by
  sorry

end OMA.S_mo_258797
