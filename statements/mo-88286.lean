import Mathlib

/-!
# Does every Abelian variety have a finite resolution by Jacobians?

Source: https://mathoverflow.net/questions/88286
Credit: @qadmium
Conventions: Work over the given field throughout. Use exact sequences of abelian varieties, with scheme-theoretic kernels and faithfully flat quotient maps. A Jacobian is characterized by the universal difference map from the square of a smooth proper geometrically integral curve (J. S. Milne, Jacobian Varieties, Proposition 6.4 and Remark 6.5).
-/

namespace OMA.S_mo_88286

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory

noncomputable section

abbrev Space (k : Type) [Field k] := Over (Spec (CommRingCat.of k))

variable {k : Type} [Field k]

def IsAbelianVariety (A : CommGrp (Space k)) : Prop :=
  Smooth A.X.hom ∧ IsProper A.X.hom ∧ GeometricallyIntegral A.X.hom

def ZeroOnDiagonal {C : Space k} {A : CommGrp (Space k)} (f : C ⊗ C ⟶ A.X) : Prop :=
  CartesianMonoidalCategory.lift (𝟙 C) (𝟙 C) ≫ f =
    CartesianMonoidalCategory.toUnit C ≫ MonObj.one

def IsJacobian (J : CommGrp (Space k)) : Prop :=
  IsAbelianVariety J ∧
    ∃ C : Space k, Smooth C.hom ∧ IsProper C.hom ∧ GeometricallyIntegral C.hom ∧
      topologicalKrullDim C.left = 1 ∧
      ∃ d : C ⊗ C ⟶ J.X, ZeroOnDiagonal d ∧
        ∀ B : CommGrp (Space k), IsAbelianVariety B →
          ∀ f : C ⊗ C ⟶ B.X, ZeroOnDiagonal f →
            ∃! u : J.X ⟶ B.X, IsMonHom u ∧ d ≫ u = f

def ShortExact (K J A : CommGrp (Space k)) : Prop :=
  ∃ (i : K.X ⟶ J.X) (p : J.X ⟶ A.X),
    IsMonHom i ∧ IsMonHom p ∧ Flat p.left ∧ Surjective p.left ∧
    IsPullback i (CartesianMonoidalCategory.toUnit K.X) p MonObj.one

theorem main :
    ∀ (F : Type) [Field F] (A : CommGrp (Space F)), IsAbelianVariety A →
      ∃ (n : ℕ) (K : Fin (n + 1) → CommGrp (Space F)),
        K 0 = A ∧ (∀ i, IsAbelianVariety (K i)) ∧ IsJacobian (K (Fin.last n)) ∧
        ∀ i : Fin n, ∃ J : CommGrp (Space F),
          IsJacobian J ∧ ShortExact (K i.succ) J (K i.castSucc) := by
  sorry

end

end OMA.S_mo_88286
