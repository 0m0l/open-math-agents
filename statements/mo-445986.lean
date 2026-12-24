import Mathlib

/-!
# Boundary divisor of an equivariant compactification of a non-trivial twist of $\mathbb{G}_a^n$

Source: https://mathoverflow.net/questions/445986
Credit: @qadmium
Conventions: the author's definition of smooth equivariant compactification
(Alfaraj, arXiv:2505.04562v1, p. 3, before Assumption 1.2) uses a smooth
projective variety and the translation action on its open orbit.
By Yoneda the natural additive bijection on all test schemes is a group
scheme isomorphism. A form is commutative by faithfully flat descent.
The geometrically reduced closed complement has the reduced structure
automatically. It is divisorial since the open orbit is affine in a
smooth variety. The example in the question does not fix the field or n.
-/

namespace OMA.S_mo_445986

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped MonoidalCategory

def VectorGroup {S : Scheme.{0}} (G : CommGrp (Over S)) (n : ℕ) : Prop :=
  ∃ e : ∀ T : Over S, (T ⟶ G.X) ≃ (Fin n → Γ(T.left, ⊤)),
    (∀ (T T' : Over S) (u : T' ⟶ T) (x : T ⟶ G.X) i,
      e T' (u ≫ x) i = u.left.appTop (e T x i)) ∧
    ∀ (T : Over S) (x y : T ⟶ G.X),
      e T (CartesianMonoidalCategory.lift x y ≫ MonObj.mul (X := G.X)) =
        e T x + e T y

def TranslationExtends {S : Scheme.{0}} (G : CommGrp (Over S))
    {X : Over S} (j : G.X ⟶ X) : Prop :=
  ∃ a : G.X ⊗ X ⟶ X, ∀ T : Over S,
    let act := fun (g : T ⟶ G.X) (x : T ⟶ X) => CartesianMonoidalCategory.lift g x ≫ a
    let mul := fun (g h : T ⟶ G.X) =>
      CartesianMonoidalCategory.lift g h ≫ MonObj.mul (X := G.X)
    (∀ x, act (SemiCartesianMonoidalCategory.toUnit T ≫ MonObj.one (X := G.X)) x = x) ∧
    (∀ g h x, act (mul g h) x = act g (act h x)) ∧
    ∀ g h, act g (h ≫ j) = mul g h ≫ j

def ProjectiveOver {K : Type} [Field K] (X : Over (Spec (CommRingCat.of K))) : Prop :=
  ∃ m : ℕ,
    let A := homogeneousSubmodule (Fin (m + 1)) K
    letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
    ∃ i : X.left ⟶ Proj A, IsClosedImmersion i ∧
      i ≫ Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap K ↥(A 0))) = X.hom

theorem main :
    ∃ (K : Type) (_ : Field K) (p n : ℕ), p.Prime ∧ CharP K p ∧ ¬ PerfectField K ∧ 0 < n ∧
    ∃ G : CommGrp (Over (Spec (CommRingCat.of K))), ¬ VectorGroup G n ∧
      (∃ (L : Type) (_ : Field L) (_ : Algebra K L),
        Module.Finite K L ∧ IsPurelyInseparable K L ∧
        VectorGroup ((Over.pullback (Spec.map
          (CommRingCat.ofHom (algebraMap K L)))).mapCommGrp.obj G) n) ∧
    ∃ (X : Over (Spec (CommRingCat.of K))) (j : G.X ⟶ X),
      Smooth X.hom ∧ ProjectiveOver X ∧ IsOpenImmersion j.left ∧ IsDominant j.left ∧
      TranslationExtends G j ∧
      ∃ (D : Over (Spec (CommRingCat.of K))) (i : D ⟶ X),
        IsClosedImmersion i.left ∧ Set.range i.left = (Set.range j.left)ᶜ ∧
        GeometricallyReduced D.hom := by
  sorry

end OMA.S_mo_445986
