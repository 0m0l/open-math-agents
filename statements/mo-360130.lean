import Mathlib

/-!
# Local acyclicity with respect to a sheaf

Source: https://mathoverflow.net/questions/360130
Asked by Ioannis Zolas.
Credit: @evnsnclr

The question asks whether an étale sheaf on a scheme is locally constant if the identity
morphism of the scheme is locally acyclic relative to the sheaf.

The reference to Definition 2.12 in SGA 4½, Exposé VII, supplies the conventions of
that exposé. The target scheme (here X itself) is noetherian. The coefficient ring
is left noetherian and is annihilated by an integer invertible on X. The sheaf is a
sheaf of left modules over this ring, regarded as a complex in degree zero.
The question asks about a sheaf without a constructibility assumption.

As in SGA 4½, Exposé I, §2.3.1, geometric points use separably closed fields.
For the identity, the variety of vanishing cycles at a geometric point of the
strict localization is that geometric point itself. Its étale cohomology is
concentrated in degree zero, so the comparison map of Definition 2.12 is an
isomorphism exactly when the induced map on stalks is an isomorphism. A point of
the strict localization over a geometric point t of X is encoded by a compatible
lift of t to every pointed étale neighborhood of x. Such lifts are the components
of a natural transformation from the lift functor of x to that of t, since the
strict localization is the inverse limit of the pointed étale neighborhoods.
The direction of the resulting map of stalks is from x to t.

Local constancy means constancy on an étale cover, as in the answer
https://mathoverflow.net/a/478792. The cover is expressed pointwise by joint
surjectivity. The constant sheaf is the sheafification of the constant presheaf.

On a separably closed field the stalk comparisons identify with the identity on the
constant value, and the identity neighborhood gives a trivializing étale cover.

For a control on local constancy with infinite stalks, consider the direct sum of
the permutation modules on the geometric points of the degree-n finite-field
extensions, with coefficients of characteristic different from the base field.
Frobenius permutes the basis of the n-th summand as an n-cycle. For the first one
through six summands, a Python check compared the first power fixing all basis
vectors with the least common multiple of the cycle lengths. Both gave
1, 2, 6, 12, 60, 60. For extension degrees d from 1 through 12 the same check
confirmed that the d-th power still moves a basis vector in summand d + 1.
The full direct sum suggests a counterexample already after pulling back to
the affine plane over the finite field. The rational origin recovers the
original action, and each finite summand has isomorphic stalk comparison maps.
-/

namespace OMA.S_mo_360130

open AlgebraicGeometry CategoryTheory

universe u

/-- The coefficient condition in Exposé VII of SGA 4½. -/
def CoefficientCondition (X : Scheme.{u}) (A : Type u) [Ring A] : Prop :=
  ∃ n : ℕ, 0 < n ∧ (n : A) = 0 ∧ ∀ x : X, IsUnit (n : X.residueField x)

/-- Postcomposition with an étale map gives the functor used to restrict a sheaf. -/
def etalePostcompose {X : Scheme.{u}} (U : X.Etale) : U.left.Etale ⥤ X.Etale where
  obj V := Scheme.Etale.mk (V.hom ≫ U.hom)
  map f := MorphismProperty.Over.homMk f.left (by
    change f.left ≫ (_ ≫ U.hom) = _ ≫ U.hom
    rw [← Category.assoc, MorphismProperty.Over.w f])
  map_id V := by
    apply MorphismProperty.Over.Hom.ext
    rfl
  map_comp f g := by
    apply MorphismProperty.Over.Hom.ext
    rfl

/-- On an étale cover the restriction is isomorphic to a constant sheaf of modules. -/
def IsEtaleLocallyConstant {X : Scheme.{u}} {A : Type u} [Ring A]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} A)) : Prop :=
  ∀ x : X, ∃ (U : X.Etale) (y : U.left) (M : ModuleCat.{u} A),
    U.hom y = x ∧
      Nonempty
        ((etalePostcompose U).op ⋙ F.obj ≅
          ((constantSheaf U.left.smallEtaleTopology (ModuleCat.{u} A)).obj M).obj)

/-- The canonical stalk comparison for every geometric generization is an isomorphism.
In Mathlib a morphism of site points from t to x maps the lift functor of x to that of t
and induces the map on stalks in the reverse direction. -/
def IsIdentityLocallyAcyclic {X : Scheme.{u}} {A : Type u} [Ring A]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} A)) : Prop :=
  ∀ (K L : Type u) [Field K] [IsSepClosed K] [Field L] [IsSepClosed L]
    (x : Spec (CommRingCat.of K) ⟶ X) (t : Spec (CommRingCat.of L) ⟶ X)
    (s : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale x),
      IsIso (s.sheafFiber.app F)

theorem main :
    ∀ (X : Scheme.{u}) [IsNoetherian X] (A : Type u) [Ring A] [IsNoetherianRing A],
      CoefficientCondition X A → ∀ (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} A)),
        IsIdentityLocallyAcyclic F → IsEtaleLocallyConstant F := by
  sorry

end OMA.S_mo_360130
