import Mathlib

/-!
# Parahoric group schemes over curves

Source https://mathoverflow.net/questions/178681 by rvarma.

Every element of the fixed Borel gives a constant section on the trivializing open.
The inclusion asks whether each of these sections extends over the curve.

The phrase smooth projective curve over ℂ uses the integral, one-dimensional convention,
as indicated by the function field K(X). Complex reductive group uses the convention
of a smooth connected affine algebraic group with trivial unipotent radical. In
characteristic zero a smooth connected affine group is unipotent exactly when
each complex point lies in the image of an algebraic homomorphism from the additive
group. Borel means a maximal smooth connected solvable closed subgroup.

The phrase the Iwahori or the inverse image of a fixed Borel is read as specifying
the standard Iwahori by reduction to B. The phrase a fixed Borel uses the same
B and the same trivialization at every missing point. The generic-fiber wording
gives an equivalent way to choose a dense trivializing open.

For GL₂ on the projective line, I compared the constant matrices lifting to the
local model with lower-left entry divisible by a uniformizer against the upper
triangular Borel. Among 48 invertible matrices with entries in {−1, 0, 1},
all 48 qualified with no marked points, and exactly the 12 Borel matrices
qualified with one or two marked points.

Not stated here: the fallback request for a description of the groups of global
sections, and the follow-up about their inclusion in G. The statement is the
initial inclusion question.
-/

namespace OMA.S_mo_178681

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonObj

noncomputable abbrev ComplexSpec : Scheme.{0} := Spec (CommRingCat.of ℂ)

abbrev ComplexGroup := Grp (Over ComplexSpec)

abbrev ComplexPoints (G : ComplexGroup) := Over.mk (𝟙 ComplexSpec) ⟶ G.X

noncomputable def pointImage {H G : ComplexGroup} (i : H ⟶ G) :
    Subgroup (ComplexPoints G) :=
  (IsMonHom.monoidHom i.hom.hom (Over.mk (𝟙 ComplexSpec))).range

noncomputable abbrev affineLine : Over ComplexSpec :=
  Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)))

noncomputable def linePoint (a : ℂ) : Over.mk (𝟙 ComplexSpec) ⟶ affineLine :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))) (by
    change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)) = 𝟙 ComplexSpec
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ) ≫
        CommRingCat.ofHom (Polynomial.evalRingHom a) = 𝟙 (CommRingCat.of ℂ) := by
      ext x
      exact Polynomial.eval_C
    rw [h, Spec.map_id])

def IsUnipotent (H : ComplexGroup) : Prop :=
  ∀ h : ComplexPoints H, ∃ f : affineLine ⟶ H.X,
    (∀ a b : ℂ, linePoint (a + b) ≫ f = (linePoint a ≫ f) * (linePoint b ≫ f)) ∧
    ∃ a : ℂ, linePoint a ≫ f = h

def IsReductive (G : ComplexGroup) : Prop :=
  IsAffine G.X.left ∧ Smooth G.X.hom ∧ ConnectedSpace G.X.left ∧
    ∀ (H : ComplexGroup) (i : H ⟶ G), IsClosedImmersion i.hom.hom.left →
      Smooth H.X.hom → ConnectedSpace H.X.left →
      (pointImage i).Normal → IsUnipotent H → pointImage i = ⊥

def IsBorel {B G : ComplexGroup} (i : B ⟶ G) : Prop :=
  IsClosedImmersion i.hom.hom.left ∧ Smooth B.X.hom ∧ ConnectedSpace B.X.left ∧
    Group.IsSolvable (ComplexPoints B) ∧
    ∀ (H : ComplexGroup) (j : H ⟶ G), IsClosedImmersion j.hom.hom.left →
      Smooth H.X.hom → ConnectedSpace H.X.left → Group.IsSolvable (ComplexPoints H) →
      pointImage i ≤ pointImage j → pointImage j ≤ pointImage i

noncomputable def projectiveSpace (n : ℕ) : Scheme.{0} :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

noncomputable def projectiveSpaceMap (n : ℕ) : projectiveSpace n ⟶ ComplexSpec :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
    Spec.map (CommRingCat.ofHom
      ((GradedRing.projZeroRingHom' (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)).comp
        MvPolynomial.C))

def IsProjectiveCurve {X : Scheme.{0}} (p : X ⟶ ComplexSpec) : Prop :=
  IsIntegral X ∧ Smooth p ∧ Order.krullDim X = 1 ∧
    ∃ (n : ℕ) (j : X ⟶ projectiveSpace n),
      IsClosedImmersion j ∧ j ≫ projectiveSpaceMap n = p

abbrev CompletedStalk {X : Scheme.{0}} (x : X) :=
  AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x)

noncomputable def completionMap {X : Scheme.{0}} (x : X) :
    Spec (CommRingCat.of (CompletedStalk x)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) (CompletedStalk x))) ≫
    X.fromSpecStalk x

noncomputable def fractionMap {X : Scheme.{0}} (x : X) :
    Spec (CommRingCat.of (FractionRing (CompletedStalk x))) ⟶
      Spec (CommRingCat.of (CompletedStalk x)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (CompletedStalk x)
    (FractionRing (CompletedStalk x))))

abbrev Trivialization {X : Scheme.{0}} (p : X ⟶ ComplexSpec)
    (U : X.Opens) (H : Grp (Over X)) (G : ComplexGroup) :=
  (Over.pullback U.ι).mapGrp.obj H ≅ (Over.pullback (U.ι ≫ p)).mapGrp.obj G

noncomputable def coordinates {X T : Scheme.{0}} {p : X ⟶ ComplexSpec}
    {U : X.Opens} {H : Grp (Over X)} {G : ComplexGroup}
    (e : Trivialization p U H G) (v : T ⟶ U) (s : T ⟶ H.X.left)
    (hs : s ≫ H.X.hom = v ≫ U.ι) : T ⟶ G.X.left :=
  pullback.lift s v hs ≫ e.hom.hom.hom.left ≫ pullback.fst G.X.hom (U.ι ≫ p)

def HasIwahoriPoints {X : Scheme.{0}} {p : X ⟶ ComplexSpec} {U : X.Opens}
    {H : Grp (Over X)} {B G : ComplexGroup}
    (e : Trivialization p U H G) (i : B ⟶ G) (x : X) : Prop :=
  ∃ (r : X.residueField x ≃+* ℂ)
    (v : Spec (CommRingCat.of (FractionRing (CompletedStalk x))) ⟶ U)
    (hv : v ≫ U.ι = fractionMap x ≫ completionMap x),
    let red := Spec.map (CommRingCat.ofHom
      (r.toRingHom.comp (AdicCompletion.evalOneₐ
        (IsLocalRing.maximalIdeal (X.presheaf.stalk x))).toRingHom))
    red ≫ completionMap x ≫ p = 𝟙 ComplexSpec ∧
    (∀ s t : Spec (CommRingCat.of (CompletedStalk x)) ⟶ H.X.left,
      s ≫ H.X.hom = completionMap x → t ≫ H.X.hom = completionMap x →
      fractionMap x ≫ s = fractionMap x ≫ t → s = t) ∧
    ∀ g : Spec (CommRingCat.of (FractionRing (CompletedStalk x))) ⟶ G.X.left,
      (∃ (s : Spec (CommRingCat.of (CompletedStalk x)) ⟶ H.X.left)
          (hs : s ≫ H.X.hom = completionMap x),
        coordinates e v (fractionMap x ≫ s)
          (by rw [Category.assoc, hs, hv]) = g) ↔
      (∃ t : Spec (CommRingCat.of (CompletedStalk x)) ⟶ G.X.left,
        t ≫ G.X.hom = completionMap x ≫ p ∧ fractionMap x ≫ t = g ∧
          ∃ b : ComplexPoints B, red ≫ t = b.left ≫ i.hom.hom.left)

theorem main :
    ∀ {X : Scheme.{0}} (p : X ⟶ ComplexSpec) (hp : IsProjectiveCurve p)
      (G B : ComplexGroup) (hG : IsReductive G) (i : B ⟶ G) (hB : IsBorel i)
      (U : X.Opens) (hU : U ≠ ⊥) (H : Grp (Over X)) (hH : Smooth H.X.hom)
      (e : Trivialization p U H G)
      (hI : ∀ x : X, x ∉ U → HasIwahoriPoints e i x),
    ∀ b : ComplexPoints B, ∃ s : X ⟶ H.X.left, ∃ hs : s ≫ H.X.hom = 𝟙 X,
      coordinates e (𝟙 (U : Scheme)) (U.ι ≫ s)
        (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]) =
      U.ι ≫ p ≫ b.left ≫ i.hom.hom.left := by
  sorry

end OMA.S_mo_178681
