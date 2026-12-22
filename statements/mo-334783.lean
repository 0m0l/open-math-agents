import Mathlib

/-!
# Fibers of blow-ups in families

Source: https://mathoverflow.net/questions/334783

Let T be a smooth complex curve, X = ℙⁿ × T, and V a closed subscheme of X
that is flat over T and has codimension at least two. The question asks when
the fiber at every t of Bl_V X → T is the blow-up of X_t along V_t. The
fiber is taken for the composite to T, and at any scheme point t it is taken
over the residue field of t.

We give an exact criterion: the inverse image E of V on Bl_V X must meet
each scheme-theoretic fiber in an effective Cartier divisor. In local
terms the pulled-back ideal defining E must be generated near every point
of each fiber by a non-zero-divisor. The empty divisor is allowed. The
conclusion concerns the blow-up map over X_t, not merely an abstract
isomorphism of schemes. The blow-up is specified by its effective Cartier
divisor universal property (Stacks Project, Tag 0806). The criterion
applies without a restriction on the dimension of V_t.
-/

namespace OMA.S_mo_334783

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable abbrev complexBase := Spec (CommRingCat.of ℂ)

abbrev grading (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ

noncomputable local instance (n : ℕ) : GradedAlgebra (grading n) :=
  MvPolynomial.gradedAlgebra

noncomputable def projectiveSpaceMap (n : ℕ) : Proj (grading n) ⟶ complexBase :=
  Proj.toSpecZero (grading n) ≫ Spec.map (CommRingCat.ofHom
    ((GradedRing.projZeroRingHom' (grading n)).comp MvPolynomial.C))

def IsEffectiveCartier {X : Scheme} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ (U.1 : Set X) ∧
    ∃ r : Γ(X, U), r ∈ nonZeroDivisors Γ(X, U) ∧ I.ideal U = Ideal.span {r}

def IsBlowup {X Y : Scheme} (I : X.IdealSheafData) (b : Y ⟶ X) : Prop :=
  IsEffectiveCartier (I.comap b) ∧
    ∀ (W : Scheme) (g : W ⟶ X), IsEffectiveCartier (I.comap g) →
      ∃! l : W ⟶ Y, l ≫ b = g

noncomputable def fiberMap {X Y T : Scheme} (b : Y ⟶ X) (p : X ⟶ T) (t : T) :
    (b ≫ p).fiber t ⟶ p.fiber t :=
  pullback.lift ((b ≫ p).fiberι t ≫ b) ((b ≫ p).fiberToSpecResidueField t)
    (by rw [Category.assoc, Scheme.Hom.fiber_fac])

theorem main : ∀ {T : Scheme} (s : T ⟶ complexBase), SmoothOfRelativeDimension 1 s →
    ∀ (n : ℕ) (I : (pullback (projectiveSpaceMap n) s).IdealSheafData),
    Flat (I.subschemeι ≫ pullback.snd (projectiveSpaceMap n) s) →
    (∀ C ∈ irreducibleComponents I.subscheme,
      topologicalKrullDim C + 2 ≤ topologicalKrullDim (pullback (projectiveSpaceMap n) s : Scheme)) →
    ∀ {Y : Scheme} (b : Y ⟶ pullback (projectiveSpaceMap n) s), IsBlowup I b →
    let p := pullback.snd (projectiveSpaceMap n) s
    (∀ t : T, IsEffectiveCartier ((I.comap b).comap ((b ≫ p).fiberι t))) ↔
      (∀ t : T, IsBlowup (I.comap (p.fiberι t)) (fiberMap b p t)) := by
  sorry

end OMA.S_mo_334783
