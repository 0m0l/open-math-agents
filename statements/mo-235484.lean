import Mathlib

/-!
# Irreducibility and flat morphism

Source: https://mathoverflow.net/questions/235484
Credit: @bufoproover

Let k be an algebraically closed field, let Y be a quasi-projective k-variety,
and let f : X → Y be a flat morphism whose fibers over closed points are proper
over k, integral, and all of the same positive dimension d. Can X be reducible?

Here a quasi-projective k-variety is an integral scheme admitting a locally closed
immersion over Spec k into projective n-space for some natural number n, with
homogeneous coordinates indexed by Fin (n + 1). A point y is closed when its
singleton is closed. Its fiber is the scheme-theoretic fiber over Spec κ(y),
and properness over k refers to the composite from that fiber to Spec κ(y),
then to Y, then to Spec k. Dimension means Krull dimension. No finite-type
hypothesis is imposed on f. The affirmative answer asserts the existence of
such Y, X, f, and a common positive natural number d, with the underlying
topological space of X not irreducible.
-/

namespace OMA.S_mo_235484

open AlgebraicGeometry CategoryTheory

noncomputable def projectiveSpaceOver.{u} (k : Type u) [Field k] (n : ℕ) :
    Over (Spec (CommRingCat.of k)) := by
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) := by
    apply MvPolynomial.gradedAlgebra
  letI : Algebra k ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0) := by
    first
    | infer_instance
    | apply SetLike.GradeZero.instAlgebra
  exact Over.mk
    (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap k ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0))))

def QuasiProjectiveOverField.{u} {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (n : ℕ) (i : Y ⟶ (projectiveSpaceOver k n).left),
    IsImmersion i ∧ i ≫ (projectiveSpaceOver k n).hom = p

theorem main : ∀ (k : Type*) [Field k] [IsAlgClosed k],
    ∃ (d : ℕ) (Y : Scheme) (p : Y ⟶ Spec (CommRingCat.of k))
      (X : Scheme) (f : X ⟶ Y),
      0 < d ∧ AlgebraicGeometry.IsIntegral Y ∧ QuasiProjectiveOverField p ∧ Flat f ∧
        (∀ y : Y, IsClosed ({y} : Set Y) →
          IsProper (f.fiberToSpecResidueField y ≫ Y.fromSpecResidueField y ≫ p) ∧
          AlgebraicGeometry.IsIntegral (f.fiber y) ∧
          topologicalKrullDim (f.fiber y) = (↑(d : ENat) : WithBot ENat)) ∧
        ¬ IrreducibleSpace X := by
  sorry

end OMA.S_mo_235484
