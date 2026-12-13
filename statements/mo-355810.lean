import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Smooth affine curve with no immersion in projective plane

Source: https://mathoverflow.net/questions/355810
Credit: @tangodelta217

Question (1) asks for an example and explicitly welcomes fields that are
not algebraically closed. We quantify over the ground field. We describe
the affine curve as Spec R, so separatedness over k is automatic. We use
the standard grading of the polynomial ring in three variables for the
projective plane, and require the immersion to be over k.
-/

namespace OMA.S_mo_355810

open AlgebraicGeometry CategoryTheory MvPolynomial
noncomputable local instance (k : Type) [Field k] : GradedAlgebra (homogeneousSubmodule (Fin 3) k) :=
  MvPolynomial.gradedAlgebra

/-- The projective plane over k. -/
noncomputable abbrev plane (k : Type) [Field k] : Scheme :=
  Proj (homogeneousSubmodule (Fin 3) k)

/-- Its structure morphism, using constants in degree zero. -/
noncomputable def projection (k : Type) [Field k] :
    plane k ⟶ Spec (.of k) :=
  Proj.toSpecZero (homogeneousSubmodule (Fin 3) k) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (homogeneousSubmodule (Fin 3) k 0)))

theorem main :
    ∃ (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : Algebra k R),
      IsDomain R ∧ ringKrullDim R = 1 ∧ Algebra.FiniteType k R ∧
      Algebra.Smooth k R ∧
      ¬ ∃ f : Spec (.of R) ⟶ plane k,
        IsImmersion f ∧ f ≫ projection k = Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
  sorry

end OMA.S_mo_355810
