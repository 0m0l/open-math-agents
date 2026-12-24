import Mathlib

/-!
# Classification of restricted Lie algebras of reductive groups
Source: https://mathoverflow.net/questions/458595

The post asks whether two reductive groups over a finite field can have
isomorphic ordinary Lie algebras but different restricted Lie algebras,
and asks the same question for ordinary universal enveloping algebras.

Over every finite field, the split two-dimensional torus and the restriction
of scalars of the multiplicative group from the quadratic extension give
such a pair. The statement uses their group-valued functors of points and
checks their splitting over the quadratic extension by natural isomorphisms.
It identifies the tangent operators of both groups in the left regular
representations, then compares their commutator Lie algebras and their
endomorphism pth powers. Ordinary enveloping algebras are functorial in
ordinary Lie isomorphisms. The source post had no posted answer.
-/

namespace OMA.S_mo_458595

open CategoryTheory
open scoped TensorProduct

/-- The functor of points of the restriction of scalars of the units group. -/
noncomputable def unitsGroup (k A : Type) [CommRing k] [CommRing A] [Algebra k A] :
    CommAlgCat k ⥤ CommGrpCat where
  obj R := CommGrpCat.of (R ⊗[k] A)ˣ
  map f := CommGrpCat.ofHom (Units.map
    (Algebra.TensorProduct.map f.hom (AlgHom.id k A)).toMonoidHom)
  map_id R := by
    apply CommGrpCat.ext
    intro x
    apply Units.ext
    change Algebra.TensorProduct.map (AlgHom.id k R) (AlgHom.id k A) (x : R ⊗[k] A) = x
    simp
  map_comp f g := by
    apply CommGrpCat.ext
    intro x
    apply Units.ext
    change Algebra.TensorProduct.map (g.hom.comp f.hom) (AlgHom.id k A) (↑x) =
      Algebra.TensorProduct.map g.hom (AlgHom.id k A)
        (Algebra.TensorProduct.map f.hom (AlgHom.id k A) (↑x))
    rw [← AlgHom.comp_id (AlgHom.id k A), Algebra.TensorProduct.map_comp]
    simp

/-- Scalar restriction on test algebras, used to base-change a functor of points. -/
def restrictAlgebras (k L : Type) [CommRing k] [CommRing L] [Algebra k L] :
    CommAlgCat L ⥤ CommAlgCat k where
  obj R :=
    letI := (algebraMap L R).comp (algebraMap k L) |>.toAlgebra
    CommAlgCat.of k R
  map {R S} f :=
    letI : Algebra k R := (algebraMap L R).comp (algebraMap k L) |>.toAlgebra
    letI : Algebra k S := (algebraMap L S).comp (algebraMap k L) |>.toAlgebra
    CommAlgCat.ofHom
      { toRingHom := f.hom.toRingHom
        commutes' := fun a => f.hom.commutes (algebraMap k L a) }

/-- The split rank-two multiplicative group on algebras over the base. -/
def splitGroup (k : Type) [CommRing k] : CommAlgCat k ⥤ CommGrpCat where
  obj R := CommGrpCat.of (Rˣ × Rˣ)
  map f := CommGrpCat.ofHom
    ((Units.map f.hom.toMonoidHom).prodMap (Units.map f.hom.toMonoidHom))

/-- Infinitesimal points reducing to the identity. -/
noncomputable def tangentPoints (k A : Type)
    [CommRing k] [CommRing A] [Algebra k A] :
    Subgroup ((unitsGroup k A).obj (CommAlgCat.of k (TrivSqZeroExt k k))) :=
  ((unitsGroup k A).map
    (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k))).hom.ker

/-- A dual number chart computes the differential of the left regular representation. -/
def tangentChart (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
    (e : (TrivSqZeroExt k k ⊗[k] A) ≃ₐ[k] TrivSqZeroExt A A) : Prop :=
  (∀ (d : TrivSqZeroExt k k) (a : A), e (d ⊗ₜ[k] a) = (d.fst • a, d.snd • a)) ∧
  ∀ T : Module.End k A,
    T ∈ (Algebra.lmul k A).range ↔
      ∃ u : tangentPoints k A, T = Algebra.lmul k A (e (Units.val (show (TrivSqZeroExt k k ⊗[k] A)ˣ from u.val))).snd

theorem main :
    (∀ (k : Type) [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p],
      let L := FiniteField.Extension k p 2
      let V := (Algebra.lmul k (k × k)).range
      let W := (Algebra.lmul k L).range
      letI : LieRing V := LieRing.ofAssociativeRing
      letI : LieRing W := LieRing.ofAssociativeRing
      Nonempty (unitsGroup k (k × k) ≅ splitGroup k) ∧
      Nonempty (restrictAlgebras k L ⋙ unitsGroup k L ≅ splitGroup L) ∧
      (∃ e, tangentChart k (k × k) e) ∧ (∃ e, tangentChart k L e) ∧
      Nonempty (V ≃ₗ⁅k⁆ W) ∧
      ¬ ∃ e : V ≃ₗ⁅k⁆ W, ∀ a, e (a ^ p) = (e a) ^ p) ∧
    (∀ (k : Type) [Field k] (A B : Type) [LieRing A] [LieRing B]
      [LieAlgebra k A] [LieAlgebra k B],
      Nonempty (A ≃ₗ⁅k⁆ B) →
      Nonempty (UniversalEnvelopingAlgebra k A ≃ₐ[k] UniversalEnvelopingAlgebra k B)) := by
  sorry

end OMA.S_mo_458595
