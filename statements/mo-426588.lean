import Mathlib

/-!
# A Greenberg connecting morphism not induced by a morphism before realization

Source: https://mathoverflow.net/questions/426588/frobenius-kernel-by-greenberg-functor

This answers numbered question 1. For the affine line over the dual numbers
over the algebraic closure of the field of three elements, use the automorphism
that negates the square-zero coordinate. The target is the actual scheme
pullback. On residue-field points the Greenberg comparison is the canonical
base change of a section along this automorphism.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped DualNumber

namespace OMA.S_mo_426588

noncomputable section

abbrev K := AlgebraicClosure (ZMod 3)
abbrev R := K[ε]
abbrev base : Scheme := Spec (CommRingCat.of R)
abbrev line : Scheme := AffineSpace PUnit base
abbrev projection : line ⟶ base := line ↘ base

def signChange : R →+* R :=
  (TrivSqZeroExt.map (-(LinearMap.id : K →ₗ[K] K))).toRingHom

abbrev signOnBase : base ⟶ base := Spec.map (CommRingCat.ofHom signChange)
abbrev twistedLine : Scheme := pullback projection signOnBase

def linePoint (x : R) : base ⟶ line :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : PUnit => x))) ≫
    (AffineSpace.SpecIso PUnit (CommRingCat.of R)).inv

/-- The actual cartesian base change of the section represented by `x`. -/
def connectingPoint (x : R) : base ⟶ twistedLine :=
  pullback.lift (signOnBase ≫ linePoint x) (𝟙 _) (by
    have h : linePoint x ≫ projection = 𝟙 _ := by
      rw [linePoint, Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp,
        Spec.map_eq_id]
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      exact MvPolynomial.eval_C r
    rw [Category.assoc, h, Category.comp_id, Category.id_comp])

theorem main :
    IsArtinianRing R ∧
      LocallyOfFiniteType projection ∧
      Nonempty (IsLocalRing.ResidueField R ≃+* K) ∧
      (∀ x : R, (signChange x).fst = x.fst) ∧
      Function.Involutive signChange ∧ (signChange : R → R) ≠ id ∧
      ¬ ∃ f : line ⟶ twistedLine,
        f ≫ pullback.snd _ _ = projection ∧
          ∀ x : R, linePoint x ≫ f = connectingPoint x := by
  sorry

end

end OMA.S_mo_426588
