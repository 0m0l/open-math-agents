import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Data.Complex.Basic

/-!
# MO 296792. Algebraic to analytic de Rham on the Zariski site

Use the site of affine opens of X, with J the induced Zariski topology.
We work with complexes of complex vector spaces: d is not O-linear.
The analytic complex means holomorphic differential forms with their
exterior differential, not a termwise O-linear pullback of d.

The following describes precisely the inputs to the sheaf comparison.
On the affine basis use the presheaf complexes
* A(U) = algebraic forms on U,
* H(U) = holomorphic forms on U^an,
* B(U) = smooth singular cochains on U^an with complex coefficients,
* R(U) = sections over U^an of a fixed bounded-below injective
  resolution of the analytic de Rham complex.

The inclusion into holomorphic forms followed by the resolution map
represents the question's natural arrow: A is the algebraic complex
restricted to the basis, R is the restriction of the pushed-forward
resolution computing Rp_*. The two integration maps agree on algebraic
forms by definition. We use the following classical results over ℂ,
stated on individual affine opens only:
1. Grothendieck's affine algebraic de Rham theorem, in its period form.
2. The holomorphic de Rham theorem on Stein manifolds.
3. Cartan B for the individual coherent holomorphic form sheaves,
   so their bounded complex computes its derived sections on a Stein open.
Here every smooth affine U has Stein analytification. No comparison
between A and H or between A and R is assumed. Exact sheafification
is applied after proving the comparison at the presheaf level; the
argument works for any topology on this basis admitting sheafification.
-/

open CategoryTheory AlgebraicGeometry

namespace OMA.S_mo_296792

abbrev Forms (X : Scheme.{0}) :=
  CochainComplex (X.affineOpensᵒᵖ ⥤ ModuleCat.{0} ℂ) ℕ

def onAffines {X : Scheme.{0}} {K L : Forms X} (u : K ⟶ L) : Prop :=
  ∀ U : X.affineOpensᵒᵖ, QuasiIso
    ((((evaluation X.affineOpensᵒᵖ (ModuleCat.{0} ℂ)).obj U).mapHomologicalComplex
      (ComplexShape.up ℕ)).map u)

theorem main : ∀ (X : Scheme.{0}) (J : GrothendieckTopology X.affineOpens)
    [HasSheafify J (ModuleCat.{0} ℂ)]
    (A H B R : Forms X)
    (inc : A ⟶ H) (res : H ⟶ R) (alg : A ⟶ B) (hol : H ⟶ B),
    inc ≫ hol = alg →
    onAffines alg → onAffines hol → onAffines res →
    QuasiIso (((presheafToSheaf J (ModuleCat.{0} ℂ)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (inc ≫ res)) := by
  sorry

end OMA.S_mo_296792
