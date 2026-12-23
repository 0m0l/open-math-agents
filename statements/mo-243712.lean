import Mathlib

/-!
# Generalised scheme of etale connected components

Source: https://mathoverflow.net/questions/243712
Credit: @bufoproover

For a scheme X, let et/X and Sm/X be the full subcategories of schemes over X
whose structure morphisms to X are étale and smooth, respectively. Morphisms
in both categories are all morphisms over X. Does the natural inclusion
i : et/X ⥤ Sm/X have a left adjoint for every scheme X?

The source motivates the question by proposing, over the spectrum of a field k,
the spectrum of the normalization of k in the global functions of the given
smooth scheme. A relative spectrum does not give such a construction in
general: a left adjoint must recover every étale object up to isomorphism,
and an étale scheme over X need not be affine over X.

The statement below gives the negative answer for the unrestricted categories:
there is a base scheme for which the inclusion is not a right adjoint.
The possible restrictions to affine or relatively affine objects mentioned
in the source are not imposed.
-/

namespace OMA.S_mo_243712

open CategoryTheory AlgebraicGeometry

abbrev smoothObjects (X : Scheme) : ObjectProperty (Over X) :=
  fun Y => Smooth Y.hom

noncomputable def inclusion (X : Scheme) :
    X.Etale ⥤ (smoothObjects X).FullSubcategory :=
  (smoothObjects X).lift (Scheme.Etale.forget X) (by
    intro Y
    change Smooth ((Scheme.Etale.forget X).obj Y).hom
    have h : AlgebraicGeometry.Etale ((Scheme.Etale.forget X).obj Y).hom := by
      first
      | exact Y.prop
      | cases Y <;> assumption
    apply (smooth_iff _).2
    intro U hU V hV e
    exact ((RingHom.etale_iff_formallyUnramified_and_smooth _).1
      ((etale_iff _).1 h hU hV e)).2)

theorem main : ¬ ∀ X : Scheme, (inclusion X).IsRightAdjoint := by
  sorry

end OMA.S_mo_243712
