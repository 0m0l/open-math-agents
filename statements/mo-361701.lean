import Mathlib

/-!
# An explicit free left fibration

Source: https://mathoverflow.net/questions/361701

The question asks for a construction of the free left fibration without passing through
its classifying functor, and in particular for an explicit covariant fibrant replacement.
Here is the left horn construction. Given a map of simplicial sets `p : X → C`,
attach fillers for left horns over `C`, then take the colimit of the resulting countable
sequence. This gives a functorial factorization `X → E → C`. The first map is a
countable composite of pushouts of coproducts of left horn inclusions and is left anodyne.
The second map is a left fibration.

This is a model for the free left fibration when `X` and `C` are quasicategories,
and applies in particular to a cocartesian fibration as in the question. The construction
works for all simplicial sets. A left anodyne map over `C` is a covariant trivial
cofibration and a left fibration over `C` is covariantly fibrant (Lurie, Higher Topos
Theory, Proposition 2.1.4.9 and the dual of Corollary 2.2.3.12).
-/

namespace OMA.S_mo_361701

open CategoryTheory MorphismProperty

universe u

/-- The horns `Λ[n,i] → Δ[n]` for `n ≥ 1` and `0 ≤ i < n`.
The index in the supremum is one less than the simplex dimension. -/
def leftHorns : MorphismProperty SSet.{u} :=
  ⨆ n : ℕ, MorphismProperty.ofHoms
    (fun i : Fin (n + 1) ↦ (SSet.horn.{u} (n + 1) i.castSucc).ι)

/-- Left fibrations have the right lifting property against every left horn. -/
def leftFibrations : MorphismProperty SSet.{u} :=
  leftHorns.rlp

/-- Left anodyne maps have the left lifting property against every left fibration. -/
def leftAnodyne : MorphismProperty SSet.{u} :=
  leftFibrations.llp

theorem main :
    ∃ F : FunctorialFactorizationData (leftAnodyne.{u}) (leftFibrations.{u}),
      ∀ f : Arrow SSet.{u},
        transfiniteCompositionsOfShape (coproducts.{u} leftHorns.{u}).pushouts ℕ
          (F.i.app f) := by
  sorry

end OMA.S_mo_361701
