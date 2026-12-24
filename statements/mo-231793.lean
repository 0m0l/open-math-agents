import Mathlib

/-!
# A question about the adjunction between pushforward and pullback of sheaves

Source: https://mathoverflow.net/questions/231793 (Rick Samuelson, 21 February 2016)
Credit: @sobrien032

Claim: $\eta_* \eta^* (M) = M \otimes_{\mathcal{O}_{X}} \underline{K} $, where $\underline{K}$ is the constant sheaf on $X$.

`main` states the asserted isomorphism of sheaves of modules for every integral scheme
and every quasi-coherent sheaf of modules on it.

* `X.functionField` is the stalk of the structure sheaf at `genericPoint X`.
  The map `genericInclusion X` is the canonical morphism from the spectrum of that stalk.
* `constantFunctionField X` models the constant sheaf of function-field scalars by the
  direct image of the structure sheaf of `Spec K`. On any nonempty open, the inverse
  image is the whole one-point spectrum, with ring of sections canonically `K`.
  The scalar map is the germ at the generic point. The empty open has the zero ring of
  sections. This is the sheaf of locally constant `K`-valued functions, since every
  nonempty open of an irreducible space is connected.
* `moduleTensor` sheafifies the sectionwise tensor product over the structure sheaf.
  The equality of sheaves is read as an isomorphism in `X.Modules`. The comparison
  is induced by the unit of the pullback–pushforward adjunction.
* The paper context and request for an explanation motivate the claim and add no
  hypotheses or separate mathematical conclusion.
-/

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

namespace OMA.S_mo_231793

universe u

noncomputable def genericInclusion (X : Scheme.{u}) [IsIntegral X] : Spec X.functionField ⟶ X :=
  X.fromSpecStalk (genericPoint X)

noncomputable def constantFunctionField (X : Scheme.{u}) [IsIntegral X] : X.Modules :=
  (Scheme.Modules.pushforward (genericInclusion X)).obj
    (SheafOfModules.unit (Spec X.functionField).ringCatSheaf)

noncomputable def moduleTensor {X : Scheme.{u}} (M N : X.Modules) :
    X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val N.val)

/-- The generic-point projection formula for quasi-coherent modules. -/
theorem main : ∀ (X : Scheme.{u}) [IsIntegral X]
    (M : X.Modules) [SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) M],
    Nonempty ((Scheme.Modules.pushforward (genericInclusion X)).obj
      ((Scheme.Modules.pullback (genericInclusion X)).obj M) ≅
      moduleTensor M (constantFunctionField X)) := by
  sorry

end OMA.S_mo_231793
