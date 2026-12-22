import Mathlib

/-!
# When are free modules on sheaves of sets quasicoherent?

Source: https://mathoverflow.net/questions/263722 (Ingo Blechschmidt, 4 March 2017)
Credit: @sobrien032

“Does quasicoherence of $\mathcal{O}_X\langle\mathcal{E}\rangle$ imply that $\mathcal{E}$ is locally constant?”

`main` states the proposed implication for every scheme and every sheaf of sets on its Zariski space.

Conventions:
* `X` is Mathlib's `Scheme`, and `E` is a type-valued sheaf on the opens of its underlying
  topological space. The common universe for the scheme and values is arbitrary.
* `freeModule X E` first forms the presheaf of free modules over the section rings of
  `X.ringCatSheaf`, with basis `E(U)` on each open `U`, then sheafifies it over that same ring
  sheaf. Quasicoherence uses Mathlib's `SheafOfModules.IsQuasicoherent`.
* Local constancy means that each point has an open neighborhood on which the restricted sheaf
  is isomorphic to the sheafification of a constant presheaf. The constant set may depend on
  the neighborhood and may have any cardinality in the chosen universe, including zero.
* The stalk formula and étalé-space description explain the construction. The special cases
  motivate the implication, which is the single question asked. The internal-language
  discussion gives the author's motivation.
-/

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace OMA.S_mo_263722

/-- Sheafification of the presheaf sending an open to the free module on its sections of `E`. -/
noncomputable def freeModule (X : Scheme.{u}) (E : TopCat.Sheaf (Type u) X) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModules.freeObj E.obj)

/-- A sheaf of sets is locally constant if it restricts to a constant sheaf near each point. -/
def IsLocallyConstantSheaf (X : Scheme.{u}) (E : TopCat.Sheaf (Type u) X) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    ((U.sheafRestrict (C := Type u)).obj E).IsConstant (Opens.grothendieckTopology U)

/-- The proposed converse from quasicoherence of the free module to local constancy. -/
theorem main : ∀ (X : Scheme.{u}) (E : TopCat.Sheaf (Type u) X),
    (freeModule X E).IsQuasicoherent → IsLocallyConstantSheaf X E := by
  sorry

end OMA.S_mo_263722
