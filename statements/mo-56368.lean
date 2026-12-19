import Mathlib

/-!
# Does the Grothendieck ring inject to the Grothendieck group?

Source: https://mathoverflow.net/questions/56368
Asked by Andrew Critch.
Credit: @evnsnclr

For every Noetherian scheme, is the canonical map from the Grothendieck ring of locally free
coherent sheaves to the Grothendieck group of coherent sheaves injective?

The opening sentence says To a Noetherian scheme X, so the scheme has Mathlib's Noetherian
hypothesis. Over such a scheme, coherent means locally finitely presented as an
`𝒪_X`-module. The phrase locally free coherent sheaves (essentially vector bundles)
means that each point has an open neighborhood on which the sheaf is a finite free module,
with the rank allowed to vary across neighborhoods.

The sentence beginning First consider the free abelian group on generators specifies the
generators, and the following sentence specifies the subgroup spanned by the relations of
short exact sequences. We use sheaves themselves as generators. The relation of a short
exact sequence given by an isomorphism followed by the zero map identifies isomorphic
generators, since the all-zero sequence already kills the zero sheaf generator.
The sentence beginning There is an inclusion map specifies the map on generators.
Injectivity of this map of modules is injectivity of its underlying additive map, so the
quotient for locally free coherent sheaves uses the additive group of the Grothendieck ring.

The linked answer to which Hailong Dao's comment refers gives the cuspidal affine curve
over the complex numbers as a counterexample.
See https://mathoverflow.net/a/27790.

Control on Spec of the field with two elements. Enumerating linear maps between vector
spaces of dimensions zero through two gave 18 short exact sequences. Both presentations
had the same relations, namely [0] and 2[1] − [2] in the basis indexed by dimension.
Both quotients in this check were identified with ℤ by dimension, and the map was the
identity on the dimension-one generator.

-/

namespace OMA.S_mo_56368

open AlgebraicGeometry CategoryTheory

universe u

abbrev IsCoherent {X : Scheme.{u}} (M : X.Modules) : Prop :=
  SheafOfModules.IsFinitePresentation M

def IsFiniteLocallyFree {X : Scheme.{u}} (M : X.Modules) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (n : ℕ), x ∈ U ∧
    Nonempty (M.restrict U.ι ≅ SheafOfModules.free (ULift.{u} (Fin n)))

def exactRelations {X : Scheme.{u}} (P : X.Modules → Prop) :
    AddSubgroup (FreeAbelianGroup { M : X.Modules // P M }) :=
  AddSubgroup.closure
    {r | ∃ (S : ShortComplex X.Modules) (_ : S.ShortExact)
        (h₁ : P S.X₁) (h₂ : P S.X₂) (h₃ : P S.X₃),
      r = FreeAbelianGroup.of ⟨S.X₁, h₁⟩ - FreeAbelianGroup.of ⟨S.X₂, h₂⟩ +
        FreeAbelianGroup.of ⟨S.X₃, h₃⟩}

abbrev GrothendieckGroup {X : Scheme.{u}} (P : X.Modules → Prop) :=
  FreeAbelianGroup { M : X.Modules // P M } ⧸ exactRelations P

def grothendieckInclusion {X : Scheme.{u}} {P Q : X.Modules → Prop}
    (h : ∀ M, P M → Q M) : GrothendieckGroup P →+ GrothendieckGroup Q :=
  QuotientAddGroup.map (exactRelations P) (exactRelations Q)
    (FreeAbelianGroup.map fun M ↦ ⟨M.val, h M.val M.property⟩) (by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨S, hS, h₁, h₂, h₃, rfl⟩
      apply AddSubgroup.subset_closure
      exact ⟨S, hS, h _ h₁, h _ h₂, h _ h₃, by simp⟩)

theorem main : ∀ (X : Scheme.{u}) [IsNoetherian X],
    Function.Injective
      (grothendieckInclusion (P := fun M : X.Modules ↦ IsCoherent M ∧ IsFiniteLocallyFree M)
        (Q := IsCoherent) fun _ hM ↦ hM.1) := by
  sorry

end OMA.S_mo_56368
