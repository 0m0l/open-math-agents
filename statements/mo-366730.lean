import Mathlib

/-!
Source: https://mathoverflow.net/questions/366730

Part 2b asks whether the singular fibers, when they occur over finitely many
points of the base, determine a deformation up to isomorphism over that base.
We state the proposed determination for proper flat families over the same
complex base, with smooth total spaces and the same smooth proper central
fiber at a marked closed complex point. The data of the singular fibers
include their positions and their isomorphism types over the residue fields.
The finite set of singular points may be empty.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_366730

noncomputable abbrev ComplexPoint : Scheme.{0} := Spec (CommRingCat.of ℂ)

def singularPoints {X S : Scheme.{0}} (f : X ⟶ S) : Set S :=
  {s | ¬ Smooth (f.fiberToSpecResidueField s)}

theorem main :
  ∀ (S X₀ X Y : Scheme.{0}) (p : S ⟶ ComplexPoint)
    (i : ComplexPoint ⟶ S) (p₀ : X₀ ⟶ ComplexPoint) (f : X ⟶ S) (g : Y ⟶ S)
    (hi : IsClosedImmersion i) (hi₀ : i ≫ p = 𝟙 ComplexPoint)
    (h₀ : IsProper p₀ ∧ Smooth p₀)
    (hf : Flat f ∧ IsProper f ∧ Smooth (f ≫ p))
    (hg : Flat g ∧ IsProper g ∧ Smooth (g ≫ p))
    (hf₀ : Nonempty (Over.mk (pullback.snd f i) ≅ Over.mk p₀))
    (hg₀ : Nonempty (Over.mk (pullback.snd g i) ≅ Over.mk p₀))
    (hD : IsClosed (singularPoints f) ∧ (singularPoints f).Finite)
    (hpos : singularPoints f = singularPoints g)
    (hfib : ∀ s ∈ singularPoints f,
      Nonempty (Over.mk (f.fiberToSpecResidueField s) ≅
        Over.mk (g.fiberToSpecResidueField s))),
    Nonempty (Over.mk f ≅ Over.mk g) := by
  sorry

end OMA.S_mo_366730
