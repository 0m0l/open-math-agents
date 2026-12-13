import Mathlib

/-!
# Factorizations of étale morphisms

Source: https://mathoverflow.net/questions/323186 (rj7k8, 2019-02-13; CC BY-SA).
Credit: @Toolbloxindex

Let `f : X ⟶ Y` be a finitely presented separated étale morphism of schemes, with `Y`
quasicompact and quasiseparated. Zariski’s main theorem gives a factorization through an
open immersion `j` followed by a finite morphism `g`. The question is “Can we choose $g$ to be flat?”

Conventions: All three schemes lie in the same arbitrary universe of Mathlib's `Scheme`.
Finite presentation means `LocallyOfFinitePresentation`, `QuasiCompact`, and `QuasiSeparated`
for the morphism. Separatedness and étaleness use `IsSeparated` and `Etale`. The target
conditions use `CompactSpace` and `QuasiSeparatedSpace` on its underlying topological space.
The composite `j ≫ g` applies `j` first. The factorization uses Mathlib's `IsOpenImmersion`,
`IsFinite`, and `Flat`.

Not stated here: The question comment's proposed counterexample involving a finite group quotient.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_323186

universe u

theorem main :
    ∀ {X Y : Scheme.{u}} (f : X ⟶ Y)
      [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f]
      [IsSeparated f] [Etale f] [CompactSpace Y] [QuasiSeparatedSpace Y],
      ∃ (Z : Scheme.{u}) (j : X ⟶ Z) (g : Z ⟶ Y),
        (j ≫ g = f) ∧ IsOpenImmersion j ∧ IsFinite g ∧ Flat g := by
  sorry

end OMA.S_mo_323186
