import Mathlib

/-!
# Equivariant form of Nagata's compactification theorem?

Source: https://mathoverflow.net/questions/224509
Credit: @SirMacke

Question: given a finite group `G` acting on an algebraic variety `X` over `ℂ`, is there always
a proper variety `X̄` with a `G`-action such that `X → X̄` is a `G`-equivariant open dense
embedding?

Conventions (standard reading):
* an algebraic variety over `ℂ` is an integral scheme `X` with a separated morphism of finite type
  `X ⟶ Spec ℂ` (finite type = locally of finite type + quasi-compact);
* a proper variety is an integral scheme with a proper structure morphism to `Spec ℂ`;
* an action of `G` on a variety is a group homomorphism `G →* Aut X` whose image consists of
  automorphisms over `ℂ` (commuting with the structure morphism);
* `X → X̄` is a morphism over `ℂ` that is an open immersion with dense image, and it is
  `G`-equivariant: `j ∘ ρ(g) = ρ̄(g) ∘ j` for every `g`.
The statement below is the affirmative answer.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_224509

theorem main :
    ∀ (G : Type) [Group G] [Finite G]
      (X : Scheme.{0}) (sX : X ⟶ Spec (.of ℂ)) [IsIntegral X]
      [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sX]
      (ρ : G →* Aut X), (∀ g : G, (ρ g).hom ≫ sX = sX) →
    ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (ρY : G →* Aut Y) (j : X ⟶ Y),
      IsIntegral Y ∧ IsProper sY ∧ (∀ g : G, (ρY g).hom ≫ sY = sY) ∧
      IsOpenImmersion j ∧ Dense (Set.range j.base) ∧ j ≫ sY = sX ∧
      ∀ g : G, (ρ g).hom ≫ j = j ≫ (ρY g).hom := by
  sorry

end OMA.S_mo_224509
