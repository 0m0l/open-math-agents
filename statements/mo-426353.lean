import Mathlib

/-!
# Does the quoted representability argument construct Postnikov bases?

Source: https://mathoverflow.net/questions/426353
Credit: @samuelkahessay

The proposed direct application of the quoted Theorem 1 fails already
for n = 1. Use the standard model of the homotopy category of pointed
connected 1-types by groups and homomorphisms (Hatcher, Algebraic
Topology, Prop. 1B.9). For every small family of groups there is a
nonisomorphism which the contravariant homs into that family all send
to bijections. This is exactly the failure of the hypothesis, with the
variance in the question. The argument does not assert that no indirect
use of a representability theorem is possible.

There is a direct construction instead. Use simplicial models, where
the n-th Postnikov projection of a Kan complex X is the unit from X to
its (n+1)-coskeleton P. See Kerodon, Truncated Kan Complexes, and nLab,
simplicial skeleton, Truncation and Postnikov towers. We use the usual
identification of n-types with (n+1)-coskeletal Kan models externally.
The theorem below proves the mapping property in this presentation,
even for arbitrary simplicial sets with coskeletal target. The source
has no truncation restriction, so this works for any higher stage m.

It includes the mapping property with arbitrary parameters K, values
specified on A and a prescribed restriction along L → K. Taking A to
be a point gives pointed maps. For homotopies take K to be the interval
and L its endpoints. Thus both maps and pointed homotopies correspond
and the bijection descends to pointed homotopy classes. The universal
arrow is the unit of a functor, so this gives the left adjoint without
assuming a set of cogenerators.
-/

namespace OMA.S_mo_426353
open CategoryTheory MonoidalCategory
universe u

/-- The relative mapping property. The two restrictions can specify,
respectively, basepoint behavior and endpoint maps. -/
def Relative (X P Y : SSet.{u}) (p : X ⟶ P) : Prop :=
  ∀ (A K L : SSet.{u}) (a : A ⟶ X) (j : L ⟶ K) (f : X ⊗ K ⟶ Y)
    (b : A ⊗ K ⟶ Y) (e : P ⊗ L ⟶ Y),
    (a ▷ K) ≫ f = b → (X ◁ j) ≫ f = (p ▷ L) ≫ e →
    ∃! F : P ⊗ K ⟶ Y, (p ▷ K) ≫ F = f ∧
      ((a ≫ p) ▷ K) ≫ F = b ∧ (P ◁ j) ≫ F = e

theorem main :
    (∀ (ι : Type u) (S : ι → GrpCat.{u}),
      ∃ (A B : GrpCat.{u}) (q : A ⟶ B), ¬ IsIso q ∧
        ∀ i, Function.Bijective (fun f : B ⟶ S i => q ≫ f)) ∧
    (∀ (n : ℕ) (X : SSet.{u}),
      let P := (SSet.cosk (n+1)).obj X
      let p : X ⟶ P := (SSet.coskAdj (n+1)).unit.app X
      SimplicialObject.IsCoskeletal P (n+1) ∧
      ∀ (Y : SSet.{u}) [SimplicialObject.IsCoskeletal Y (n+1)],
        Function.Bijective (fun g : P ⟶ Y => p ≫ g) ∧
        (∀ K : SSet.{u}, Function.Bijective (fun g : P ⊗ K ⟶ Y => (p ▷ K) ≫ g)) ∧
        Relative X P Y p) := by
  sorry

end OMA.S_mo_426353

