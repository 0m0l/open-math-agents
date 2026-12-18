import Mathlib

namespace OMA.S_mo_477471

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

universe u

/-- The automorphism group of the base change of X to S, over S. -/
abbrev RelativeAut {B : Scheme.{u}} (X S : Over B) :=
  Aut (Over.mk (fst S X))

/-- The group-valued functor of relative automorphisms of X is represented by G. -/
def RepresentsAut {B : Scheme.{u}} (X G : Over B) [GrpObj G] : Prop :=
  ∃ e : ∀ S : Over B, (S ⟶ G) ≃* RelativeAut X S,
    ∀ (S T : Over B) (f : T ⟶ S) (g : S ⟶ G),
      (e T (f ≫ g)).hom.left ≫ (f ▷ X) = (f ▷ X) ≫ (e S g).hom.left

theorem main :
    ∀ (k : Type u) [Field k] (X G : Over (Spec (CommRingCat.of k)))
      [IsProper X.hom] [GrpObj G] [LocallyOfFiniteType G.hom],
      RepresentsAut X G →
      ∃ (H : Over (Spec (CommRingCat.of k))) (_ : GrpObj H) (i : H ⟶ G),
        IsMonHom i ∧ IsOpenImmersion i.left ∧ IsClosedImmersion i.left ∧
        (∀ x : (Spec (CommRingCat.of k)),
          Set.range i.left = connectedComponent (η[G].left x)) ∧
        LocallyOfFiniteType H.hom ∧ QuasiCompact H.hom := by sorry

end OMA.S_mo_477471
