import Mathlib

/-!
# Pushout of C*-algebras using generalised morphisms

Source: https://mathoverflow.net/questions/372841

The conjecture asks whether the pushout of a full corner inclusion along an arbitrary
generalised morphism exists and has its map from the other object again a full corner
inclusion. The square and its universal property use exact commutativity.

Objects are complex C*-algebras, possibly nonunital. A generalised morphism from A to B
is a strictly continuous, possibly degenerate *-homomorphism from A to M(B).
We represent it by its unique strictly continuous extension from M(A) to M(B),
as in the source's description of composition by strict completion. The strict
topology is pointwise norm convergence on both sides of multiplication by elements
of the underlying algebra. There is no requirement that a map preserve the unit of
a multiplier algebra.

For a projection p in M(B), a full corner inclusion has underlying range pBp
in B, is injective, and the complex linear span of BpB is norm dense in B.
The general statement allows an arbitrary second leg from the corner, including
the restriction of a generalised morphism from the ambient algebra as in the edit.
-/

namespace OMA.S_mo_372841

open scoped MultiplierAlgebra
open DoubleCentralizer

/-- The strict topology on the multiplier algebra of a C*-algebra. -/
noncomputable def strictTopology (A : Type) [NonUnitalCStarAlgebra A] : TopologicalSpace 𝓜(ℂ, A) :=
  TopologicalSpace.induced (fun m : 𝓜(ℂ, A) =>
    ((fun a : A => m.fst a), (fun a : A => m.snd a))) inferInstance

/-- A generalised morphism, represented on the multiplier algebras. -/
structure GeneralizedHom (A B : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] where
  hom : 𝓜(ℂ, A) →⋆ₙₐ[ℂ] 𝓜(ℂ, B)
  continuous : @Continuous _ _ (strictTopology A) (strictTopology B) hom

/-- The canonical inclusion of an algebra in its multiplier algebra. -/
noncomputable def embed (A : Type) [NonUnitalCStarAlgebra A] :
    A →⋆ₙₐ[ℂ] 𝓜(ℂ, A) :=
  DoubleCentralizer.coeHom

/-- The restriction of the morphism identifies the domain with a full corner. -/
def IsFullCorner {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : GeneralizedHom A B) : Prop :=
  Function.Injective (fun a => f.hom (embed A a)) ∧
    ∃ p : 𝓜(ℂ, B), star p = p ∧ p * p = p ∧
      Set.range (fun a => f.hom (embed A a)) =
        Set.range (fun b : B => embed B (p.fst (p.snd b))) ∧
      Dense (Submodule.span ℂ (Set.range fun xy : B × B => xy.1 * p.fst xy.2) : Set B)

/-- The pushout property expressed using the extended multiplier maps. -/
def IsPushout {A₀ A B D : Type} [NonUnitalCStarAlgebra A₀] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra D]
    (j : GeneralizedHom A₀ A) (f : GeneralizedHom A₀ B)
    (g : GeneralizedHom A D) (i : GeneralizedHom B D) : Prop :=
  g.hom.comp j.hom = i.hom.comp f.hom ∧
    ∀ (C : Type) [NonUnitalCStarAlgebra C]
      (u : GeneralizedHom A C) (v : GeneralizedHom B C),
      u.hom.comp j.hom = v.hom.comp f.hom →
      ∃! w : GeneralizedHom D C, w.hom.comp g.hom = u.hom ∧ w.hom.comp i.hom = v.hom

theorem main :
    ∀ (A₀ A B : Type) [NonUnitalCStarAlgebra A₀] [NonUnitalCStarAlgebra A]
      [NonUnitalCStarAlgebra B] (j : GeneralizedHom A₀ A) (f : GeneralizedHom A₀ B),
      IsFullCorner j →
      ∃ (D : Type) (_ : NonUnitalCStarAlgebra D)
        (g : GeneralizedHom A D) (i : GeneralizedHom B D),
        IsPushout j f g i ∧ IsFullCorner i := by
  sorry

end OMA.S_mo_372841
