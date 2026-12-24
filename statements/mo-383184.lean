import Mathlib

/-!
# Fibrewise very ampleness and relative very ampleness

Source: https://mathoverflow.net/questions/383184
Credit: @xstreck1
-/

namespace OMA.S_mo_383184

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules

/-- An invertible sheaf is locally isomorphic to the structure sheaf. -/
def LineBundle {X : Scheme} (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- The pullback of a global section results from the adjunction unit. -/
noncomputable def pullSection {X T : Scheme} (f : T ⟶ X) (L : X.Modules)
    (s : Γ(L, ⊤)) : Γ((Scheme.Modules.pullback f).obj L, ⊤) :=
  Hom.app ((pullbackPushforwardAdjunction f).unit.app L) ⊤ s

/-- On an affine base the complete linear system defines a map to projective
space if the sections generate at every point. It is a monomorphism exactly
when its invertible quotients distinguish all scheme-valued points: two
quotients define the same point iff an isomorphism identifies their sections.
For the proper morphisms here, such a monomorphism is a closed immersion. -/
def VeryAmpleOnAffineBase {X S : Scheme.{0}} (f : X ⟶ S) (L : X.Modules) : Prop :=
  (∀ x : X, ∃ s : Γ(L, ⊤), pullSection (X.fromSpecResidueField x) L s ≠ 0) ∧
  ∀ (T : Scheme.{0}) (a b : T ⟶ X), a ≫ f = b ≫ f →
    (∃ e : (Scheme.Modules.pullback a).obj L ≅ (Scheme.Modules.pullback b).obj L,
      ∀ s : Γ(L, ⊤), Hom.app e.hom ⊤ (pullSection a L s) = pullSection b L s) →
    a = b

/-- Relative very ampleness is local on the base for a proper morphism
(Stacks Project, Section 29.39). -/
def RelativelyVeryAmple {X S : Scheme.{0}} (f : X ⟶ S) (L : X.Modules) : Prop :=
  ∀ s : S, ∃ V : S.Opens, s ∈ V ∧ IsAffineOpen V ∧
    VeryAmpleOnAffineBase (Limits.pullback.snd f V.ι)
      ((Scheme.Modules.pullback (Limits.pullback.fst f V.ι)).obj L)

theorem main :
    ∀ (X S : Scheme.{0}) (f : X ⟶ S) (L : X.Modules),
      IsProper f → LineBundle L →
      (∀ s : S, let i := S.fromSpecResidueField s
        VeryAmpleOnAffineBase (Limits.pullback.snd f i)
          ((Scheme.Modules.pullback (Limits.pullback.fst f i)).obj L)) →
      RelativelyVeryAmple f L := by
  sorry

end OMA.S_mo_383184
