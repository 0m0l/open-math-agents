import Mathlib

/-! # Proper and flat morphism, geometric fibers nonempty, connected, and reduced implies isomorphism?
Source: MathOverflow question 324164
Let A be a Noetherian commutative ring and let f from X to Spec A be proper and flat.
Assume every geometric fiber is nonempty, connected, and reduced.
Mathlib includes nonemptiness in its notion of geometric connectedness.
The claim is that the natural map from A to the global sections of X is a ring isomorphism. -/

namespace OMA.S_mo_324164

open AlgebraicGeometry CategoryTheory

theorem main :
    ∀ (A : CommRingCat) [IsNoetherianRing ↑A] (X : Scheme) (f : X ⟶ Spec A),
      IsProper f → Flat f → GeometricallyConnected f → GeometricallyReduced f →
        IsIso ((Scheme.ΓSpecIso A).inv ≫ f.appTop) := by
  sorry

end OMA.S_mo_324164