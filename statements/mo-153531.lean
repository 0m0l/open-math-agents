import Mathlib

/-!
# Categorical characterization of surjectivity in Chevalley's theorem

Source: https://mathoverflow.net/questions/153531

The post asks what surjectivity means in Chevalley's affineness theorem for finite
morphisms of Noetherian separated schemes, and how to characterize it categorically.

A morphism is surjective on the underlying spaces exactly when pullback along it
reflects initial objects: for each scheme Z over the target, if the pullback is
initial, then Z is initial. This holds for arbitrary schemes and hence also for
the finite morphisms in the question. Even among finite morphisms from affine
Noetherian separated schemes to Noetherian separated schemes, surjectivity does
not imply epimorphism. The same example rules out strict epimorphisms, which
are epimorphisms.

The result answers the question about the surjectivity hypothesis in Chevalley's
theorem.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_153531

universe u

/-- The condition on initial objects is expressed only in the category of schemes. -/
def ReflectsInitialPullbacks {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (Z : Scheme.{u}) (g : Z ⟶ Y),
    Nonempty (IsInitial (pullback f g)) → Nonempty (IsInitial Z)

theorem main :
    (∀ (X Y : Scheme.{u}) (f : X ⟶ Y), Surjective f ↔ ReflectsInitialPullbacks f) ∧
    (∃ (X Y : Scheme.{0}) (f : X ⟶ Y),
      IsAffine X ∧ AlgebraicGeometry.IsNoetherian X ∧ AlgebraicGeometry.IsNoetherian Y ∧
      X.IsSeparated ∧ Y.IsSeparated ∧ IsFinite f ∧ Surjective f ∧ ¬ Epi f) := by
  sorry

end OMA.S_mo_153531
