import Mathlib

/-!
# Uniform simplex homotopies and absolute weak equivalences

MathOverflow question by Zhen Lin, https://mathoverflow.net/questions/510536

This states the direct converse of Proposition 2, the concrete candidate for
the characterization suggested in the post. A simplex is represented by its
Yoneda map from the standard simplex. For each degree one bound applies to all
target simplices. Homotopy length counts elementary simplicial homotopies in a
zigzag, with each step allowed to have either orientation. Choosing a source
simplex for each target simplex is expressed by pointwise existence.

Exponentiation by a discrete set is the simplicial product indexed by that set.
The products range over sets in the universe of the simplicial sets, which
includes the sets of simplices used in Proposition 1. Weak homotopy equivalence
is tested on geometric realization. The map must give a bijection on path
components and, at every source base point, a bijection on homotopy classes of
based cubical loops in every positive dimension.
-/

namespace OMA.S_mo_510536

open CategoryTheory
open scoped Simplicial Topology

universe u

private def postcompose {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {N : Type} {x : X} (f : C(X, Y)) (loop : GenLoop N X x) : GenLoop N Y (f x) :=
  ⟨f.comp loop.val, fun t ht => congrArg f (loop.property t ht)⟩

private def IsWeakHomotopyEquivalence {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Prop :=
  (∀ y : Y, ∃ x : X, Joined (f x) y) ∧
  (∀ x x' : X, Joined (f x) (f x') → Joined x x') ∧
  ∀ (n : ℕ) (x : X),
    (∀ q : GenLoop (Fin (n + 1)) Y (f x),
      ∃ p : GenLoop (Fin (n + 1)) X x, GenLoop.Homotopic (postcompose f p) q) ∧
    (∀ p q : GenLoop (Fin (n + 1)) X x,
      GenLoop.Homotopic (postcompose f p) (postcompose f q) → GenLoop.Homotopic p q)

private def HasBoundedHomotopy {D X : SSet.{u}} (k : ℕ) (f g : D ⟶ X) : Prop :=
  ∃ (m : ℕ) (steps : Fin (m + 1) → (D ⟶ X)),
    m ≤ k ∧ steps 0 = f ∧ steps (Fin.last m) = g ∧
    ∀ i : Fin m,
      Nonempty (SSet.Homotopy (steps i.castSucc) (steps i.succ)) ∨
      Nonempty (SSet.Homotopy (steps i.succ) (steps i.castSucc))

theorem main :
    ∀ (X Y : SSet.{u}) (f : X ⟶ Y),
      (∀ n : ℕ, ∃ k : ℕ, ∀ b : Δ[n] ⟶ Y,
        ∃ a : Δ[n] ⟶ X, HasBoundedHomotopy k (a ≫ f) b) →
      ∀ P : Type u,
        IsWeakHomotopyEquivalence
          (SSet.toTop.map (Limits.Pi.map (f := fun _ : P => X) (g := fun _ : P => Y)
            (fun _ : P => f))).hom := by
  sorry

end OMA.S_mo_510536
