import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Topology of the space of apparent contour types

Source: https://mathoverflow.net/questions/103646 (Fly by Night)
Credit: @samuelkahessay

We describe the quotient for both homeomorphisms (k = 0) and smooth
diffeomorphisms (k = ∞). We describe the quotient map relating them and
give an exact two-point example. A unit normal
represents a plane. Opposite normals give identical projections and contours,
so taking this quotient of the sphere also quotients the projective plane.

At a regular point the projection restricted to the tangent plane loses rank
exactly when its kernel direction belongs to that plane, i.e. df(x)n = 0.
We transport a plane and its contour together by an ambient equivalence.
A plane equivalence extends by the identity in the normal coordinates.
An ambient equivalence carrying one plane to the other restricts to one
between the planes.
-/

namespace OMA.S_mo_103646

open Metric Set
open scoped RealInnerProductSpace ContDiff

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Direction := ↥(sphere (0 : Space) 1)

def RegularLevel (f : Space → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ∀ x, f x = 0 → Function.Surjective (fderiv ℝ f x)

def plane (n : Direction) : Set Space := {x | ⟪n.val, x⟫ = 0}

noncomputable def project (n : Direction) (x : Space) : Space :=
  x - ⟪n.val, x⟫ • n.val

def contour (f : Space → ℝ) (n : Direction) : Set Space :=
  project n '' {x | f x = 0 ∧ fderiv ℝ f x n.val = 0}

def types (f : Space → ℝ) (k : ℕ∞ω) : Setoid Direction where
  r n m := ∃ h : Space ≃ₜ Space, ContDiff ℝ k h ∧ ContDiff ℝ k h.symm ∧
    h '' plane n = plane m ∧ h '' contour f n = contour f m
  iseqv := by
    constructor
    · intro n
      exact ⟨Homeomorph.refl _, contDiff_id, contDiff_id, image_id _, image_id _⟩
    · rintro n m ⟨h, hs, ht, hp, hc⟩
      refine ⟨h.symm, ht, hs, ?_, ?_⟩
      · rw [← hp, image_image]
        simp
      · rw [← hc, image_image]
        simp
    · rintro n m l ⟨h, hs, ht, hp, hc⟩ ⟨g, gs, gt, gp, gc⟩
      refine ⟨h.trans g, gs.comp hs, ht.comp gt, ?_, ?_⟩
      · rw [← gp, ← hp, image_image]; rfl
      · rw [← gc, ← hc, image_image]; rfl

theorem main :
    (∀ f : Space → ℝ, RegularLevel f → ∀ k : ℕ∞ω,
      CompactSpace (Quotient (types f k)) ∧ PathConnectedSpace (Quotient (types f k)) ∧
      (T1Space (Quotient (types f k)) ↔
        ∀ n : Direction, IsClosed {m | (types f k).r m n}) ∧
      ∀ j ≤ k, ∃ q : Quotient (types f k) → Quotient (types f j),
        Topology.IsQuotientMap q ∧
        ∀ n, q (Quotient.mk (types f k) n) = Quotient.mk (types f j) n) ∧
    (∃ f : Space → ℝ, RegularLevel f ∧ ∀ k : ℕ∞ω,
      ∃ a b : Quotient (types f k), a ≠ b ∧ (∀ c, c = a ∨ c = b) ∧
        IsOpen ({a} : Set (Quotient (types f k))) ∧
        ¬ IsOpen ({b} : Set (Quotient (types f k))) ∧
        ∀ n, Quotient.mk (types f k) n = a ↔ contour f n = ∅) := by
  sorry

end OMA.S_mo_103646
