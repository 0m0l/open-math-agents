import Mathlib

/-! # Null-homotopic cellular loops are elementary null-homotopic?
https://mathoverflow.net/questions/385381

A connected based CW 2-complex becomes a one-vertex cellular complex after
collapsing a maximal tree in its 1-skeleton. Its oriented non-tree edges are
letters, and its 2-cell attaching maps are words. In this standard cellular
presentation, `Cut` is exactly the elementary-homotopy relation: `spur` is
free cancellation and `face` inserts or deletes a subword going around a
2-cell. Thus the theorem is the van Kampen assertion asked for in the
question, in the maximal-tree normal form.
-/
namespace OMA.S_mo_385381

abbrev Word (A : Type*) := List (A × Bool)

inductive Cut {A : Type*} (R : Set (Word A)) : Word A → Word A → Prop
  | spur {x y} : FreeGroup.Red.Step x y → Cut R x y
  | face (p s r : Word A) : r ∈ R → Cut R (p ++ r ++ s) (p ++ s)

theorem main : ∀ (A : Type*) (R : Set (Word A)) (w : Word A),
    PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1 →
    Relation.EqvGen (Cut R) w [] := by sorry

end OMA.S_mo_385381
