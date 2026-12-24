import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
Source: https://mathoverflow.net/questions/224394
Credit: @Kay0k1

Degree-one integral stability criterion for orthogonal groups in
characteristic two. Use the symmetry presentation data: vertices
are nonsingular vectors, adjacency means polar pairing one, and s v
is the involutory symmetry at v. Along an edge v,w the symmetry at
v+w conjugates s v to s w. We require this local relation, diameter
at most two, generation, and a character detecting one symmetry
(in applications the Dickson invariant). No compatibility of the
characters under stabilization is required.

We compute H1 as the abelianization: exactly two elements, and any
map preserving a distinguished symmetry induces an isomorphism.
This conditional result separates the group calculation from the
quadratic-space generation and incidence hypotheses; it gives no
rank bound and makes no claim in higher homological degrees.
-/

namespace OMA.S_mo_224394

structure Symmetries (G : Type) [Group G] where
  V : Type
  base : V
  edge : V → V → Prop
  s : V → G
  invol : ∀ v, s v * s v = 1
  localRel : ∀ v w, edge v w → ∃ u, s u * s v = s w * s u
  diameter : ∀ v w, v = w ∨ edge v w ∨ ∃ z, edge v z ∧ edge z w
  generate : ∀ g : G, ∃ l : List V, (l.map s).prod = g
  detect : ∃ (A : Type) (_ : CommGroup A) (d : G →* A), d (s base) ≠ 1

open Abelianization

theorem main :
    ∀ (G H : Type) [Group G] [Group H] (D : Symmetries G) (E : Symmetries H)
      (f : G →* H), f (D.s D.base) = E.s E.base →
      of (D.s D.base) ≠ 1 ∧
      (∀ x : Abelianization G, x = 1 ∨ x = of (D.s D.base)) ∧
      Function.Bijective (Abelianization.map f) := by
  sorry

end OMA.S_mo_224394
