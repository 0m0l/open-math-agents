import Mathlib

namespace OMA.S_mo_295712

open Set

/-! https://mathoverflow.net/questions/295712
Can the player moving first force the final separator in the unit square to contain a
relatively clopen Jordan curve surrounding the designated point? This formalizes the
specific planar question. The square has its subspace topology and its boundary starts
in the second closed set. Each strategy sees the round number, the complete earlier
history in reverse order, and the present position. One round contains one move by
each player. Taking the union of the positions after completed rounds includes the
intermediate moves because both sets increase. Surrounding means that the component
of the point in the planar complement of the curve is bounded.
There was no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

abbrev Square := unitInterval × unitInterval

def border : Set Square := {x | x.1=0 ∨ x.1=1 ∨ x.2=0 ∨ x.2=1}

def plane (x : Square) : ℝ × ℝ := (x.1.val,x.2.val)

structure Position where
  A : Set Square
  B : Set Square
  closedA : IsClosed A
  closedB : IsClosed B
  apart : Disjoint A B

def Follows (p q : Position) : Prop := p.A ⊆ interior q.A ∧ p.B ⊆ interior q.B

abbrev Strategy := ℕ → List Position → (p : Position) → {q : Position // Follows p q}

def trace (s t : Strategy) (p : Position) : ℕ → List Position × Position
  | 0 => ([],p)
  | k+1 =>
    let h := trace s t p k
    let q := (s k h.1 h.2).val
    (q :: h.2 :: h.1,(t k (h.2 :: h.1) q).val)

def separator (s t : Strategy) (p : Position) : Set Square :=
  ((⋃ k, (trace s t p k).2.A) ∪ (⋃ k, (trace s t p k).2.B))ᶜ

def surrounds (a : Square) (D : Set Square) : Prop :=
  (∃ f : Circle → Square, Topology.IsEmbedding f ∧ Set.range f = D) ∧
  plane a ∉ plane '' D ∧ Bornology.IsBounded (connectedComponentIn (plane '' D)ᶜ (plane a))

theorem main : ∀ (a : Square) (p : Position), a ∉ border → p.A = {a} → border ⊆ p.B →
    ∃ s : Strategy, ∀ t : Strategy, ∃ D : Set Square,
      D ⊆ separator s t p ∧ IsClosed D ∧ IsClosed (separator s t p \ D) ∧ surrounds a D := by
  sorry

end OMA.S_mo_295712
