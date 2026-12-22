import Mathlib

/-! # Mori dream surfaces with only contractions to projective spaces are del Pezzo
Source: https://mathoverflow.net/questions/497922

Counterexample in the lattice-polytope model for polarized projective toric surfaces
(over ℂ). Use the **normal** toric surface of the lattice parallelogram [0,u]+[0,v].
Its complete simplicial projective fan gives a Q-factorial Mori dream surface.
Nef classes in polygon coordinates are the edge multipliers of polygons with this
normal fan or a coarsening, modulo translation: they are nonnegative and the
oriented edges sum to zero. This includes degenerate polygons. The target of the
semiample contraction is the normal toric variety of the resulting polygon, in
its affine span. In particular any segment gives P¹. At the vertex 0 the fixed
point is smooth iff the primitive edge directions form a lattice basis.
-/
namespace OMA.S_mo_497922

abbrev Lattice := ℤ × ℤ
abbrev Edges := Fin 4 → ℝ

def det (u v : Lattice) : ℤ := u.1*v.2-u.2*v.1

def primitive (u : Lattice) : Prop := Nat.Coprime u.1.natAbs u.2.natAbs

/-- Cyclic edges parallel to u,v,-u,-v. The last two equations close the polygon. -/
def nef (u v : Lattice) (a : Edges) : Prop :=
  (∀ i, 0 ≤ a i) ∧
  a 0*u.1 + a 1*v.1 - a 2*u.1 - a 3*v.1 = 0 ∧
  a 0*u.2 + a 1*v.2 - a 2*u.2 - a 3*v.2 = 0

/-- Nonzero generator of an extremal ray of the closed nef cone. -/
def extremal (u v : Lattice) (a : Edges) : Prop := nef u v a ∧ a ≠ 0 ∧
  ∀ b c : Edges, nef u v b → nef u v c → b + c = a → ∃ t : ℝ, 0 ≤ t ∧ b = t • a

/-- The polygon collapses to a segment: only one opposite pair of edges survives. -/
def segment (a : Edges) : Prop :=
  (a 0 = 0 ∧ a 2 = 0 ∧ 0 < a 1 ∧ 0 < a 3) ∨
  (a 1 = 0 ∧ a 3 = 0 ∧ 0 < a 0 ∧ 0 < a 2)

/-- A singular toric Mori dream surface for which *every* nef ray contracts to P¹. -/
theorem main : ∃ u v : Lattice, primitive u ∧ primitive v ∧ 0 < det u v ∧
    (det u v).natAbs ≠ 1 ∧ ∀ a, extremal u v a → segment a := by sorry

end OMA.S_mo_497922
