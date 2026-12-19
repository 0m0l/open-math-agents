import Mathlib

/-!
# Delzant polytopes and combinatorial types

Source: https://mathoverflow.net/questions/225012

The concrete question is whether a polytope of the combinatorial type of the
regular dodecahedron can be Delzant. The answer cites Delaunay's obstruction
that a three-dimensional Delzant polytope has a triangular or quadrangular
facet. We formalize the resulting negative answer for the dodecahedron.

The table gives the cyclically ordered neighbors of each of the twelve
facets, or equivalently the oriented links of the vertices of the dual
icosahedron. Consecutive neighbors together with the central facet name a
vertex. The table consists of two pentagonal rings and two poles.

The realization uses twelve supporting halfspaces with arbitrary real
support numbers and integral outward normals. The listed vertex triples
have determinant one with respect to the chosen orientation. This choice
of orientation is without loss of generality: their signs agree for a
consistently oriented dual sphere, and a lattice reflection changes them
all. A determinant of one makes each of the three normals primitive and
gives the Delzant basis condition. At every listed vertex all unlisted
inequalities are strict. This gives the specified incidence and simple
vertices. Every edge incident to a listed vertex leads to another listed
vertex, so connectedness of the graph of the bounded polytope excludes
additional vertices. The homogeneous inequalities having only the zero
solution is the boundedness condition.
-/

namespace OMA.S_mo_225012

abbrev Face := Fin 12
abbrev Slot := Fin 5
abbrev Edge := Face × Slot
abbrev Vec (R : Type) := R × R × R

/-- Cyclic links in the oriented dual icosahedron. -/
def neighbors : Face → Slot → Face := ![
  ![1, 2, 3, 4, 5],
  ![0, 5, 10, 6, 2],
  ![0, 1, 6, 7, 3],
  ![0, 2, 7, 8, 4],
  ![0, 3, 8, 9, 5],
  ![0, 4, 9, 10, 1],
  ![1, 10, 11, 7, 2],
  ![2, 6, 11, 8, 3],
  ![3, 7, 11, 9, 4],
  ![4, 8, 11, 10, 5],
  ![1, 5, 9, 11, 6],
  ![6, 10, 9, 8, 7]]

def adj (e : Edge) : Face := neighbors e.1 e.2
def next (e : Edge) : Face := neighbors e.1 (e.2 + 1)
def prev (e : Edge) : Face := neighbors e.1 (e.2 - 1)

def dot {R : Type} [CommRing R] (u v : Vec R) : R :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def cross {R : Type} [CommRing R] (u v : Vec R) : Vec R :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

def realVec (u : Vec ℤ) : Vec ℝ := (u.1, u.2.1, u.2.2)

/-- The intersection point of the three supporting planes, by Cramer's rule. -/
def vertex (u : Face → Vec ℝ) (h : Face → ℝ) (e : Edge) : Vec ℝ :=
  h e.1 • cross (u (adj e)) (u (next e)) +
  h (adj e) • cross (u (next e)) (u e.1) +
  h (next e) • cross (u e.1) (u (adj e))

def DelzantDodecahedron (z : Face → Vec ℤ) (h : Face → ℝ) : Prop :=
  let u := fun i => realVec (z i)
  (∀ e : Edge, dot (z e.1) (cross (z (adj e)) (z (next e))) = 1) ∧
  (∀ (e : Edge) (i : Face), i ≠ e.1 → i ≠ adj e → i ≠ next e →
    dot (u i) (vertex u h e) < h i) ∧
  (∀ d : Vec ℝ, (∀ i, dot (u i) d ≤ 0) → d = 0)

theorem main : ¬ ∃ (z : Face → Vec ℤ) (h : Face → ℝ), DelzantDodecahedron z h := by
  sorry

end OMA.S_mo_225012
