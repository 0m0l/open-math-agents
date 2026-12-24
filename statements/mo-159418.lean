import Mathlib

/-!
# Discrepancies under a pseudo-isomorphism

Source: https://mathoverflow.net/questions/159418

Can a prime divisor on a blow-up of a smooth projective irreducible threefold
have different discrepancies over that threefold and over a smooth projective
irreducible threefold pseudo-isomorphic to it? The second discrepancy uses the
same divisorial valuation, via the birational map.

We give an example over ℂ in the normal-polytope description of split toric
threefolds. Each polytope is cut out by the nine inequalities
`ray i · p ≤ h i`. Positive heights put the origin in its interior, and the
six coordinate bounds make it bounded. A nonzero determinant triple defines a
vertex precisely when its intersection satisfies all the inequalities.
The vertex test uses signed Cramer's rule over the integers. At each vertex
exactly three facets meet, and their primitive normals form a lattice basis.
Every listed normal occurs at a vertex, so each gives a facet. The normal fan
thus gives a smooth projective irreducible threefold. The common list of rays
gives the same torus and codimension-one orbits, hence the identity on the
torus extends to an isomorphism outside a finite union of invariant curves.

For an ordered vertex triple (i,j,k), let (u,v,s) be the affine toric
coordinates dual to that basis. For a positive integer m, blow up the sum of
the ideal sheaf of the invariant divisor for i to the m-th power and the
ideal sheaf of the invariant divisor for j. In this chart the ideal is
(u^m,v). The blow-up chart with v = u^m t is smooth, and u = 0 there
determines a prime divisor on the blow-up. Its primitive valuation ray is
ray i + m • ray j. Substitution in du ∧ dv ∧ ds gives order m, its
discrepancy. Equal rays in the common lattice designate the same valuation.
Thus the theorem exhibits two models, a common valuation, and distinct
discrepancies, with the first divisor occurring on an ordinary blow-up.
-/

namespace OMA.S_mo_159418

abbrev Lattice := ℤ × ℤ × ℤ
abbrev Facet := Fin 9
abbrev Heights := Facet → ℤ
abbrev Triple := Facet × Facet × Facet

def ray (i : Facet) : Lattice :=
  match i.val with
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (0, 0, 1)
  | 3 => (-1, 0, 0)
  | 4 => (0, -1, 0)
  | 5 => (0, 0, -1)
  | 6 => (1, 1, 0)
  | 7 => (0, 1, 1)
  | _ => (2, 1, 0)

def dot (a b : Lattice) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def cross (a b : Lattice) : Lattice :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
    a.2.2 * b.1 - a.1 * b.2.2,
    a.1 * b.2.1 - a.2.1 * b.1)

def det (t : Triple) : ℤ :=
  dot (ray t.1) (cross (ray t.2.1) (ray t.2.2))

def numer (h : Heights) (t : Triple) : Lattice :=
  h t.1 • cross (ray t.2.1) (ray t.2.2) +
  h t.2.1 • cross (ray t.2.2) (ray t.1) +
  h t.2.2 • cross (ray t.1) (ray t.2.1)

def facets : List Facet := List.finRange 9

def triples : List Triple :=
  facets.flatMap fun i => facets.flatMap fun j =>
    (facets.filter fun k => decide (i < j ∧ j < k)).map fun k => (i, j, k)

def onTriple (i : Facet) (t : Triple) : Bool :=
  i == t.1 || i == t.2.1 || i == t.2.2

def isVertex (h : Heights) (t : Triple) : Bool :=
  let d := det t
  let n := numer h t
  d != 0 && facets.all (fun i => decide ((dot (ray i) n - d * h i) * d ≤ 0))

def isSimpleUnimodular (h : Heights) (t : Triple) : Bool :=
  let d := det t
  let n := numer h t
  d.natAbs == 1 &&
    facets.all (fun i => (dot (ray i) n == d * h i) == onTriple i t)

/-- Full-dimensional bounded polytope with the prescribed facets and a smooth normal fan. -/
def isSmoothModel (h : Heights) : Bool :=
  let vertices := triples.filter (isVertex h)
  facets.all (fun i => decide (0 < h i) && vertices.any (onTriple i)) &&
    vertices.all (isSimpleUnimodular h)

def blowUpRay (t : Triple) (m : ℕ) : Lattice :=
  ray t.1 + (m : ℤ) • ray t.2.1

def discrepancy (m : ℕ) : ℤ := m

theorem main :
    ∃ (hX hY : Heights) (tX tY : Triple) (mX mY : ℕ),
      isSmoothModel hX = true ∧ isSmoothModel hY = true ∧
      isVertex hX tX = true ∧ isVertex hY tY = true ∧
      0 < mX ∧ 0 < mY ∧
      blowUpRay tX mX = blowUpRay tY mY ∧ discrepancy mX ≠ discrepancy mY := by
  sorry

end OMA.S_mo_159418
