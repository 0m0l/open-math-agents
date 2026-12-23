import Mathlib
/-! # L₁ and L∞ Voronoi diagrams and tropical geometry
Source: https://mathoverflow.net/questions/140916

Each planar distance is a max-plus Laurent polynomial with four monomials.
A bisector is the part of the tropical corner locus of the two lists taken
together where a term of each site's list attains the joint maximum (terms
are labeled by site). This is a union of at most sixteen polyhedra, not
necessarily of pure codimension one. Intersecting with the nearest-site
conditions recovers the shared part of the two closed Voronoi cells.
The final clause gives the distance-preserving change of coordinates.
-/
namespace OMA.S_mo_140916
abbrev Point := ℝ × ℝ
def dist (one : Bool) (x p : Point) : ℝ :=
 if one then |x.1-p.1| + |x.2-p.2| else max |x.1-p.1| |x.2-p.2|
def forms (one : Bool) (x p : Point) : Fin 4 → ℝ :=
 if one then ![(x.1-p.1)+(x.2-p.2), (x.1-p.1)-(x.2-p.2),
 -(x.1-p.1)+(x.2-p.2), -(x.1-p.1)-(x.2-p.2)]
 else ![x.1-p.1, -(x.1-p.1), x.2-p.2, -(x.2-p.2)]
def max4 (f : Fin 4 → ℝ) : ℝ := max (max (f 0) (f 1)) (max (f 2) (f 3))
def rotate (x : Point) : Point := (x.1 + x.2, x.1 - x.2)
def cell (one : Bool) (S : Finset Point) (p : Point) : Set Point :=
 {x | ∀ r ∈ S, dist one x p ≤ dist one x r}
theorem main :
 (∀ (one : Bool) (x p : Point), dist one x p = max4 (forms one x p)) ∧
 (∀ (one : Bool) (p q x : Point),
 dist one x p = dist one x q ↔
 ∃ i j : Fin 4,
 (∀ k, forms one x p k ≤ forms one x p i) ∧
 (∀ k, forms one x q k ≤ forms one x q j) ∧
 forms one x p i = forms one x q j) ∧
 (∀ (one : Bool) (S : Finset Point) (p q : Point), p ∈ S → q ∈ S →
 ∀ x : Point, x ∈ cell one S p ∩ cell one S q ↔
 ∃ i j : Fin 4,
 (∀ k, forms one x p k ≤ forms one x p i) ∧
 (∀ k, forms one x q k ≤ forms one x q j) ∧
 forms one x p i = forms one x q j ∧
 ∀ r ∈ S, ∃ k : Fin 4, forms one x p i ≤ forms one x r k) ∧
 (∀ x p : Point, dist true x p = dist false (rotate x) (rotate p)) := by sorry
end OMA.S_mo_140916
