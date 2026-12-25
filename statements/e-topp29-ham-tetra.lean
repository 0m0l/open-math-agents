import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.List.Chain

/-!
# Hamiltonian tetrahedralizations of convex polytopes

Source: https://topp.openproblem.net/p29
Credit: @rdrd111

We encode the tetrahedra in path order. Other pairs may also share faces.
No general position or degree hypothesis is imposed.
-/

namespace OMA.S_e_topp29_ham_tetra

abbrev Point := Fin 3 → ℝ
abbrev Cell := Finset Point

/-- A three-dimensional convex polytope is represented by its finite set of
vertices. Each vertex must be extreme in the convex hull. -/
def IsVertexSet (V : Finset Point) : Prop :=
  affineSpan ℝ (V : Set Point) = ⊤ ∧
  ∀ v ∈ V, v ∉ convexHull ℝ ((V : Set Point) \ {v})

/-- The order of the four vertices within a tetrahedron is immaterial. -/
def IsTet (V : Finset Point) (t : Cell) : Prop :=
  t ⊆ V ∧ t.card = 4 ∧ AffineIndependent ℝ (fun v : ↥t => (v : Point))

def region (t : Cell) : Set Point := convexHull ℝ (t : Set Point)

/-- The cells fill the polytope and meet face to face, including the case
of empty intersection. Every vertex of a cell belongs to the original hull. -/
def IsTetrahedralization (V : Finset Point) (ts : List Cell) : Prop :=
  (∀ t ∈ ts, IsTet V t) ∧
  (∀ x : Point, x ∈ convexHull ℝ (V : Set Point) ↔ ∃ t ∈ ts, x ∈ region t) ∧
  ∀ t ∈ ts, ∀ u ∈ ts, t ≠ u →
    region t ∩ region u = convexHull ℝ ((t : Set Point) ∩ (u : Set Point))

/-- For distinct tetrahedra in a face-to-face complex, exactly three
common vertices specify an entire triangular face. -/
def ShareTriangle (t u : Cell) : Prop := by
  classical
  exact (t ∩ u).card = 3

/-- Each cell appears once and successive cells are dual neighbors.
A single tetrahedron gives a valid path without any edges. -/
theorem main : ∀ V : Finset Point, IsVertexSet V →
    ∃ ts : List Cell, IsTetrahedralization V ts ∧
      ts ≠ [] ∧ ts.Nodup ∧ ts.IsChain ShareTriangle := by
  sorry

end OMA.S_e_topp29_ham_tetra
