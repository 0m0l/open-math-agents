import Mathlib

/-!
# Automorphisms of an infinite graph built from a finite motif

Source: https://mathoverflow.net/questions/244692

Greg Egan asks if a graph automorphism can fail to induce a single permutation
of the edge colors inherited from an embedded motif. It can. Use a square
lattice of six-spoke motifs. Four spokes meet their neighbors at side
midpoints. The other two are pendant edges, which can be swapped in just one
cell while their translated copies remain fixed.

The statement uses square cells with centers in four times the integer
lattice and closed straight segments for the spokes. The injective vertex
position map and the endpoints of the spokes specify exactly the gluing at
coincident positions. Each undirected edge has a unique cell and spoke
index. Its color is that spoke index, so a consistent permutation would
have to carry it to the index of the image edge in every cell. The question
allows arbitrary graph automorphisms. The source page has no posted answer.
-/

namespace OMA.S_mo_244692

open Set
open scoped Sym2

abbrev Cell := ℤ × ℤ
abbrev Vertex := Cell × Fin 5

def center (c : Cell) : ℝ × ℝ := (4 * c.1, 4 * c.2)

def square (c : Cell) : Set (ℝ × ℝ) :=
  Icc ((center c).1 - 2) ((center c).1 + 2) ×ˢ
  Icc ((center c).2 - 2) ((center c).2 + 2)

def offsets : Fin 5 → ℤ × ℤ := ![(0,0), (2,0), (0,2), (1,1), (-1,-1)]

def position (v : Vertex) : ℝ × ℝ :=
  center v.1 + (((offsets v.2).1 : ℝ), ((offsets v.2).2 : ℝ))

def root (c : Cell) : Vertex := (c, 0)

def tip (c : Cell) : Fin 6 → Vertex :=
  ![(c, 1), ((c.1 - 1, c.2), 1), (c, 2), ((c.1, c.2 - 1), 2), (c, 3), (c, 4)]

def spokes : Fin 6 → ℝ × ℝ :=
  ![(2,0), (-2,0), (0,2), (0,-2), (1,1), (-1,-1)]

def ray (c : Cell) (k : Fin 6) (t : ℝ) : ℝ × ℝ :=
  center c + t • spokes k

def edge (e : Cell × Fin 6) : Sym2 Vertex := s(root e.1, tip e.1 e.2)

def graph : SimpleGraph Vertex := SimpleGraph.fromEdgeSet (range edge)

theorem main :
    Nonempty (square 0 ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
    (∀ c : Cell, square c = (fun p => center c + p) '' square 0) ∧
    (∀ p : ℝ × ℝ, ∃ c : Cell, p ∈ square c) ∧
    (∀ c d : Cell, c ≠ d → square c ∩ square d ⊆ frontier (square c) ∩ frontier (square d)) ∧
    (∃ k : Fin 6, ray 0 k 1 ∈ frontier (square 0)) ∧
    (∀ c k, Continuous (ray c k) ∧ Function.Injective (ray c k) ∧
      ray c k 0 = position (root c) ∧ ray c k 1 = position (tip c k) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ray c k t ∈ square c) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ray c k t ∈ interior (square c))) ∧
    (∀ c (k l : Fin 6), k ≠ l → ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      ray c k t = ray c l u → t = 0 ∧ u = 0) ∧
    Function.Injective position ∧ Infinite Vertex ∧ graph.Connected ∧ graph.edgeSet = range edge ∧
    Function.Injective edge ∧
    ∃ φ : graph ≃g graph, ¬ ∃ ρ : Equiv.Perm (Fin 6),
      ∀ c d : Cell, ∀ k l : Fin 6,
        s(φ (root c), φ (tip c k)) = edge (d,l) → ρ k = l := by
  sorry

end OMA.S_mo_244692
