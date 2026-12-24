import Mathlib

/-!
# Complexity of 3-edge-colourability of planar graphs

Source: L. Goetze, P. Jungeblut and T. Ueckerdt, Efficient recognition of subgraphs of planar
cubic bridgeless graphs, ESA 2022, https://doi.org/10.4230/LIPIcs.ESA.2022.62, and
Algorithmica (2026), https://doi.org/10.1007/s00453-025-01350-8; https://arxiv.org/abs/2611.13917.
Reference: TCS500 (TCS-5969),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Graphs.lean#L14
Problem: https://lefttosolve.com/cs/p/e-planar-3ec
Credit: @nlhoahiep

Is there a polynomial-time algorithm deciding whether a given simple planar graph has a proper
3-edge-colouring? (For cubic planar graphs it is easy by the Four Colour Theorem; it is open for
planar graphs of maximum degree 3.)

Conventions:
* A simple graph on the vertex set `Fin n` is given by a Boolean adjacency matrix `adj`, symmetric
  with `false` on the diagonal; it is encoded as `n` in unary (`n` times `true`, then `false`)
  followed by the `n × n` matrix row by row.
* Planarity is defined by a straight-line plane drawing in `ℝ × ℝ`: distinct vertices go to
  distinct points, no vertex lies on the segment of an edge it is not an end of, and the segments
  of two distinct edges meet only in common end points. By Fáry's theorem a finite simple graph
  has such a drawing if and only if it is planar.
* A proper 3-edge-colouring gives each edge one of 3 colours (a symmetric function of its ends),
  edges with a common end getting different colours.
* The input is promised to be planar: the algorithm must answer correctly on (encodings of)
  planar graphs, and may answer anything on other strings.
* Deterministic polynomial-time algorithms are Mathlib's `Turing.TM2ComputableInPolyTime` on
  `List Bool`, one output bit, with finite stack alphabets.
* `main` states that such an algorithm exists. Its negation answers the question too.
-/

namespace OMA.S_e_planar_3ec

/-- `f : List Bool → Bool` is computable in deterministic polynomial time by a finite-alphabet
TM2 machine. -/
def PolyTimeBool (f : List Bool → Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (fun b : Bool => [b]) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- `adj` is the adjacency matrix of a simple graph. -/
def IsSimple {n : ℕ} (adj : Fin n → Fin n → Bool) : Prop :=
  (∀ i j, adj i j = adj j i) ∧ ∀ i, adj i i = false

/-- Bit encoding of the graph with adjacency matrix `adj`. -/
def encode (n : ℕ) (adj : Fin n → Fin n → Bool) : List Bool :=
  List.replicate n true ++ [false] ++
    (List.finRange n).flatMap fun i => (List.finRange n).map fun j => adj i j

/-- A straight-line plane drawing of the graph in `ℝ × ℝ`. -/
def IsPlaneDrawing {n : ℕ} (adj : Fin n → Fin n → Bool) (p : Fin n → ℝ × ℝ) : Prop :=
  Function.Injective p ∧
    (∀ u v w, adj u v = true → w ≠ u → w ≠ v → p w ∉ segment ℝ (p u) (p v)) ∧
    (∀ u v x y, adj u v = true → adj x y = true → s(u, v) ≠ s(x, y) →
      segment ℝ (p u) (p v) ∩ segment ℝ (p x) (p y) ⊆ ({p u, p v} : Set (ℝ × ℝ)) ∩ {p x, p y})

/-- The graph is planar (equivalently, by Fáry's theorem, it has a straight-line plane
drawing). -/
def IsPlanar {n : ℕ} (adj : Fin n → Fin n → Bool) : Prop :=
  ∃ p : Fin n → ℝ × ℝ, IsPlaneDrawing adj p

/-- The graph has a proper 3-edge-colouring. -/
def ThreeEdgeColourable {n : ℕ} (adj : Fin n → Fin n → Bool) : Prop :=
  ∃ col : Fin n → Fin n → Fin 3, (∀ i j, col i j = col j i) ∧
    ∀ i j k, adj i j = true → adj i k = true → j ≠ k → col i j ≠ col i k

/-- Some deterministic polynomial-time algorithm decides, for every simple planar graph, whether
it has a proper 3-edge-colouring. (A proof of the negation answers the question too.) -/
theorem main : ∃ f : List Bool → Bool, PolyTimeBool f ∧
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool), IsSimple adj → IsPlanar adj →
      (f (encode n adj) = true ↔ ThreeEdgeColourable adj) := by
  sorry

end OMA.S_e_planar_3ec
