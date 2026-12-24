import Mathlib

/-!
# Track number of planar graphs: between 8 and 180

Source: V. Dujmović, A. Pór and D. R. Wood, Track layouts of graphs, Discrete Math. Theor.
Comput. Sci. 6 (2004) (a planar 3-tree needing 8 tracks); V. Dujmović, G. Joret, P. Micek,
P. Morin, T. Ueckerdt and D. R. Wood, Planar graphs have bounded queue-number, J. ACM 67 (2020);
arXiv:2612.26600 (every planar graph has track number at most 180).
Problem: https://lefttosolve.com/cs/p/e-track-number-planar
Credit: @nlhoahiep

A `k`-track layout of `G` partitions `V(G)` into `k` ordered independent sets (tracks) so that for
any two tracks the edges between them do not cross (no edges `uv`, `xy` with `u < x` on one track
and `y < v` on the other). The track number `tn(G)` is the least such `k`. Determine the maximum
track number of planar graphs. Known: some planar 3-tree needs 8 tracks; every planar graph has
`tn ≤ 180`.

Conventions:
* Graphs are finite simple graphs `G : SimpleGraph (Fin n)`.
* Planarity is defined by a straight-line plane drawing in `ℝ × ℝ`: distinct vertices go to
  distinct points, no vertex lies on the segment of an edge it is not an end of, and the segments
  of two distinct edges meet only in common end points. By Fáry's theorem a finite simple graph
  has such a drawing if and only if it is planar.
* A `k`-track layout is a track `t v : Fin k` for each vertex and a vertex order `σ` (vertex `v`
  at position `σ v`; each track is ordered by `σ`), such that adjacent vertices are on different
  tracks and there are no edges `uv`, `xy` with `t u = t x`, `t v = t y`, `σ u < σ x` and
  `σ y < σ v`.
* The page accepts two answers: a planar graph with track number at least `9`, or a proof that
  every planar graph has track number at most `179`. `main` states the second. Its negation (a
  planar graph with track number at least `180`) settles the question too; a planar graph with
  track number at least `9` is the other target and is not the negation of `main`.
-/

namespace OMA.S_e_track_number_planar

/-- A straight-line plane drawing of `G` in `ℝ × ℝ`. -/
def IsPlaneDrawing {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → ℝ × ℝ) : Prop :=
  Function.Injective p ∧
    (∀ u v w, G.Adj u v → w ≠ u → w ≠ v → p w ∉ segment ℝ (p u) (p v)) ∧
    (∀ u v x y, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
      segment ℝ (p u) (p v) ∩ segment ℝ (p x) (p y) ⊆ ({p u, p v} : Set (ℝ × ℝ)) ∩ {p x, p y})

/-- `G` is planar: it has a straight-line plane drawing (equivalent to planarity by Fáry's
theorem). -/
def IsPlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → ℝ × ℝ, IsPlaneDrawing G p

/-- `(t, σ)` is a `k`-track layout of `G`. -/
def IsTrackLayout {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (t : Fin n → Fin k)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ u v, G.Adj u v → t u ≠ t v) ∧
    ∀ u v x y, G.Adj u v → G.Adj x y → t u = t x → t v = t y → σ u < σ x → ¬ σ y < σ v

/-- `G` has track number at most `k`. -/
def HasTrackLayout {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ (t : Fin n → Fin k) (σ : Equiv.Perm (Fin n)), IsTrackLayout G k t σ

/-- Every planar graph has track number at most `179`. (A proof of the negation settles the
question too.) -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsPlanar G → HasTrackLayout G 179 := by
  sorry

end OMA.S_e_track_number_planar
