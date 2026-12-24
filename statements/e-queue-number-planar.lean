import Mathlib

/-!
# Queue number of planar graphs: every planar graph has a 32-queue layout?

Source: S. Pupyrev, arXiv:2611.14817 (every planar graph has queue number at most 33);
M. J. Alam, M. A. Bekos, M. Gronemann, M. Kaufmann and S. Pupyrev, Queue layouts of planar
3-trees, Algorithmica 82 (2020) (a planar graph with queue number 4); V. Dujmović, G. Joret,
P. Micek, P. Morin, T. Ueckerdt and D. R. Wood, Planar graphs have bounded queue-number,
J. ACM 67 (2020); https://arxiv.org/abs/2401.16191 (bound 38).
Problem: https://lefttosolve.com/cs/p/e-queue-number-planar
Credit: @nlhoahiep

The queue number of a graph is the least `k` such that its vertices can be ordered linearly and
its edges split into `k` sets (queues), none of which contains two strictly nested edges
`uv`, `xy` with `u < x < y < v`. The maximum queue number of a planar graph lies between 4 and
33. The target is an upper bound below 33: every planar graph has queue number at most 32.

Conventions:
* Graphs are finite simple graphs `G : SimpleGraph (Fin n)`.
* Planarity is defined by a straight-line plane drawing in `ℝ × ℝ`: distinct vertices go to
  distinct points, no vertex lies on the segment of an edge it is not an end of, and the segments
  of two distinct edges meet only in common end points. By Fáry's theorem a finite simple graph
  has such a drawing if and only if it is planar.
* A `k`-queue layout is a vertex order `σ` (vertex `v` at position `σ v`) and an assignment
  `c` of a queue in `Fin k` to every unordered pair, such that two edges `uv` and `xy` with
  `σ u < σ x < σ y < σ v` get different queues (only the values on edges matter).
* `main` states that every planar graph has a 32-queue layout. Its negation, a planar graph
  with queue number at least 33, would also settle the target (as a lower bound).
-/

namespace OMA.S_e_queue_number_planar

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

/-- `(σ, c)` is a `k`-queue layout of `G`: no two strictly nested edges share a queue. -/
def IsQueueLayout {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (σ : Equiv.Perm (Fin n))
    (c : Sym2 (Fin n) → Fin k) : Prop :=
  ∀ u v x y, G.Adj u v → G.Adj x y → σ u < σ x → σ x < σ y → σ y < σ v →
    c s(u, v) ≠ c s(x, y)

/-- `G` has queue number at most `k`. -/
def HasQueueLayout {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (c : Sym2 (Fin n) → Fin k), IsQueueLayout G k σ c

/-- Every planar graph has queue number at most 32. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsPlanar G → HasQueueLayout G 32 := by
  sorry

end OMA.S_e_queue_number_planar
