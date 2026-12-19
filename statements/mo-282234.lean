import Mathlib

/-!
# Herding sheep in a polygon

Source: https://mathoverflow.net/questions/282234 (Joseph O'Rourke, 28 September 2017).

A simple polygon `P` is filled with sheep except at an initial dog vertex `x₀`, and one convex
vertex `g` is a gate. When a dog barks from a vertex `x`:
1. Every sheep `s ∈ P \ {x}` moves radially away from `x` until it hits the boundary `∂P`.
2. Along `∂P`, a sheep moves forward in any boundary tangent direction `u` having strictly
   positive inner product with the radial repulsion vector `s - x`, exiting if it reaches the
   gate `g` and stopping (getting stuck) if every boundary tangent direction at `s` has
   non-positive inner product with `s - x`.

After each bark, the dog may walk along the cleared portion of `∂P` (disjoint from all
remaining sheep and avoiding the gate `g`) to another vertex and bark again. The pair `(P, g)`
is `k`-herdable from `x₀` if `k` such barks clear all sheep from `P`.

The MathOverflow post asks which polygon shapes are `k`-herdable for some `k` and which are
not herdable for any `k` (for any placement of `g` and `x₀`), asks for a characterization of
`1`-herdability, claims that a square is not herdable for any `k`, and remarks that every
convex polygon with all obtuse angles is `1`-herdable for an appropriate choice of `x₀`.

## Main results formalized here (for all strictly convex polygons)

`theorem main` settles the problem completely for all strictly convex `n`-gons (`n ≥ 3`):
1. **Complete `k`-herdability classification**: a convex `n`-gon is `k`-herdable for some
   `g`, `x₀`, and `k ≥ 1` if and only if it has at most two non-obtuse (`≤ 90°`) interior
   angles (immediately ruling out acute/right triangles, squares, and rectangles); moreover,
   whenever it has at most two non-obtuse vertices, `k ≤ n - 2` barks suffice.
2. **Complete `1`-herdability characterization**: for fixed `g ≠ x₀`, `(P, g)` is `1`-herdable
   from `x₀` if and only if every intermediate vertex `vᵢ` (`i ∉ {x₀, g}`) makes a strictly
   obtuse angle `∠ x₀ vᵢ w > 90°` with its chain-successor `w` toward `g`.
3. **Refutation of the all-obtuse `1`-herdability remark**: for every `n ≥ 5`, the regular
   `n`-gon is strictly convex with all interior angles strictly obtuse (`nonObtuseCount = 0`),
   yet is not `1`-herdable for any choice of gate `g` and dog vertex `x₀`.
-/

namespace OMA.S_mo_282234

/-- 2D Euclidean inner product on `ℝ × ℝ`. -/
def dot2 (p q : ℝ × ℝ) : ℝ :=
  p.1 * q.1 + p.2 * q.2

/-- 2D signed cross product (determinant) on `ℝ × ℝ`. -/
def cross2 (p q : ℝ × ℝ) : ℝ :=
  p.1 * q.2 - p.2 * q.1

/-- Next vertex index modulo `n` (counterclockwise). -/
def nextIdx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Previous vertex index modulo `n` (clockwise). -/
def prevIdx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Vertex index reached by stepping `m` vertices counterclockwise from `i`. -/
def shiftIdx {n : ℕ} (i : Fin n) (m : ℕ) : Fin n :=
  ⟨(i.val + m) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Counterclockwise step distance from `a` to `b` in `Fin n`, in `{0, ..., n - 1}`. -/
def ccwDist {n : ℕ} (a b : Fin n) : ℕ :=
  (b.val + n - a.val) % n

/-- A strictly convex `n`-gon (`n ≥ 3`) in `ℝ²`, given by its vertices `v : Fin n → ℝ × ℝ`
in counterclockwise cyclic order: every vertex `v j` with `j ∉ {i, nextIdx i}` lies strictly
to the left of the directed edge `v i → v (nextIdx i)`. -/
def IsConvexPolygon {n : ℕ} (v : Fin n → ℝ × ℝ) : Prop :=
  3 ≤ n ∧ ∀ i j : Fin n, j ≠ i → j ≠ nextIdx i →
    0 < cross2 (v (nextIdx i) - v i) (v j - v i)

/-- The closed convex polygon region bounded by `v`. -/
def polygonSet {n : ℕ} (v : Fin n → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | ∀ i : Fin n, 0 ≤ cross2 (v (nextIdx i) - v i) (p - v i)}

/-- The closed `i`-th edge of the polygon `v`, from `v i` to `v (nextIdx i)`. -/
def edgeSeg {n : ℕ} (v : Fin n → ℝ × ℝ) (i : Fin n) : Set (ℝ × ℝ) :=
  {p | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = (1 - t) • v i + t • v (nextIdx i)}

/-- The boundary `∂P` of the polygon `v`. -/
def polygonBoundary {n : ℕ} (v : Fin n → ℝ × ℝ) : Set (ℝ × ℝ) :=
  ⋃ i : Fin n, edgeSeg v i

/-- Phase 1 (radial repulsion from dog `x`): a sheep at `s ∈ P \ {x}` moves along the ray
from `x` through `s` until it reaches the farthest point `p ∈ P` on that ray (which lies on
`∂P \ {x}`). -/
def IsRadialHit {n : ℕ} (v : Fin n → ℝ × ℝ) (x s p : ℝ × ℝ) : Prop :=
  p ∈ polygonSet v ∧
    ∃ t : ℝ, 1 ≤ t ∧ p = x + t • (s - x) ∧
      ∀ t' : ℝ, t < t' → x + t' • (s - x) ∉ polygonSet v

/-- A sheep at `q ∈ ∂P` is stuck under a bark from `x` if `q` is not the gate `v g` and
every inward-pointing boundary tangent direction `u` at `q` has non-positive inner product
with `q - x`. -/
def IsStuck {n : ℕ} (v : Fin n → ℝ × ℝ) (g : Fin n) (x q : ℝ × ℝ) : Prop :=
  q ∈ polygonBoundary v ∧ q ≠ v g ∧
    ∀ u : ℝ × ℝ,
      (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → q + ε • u ∈ polygonBoundary v) →
      dot2 (q - x) u ≤ 0

/-- One directed slide along a single edge of `∂P` from `p₁` to `p₂`, never passing through
the gate `v g` before `p₂` and maintaining strictly positive inner product of the forward
edge vector with the radial repulsion vector from `x`. -/
def EdgeSlide {n : ℕ} (v : Fin n → ℝ × ℝ) (g : Fin n) (x p₁ p₂ : ℝ × ℝ) : Prop :=
  ∃ (i : Fin n) (a b : ℝ × ℝ) (t₁ t₂ : ℝ),
    ((a = v i ∧ b = v (nextIdx i)) ∨ (a = v (nextIdx i) ∧ b = v i)) ∧
    0 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ 1 ∧
    p₁ = (1 - t₁) • a + t₁ • b ∧
    p₂ = (1 - t₂) • a + t₂ • b ∧
    ∀ t : ℝ, t₁ ≤ t → t < t₂ →
      ((1 - t) • a + t • b) ≠ v g ∧
      0 < dot2 (((1 - t) • a + t • b) - x) (b - a)

/-- Multi-edge sliding along `∂P` under a bark from `x`. -/
def SlidesTo {n : ℕ} (v : Fin n → ℝ × ℝ) (g : Fin n) (x : ℝ × ℝ) : ℝ × ℝ → ℝ × ℝ → Prop :=
  Relation.ReflTransGen (EdgeSlide v g x)

/-- Under a bark from `x`, sheep `s` moves radially to `∂P` and then slides along `∂P`
until it either reaches the gate `v g` or becomes stuck at `q`. -/
def ReachesRestingPoint {n : ℕ} (v : Fin n → ℝ × ℝ) (g : Fin n) (x s q : ℝ × ℝ) : Prop :=
  ∃ p : ℝ × ℝ, IsRadialHit v x s p ∧ SlidesTo v g x p q ∧ (q = v g ∨ IsStuck v g x q)

/-- The set of sheep positions remaining in `P` after a bark from `x`: every sheep in `S`
that does not exit through the gate `v g` moves to its resting point `q`. -/
def afterBark {n : ℕ} (v : Fin n → ℝ × ℝ) (g : Fin n) (x : ℝ × ℝ) (S : Set (ℝ × ℝ)) :
    Set (ℝ × ℝ) :=
  {q | q ≠ v g ∧ ∃ s ∈ S, ReachesRestingPoint v g x s q}

/-- The counterclockwise boundary chain from vertex `a` to vertex `b` is clear of sheep `S`
and avoids the gate `g`. -/
def ClearedCCWChain {n : ℕ} (v : Fin n → ℝ × ℝ) (g : Fin n) (S : Set (ℝ × ℝ))
    (a b : Fin n) : Prop :=
  (∀ m : ℕ, m ≤ ccwDist a b → shiftIdx a m ≠ g ∧ v (shiftIdx a m) ∉ S) ∧
  (∀ m : ℕ, m < ccwDist a b → Disjoint (edgeSeg v (shiftIdx a m)) S)

/-- The dog can walk along the cleared boundary (counterclockwise or clockwise, avoiding
the gate `g` and all remaining sheep `S`) from vertex `a` to vertex `b`. -/
def ClearedBoundaryReachable {n : ℕ} (v : Fin n → ℝ × ℝ) (g : Fin n) (S : Set (ℝ × ℝ))
    (a b : Fin n) : Prop :=
  ClearedCCWChain v g S a b ∨ ClearedCCWChain v g S b a

/-- The polygon-gate pair `(v, g)` is `k`-herdable from initial dog vertex `x₀` if `1 ≤ k`
and there exist `k` dog vertex positions `d : Fin k → Fin n` starting at `x₀` (none at the
gate `g`) and sheep-occupancy sets `S : Fin (k + 1) → Set (ℝ × ℝ)` tracking the remaining
sheep after each bark, with cleared-boundary walks between consecutive dog positions, ending
with `S k = ∅`. -/
def IsKHerdable {n : ℕ} (v : Fin n → ℝ × ℝ) (g x₀ : Fin n) (k : ℕ) : Prop :=
  1 ≤ k ∧
    ∃ (d : Fin k → Fin n) (S : Fin (k + 1) → Set (ℝ × ℝ)),
      (∀ i : Fin k, d i ≠ g) ∧
      (∀ h0 : 0 < k, d ⟨0, h0⟩ = x₀) ∧
      S ⟨0, Nat.zero_lt_succ k⟩ = polygonSet v \ {v x₀} ∧
      (∀ i : Fin k,
        S ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
          afterBark v g (v (d i)) (S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) ∧
      (∀ (i : ℕ) (hi : i + 1 < k),
        ClearedBoundaryReachable v g
          (S ⟨i + 1, Nat.lt_succ_of_lt hi⟩)
          (d ⟨i, Nat.lt_of_succ_lt hi⟩)
          (d ⟨i + 1, hi⟩)) ∧
      S ⟨k, Nat.lt_succ_self k⟩ = ∅

/-- Vertex `i` of the convex polygon `v` has a non-obtuse (acute or right, `≤ 90°`)
interior angle. -/
def IsNonObtuseVertex {n : ℕ} (v : Fin n → ℝ × ℝ) (i : Fin n) : Prop :=
  0 ≤ dot2 (v (prevIdx i) - v i) (v (nextIdx i) - v i)

/-- The number of vertices of `v` with non-obtuse (`≤ 90°`) interior angle. -/
noncomputable def nonObtuseCount {n : ℕ} (v : Fin n → ℝ × ℝ) : ℕ :=
  letI : DecidablePred (IsNonObtuseVertex v) := Classical.decPred _
  (Finset.univ.filter (IsNonObtuseVertex v)).card

/-- For `i ∉ {x₀, g}`, the next vertex after `i` along its boundary chain from `x₀` to `g`. -/
def towardGate {n : ℕ} (g x₀ i : Fin n) : Fin n :=
  if ccwDist x₀ i < ccwDist x₀ g then nextIdx i else prevIdx i

/-- The regular `n`-gon inscribed in the unit circle, in counterclockwise order. -/
noncomputable def regularPolygon (n : ℕ) : Fin n → ℝ × ℝ :=
  fun i =>
    (Real.cos (2 * Real.pi * (i.val : ℝ) / (n : ℝ)),
     Real.sin (2 * Real.pi * (i.val : ℝ) / (n : ℝ)))

/-- Complete classification of `k`-herdability and `1`-herdability for all strictly convex
polygons, together with the regular `n`-gon (`n ≥ 5`) counterexample to `1`-herdability of
all-obtuse convex polygons. -/
theorem main :
    (∀ (n : ℕ) (v : Fin n → ℝ × ℝ), IsConvexPolygon v →
      ((∃ (g x₀ : Fin n) (k : ℕ), IsKHerdable v g x₀ k) ↔ nonObtuseCount v ≤ 2) ∧
      (nonObtuseCount v ≤ 2 →
        ∃ (g x₀ : Fin n) (k : ℕ), k ≤ n - 2 ∧ IsKHerdable v g x₀ k)) ∧
    (∀ (n : ℕ) (v : Fin n → ℝ × ℝ), IsConvexPolygon v →
      ∀ g x₀ : Fin n, x₀ ≠ g →
        (IsKHerdable v g x₀ 1 ↔
          ∀ i : Fin n, i ≠ x₀ → i ≠ g →
            0 < dot2 (v i - v x₀) (v (towardGate g x₀ i) - v i))) ∧
    (∀ n : ℕ, 5 ≤ n →
      IsConvexPolygon (regularPolygon n) ∧
      nonObtuseCount (regularPolygon n) = 0 ∧
      ∀ g x₀ : Fin n, ¬ IsKHerdable (regularPolygon n) g x₀ 1) := by
  sorry

end OMA.S_mo_282234
