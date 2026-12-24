import Mathlib

/-!
# Planar straight-line drawings on a bounded number of disjoint convex curves

Source: https://cccg-wads-2025.eecs.yorku.ca/CCCG_2025_Open_Problems.pdf#page=4
Credit: @SkylerIreland

A convex curve is a connected subset of the boundary of a closed convex set with nonempty interior
in the plane. Is there an integer `k ≥ 1` such that every finite simple planar graph has a
crossing-free straight-line drawing whose vertices all lie on at most `k` pairwise disjoint convex
curves? The drawing and the curves may depend on the graph. Vertices occupy distinct points, and
two edge segments may meet only at a common endpoint.

The plane is `EuclideanSpace ℝ (Fin 2)`. As usual for straight-line drawings, an edge contains no
vertex other than its endpoints. By Fáry's theorem a finite graph is planar exactly when it has a
crossing-free straight-line drawing, which is how planarity is written here.
-/

namespace OMA.S_cccg_2025_planar_drawings_on_disjoint_convex_curves

/-- The plane. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- `pos` is a crossing-free straight-line drawing of `G`. -/
def IsDrawing {V : Type} (G : SimpleGraph V) (pos : V → E) : Prop :=
  Function.Injective pos ∧
    (∀ v a b, G.Adj a b → pos v ∈ segment ℝ (pos a) (pos b) → v = a ∨ v = b) ∧
    ∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
      segment ℝ (pos a) (pos b) ∩ segment ℝ (pos c) (pos d) ⊆
        ({pos a, pos b} : Set E) ∩ {pos c, pos d}

/-- A convex curve. -/
def IsConvexCurve (C : Set E) : Prop :=
  IsConnected C ∧ ∃ K : Set E, IsClosed K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ C ⊆ frontier K

theorem main : ∃ k : ℕ, 1 ≤ k ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∃ pos, IsDrawing G pos) → ∃ pos, IsDrawing G pos ∧ ∃ j ≤ k, ∃ C : Fin j → Set E,
      (∀ i, IsConvexCurve (C i)) ∧ (∀ i i', i ≠ i' → Disjoint (C i) (C i')) ∧
        ∀ v, ∃ i, pos v ∈ C i := by
  sorry

end OMA.S_cccg_2025_planar_drawings_on_disjoint_convex_curves
