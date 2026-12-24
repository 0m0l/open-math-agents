import Mathlib

/-!
# Polynomial grid for convex realisations of 3-polytopes (quantitative Steinitz)

Source: A. Ribó Mor, G. Rote and A. Schulz, Small grid embeddings of 3-polytopes, Discrete
Comput. Geom. 45 (2011) (grid `2^{O(n)}`); hexagonmath 2612.05654 (`n^{O(log n)}` for
triangulations, claimed); https://aixiv.online/problems/quantitative-steinitz-problem.
Problem: https://lefttosolve.com/cs/p/e-polygrid-steinitz
Credit: @nlhoahiep

Does every 3-connected planar graph on `n` vertices have a realisation as a convex 3-polytope
with integer vertex coordinates bounded by a polynomial in `n`?

Conventions:
* Graphs are finite simple graphs `G : SimpleGraph (Fin n)`, `n ≥ 4`. Planarity is defined by a
  straight-line plane drawing in `ℝ × ℝ` (equivalent to planarity by Fáry's theorem). `G` is
  3-connected when deleting any set of at most two vertices leaves a connected graph.
* A realisation is a map `v : Fin n → ℤ³` such that every `v i` is a vertex of the convex hull
  (some linear functional is maximised over the points exactly at `v i`), and `ij` is an edge of
  `G` exactly when `[v i, v j]` is an edge of the polytope (some linear functional is maximised
  over the points exactly at `v i` and `v j`). By Steinitz's theorem realisations exist.
* "Coordinates bounded by a polynomial": `|coordinate| ≤ c · n^k` for constants `c, k`.
* `main` states that such a bound exists. Its negation answers the question too.
-/

namespace OMA.S_e_polygrid_steinitz

/-- A straight-line plane drawing of `G` in `ℝ × ℝ`. -/
def IsPlaneDrawing {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → ℝ × ℝ) : Prop :=
  Function.Injective p ∧
    (∀ u v w, G.Adj u v → w ≠ u → w ≠ v → p w ∉ segment ℝ (p u) (p v)) ∧
    (∀ u v x y, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
      segment ℝ (p u) (p v) ∩ segment ℝ (p x) (p y) ⊆ ({p u, p v} : Set (ℝ × ℝ)) ∩ {p x, p y})

/-- `G` is planar: it has a straight-line plane drawing (equivalent by Fáry's theorem). -/
def IsPlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → ℝ × ℝ, IsPlaneDrawing G p

/-- `G` stays connected after deleting any set of at most two vertices. -/
def ThreeConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ 2 → (G.induce ((S : Set (Fin n))ᶜ)).Connected

/-- The integer point `v i` as a real vector. -/
def toReal {n : ℕ} (v : Fin n → Fin 3 → ℤ) (i : Fin n) : Fin 3 → ℝ :=
  fun d => (v i d : ℝ)

/-- `v` realises `G` as a convex polytope: every point is a vertex, and the polytope edges are
exactly the edges of `G`. -/
def Realizes {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n → Fin 3 → ℤ) : Prop :=
  (∀ i, ∃ a : Fin 3 → ℝ, ∀ j, j ≠ i → a ⬝ᵥ toReal v j < a ⬝ᵥ toReal v i) ∧
    ∀ i j, i ≠ j → (G.Adj i j ↔ ∃ a : Fin 3 → ℝ, a ⬝ᵥ toReal v i = a ⬝ᵥ toReal v j ∧
      ∀ k, k ≠ i → k ≠ j → a ⬝ᵥ toReal v k < a ⬝ᵥ toReal v i)

/-- Every 3-connected planar graph has a convex realisation with integer coordinates of
polynomial size. (A proof of the negation answers the question too.) -/
theorem main : ∃ c k : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 4 ≤ n → IsPlanar G →
    ThreeConnected G → ∃ v : Fin n → Fin 3 → ℤ, (∀ i d, |v i d| ≤ c * n ^ k) ∧ Realizes G v := by
  sorry

end OMA.S_e_polygrid_steinitz
