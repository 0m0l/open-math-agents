import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Real.Basic

namespace OMA.S_mo_472444

/-!
# Bottleneck for Searching for a Planar Unit-Distance Graph of Chromatic Number 6 (`mo-472444`)

We formalize the planar unit-distance graph `unitDistGraph : SimpleGraph (ℝ × ℝ)`
(two points in `ℝ²` are adjacent iff their squared Euclidean distance equals `1`)
and establish four structural theorems governing the Hadwiger-Nelson chromatic
number `χ(ℝ²)` and the combinatorial bottlenecks in constructing high-chromatic
planar unit-distance subgraphs:

1. **Triangle embedding and `K₄`-freeness**: `unitDistGraph` contains an equilateral
   triangle `K₃` (so `χ(ℝ²) ≥ 3`), yet is `K₄`-free (`unitDistGraph.CliqueFree 4`).
2. **Moser spindle lower bound (`χ(ℝ²) ≥ 4`)**: An explicit 7-vertex finite subgraph
   (the Moser spindle) of `unitDistGraph` is not 3-colorable, hence `unitDistGraph`
   itself admits no 3-coloring.
3. **Hadwiger-Isbell upper bound (`χ(ℝ²) ≤ 7`)**: An explicit shifted-brick 7-coloring
   of `ℝ²` avoids unit distance, so `unitDistGraph` and every finite planar
   unit-distance subgraph are 7-colorable.
4. **Gluing and criticality bottlenecks for raising `χ`**:
   - *Clique-gluing obstruction*: Combining two `k`-colorable induced subgraphs
     `G|_A` and `G|_B` with no cross-edges outside `A ∩ B` along a clique `A ∩ B`
     (which in `unitDistGraph` has size at most `3` by Part 1) never raises the
     chromatic number above `k`.
   - *Critical minimum-degree obstruction*: In any finite non-`k`-colorable graph,
     any critical vertex whose deletion yields a `k`-colorable graph must have
     degree at least `k` (in particular, degree at least `5` in any minimal
     6-chromatic planar unit-distance graph).
-/

/-- The planar unit-distance graph on `ℝ × ℝ`: two points are adjacent iff
their squared Euclidean distance is `1`. -/
def unitDistGraph : SimpleGraph (ℝ × ℝ) where
  Adj p q := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1
  symm := ⟨fun p q h => by
    have h1 : (q.1 - p.1) ^ 2 = (p.1 - q.1) ^ 2 := by rw [← neg_sub, neg_sq]
    have h2 : (q.2 - p.2) ^ 2 = (p.2 - q.2) ^ 2 := by rw [← neg_sub, neg_sq]
    rw [h1, h2]
    exact h⟩
  loopless := ⟨fun p h => by
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
    exact zero_ne_one h⟩

theorem main :
    -- Part 1: K₃ embeds in the planar unit-distance graph, while K₄ does not.
    ((∃ f : Fin 3 → ℝ × ℝ, ∀ i j : Fin 3, i ≠ j → unitDistGraph.Adj (f i) (f j)) ∧
      unitDistGraph.CliqueFree 4) ∧
    -- Part 2: Moser spindle (7 vertices) gives a finite non-3-colorable subgraph,
    -- hence χ(ℝ²) ≥ 4.
    ((∃ f : Fin 7 → ℝ × ℝ, ¬ Nonempty ((unitDistGraph.comap f).Coloring (Fin 3))) ∧
      ¬ Nonempty (unitDistGraph.Coloring (Fin 3))) ∧
    -- Part 3: Hadwiger-Isbell upper bound χ(ℝ²) ≤ 7 (and for all finite subgraphs).
    (Nonempty (unitDistGraph.Coloring (Fin 7)) ∧
      (∀ (n : Nat) (f : Fin n → ℝ × ℝ), Nonempty ((unitDistGraph.comap f).Coloring (Fin 7)))) ∧
    -- Part 4: Structural bottlenecks for combining copies to reach higher chromatic number:
    -- (a) Gluing two k-colorable subgraphs along a clique preserves k-colorability;
    -- (b) Any critical vertex in a non-k-colorable finite graph has degree at least k.
    ((∀ {V : Type} (G : SimpleGraph V) (A B : Set V) (k : Nat),
        (∀ v : V, v ∈ A ∨ v ∈ B) →
        (∀ u v : V, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) →
        (∀ u v : V, u ∈ A ∩ B → v ∈ A ∩ B → u ≠ v → G.Adj u v) →
        Nonempty ((G.induce A).Coloring (Fin k)) →
        Nonempty ((G.induce B).Coloring (Fin k)) →
        Nonempty (G.Coloring (Fin k))) ∧
      (∀ (n k : Nat) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n),
        ¬ Nonempty (G.Coloring (Fin k)) →
        Nonempty ((G.induce {u : Fin n | u ≠ v}).Coloring (Fin k)) →
        k ≤ (Finset.univ.filter (fun u : Fin n => G.Adj v u)).card)) := by
  sorry

end OMA.S_mo_472444
