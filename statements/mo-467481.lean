import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Edge-intersection separators for graphs drawn in the plane

Given a finite graph G drawn in the plane with crossings, does there exist a sublinear
bound f(n) = o(n) such that G always admits a set S of at most f(|V(G)|) edges whose
closed-arc neighborhood (all edges intersecting or sharing an endpoint with an edge in S)
separates G into connected components each having at most (2/3)|V(G)| vertices?

Source: https://mathoverflow.net/questions/467481
-/

namespace OMA.S_mo_467481

/-- A plane drawing of a finite simple graph G by simple Jordan arcs. -/
structure PlaneDrawing {V : Type} [Fintype V] (G : SimpleGraph V) where
  pos : V → ℝ × ℝ
  pos_inj : Function.Injective pos
  arc : ∀ u v : V, G.Adj u v → Set.Icc (0 : ℝ) 1 → ℝ × ℝ
  arc_cont : ∀ u v (h : G.Adj u v), Continuous (arc u v h)
  arc_inj : ∀ u v (h : G.Adj u v), Function.Injective (arc u v h)
  arc_start : ∀ u v (h : G.Adj u v), arc u v h ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = pos u
  arc_end : ∀ u v (h : G.Adj u v), arc u v h ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = pos v
  arc_symm : ∀ u v (h : G.Adj u v) (t : Set.Icc (0 : ℝ) 1),
    arc v u h.symm t = arc u v h ⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩
  arc_avoid : ∀ u v (h : G.Adj u v) (t : Set.Icc (0 : ℝ) 1),
    0 < t.1 → t.1 < 1 → ∀ w : V, arc u v h t ≠ pos w

/-- The subgraph obtained from a plane drawing of G by removing all edges whose closed arc
intersects (or shares an endpoint with) the closed arc of any edge in S. -/
def removeIntersecting {V : Type} [Fintype V] {G : SimpleGraph V}
    (D : PlaneDrawing G) (S : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v :=
    ∃ h : G.Adj u v, ∀ u' v' (h' : G.Adj u' v'), s(u', v') ∈ S →
      ∀ t t' : Set.Icc (0 : ℝ) 1, D.arc u v h t ≠ D.arc u' v' h' t'
  symm := ⟨fun u v ⟨h, hall⟩ => by
    refine ⟨h.symm, fun u' v' h' hs t t' heq => ?_⟩
    rw [D.arc_symm u v h] at heq
    exact hall u' v' h' hs _ t' heq⟩
  loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩

theorem main :
    ∃ f : ℕ → ℕ,
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (f n : ℝ) ≤ ε * (n : ℝ)) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (D : PlaneDrawing G),
        ∃ S : Finset (Sym2 (Fin n)),
          S.card ≤ f n ∧
          (∀ e ∈ S, e ∈ G.edgeSet) ∧
          let G' := removeIntersecting D S
          ∀ u : Fin n, by
            classical
            exact 3 * (Finset.univ.filter (fun v => G'.Reachable u v)).card ≤ 2 * n := by
  sorry

end OMA.S_mo_467481

