import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3
import Mathlib

namespace OpgOddCycleTransversalR3H1

private lemma walk_color_iff_even {V : Type} {G : SimpleGraph V} (f : G.Coloring (Fin 2)) :
    ∀ {u v : V} (p : G.Walk u v), f u = f v ↔ Even p.length
  | _, _, .nil => by simp
  | u, v, .cons hadj p => by
    have hne : f u ≠ f _ := f.valid hadj
    have ih := walk_color_iff_even f p
    simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    have hfin2 : ∀ a b c : Fin 2, a ≠ b → (a = c ↔ b ≠ c) := by decide
    rw [hfin2 (f u) (f _) (f v) hne, ne_eq, ih]

private theorem solve_H1 : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3.H1 := by
  intro V _ G _ hcol
  obtain ⟨f⟩ := hcol
  refine ⟨∅, by simp; positivity, fun v c _ => ?_⟩
  have hle : G.deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) ≤ G := SimpleGraph.deleteEdges_le _
  let c' : G.Walk v v := c.map (SimpleGraph.Hom.ofLE hle)
  have hlen : c'.length = c.length := SimpleGraph.Walk.length_map _ _
  rw [← hlen]
  exact (walk_color_iff_even f c').mp rfl

end OpgOddCycleTransversalR3H1

theorem OMA.solution : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3.H1 :=
  OpgOddCycleTransversalR3H1.solve_H1
