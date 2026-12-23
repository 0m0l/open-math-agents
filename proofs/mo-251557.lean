import OMAStatements.S_mo_251557
import Mathlib

open OMA.S_mo_251557 SimpleGraph

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251557.main) := by
  intro h
  let P (W : Type) (_ : SimpleGraph W) : Prop := Nat.card W = 2
  obtain ⟨u, c, -, hc⟩ := h P (fun _ _ _ _ ⟨e⟩ => by simp [P, Nat.card_congr e.toEquiv])
    (fun V _ _ G hcon _ hl _ => by
      obtain ⟨v⟩ := hcon.nonempty
      have hv2 : Nat.card (G.neighborSet v) = 2 := hl v
      have hn : (G.neighborSet v).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [← Nat.card_coe_set_eq, hv2]; decide)
      obtain ⟨p, hp, hv⟩ := (show G.IsCycles from fun w _ => by rw [← Nat.card_coe_set_eq]; exact hl w).exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
        (c := G.connectedComponentMk v) rfl hn
      refine ⟨v, p, Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.2 ⟨hp, fun b => List.count_eq_one_of_mem hp.support_nodup ?_⟩⟩
      have hb : b ∈ p.support := by rw [← Walk.mem_verts_toSubgraph, hv]; exact ConnectedComponent.eq.2 (hcon.preconnected b v)
      exact (Walk.mem_support_iff p).1 hb |>.elim (fun e => e ▸ Walk.end_mem_tail_support hp.not_nil) id)
    (Fin 4) (cycleGraph 4) cycleGraph_connected (by decide)
    (fun v => by show Nat.card _ = 2; rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]; exact cycleGraph_degree_three_le)
    3 le_rfl (by decide)
  have h0 := c.adj_getVert_succ (i := 0) (by omega)
  have h1 := c.adj_getVert_succ (i := 1) (by omega)
  have h2 := c.adj_getVert_succ (i := 2) (by omega)
  rw [Walk.getVert_zero] at h0
  rw [show 2 + 1 = c.length by omega, Walk.getVert_length] at h2
  exact (by decide : ∀ a b d : Fin 4, (cycleGraph 4).Adj a b → (cycleGraph 4).Adj b d → (cycleGraph 4).Adj d a → False) _ _ _ h0 h1 h2
