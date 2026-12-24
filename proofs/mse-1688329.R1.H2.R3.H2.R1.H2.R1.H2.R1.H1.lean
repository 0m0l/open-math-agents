import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The new graph lives on `{x // x ∈ S}`. A cycle through the new edge is rotated to start at `a`
and cut open there. -/

namespace OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1
open OMA.S_mse_1688329

variable {V : Type}

/-- Cut a cycle open at one of its edges. -/
theorem cut_open {W : Type} [DecidableEq W] {J : SimpleGraph W} {a c u : W} (w : J.Walk u u)
    (hw : w.IsCycle) (he : s(a, c) ∈ w.edges) :
    ∃ q : J.Walk a c, q.IsPath ∧ s(a, c) ∉ q.edges ∧ q.length + 1 = w.length := by
  have ha : a ∈ w.support := w.fst_mem_support_of_mem_edges he
  have hw' := hw.rotate ha
  have he' : s(a, c) ∈ (w.rotate a ha).edges := (w.rotate_edges a ha).perm.mem_iff.mpr he
  have hl : (w.rotate a ha).length = w.length := SimpleGraph.Walk.length_rotate _ _ _
  generalize w.rotate a ha = d at hw' he' hl
  cases d with
  | nil => simp at he'
  | @cons _ v _ hv p =>
    obtain ⟨hp, hvp⟩ := (SimpleGraph.Walk.cons_isCycle_iff p hv).mp hw'
    rw [SimpleGraph.Walk.length_cons] at hl
    by_cases hvc : v = c
    · subst hvc
      exact ⟨p.reverse, hp.reverse, by simpa using hvp, by simpa using hl⟩
    · have hep : s(a, c) ∈ p.edges := by
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he'
        rcases he' with h | h
        · rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd h.symm hvc
          · exact absurd h hv.ne
        · exact h
      have hr : p.reverse.IsPath := hp.reverse
      have hrl : p.reverse.length = p.length := p.length_reverse
      have hre : s(a, c) ∈ p.reverse.edges := by simpa using hep
      generalize p.reverse = r at hr hrl hre
      cases r with
      | nil => simp at hre
      | @cons _ x _ hx r =>
        rw [SimpleGraph.Walk.cons_isPath_iff] at hr
        have har : s(a, c) ∉ r.edges := fun h => hr.2 (r.fst_mem_support_of_mem_edges h)
        obtain rfl : c = x := by
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hre
          rcases hre with h | h
          · rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hx.ne
          · exact absurd h har
        refine ⟨.cons hv r.reverse, ?_, ?_, ?_⟩
        · rw [SimpleGraph.Walk.cons_isPath_iff]
          exact ⟨hr.1.reverse, by simpa using hr.2⟩
        · rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
          refine ⟨fun h => ?_, by simpa using har⟩
          rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
          · exact hvc h.symm
          · exact hv.ne h
        · rw [SimpleGraph.Walk.length_cons] at hrl ⊢
          rw [SimpleGraph.Walk.length_reverse]
          omega

/-- `G[S]` with the edge `ac`. -/
def J (G : SimpleGraph V) (S : Finset V) (a c : {x // x ∈ S}) : SimpleGraph {x // x ∈ S} :=
  G.comap Subtype.val ⊔ SimpleGraph.edge a c

theorem edges_old (G : SimpleGraph V) (S : Finset V) (a c : {x // x ∈ S})
    (e : Sym2 {x // x ∈ S}) (he : e ∈ (J G S a c).edgeSet) (hne : e ≠ s(a, c)) :
    e ∈ (G.comap (Subtype.val : {x // x ∈ S} → V)).edgeSet := by
  induction e using Sym2.ind with
  | _ x y =>
    have h : (J G S a c).Adj x y := he
    rcases (SimpleGraph.sup_adj _ _ _ _).mp h with h | h
    · exact h
    · exact absurd (SimpleGraph.adj_edge a c |>.mp h).1.symm hne

theorem cycles (G : SimpleGraph V) (S : Finset V) (a c : {x // x ∈ S})
    (h : HasPowerOfTwoCycle (J G S a c)) : HasPowerOfTwoCycle G ∨
    ∃ (p : G.Walk a.1 c.1) (k : ℕ), p.IsPath ∧ p.length + 1 = 2 ^ k ∧ 1 ≤ k ∧
      ∀ z ∈ p.support, z ∈ S := by
  classical
  obtain ⟨u, w, k, hw, hk⟩ := h
  let f : G.comap (Subtype.val : {x // x ∈ S} → V) →g G := ⟨Subtype.val, fun h => h⟩
  have hf : Function.Injective f := Subtype.val_injective
  have h3 := hw.three_le_length
  by_cases he : s(a, c) ∈ w.edges
  · right
    obtain ⟨q, hq, hqe, hql⟩ := cut_open w hw he
    have ht : ∀ e ∈ q.edges, e ∈ (G.comap (Subtype.val : {x // x ∈ S} → V)).edgeSet :=
      fun e h => edges_old G S a c e (q.edges_subset_edgeSet h) (fun h' => hqe (h' ▸ h))
    refine ⟨(q.transfer _ ht).map f, k, (hq.transfer ht).map hf, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_transfer, hql, hk]
    · by_contra h0
      obtain rfl : k = 0 := by omega
      simp at hk
      omega
    · intro z hz
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
      obtain ⟨y, _, rfl⟩ := hz
      exact y.2
  · left
    have ht : ∀ e ∈ w.edges, e ∈ (G.comap (Subtype.val : {x // x ∈ S} → V)).edgeSet :=
      fun e h => edges_old G S a c e (w.edges_subset_edgeSet h) (fun h' => he (h' ▸ h))
    exact ⟨_, (w.transfer _ ht).map f, k, (hw.transfer ht).map hf, by
      rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_transfer, hk]⟩

/-- Old neighbours in `S` together with a set `T` of new neighbours. -/
theorem deg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (a c : {x // x ∈ S}) [DecidableRel (J G S a c).Adj] (u : {x // x ∈ S})
    (T : Finset V) (hT : ∀ t ∈ T, ¬ G.Adj u.1 t ∧ ∃ h : t ∈ S, (J G S a c).Adj u ⟨t, h⟩) :
    (G.neighborFinset u.1 ∩ S).card + T.card ≤ (J G S a c).degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map (Function.Embedding.subtype _), ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun t ht => ?_
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨t1, t2⟩ := Finset.mem_inter.mp ht
      refine Finset.mem_map.mpr ⟨⟨t, t2⟩, ((J G S a c).mem_neighborFinset _ _).mpr ?_, rfl⟩
      exact (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl ((G.mem_neighborFinset _ _).mp t1))
    · obtain ⟨_, h, h'⟩ := hT t ht
      exact Finset.mem_map.mpr ⟨⟨t, h⟩, ((J G S a c).mem_neighborFinset _ _).mpr h', rfl⟩
  · rw [Finset.disjoint_left]
    intro t t1 t2
    exact (hT t t2).1 ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp t1).1)

end OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ _ G _ S a c ha hc hac hn hdS haS hcS
  have hne : (⟨a, ha⟩ : {x // x ∈ S}) ≠ ⟨c, hc⟩ := fun h => hac (congrArg Subtype.val h)
  have hJ : (J G S ⟨a, ha⟩ ⟨c, hc⟩).Adj ⟨a, ha⟩ ⟨c, hc⟩ :=
    (SimpleGraph.sup_adj _ _ _ _).mpr
      (Or.inr ((SimpleGraph.adj_edge _ _).mpr ⟨rfl, hne⟩))
  refine ⟨{x // x ∈ S}, inferInstance, inferInstance, ⟨⟨a, ha⟩⟩, J G S ⟨a, ha⟩ ⟨c, hc⟩,
    Classical.decRel _, Fintype.card_coe S, ?_, cycles G S ⟨a, ha⟩ ⟨c, hc⟩⟩
  rintro ⟨u, hu⟩
  by_cases hua : u = a
  · subst hua
    have := deg G S ⟨u, ha⟩ ⟨c, hc⟩ ⟨u, hu⟩ {c} (by
      intro t ht
      obtain rfl := Finset.mem_singleton.mp ht
      exact ⟨hn, hc, hJ⟩)
    rw [Finset.card_singleton] at this
    exact le_trans (Nat.succ_le_succ haS) this
  by_cases huc : u = c
  · subst huc
    have := deg G S ⟨a, ha⟩ ⟨u, hc⟩ ⟨u, hu⟩ {a} (by
      intro t ht
      obtain rfl := Finset.mem_singleton.mp ht
      exact ⟨fun h => hn h.symm, ha, hJ.symm⟩)
    rw [Finset.card_singleton] at this
    exact le_trans (Nat.succ_le_succ hcS) this
  · have := deg G S ⟨a, ha⟩ ⟨c, hc⟩ ⟨u, hu⟩ ∅ (by simp)
    rw [Finset.card_empty] at this
    exact le_trans (hdS u hu hua huc) this
