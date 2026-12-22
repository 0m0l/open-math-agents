import OMAReductions.R_mo_26890_R1_H1_R1

-- Step mo-26890.R1.H1.R1.H1: hypothesis H1 of reduction mo-26890.R1.H1.R1
-- Credit: @lennyRug
-- H1 := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsEdgeConnected 2 →     ∀ (s t u : Fin n), s ≠ t → t ≠ u → s ≠ u →       ∃ p : G.Walk s u, p.IsTrail ∧ t ∈ p.support
-- Idea: the set of vertices lying on some s-u trail is closed under adjacency. If x is on a
-- trail p and y is a neighbour of x off p, take a shortest walk r from y to p avoiding the
-- edge xy (it exists since xy is not a bridge). It meets p only in its endpoint z, so the
-- detour x, y, r, z can be spliced into p, on either side of x.

namespace OMA.T26890

open SimpleGraph

theorem trail_append {V : Type} {G : SimpleGraph V} {a b c : V} (p : G.Walk a b) (q : G.Walk b c)
    (hp : p.IsTrail) (hq : q.IsTrail) (hd : ∀ e ∈ p.edges, e ∉ q.edges) :
    (p.append q).IsTrail := by
  rw [Walk.isTrail_def, Walk.edges_append, List.nodup_append]
  exact ⟨hp.edges_nodup, hq.edges_nodup, fun e he f hf hef => hd e he (hef ▸ hf)⟩

theorem trail_three {V : Type} {G : SimpleGraph V} {a b c d : V} (P : G.Walk a b) (Q : G.Walk b c)
    (R : G.Walk c d) (hP : P.IsTrail) (hQ : Q.IsTrail) (hR : R.IsTrail)
    (hPQ : ∀ e ∈ P.edges, e ∉ Q.edges) (hPR : ∀ e ∈ P.edges, e ∉ R.edges)
    (hQR : ∀ e ∈ Q.edges, e ∉ R.edges) : (P.append (Q.append R)).IsTrail := by
  apply trail_append _ _ hP (trail_append _ _ hQ hR hQR)
  intro e he
  rw [Walk.edges_append, List.mem_append]
  rintro (h | h)
  · exact hPQ e he h
  · exact hPR e he h

theorem step {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (h2 : ∀ e, (G.deleteEdges {e}).Preconnected) (s u x y : V) (hxy : G.Adj x y)
    (p : G.Walk s u) (hp : p.IsTrail) (hx : x ∈ p.support) :
    ∃ p' : G.Walk s u, p'.IsTrail ∧ y ∈ p'.support := by
  classical
  by_cases hy : y ∈ p.support
  · exact ⟨p, hp, hy⟩
  have hex : ∃ k : ℕ, ∃ z, z ∈ p.support ∧
      ∃ r : G.Walk y z, s(x, y) ∉ r.edges ∧ r.length = k := by
    obtain ⟨q⟩ := h2 s(x, y) y x
    refine ⟨_, x, hx, q.mapLe (G.deleteEdges_le _), ?_, rfl⟩
    rw [Walk.edges_mapLe_eq_edges]
    intro hmem
    have := Walk.edges_subset_edgeSet q hmem
    simp at this
  obtain ⟨z, hz, r0, hr0e, hr0l⟩ := Nat.find_spec hex
  have hmin : ∀ z' ∈ p.support, ∀ r' : G.Walk y z', s(x, y) ∉ r'.edges →
      Nat.find hex ≤ r'.length :=
    fun z' hz' r' hr' => Nat.find_min' hex ⟨z', hz', r', hr', rfl⟩
  obtain ⟨r, hrp, hre, hrl⟩ : ∃ r : G.Walk y z, r.IsPath ∧ s(x, y) ∉ r.edges ∧
      r.length = Nat.find hex := by
    refine ⟨r0.bypass, r0.bypass_isPath, fun h => hr0e (r0.edges_bypass_subset_edges h), ?_⟩
    have h1 := r0.length_bypass_le_length
    have h3 := hmin z hz r0.bypass (fun h => hr0e (r0.edges_bypass_subset_edges h))
    omega
  have huniq : ∀ w ∈ r.support, w ∈ p.support → w = z := by
    intro w hw hwp
    by_contra hne
    have hlt := Walk.length_takeUntil_lt_length hw hne
    have := hmin w hwp (r.takeUntil w hw)
      (fun h => hre (r.edges_takeUntil_subset_edges hw h))
    omega
  have hrp_disj : ∀ e ∈ r.edges, e ∉ p.edges := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro her hep
      have ha := huniq a (r.fst_mem_support_of_mem_edges her)
        (p.fst_mem_support_of_mem_edges hep)
      have hb := huniq b (r.snd_mem_support_of_mem_edges her)
        (p.snd_mem_support_of_mem_edges hep)
      have hadj := r.adj_of_mem_edges her
      rw [ha, hb] at hadj
      exact hadj.ne rfl
  have hxyp : s(x, y) ∉ p.edges := fun h => hy (p.snd_mem_support_of_mem_edges h)
  -- the detour from x through y to z
  obtain ⟨c, hc, hcp, hyc⟩ : ∃ c : G.Walk x z, c.IsTrail ∧ (∀ e ∈ c.edges, e ∉ p.edges) ∧
      y ∈ c.support := by
    refine ⟨Walk.cons hxy r, ?_, ?_, ?_⟩
    · rw [Walk.isTrail_cons]
      exact ⟨hrp.isTrail, hre⟩
    · intro e he
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact hxyp
      · exact hrp_disj e he
    · rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ r.start_mem_support
  have hT : (p.takeUntil x hx).IsTrail := hp.takeUntil hx
  have hD : (p.dropUntil x hx).IsTrail := hp.dropUntil hx
  have hTp : ∀ e ∈ (p.takeUntil x hx).edges, e ∈ p.edges :=
    fun e he => p.edges_takeUntil_subset_edges hx he
  have hDp : ∀ e ∈ (p.dropUntil x hx).edges, e ∈ p.edges :=
    fun e he => p.edges_dropUntil_subset_edges hx he
  have hTD : ∀ e ∈ (p.takeUntil x hx).edges, e ∉ (p.dropUntil x hx).edges :=
    fun e he he' => List.disjoint_left.mp (hp.disjoint_edges_takeUntil_dropUntil hx) he he'
  have hz' : z ∈ ((p.takeUntil x hx).append (p.dropUntil x hx)).support := by
    rw [p.take_spec hx]
    exact hz
  rcases (Walk.mem_support_append_iff _ _).mp hz' with hzT | hzD
  · -- z comes before x on p
    refine ⟨((p.takeUntil x hx).takeUntil z hzT).append (c.reverse.append (p.dropUntil x hx)),
      ?_, ?_⟩
    · apply trail_three _ _ _ (hT.takeUntil hzT) (hc.reverse) hD
      · intro e he he'
        rw [Walk.edges_reverse, List.mem_reverse] at he'
        exact hcp e he' (hTp e ((p.takeUntil x hx).edges_takeUntil_subset_edges hzT he))
      · intro e he
        exact hTD e ((p.takeUntil x hx).edges_takeUntil_subset_edges hzT he)
      · intro e he he'
        rw [Walk.edges_reverse, List.mem_reverse] at he
        exact hcp e he (hDp e he')
    · rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, Walk.support_reverse,
        List.mem_reverse]
      exact Or.inr (Or.inl hyc)
  · -- z comes after x on p
    refine ⟨(p.takeUntil x hx).append (c.append ((p.dropUntil x hx).dropUntil z hzD)), ?_, ?_⟩
    · apply trail_three _ _ _ hT hc (hD.dropUntil hzD)
      · intro e he he'
        exact hcp e he' (hTp e he)
      · intro e he he'
        exact hTD e he ((p.dropUntil x hx).edges_dropUntil_subset_edges hzD he')
      · intro e he he'
        exact hcp e he (hDp e ((p.dropUntil x hx).edges_dropUntil_subset_edges hzD he'))
    · rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff]
      exact Or.inr (Or.inl hyc)

end OMA.T26890

theorem OMA.solution : OMA.R_mo_26890_R1_H1_R1.H1 := by
  intro n G hG s t u _ _ _
  have h2 : ∀ e, (G.deleteEdges {e}).Preconnected := SimpleGraph.isEdgeConnected_two.mp hG
  have hpre : G.Preconnected := hG.preconnected (by norm_num)
  have key : ∀ (a b : Fin n) (w : G.Walk a b),
      (∃ p : G.Walk s u, p.IsTrail ∧ b ∈ p.support) →
      ∃ p : G.Walk s u, p.IsTrail ∧ a ∈ p.support := by
    intro a b w
    induction w with
    | nil => exact id
    | cons h w ih =>
      intro hb
      obtain ⟨p, hp, hmem⟩ := ih hb
      exact OMA.T26890.step G h2 s u _ _ h.symm p hp hmem
  obtain ⟨p0, hp0⟩ := (hpre s u).exists_isPath
  obtain ⟨w⟩ := hpre t s
  exact key t s w ⟨p0, hp0.isTrail, p0.start_mem_support⟩
