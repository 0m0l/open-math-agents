import OMAReductions.R_Erdos583_erdos_583_R3_H2_R1
import Mathlib

/-! Step Erdos583.erdos_583.R3.H2.R1.H2: hypothesis H2 of reduction Erdos583.erdos_583.R3.H2.R1
Credit: @nunukim
Take a longest path `p`. If a vertex were off `p`, connectivity gives an edge from a vertex `x` of
`p` to a vertex off `p`; if `x` is an endpoint the path extends, and if `x` is internal it has
degree at least three. So `p` passes through all `n` vertices and has `n - 1` edges, while the
graph has at most `n` edges (degree sum). Hence at most one edge is left, and the decomposition
is `p` together with at most one single-edge path. -/

namespace OMA.Erdos583H2

open SimpleGraph Erdos583

/-- A longest path of a connected graph of maximum degree at most two is spanning. -/
lemma spanning {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hc : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ 2) {u v : Fin n} (p : G.Walk u v) (hp : p.IsPath)
    (hmax : ∀ (a b : Fin n) (q : G.Walk a b), q.IsPath → q.length ≤ p.length) :
    ∀ w, w ∈ p.support := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w, hw⟩ := hcon
  obtain ⟨q⟩ := hc.preconnected u w
  obtain ⟨d, -, hd1, hd2⟩ :=
    q.exists_boundary_dart {x | x ∈ p.support} p.start_mem_support hw
  simp only [Set.mem_ofPred_eq] at hd1 hd2
  obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hd1
  have hadj : G.Adj (p.getVert i) d.snd := hi ▸ d.adj
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    rw [Walk.getVert_zero] at hadj
    have := hmax _ _ (Walk.cons hadj.symm p) ((Walk.cons_isPath_iff _ _).2 ⟨hp, hd2⟩)
    rw [Walk.length_cons] at this
    omega
  rcases hil.eq_or_lt with h1 | h1
  · rw [h1, Walk.getVert_length] at hadj
    have := hmax _ _ (p.concat hadj) (hp.concat hd2 hadj)
    rw [Walk.length_concat] at this
    omega
  · have ha := p.adj_getVert_succ (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at ha
    have hb := p.adj_getVert_succ h1
    have hab : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
      intro h
      have := hp.getVert_injOn (x₁ := i - 1) (x₂ := i + 1)
        (by first | (rw [Set.mem_ofPred_eq]; omega) | (simp; omega))
        (by first | (rw [Set.mem_ofPred_eq]; omega) | (simp; omega)) h
      omega
    have hay : p.getVert (i - 1) ≠ d.snd := fun h => hd2 (h ▸ p.getVert_mem_support _)
    have hby : p.getVert (i + 1) ≠ d.snd := fun h => hd2 (h ▸ p.getVert_mem_support _)
    have hsub : ({p.getVert (i - 1), p.getVert (i + 1), d.snd} : Finset (Fin n)) ⊆
        G.neighborFinset (p.getVert i) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl | rfl
      · exact ha.symm
      · exact hb
      · exact hadj
    have h3 : ({p.getVert (i - 1), p.getVert (i + 1), d.snd} : Finset (Fin n)).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, hab, hay, hby, rfl⟩
    have := Finset.card_le_card hsub
    rw [h3, card_neighborFinset_eq_degree] at this
    have := hdeg (p.getVert i)
    omega

theorem main : OMA.R_Erdos583_erdos_583_R3_H2_R1.H2 := by
  intro n hn G _ hc _ _ hdeg
  classical
  have hn0 : 0 < n := by omega
  -- a longest path
  let P : ℕ → Prop := fun k => ∃ (a b : Fin n) (q : G.Walk a b), q.IsPath ∧ q.length = k
  have hP0 : P 0 := ⟨⟨0, hn0⟩, ⟨0, hn0⟩, Walk.nil, Walk.IsPath.nil, rfl⟩
  obtain ⟨u, v, p, hp, hlen⟩ : P (Nat.findGreatest P n) :=
    Nat.findGreatest_spec (Nat.zero_le n) hP0
  have hmax : ∀ (a b : Fin n) (q : G.Walk a b), q.IsPath → q.length ≤ p.length := by
    intro a b q hq
    rw [hlen]
    have hlt := hq.length_lt
    rw [Fintype.card_fin] at hlt
    exact Nat.le_findGreatest hlt.le ⟨a, b, q, hq, rfl⟩
  have hspan := spanning G hc hdeg p hp hmax
  -- `p` has `n - 1` edges
  have hsupp : p.support.toFinset = Finset.univ := by
    ext w; simp [hspan w]
  have hlen' : p.length + 1 = n := by
    rw [← Walk.length_support, ← List.toFinset_card_of_nodup hp.support_nodup, hsupp,
      Finset.card_univ, Fintype.card_fin]
  -- the graph has at most `n` edges
  have hE : G.edgeFinset.card ≤ n := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 : ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, 2 := Finset.sum_le_sum (fun v _ => hdeg v)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega
  have hpsub : p.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    rw [mem_edgeFinset]
    exact p.edges_subset_edgeSet (List.mem_toFinset.mp he)
  have hpcard : p.edges.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]
  have hR : (G.edgeFinset \ p.edges.toFinset).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hpsub, hpcard]
    omega
  have hPe : p.toSubgraph.edgeSet = {e | e ∈ p.edges} := by
    rw [Walk.edgeSet_toSubgraph]; rfl
  rcases (G.edgeFinset \ p.edges.toFinset).eq_empty_or_nonempty with hemp | ⟨e, he⟩
  · refine ⟨{p.toSubgraph}, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro H hH
      rw [Finset.mem_singleton] at hH
      exact ⟨u, v, p, hp, hH⟩
    · rw [Finset.coe_singleton]
      exact Set.pairwiseDisjoint_singleton _ _
    · ext e
      simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, hPe, Set.mem_ofPred_eq]
      constructor
      · exact fun h => p.edges_subset_edgeSet h
      · intro h
        by_contra hne
        have : e ∈ G.edgeFinset \ p.edges.toFinset := by
          rw [Finset.mem_sdiff, mem_edgeFinset, List.mem_toFinset]; exact ⟨h, hne⟩
        rw [hemp] at this
        exact absurd this (Finset.notMem_empty _)
    · rw [Finset.card_singleton, Nat.one_le_ceil_iff]
      have : (0 : ℚ) < n := by exact_mod_cast hn0
      positivity
  · have huniq : ∀ e' ∈ G.edgeFinset \ p.edges.toFinset, e' = e :=
      fun e' he' => Finset.card_le_one.mp hR e' he' e he
    rw [Finset.mem_sdiff, mem_edgeFinset, List.mem_toFinset] at he
    obtain ⟨heG, hep⟩ := he
    induction e using Sym2.ind with
    | _ a b =>
    have hab : G.Adj a b := heG
    have hQe : (G.subgraphOfAdj hab).edgeSet = {s(a, b)} := edgeSet_subgraphOfAdj hab
    have hdisj : Disjoint p.toSubgraph.edgeSet (G.subgraphOfAdj hab).edgeSet := by
      rw [hPe, hQe, Set.disjoint_singleton_right]
      exact hep
    refine ⟨{p.toSubgraph, G.subgraphOfAdj hab}, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro H hH
      rw [Finset.mem_insert, Finset.mem_singleton] at hH
      rcases hH with hH | hH
      · exact ⟨u, v, p, hp, hH⟩
      · refine ⟨a, b, Walk.cons hab Walk.nil, ?_, ?_⟩
        · rw [Walk.cons_isPath_iff]
          refine ⟨Walk.IsPath.nil, ?_⟩
          rw [Walk.support_nil, List.mem_singleton]
          exact hab.ne
        · rw [hH, Walk.toSubgraph_cons_nil_eq_subgraphOfAdj]
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hxy
    · ext e'
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.iUnion_iUnion_eq_or_left,
        Set.iUnion_iUnion_eq_left, Set.mem_union, hPe, hQe, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      constructor
      · rintro (h | h)
        · exact p.edges_subset_edgeSet h
        · rw [h]; exact heG
      · intro h
        by_cases hne : e' ∈ p.edges
        · exact Or.inl hne
        · right
          apply huniq
          rw [Finset.mem_sdiff, mem_edgeFinset, List.mem_toFinset]
          exact ⟨h, hne⟩
    · refine le_trans Finset.card_le_two ?_
      have h1 : 1 < ⌈(n : ℚ) / 2⌉₊ := by
        rw [Nat.lt_ceil]
        have : (7 : ℚ) ≤ n := by exact_mod_cast hn
        push_cast
        linarith
      omega

end OMA.Erdos583H2

theorem OMA.solution : OMA.R_Erdos583_erdos_583_R3_H2_R1.H2 := OMA.Erdos583H2.main
