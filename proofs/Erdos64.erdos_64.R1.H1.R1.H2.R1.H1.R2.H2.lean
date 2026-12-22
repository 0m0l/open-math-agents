import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R2

/-! Two odd vertices determine a path when the edge set has no nonempty even subset. -/

open SimpleGraph
open scoped Classical

private theorem terminals_reachable {V : Type} [Fintype V] (K : SimpleGraph V)
    [DecidableRel K.Adj] {a b : V}
    (boundary : ∀ v, Odd (K.degree v) ↔ v = a ∨ v = b) : K.Reachable a b := by
  classical
  let U : Set V := {v | K.Reachable a v}
  let r : U := ⟨a, Reachable.rfl⟩
  have deg (v : U) : (K.induce U).degree v = K.degree v.val :=
    degree_induce_of_neighborSet_subset (fun w hw ↦ v.property.trans hw.reachable)
  have hr : Odd ((K.induce U).degree r) := (deg r) ▸ (boundary a).2 (Or.inl rfl)
  obtain ⟨w, hne, hw⟩ := (K.induce U).exists_ne_odd_degree_of_exists_odd_degree r hr
  rcases (boundary w.val).1 ((deg w) ▸ hw) with e | e
  · exact (hne (Subtype.ext e)).elim
  · exact e ▸ w.property

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R2.H2 := by
  intro V G _ _ a b S hab hS bd forest
  classical
  let K := fromEdgeSet (S : Set (Sym2 V))
  have edges : K.edgeFinset = S := by
    ext e
    have nd (h : e ∈ S) : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp (hS h))
    simpa [K, edgeSet_fromEdgeSet, Sym2.diagSet] using nd
  have sub : K ≤ G := by
    intro v w hvw
    exact G.mem_edgeFinset.mp (hS hvw.1)
  have boundary (v : V) : Odd (K.degree v) ↔ v = a ∨ v = b := by
    rw [← K.card_incidenceFinset_eq_degree v, K.incidenceFinset_eq_filter, edges]
    exact bd v
  obtain ⟨p, hp⟩ := (terminals_reachable K boundary).exists_isPath
  let q := p.mapLe sub
  have hq : q.IsPath := hp.mapLe sub
  let P := hq.isTrail.edgesFinset
  have memP (e : Sym2 V) : e ∈ P ↔ e ∈ q.edges := Multiset.mem_coe
  have cover : P ⊆ S := by
    intro e he
    have he' : e ∈ q.edges := (memP e).mp he
    rw [Walk.edges_mapLe_eq_edges] at he'
    exact edges ▸ (K.mem_edgeFinset.mpr (p.edges_subset_edgeSet he'))
  have rempty := forest (S \ P) Finset.sdiff_subset (by
    intro v
    have parity := hq.isTrail.even_countP_edges_iff v
    have count : (P.filter (v ∈ ·)).card = (q.edges.countP fun e ↦ v ∈ e) := by
      rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
      rfl
    rw [← count] at parity
    have parts := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter (v ∈ ·) cover)
    have split : (S \ P).filter (v ∈ ·) = S.filter (v ∈ ·) \ P.filter (v ∈ ·) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [split]
    have h := bd v
    rw [Nat.even_iff] at parity ⊢
    rw [Nat.odd_iff] at h
    by_cases ep : v = a ∨ v = b
    · have hodd := h.mpr ep
      have hpodd : ¬ (P.filter (v ∈ ·)).card % 2 = 0 := fun ev ↦ by
        rcases parity.mp ev hab with ⟨ha,hb⟩
        exact ep.elim ha hb
      omega
    · have hev := parity.mpr (by tauto)
      have hs := mt h.mp ep
      omega)
  have eq : S = P := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp rempty) cover
  have len : q.length = S.card := by
    rw [eq]
    exact q.length_edges.symm
  refine ⟨⟨q, hq, len⟩, ?_⟩
  intro adj fresh
  refine ⟨Walk.cons adj q.reverse, (Walk.cons_isCycle_iff _ _).mpr ⟨hq.reverse, ?_⟩, ?_⟩
  · simpa [eq, memP, Walk.edges_reverse] using fresh
  · simp [len]
