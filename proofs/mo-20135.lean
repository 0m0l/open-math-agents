import OMAStatements.S_mo_20135

open OMA.S_mo_20135

theorem OMA.solution : type_of% @OMA.S_mo_20135.main := by
  intro V G g
  classical
  constructor
  · intro hg s hs a c hc
    have hc' : (c.map (SimpleGraph.Embedding.induce (G := G) (s : Set V)).toHom).IsCycle :=
      (SimpleGraph.Walk.isCycle_map_iff_of_injective
        (SimpleGraph.Embedding.induce (G := G) (s : Set V)).injective).mpr hc
    have h1 := SimpleGraph.egirth_le_length hc'
    rw [SimpleGraph.Walk.length_map] at h1
    have h2 := hc.support_nodup.length_le_card
    have h3 : c.support.tail.length = c.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; simp
    have h4 : Fintype.card (s : Set V) = s.card := by simp
    have h5 : c.length < g := by omega
    have h6 : (g : ℕ∞) ≤ (c.length : ℕ∞) := le_trans hg h1
    exact absurd (by exact_mod_cast h6 : g ≤ c.length) (by omega)
  · intro h
    rw [SimpleGraph.le_egirth]
    intro a w hw
    by_contra hlt
    push Not at hlt
    have hlt' : w.length < g := by exact_mod_cast hlt
    set s : Finset V := w.support.tail.toFinset with hs_def
    have hcard : s.card = w.length := by
      rw [hs_def, List.toFinset_card_of_nodup hw.support_nodup, List.length_tail,
        SimpleGraph.Walk.length_support]; simp
    have hmem : ∀ x ∈ w.support, x ∈ (s : Set V) := by
      intro x hx
      rw [← SimpleGraph.Walk.cons_tail_support] at hx
      rw [Finset.mem_coe, hs_def, List.mem_toFinset]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact SimpleGraph.Walk.end_mem_tail_support hw.not_nil
      · exact hx
    have hc : (w.induce (s : Set V) hmem).IsCycle := by
      have key := SimpleGraph.Walk.isCycle_map_iff_of_injective (p := w.induce (s : Set V) hmem)
        (f := (SimpleGraph.Embedding.induce (G := G) (s : Set V)).toHom)
        (SimpleGraph.Embedding.induce (G := G) (s : Set V)).injective
      rw [SimpleGraph.Walk.map_induce] at key
      exact key.mp hw
    exact h s (by omega) _ hc
