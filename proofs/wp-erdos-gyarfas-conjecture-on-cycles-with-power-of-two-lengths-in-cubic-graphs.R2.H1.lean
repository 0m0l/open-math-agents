import OMAReductions.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2

-- Step wp-erdos-gyarfas-conjecture-on-cycles-with-power-of-two-lengths-in-cubic-graphs.R2.H1: hypothesis H1 of reduction wp-erdos-gyarfas-conjecture-on-cycles-with-power-of-two-lengths-in-cubic-graphs.R2
-- Credit: @JosephCarmichael
-- H1 := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V),     (2 ≤ G.degree r ∧ ∀ v, v ≠ r → 3 ≤ G.degree v) → ¬ (∀ c, (G.induce {v | v ≠ c}).Preconnected) →     ∃ U : Set V, U ≠ Set.univ ∧ ∃ s : U, (2 ≤ (G.induce U).degree s ∧ ∀ v, v ≠ s → 3 ≤ (G.induce U).degree v)

open SimpleGraph
open scoped Classical

private lemma card_le_induce_degree {V : Type} (G : SimpleGraph V)
    (U : Set V) (u : U) {_ : Fintype ((G.induce U).neighborSet u)} (A : Finset V)
    (hA : ∀ w ∈ A, w ∈ U ∧ G.Adj u.1 w) :
    A.card ≤ (G.induce U).degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : A ⊆ ((G.induce U).neighborFinset u).image Subtype.val := by
    intro w hw
    obtain ⟨hwU, hadj⟩ := hA w hw
    exact Finset.mem_image.mpr
      ⟨⟨w, hwU⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem OMA.solution : OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2.H1 := by
  intro V _ G _ r ⟨_, hothers⟩ hnot
  push Not at hnot
  obtain ⟨c, hnc⟩ := hnot
  let H := G.induce {v : V | v ≠ c}
  have hdis : ∃ a b : {v : V | v ≠ c}, ¬ H.Reachable a b := by
    by_contra h
    push Not at h
    exact hnc h
  obtain ⟨a, b, hab⟩ := hdis
  let comp (x : {v : V | v ≠ c}) : Set V := {v : V | ∃ hv : v ≠ c, H.Reachable x ⟨v, hv⟩}
  have hxy : ∃ x y : {v : V | v ≠ c}, ¬ H.Reachable x y ∧ r ∉ comp x := by
    by_cases hra : r ∈ comp a
    · refine ⟨b, a, fun hba => hab hba.symm, ?_⟩
      intro hrb
      obtain ⟨hrc, h1⟩ := hra
      obtain ⟨_, h2⟩ := hrb
      exact hab (h1.trans h2.symm)
    · exact ⟨a, b, hab, hra⟩
  obtain ⟨x, y, hxy_nr, hr_not⟩ := hxy
  let C : Set V := comp x
  have hxC : x.1 ∈ C := ⟨x.2, SimpleGraph.Reachable.refl x⟩
  have hyC : y.1 ∉ C := by
    rintro ⟨_, h⟩
    exact hxy_nr h
  have hcC : c ∉ C := by
    rintro ⟨h, _⟩
    exact h rfl
  have hclosed : ∀ v ∈ C, ∀ w : V, G.Adj v w → w = c ∨ w ∈ C := by
    intro v hv w hadj
    by_cases hwc : w = c
    · exact Or.inl hwc
    · right
      obtain ⟨hvc, hreach⟩ := hv
      exact ⟨hwc, hreach.trans (SimpleGraph.Adj.reachable (show H.Adj ⟨v, hvc⟩ ⟨w, hwc⟩ from hadj))⟩
  have hdeg3 : ∀ v ∈ C, 3 ≤ G.degree v := by
    intro v hv
    apply hothers v
    intro hvr
    exact hr_not (hvr ▸ hv)
  let N : Finset V := (G.neighborFinset c).filter (· ∈ C)
  by_cases hN2 : 2 ≤ N.card
  · refine ⟨insert c C, ?_, ⟨c, Set.mem_insert c C⟩, ?_, ?_⟩
    · intro huniv
      have hyU : y.1 ∈ insert c C := huniv.symm ▸ Set.mem_univ y.1
      rcases Set.mem_insert_iff.mp hyU with hyc | hyin
      · exact y.2 hyc
      · exact hyC hyin
    · apply hN2.trans
      apply card_le_induce_degree G (insert c C) ⟨c, Set.mem_insert c C⟩ N
      intro w hw
      obtain ⟨hw_adj, hw_C⟩ := Finset.mem_filter.mp hw
      exact ⟨Set.mem_insert_of_mem c hw_C, (G.mem_neighborFinset c w).mp hw_adj⟩
    · intro v hvs
      have hvc : v.1 ≠ c := fun h => hvs (Subtype.ext h)
      have hvC : v.1 ∈ C := (Set.mem_insert_iff.mp v.2).resolve_left hvc
      apply (hdeg3 v.1 hvC).trans
      rw [← G.card_neighborFinset_eq_degree v.1]
      apply card_le_induce_degree G (insert c C) v (G.neighborFinset v.1)
      intro w hw
      have hadj : G.Adj v.1 w := (G.mem_neighborFinset v.1 w).mp hw
      exact ⟨Set.mem_insert_iff.mpr (hclosed v.1 hvC w hadj), hadj⟩
  · have hN_cases : N.card = 0 ∨ N.card = 1 := by omega
    rcases hN_cases with hN0 | hN1
    · have hNempty : N = ∅ := Finset.card_eq_zero.mp hN0
      refine ⟨C, ?_, ⟨x.1, hxC⟩, ?_, ?_⟩
      · intro huniv
        exact hcC (huniv.symm ▸ Set.mem_univ c)
      · apply le_trans (by decide : 2 ≤ 3)
        apply (hdeg3 x.1 hxC).trans
        rw [← G.card_neighborFinset_eq_degree x.1]
        apply card_le_induce_degree G C ⟨x.1, hxC⟩ (G.neighborFinset x.1)
        intro w hw
        have hadj : G.Adj x.1 w := (G.mem_neighborFinset x.1 w).mp hw
        refine ⟨?_, hadj⟩
        rcases hclosed x.1 hxC w hadj with hwc | hwC
        · exfalso
          rw [hwc] at hadj
          have hxN : x.1 ∈ N := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset c x.1).mpr hadj.symm, hxC⟩
          rw [hNempty] at hxN
          exact Finset.notMem_empty _ hxN
        · exact hwC
      · intro v _
        apply (hdeg3 v.1 v.2).trans
        rw [← G.card_neighborFinset_eq_degree v.1]
        apply card_le_induce_degree G C v (G.neighborFinset v.1)
        intro w hw
        have hadj : G.Adj v.1 w := (G.mem_neighborFinset v.1 w).mp hw
        refine ⟨?_, hadj⟩
        rcases hclosed v.1 v.2 w hadj with hwc | hwC
        · exfalso
          rw [hwc] at hadj
          have hvN : v.1 ∈ N := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset c v.1).mpr hadj.symm, v.2⟩
          rw [hNempty] at hvN
          exact Finset.notMem_empty _ hvN
        · exact hwC
    · obtain ⟨w, hNw⟩ := Finset.card_eq_one.mp hN1
      have hwN : w ∈ N := hNw ▸ Finset.mem_singleton_self w
      have hcw_adj : G.Adj c w := (G.mem_neighborFinset c w).mp (Finset.mem_filter.mp hwN).1
      have hwC : w ∈ C := (Finset.mem_filter.mp hwN).2
      refine ⟨C, ?_, ⟨w, hwC⟩, ?_, ?_⟩
      · intro huniv
        exact hcC (huniv.symm ▸ Set.mem_univ c)
      · have hcard : 2 ≤ ((G.neighborFinset w).erase c).card := by
          have h3 := hdeg3 w hwC
          rw [← G.card_neighborFinset_eq_degree w] at h3
          have hc_mem : c ∈ G.neighborFinset w := (G.mem_neighborFinset w c).mpr hcw_adj.symm
          rw [Finset.card_erase_of_mem hc_mem]
          omega
        apply hcard.trans
        apply card_le_induce_degree G C ⟨w, hwC⟩ ((G.neighborFinset w).erase c)
        intro u hu
        obtain ⟨huc, hu_adj⟩ := Finset.mem_erase.mp hu
        have hadj : G.Adj w u := (G.mem_neighborFinset w u).mp hu_adj
        exact ⟨(hclosed w hwC u hadj).resolve_left huc, hadj⟩
      · intro v hvs
        have hvw : v.1 ≠ w := fun h => hvs (Subtype.ext h)
        apply (hdeg3 v.1 v.2).trans
        rw [← G.card_neighborFinset_eq_degree v.1]
        apply card_le_induce_degree G C v (G.neighborFinset v.1)
        intro u hu
        have hadj : G.Adj v.1 u := (G.mem_neighborFinset v.1 u).mp hu
        refine ⟨?_, hadj⟩
        rcases hclosed v.1 v.2 u hadj with huc | huC
        · exfalso
          rw [huc] at hadj
          have hvN : v.1 ∈ N := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset c v.1).mpr hadj.symm, v.2⟩
          rw [hNw] at hvN
          exact hvw (Finset.mem_singleton.mp hvN)
        · exact huC
