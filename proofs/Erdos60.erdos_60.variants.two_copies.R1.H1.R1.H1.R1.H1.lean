import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1_H1_R1

/-! Saturation of an extremal four-cycle-free graph. -/

open Filter SimpleGraph

private theorem cycle_edges : ∀ i : Fin 4, (cycleGraph 4).Adj i (i + 1) := by decide

private theorem cycle_indices : ∀ i : Fin 4,
    (i + 1) + 1 = i + 2 ∧ (i + 2) + 1 = i + 3 ∧ (i + 3) + 1 = i ∧
    i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 3 ≠ i := by decide

private theorem not_two_cycle : ∀ i : Fin 4, (i + 1) + 1 ≠ i := by decide

theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1_H1_R1.H1 := by
  refine Eventually.of_forall ?_
  intro n F _ hfree hcard u v huv hnon
  classical
  let G := F ⊔ SimpleGraph.edge u v
  have hG : F < G := lt_sup_edge F u v huv hnon
  have hExt : F.IsExtremal (cycleGraph 4).Free :=
    isExtremal_free_iff.mpr ⟨hfree, by
      simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard, Fintype.card_fin] using hcard⟩
  have hcopy : (cycleGraph 4).IsContained G := by
    by_contra hnot
    exact hG.ne ((hExt.le_iff_eq hnot).mp hG.le)
  obtain ⟨f⟩ := hcopy
  have hcycle (i : Fin 4) : G.Adj (f i) (f (i + 1)) := f.toHom.map_rel (cycle_edges i)
  have hmissing : ∃ i : Fin 4, ¬ F.Adj (f i) (f (i + 1)) := by
    by_contra! hall
    apply hfree
    refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
    intro j k hjk
    rcases cycleGraph_adj.mp hjk with h | h
    · have he := sub_eq_iff_eq_add.mp h
      simpa only [he, add_comm] using (hall k).symm
    · have he := sub_eq_iff_eq_add.mp h
      simpa only [he, add_comm] using hall j
  obtain ⟨i, hi⟩ := hmissing
  have pos (j : Fin 4) (h : ¬F.Adj (f j) (f (j+1))) :
      (f j = u ∧ f (j+1) = v) ∨ (f j = v ∧ f (j+1) = u) := by
    have he := (sup_adj F (SimpleGraph.edge u v) _ _).mp (hcycle j)
    exact ((edge_adj u v _ _).mp (he.resolve_left h)).1
  have hends := pos i hi
  have old (j : Fin 4) (hji : j ≠ i) : F.Adj (f j) (f (j+1)) := by
    by_contra hj
    rcases pos j hj with hjv | hjv <;> rcases hends with hiv | hiv
    · exact hji (f.injective (hjv.1.trans hiv.1.symm))
    · have he : j = i+1 := f.injective (hjv.1.trans hiv.2.symm)
      have he' : j+1 = i := f.injective (hjv.2.trans hiv.1.symm)
      exact not_two_cycle i (he ▸ he')
    · have he : j = i+1 := f.injective (hjv.1.trans hiv.2.symm)
      have he' : j+1 = i := f.injective (hjv.2.trans hiv.1.symm)
      exact not_two_cycle i (he ▸ he')
    · exact hji (f.injective (hjv.1.trans hiv.1.symm))
  obtain ⟨e1, e2, e3, d1, d2, d3⟩ := cycle_indices i
  have h1 : F.Adj (f (i+1)) (f (i+2)) := by simpa only [e1] using old (i+1) d1
  have h2 : F.Adj (f (i+2)) (f (i+3)) := by simpa only [e2] using old (i+2) d2
  have h3 : F.Adj (f (i+3)) (f i) := by simpa only [e3] using old (i+3) d3
  apply Nat.succ_le_of_lt
  rw [Set.ncard_pos]
  rcases hends with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · refine ⟨(f (i+3), f (i+2)), ?_⟩
    change F.Adj u (f (i+3)) ∧ F.Adj (f (i+3)) (f (i+2)) ∧ F.Adj (f (i+2)) v
    rw [← hu, ← hv]
    exact ⟨h3.symm, h2.symm, h1.symm⟩
  · refine ⟨(f (i+2), f (i+3)), ?_⟩
    change F.Adj u (f (i+2)) ∧ F.Adj (f (i+2)) (f (i+3)) ∧ F.Adj (f (i+3)) v
    rw [← hu, ← hv]
    exact ⟨h1, h2, h3⟩
