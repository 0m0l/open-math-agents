import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro m v n c hv G hg hc
  let f := Fin.castLEEmb hv
  let H := G.map f
  let i : G ↪g H := SimpleGraph.Embedding.map f G
  have girth : G.egirth ≤ H.egirth := by
    apply le_egirth.mpr
    intro a w hw
    -- Every vertex on a cycle is incident to an edge in the image.
    have hs : ∀ x ∈ w.support, x ∈ Set.range i := by
      intro x hx
      obtain ⟨e, he, hxe⟩ :=
        (Walk.mem_support_iff_exists_mem_edges_of_not_nil hw.not_nil).mp hx
      obtain ⟨y, rfl⟩ := hxe
      obtain ⟨u, _, _, hu, _⟩ := (SimpleGraph.map_adj f G _ _).mp (w.adj_of_mem_edges he)
      exact ⟨u, hu⟩
    let q := w.induce (Set.range i) hs
    have hq : q.map (SimpleGraph.Embedding.induce _).toHom = w := Walk.map_induce w hs
    have cyc : q.IsCycle := Walk.IsCycle.of_map (hq.symm ▸ hw : (q.map
      (SimpleGraph.Embedding.induce _).toHom).IsCycle)
    have len : w.length = q.length := (congrArg Walk.length hq).symm.trans (Walk.length_map _ _)
    rw [i.isoInduceRange.egirth_eq, len]
    exact egirth_le_length cyc
  have bound := H.chromaticNumber_le_card
  rw [Fintype.card_fin] at bound
  have fin : H.chromaticNumber ≠ ⊤ := (bound.trans_lt (WithTop.coe_lt_top n)).ne
  have eq := ENat.coe_toNat fin
  have lower := hc.trans (chromaticNumber_mono_of_hom i.toHom)
  rw [← eq] at lower
  unfold Erdos626.h
  refine (ENat.natCast_le_natCast.mp lower).trans (le_csSup ?_ ⟨H, hg.trans_le girth, eq.symm⟩)
  refine ⟨n, ?_⟩
  rintro d ⟨K, _, hd⟩
  have h := K.chromaticNumber_le_card
  rw [hd, Fintype.card_fin] at h
  exact ENat.natCast_le_natCast.mp h
