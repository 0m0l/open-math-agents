import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R1

-- Step Erdos626.erdos_626.variants.h_odd_conjecture.R1.H2.R1.H2.R1.H1
-- Credit: @derek1403
-- Embed `Fin v` into `Fin n` and push the graph forward: the new vertices are isolated, every
-- cycle of the pushed graph comes from a cycle of `G` of the same length, and `G` maps into it.

open SimpleGraph

theorem OMA.solution :
    OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro m v n c hvn G hg hc
  let f : Fin v ↪ Fin n := Fin.castLEEmb hvn
  let G' : SimpleGraph (Fin n) := G.map f
  have hgir : G.egirth ≤ G'.egirth := by
    rw [le_egirth]
    intro a w hw
    have hs : ∀ x ∈ w.support, x ∈ Set.range f := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hw.not_nil).1 hx
      have hE := w.edges_subset_edgeSet he
      induction e using Sym2.ind with
      | h y z =>
        rw [mem_edgeSet] at hE
        obtain ⟨u, u', -, hu, hu'⟩ := (map_adj f G y z).1 hE
        rcases Sym2.mem_iff.1 hxe with rfl | rfl
        · exact ⟨u, hu⟩
        · exact ⟨u', hu'⟩
    let p := w.induce (Set.range f) hs
    have hmap : p.map (Embedding.induce (G := G') (Set.range f)).toHom = w := Walk.map_induce w hs
    have hpc : p.IsCycle := by
      apply Walk.IsCycle.of_map (f := (Embedding.induce (G := G') (Set.range f)).toHom)
      rw [hmap]; exact hw
    let eq : Set.range f ≃ Fin v := (Equiv.ofInjective f f.injective).symm
    have hfe : ∀ x : Set.range f, f (eq x) = x := fun x => Equiv.apply_ofInjective_symm f.injective x
    let ψ : G'.induce (Set.range f) →g G :=
      { toFun := eq
        map_rel' := by
          intro x y hxy
          have h1 : G'.Adj (f (eq x)) (f (eq y)) := by rw [hfe, hfe]; exact hxy
          exact (Embedding.map f G).map_adj_iff.1 h1 }
    have hinj : Function.Injective ψ := eq.injective
    have hq : (p.map ψ).IsCycle := (Walk.isCycle_map_iff_of_injective hinj).2 hpc
    have hlen : (p.map ψ).length = w.length := by
      have h := congrArg Walk.length hmap
      rw [Walk.length_map] at h
      rw [Walk.length_map]; exact h
    calc G.egirth ≤ ((p.map ψ).length : ℕ∞) := egirth_le_length hq
      _ = w.length := by rw [hlen]
  have hchi : G.chromaticNumber ≤ G'.chromaticNumber :=
    chromaticNumber_mono_of_hom (Embedding.map f G).toHom
  have hfin : G'.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card (Fin n))) (chromaticNumber_le_card (G := G'))
  have hmem : G'.chromaticNumber.toNat ∈
      {c : ℕ | ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c} :=
    ⟨G', lt_of_lt_of_le hg hgir, (ENat.natCast_toNat hfin).symm⟩
  have hbdd : BddAbove
      {c : ℕ | ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c} := by
    refine ⟨n, ?_⟩
    rintro c' ⟨H, -, hH⟩
    have := chromaticNumber_le_card (G := H)
    rw [hH, Fintype.card_fin] at this
    exact_mod_cast this
  have hck : c ≤ G'.chromaticNumber.toNat := by
    have : (c : ℕ∞) ≤ (G'.chromaticNumber.toNat : ℕ∞) := by
      rw [ENat.natCast_toNat hfin]; exact hc.trans hchi
    exact_mod_cast this
  unfold Erdos626.h
  exact hck.trans (le_csSup hbdd hmem)
