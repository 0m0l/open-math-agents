import FormalConjectures.ErdosProblems.«629»

open SimpleGraph Finset

private lemma ext3 {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {k : ℕ}
    (hk : 2 ≤ k) (hU : H.IsUniform k) (hN : ¬ H.HypergraphColorable 2) :
    ∃ J ⊆ H, J.IsUniform k ∧ J.HasHypergraphChromaticNumber 3 := by
  classical
  let bad := H.powerset.filter fun J => ¬ J.HypergraphColorable 2
  obtain ⟨J, hJ, hmin⟩ := bad.exists_min_image card ⟨H, mem_filter.2 ⟨mem_powerset.2 Subset.rfl, hN⟩⟩
  obtain ⟨hJs, hJn⟩ := mem_filter.1 hJ
  have hsub := mem_powerset.1 hJs
  have hJU : J.IsUniform k := fun e he => hU e (hsub he)
  obtain ⟨e, he⟩ : J.Nonempty := by
    by_contra h; exact hJn ⟨fun _ => 0, by simp [not_nonempty_iff_eq_empty.1 h, IsProperHypergraphColoring]⟩
  have ⟨col, hcol⟩ : (J.erase e).HypergraphColorable 2 := by
    by_contra h
    have := hmin _ (mem_filter.2 ⟨mem_powerset.2 ((erase_subset e J).trans hsub), h⟩)
    have := card_pos.2 ⟨e, he⟩; rw [card_erase_of_mem he] at *; omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (show 1 < e.card by rw [hJU e he]; omega)
  let f (x : V) : Fin 3 := if x = a then 2 else Fin.castLE (by omega) (col x)
  have h2 {x : V} (hx : x ≠ a) : f x ≠ 2 := by simp [f, hx, Fin.ext_iff]; omega
  refine ⟨J, hsub, hJU, ⟨f, fun g hg => ?_⟩, fun j hj ⟨c, hc⟩ => hJn ⟨fun x => Fin.castLE (by omega) (c x), fun g hg => ?_⟩⟩
  · by_cases hge : g = e
    · exact hge ▸ ⟨a, ha, b, hb, by simp [f, (h2 hab.symm).symm]⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hcol g (mem_erase.2 ⟨hge, hg⟩)
      refine ⟨x, hx, y, hy, ?_⟩
      by_cases hxa : x = a
      · exact hxa ▸ by simp [f, (h2 fun h => hxy (congrArg col (hxa.trans h.symm))).symm]
      · by_cases hya : y = a
        · rw [hya, show f a = 2 from if_pos rfl]; exact h2 hxa
        · simpa [f, hxa, hya] using (Fin.castLE_injective (by omega : 2 ≤ 3)).ne hxy
  · obtain ⟨x, hx, y, hy, hxy⟩ := hc g hg
    exact ⟨x, hx, y, hy, (Fin.castLE_injective (by omega : j ≤ 2)).ne hxy⟩

private lemma min_le {k m : ℕ} {H : Finset (Finset (Fin m))} (hU : H.IsUniform k)
    (hC : H.HasHypergraphChromaticNumber 3) : Hypergraph.minChromaticEdges k 3 ≤ H.card :=
  iInf_le_of_le m (iInf_le_of_le H (iInf_le_of_le hU (iInf_le_of_le hC le_rfl)))

theorem OMA.solution : type_of% @Erdos629.erdos_629.variants.property_b := by
  classical
  intro k hk
  have hwit : ∃ (m : ℕ) (H : Finset (Finset (Fin m))), H.IsUniform k ∧ H.HasHypergraphChromaticNumber 3 := by
    let H := (univ : Finset (Fin (2 * k - 1))).powersetCard k
    have hN : ¬ H.HypergraphColorable 2 := by
      rintro ⟨c, hc⟩
      let A := univ.filter fun x : Fin (2 * k - 1) => c x = 0
      have : k ≤ A.card ∨ k ≤ (univ \ A).card := by
        have := card_sdiff_of_subset (subset_univ A); simp only [card_univ, Fintype.card_fin] at this; omega
      rcases this with hA | hB
      · obtain ⟨e, he, h⟩ := exists_subset_card_eq hA
        obtain ⟨x, hx, y, hy, hne⟩ := hc e (mem_powersetCard.2 ⟨subset_univ _, h⟩)
        exact hne ((mem_filter.1 (he hx)).2.trans (mem_filter.1 (he hy)).2.symm)
      · obtain ⟨e, he, h⟩ := exists_subset_card_eq hB
        obtain ⟨x, hx, y, hy, hne⟩ := hc e (mem_powersetCard.2 ⟨subset_univ _, h⟩)
        have : c x ≠ 0 := fun h => (mem_sdiff.1 (he hx)).2 (mem_filter.2 ⟨mem_univ _, h⟩)
        have : c y ≠ 0 := fun h => (mem_sdiff.1 (he hy)).2 (mem_filter.2 ⟨mem_univ _, h⟩)
        omega
    obtain ⟨J, _, hJU, hJC⟩ := ext3 hk (fun _ he => (mem_powersetCard.1 he).2) hN
    exact ⟨_, J, hJU, hJC⟩
  let sizes : Set ℕ := {d | ∃ (m : ℕ) (J : Finset (Finset (Fin m))), J.IsUniform k ∧ J.HasHypergraphChromaticNumber 3 ∧ J.card = d}
  obtain ⟨m₀, H₀, hU₀, hC₀⟩ := hwit
  obtain ⟨m, H, hU, hC, hCard⟩ := Nat.sInf_mem (⟨H₀.card, m₀, H₀, hU₀, hC₀, rfl⟩ : sizes.Nonempty)
  have hmin : Hypergraph.minChromaticEdges k 3 = H.card := le_antisymm (min_le hU hC) (by
    rw [hCard]; exact le_iInf fun n => le_iInf fun J => le_iInf fun hJU => le_iInf fun hJC =>
      by exact_mod_cast Nat.sInf_le (s := sizes) ⟨n, J, hJU, hJC, rfl⟩)
  let e : Fin (2 * H.card) ≃ Fin 2 × ↥H := Fintype.equivOfCardEq (by simp)
  let G : SimpleGraph (Fin (2 * H.card)) := ⟨fun a b => (e a).1 ≠ (e b).1, ⟨fun _ _ => Ne.symm⟩, ⟨fun _ h => h rfl⟩⟩
  have hGb : ¬ G.IsKChoosable k := fun h => by
    obtain ⟨C, hC'⟩ := h (fun v => (e v).2.1.map Fin.valEmbedding) fun v => by rw [card_map]; exact hU _ (e v).2.2
    refine hC.2 2 (by omega) ⟨fun x => if ∃ d : ↥H, C (e.symm (0, d)) = x.1 then 0 else 1, fun edge he => ?_⟩
    let E : ↥H := ⟨edge, he⟩
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ edge, x.1 = C (e.symm (0, E)) := by simpa [E] using hC' (e.symm (0, E))
    obtain ⟨y, hy, hye⟩ : ∃ y ∈ edge, y.1 = C (e.symm (1, E)) := by simpa [E] using hC' (e.symm (1, E))
    have h0 : (if ∃ d : ↥H, C (e.symm (0, d)) = x.1 then (0 : Fin 2) else 1) = 0 := if_pos ⟨E, hxe.symm⟩
    have h1 : (if ∃ d : ↥H, C (e.symm (0, d)) = y.1 then (0 : Fin 2) else 1) = 1 :=
      if_neg fun ⟨F, hF⟩ => C.valid (show (e (e.symm (0, F))).1 ≠ (e (e.symm (1, E))).1 by simp) (hF.trans hye)
    exact ⟨x, hx, y, hy, by dsimp only; rw [h0, h1]; decide⟩
  have hGf : G.IsKChoosable (Fintype.card (Fin (2 * H.card))) := fun L hL => by
    obtain ⟨c, hi, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).1 fun S => by
      rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · simp
      · exact (card_le_univ S).trans ((hL v).symm.trans_le (card_le_card fun _ h => mem_biUnion.2 ⟨v, hv, h⟩))
    exact ⟨Coloring.mk c fun h => hi.ne h.ne, hm⟩
  have hGl : k < G.listChromaticNumber := by
    by_contra! hle
    refine hGb fun L hL => ?_
    choose M hMs hMc using fun v => exists_subset_card_eq (n := G.listChromaticNumber) (by rw [hL v]; exact hle)
    obtain ⟨C, hCM⟩ := (Nat.sInf_mem (s := {j | G.IsKChoosable j}) ⟨_, hGf⟩) M hMc
    exact ⟨C, fun v => hMs v (hCM v)⟩
  have hGc : G.Colorable 2 := ⟨Coloring.mk (fun v => (e v).1) fun h => h⟩
  have hUp : Erdos629.n k ≤ 2 * H.card := Erdos629.n_le G hGc hGl
  obtain ⟨J, ⟨CJ⟩, hJL⟩ := Nat.sInf_mem (⟨2 * H.card, G, hGc, hGl⟩ :
    {v : ℕ | ∃ J : SimpleGraph (Fin v), J.Colorable 2 ∧ k < J.listChromaticNumber}.Nonempty)
  have ⟨L, hL, hNo⟩ : ∃ L : Fin (Erdos629.n k) → Finset ℕ, (∀ v, (L v).card = k) ∧ ¬ ∃ C : J.Coloring ℕ, ∀ v, C v ∈ L v := by
    by_contra h; exact (not_le_of_gt hJL) (Nat.sInf_le fun L hL => by_contra fun hC => h ⟨L, hL, hC⟩)
  let M := (univ.biUnion L).sup id + 1
  let E (v : Fin (Erdos629.n k)) : Finset (Fin M) := univ.filter fun x : Fin M => x.1 ∈ L v
  have hEm (v : Fin (Erdos629.n k)) : (E v).map Fin.valEmbedding = L v := by
    ext y; simp only [E, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨⟨y, Nat.lt_succ_of_le (le_sup (f := id) (mem_biUnion.2 ⟨v, mem_univ _, hy⟩))⟩, hy, rfl⟩⟩
  let K := univ.image E
  have hKU : K.IsUniform k := fun _ he => by obtain ⟨v, _, rfl⟩ := mem_image.1 he; rw [← card_map Fin.valEmbedding, hEm, hL]
  have hKN : ¬ K.HypergraphColorable 2 := fun ⟨c, hc⟩ => by
    have hsel (v : Fin (Erdos629.n k)) : ∃ x : Fin M, x.1 ∈ L v ∧ c x = CJ v := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hc (E v) (mem_image_of_mem _ (mem_univ _))
      rcases (by omega : c x = CJ v ∨ c y = CJ v) with h | h
      · exact ⟨x, (mem_filter.1 hx).2, h⟩
      · exact ⟨y, (mem_filter.1 hy).2, h⟩
    choose q hqL hqC using hsel
    exact hNo ⟨Coloring.mk (fun v => (q v).1) fun hab heq => CJ.valid hab ((hqC _).symm.trans ((congrArg c (Fin.ext heq)).trans (hqC _))), hqL⟩
  obtain ⟨K', hKs, hKU', hKC'⟩ := ext3 hk hKU hKN
  have hKle : H.card ≤ K'.card := by exact_mod_cast (hmin ▸ min_le hKU' hKC')
  rw [hmin, ENat.toNat_natCast]
  exact ⟨hKle.trans ((card_le_card hKs).trans (card_image_le.trans_eq (by simp))), hUp⟩
