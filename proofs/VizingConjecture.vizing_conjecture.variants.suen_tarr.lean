import FormalConjectures.Wikipedia.VizingConjecture

open SimpleGraph Finset

set_option maxHeartbeats 2000000 in
private lemma cell_count {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (D : Finset (α × β))
    (hD : (G □ H).IsDominating (D : Set (α × β))) (U : Finset α)
    (hU : G.IsNDominatingSet G.dominationNumber U) :
    ∃ W : α → Finset β, (∀ u ∈ U, H.IsDominating (W u : Set β) ∧ W u ⊆ D.image Prod.snd) ∧
      (∑ u ∈ U, (W u).card) ≤ D.card + (D.filter fun p => p.1 ∉ U).card := by
  classical
  have asgn (x : α) : ∃ u ∈ U, (x ∈ U → x = u) ∧ (x = u ∨ G.Adj x u) :=
    if hx : x ∈ U then ⟨x, hx, fun _ => rfl, .inl rfl⟩
    else (hU.isDominating x).elim (fun h => (hx h).elim) fun ⟨u, hu, ha⟩ => ⟨u, hu, fun h => (hx h).elim, .inr ha⟩
  choose c hc hfix hadj using asgn
  let P u := (D.filter fun p => c p.1 = u).image Prod.snd
  let C u := univ.filter fun y => y ∉ P u ∧ ∀ z ∈ P u, ¬ H.Adj y z
  let W u := P u ∪ C u
  let out := D.filter fun p => p.1 ∉ U
  have proj (p : α × β) (hp : p ∈ D) : p.2 ∈ P (c p.1) := mem_image_of_mem _ (mem_filter.2 ⟨hp, rfl⟩)
  have horiz (x : α) (y : β) (hy : y ∈ C (c x)) : ∃ z : α, (z, y) ∈ D ∧ G.Adj x z := by
    have hn := (mem_filter.1 hy).2
    rcases hD (x, y) with hp | ⟨⟨z, w⟩, hp, ha⟩
    · exact (hn.1 (proj (x, y) hp)).elim
    · rcases boxProd_adj.1 ha with ⟨ha, rfl⟩ | ⟨ha, rfl⟩
      · exact ⟨z, hp, ha⟩
      · exact (hn.2 w (proj (x, w) hp) ha).elim
  have row (y : β) : (U.filter fun u => y ∈ C u).card ≤ (out.filter fun p => p.2 = y).card := by
    let T := U.filter fun u => y ∈ C u
    let F := (out.filter fun p => p.2 = y).image Prod.fst
    have hdom : G.IsDominating ((F ∪ (U \ T) : Finset α) : Set α) := fun x => by
      by_cases hx : c x ∈ T
      · obtain ⟨z, hz, ha⟩ := horiz x y (mem_filter.1 hx).2
        refine .inr ⟨z, ?_, ha⟩
        by_cases hzU : z ∈ U
        · have hP : y ∈ P z := by simpa only [← hfix z hzU] using proj (z, y) hz
          exact mem_union_right _ (mem_sdiff.2 ⟨hzU, fun h => (mem_filter.1 (mem_filter.1 h).2).2.1 hP⟩)
        · exact mem_union_left _ (mem_image_of_mem Prod.fst (show (z, y) ∈ out.filter (fun p => p.2 = y) from mem_filter.2 ⟨mem_filter.2 ⟨hz, hzU⟩, rfl⟩))
      · have hm : c x ∈ F ∪ (U \ T) := mem_union_right _ (mem_sdiff.2 ⟨hc x, hx⟩)
        exact (hadj x).elim (fun h => .inl (h.symm ▸ hm)) fun h => .inr ⟨c x, hm, h⟩
    have := (dominationNumber_le_of_isDominating G _ hdom).trans (card_union_le _ _)
    have : (U \ T).card + T.card = U.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have : F.card ≤ (out.filter fun p => p.2 = y).card := card_image_le
    have := hU.card_eq
    change T.card ≤ _; omega
  refine ⟨W, fun u hu => ⟨fun y => by
    by_cases hy : y ∈ W u
    · exact .inl hy
    · right; by_contra! hn
      exact hy (mem_union_right _ (mem_filter.2 ⟨mem_univ _, fun hp => hy (mem_union_left _ hp),
        fun z hz => hn z (mem_union_left _ hz)⟩)),
    fun y hy => (mem_union.1 hy).elim (fun hp => (image_subset_image (filter_subset _ D)) hp) fun hp => by
      obtain ⟨z, hz, -⟩ := horiz u y (by simpa only [← hfix u hu] using hp)
      exact mem_image_of_mem _ hz⟩, ?_⟩
  have hP : ∑ u ∈ U, (P u).card ≤ D.card :=
    (sum_le_sum fun _ _ => card_image_le).trans (card_eq_sum_card_fiberwise fun p _ => hc p.1).ge
  have hC : ∑ u ∈ U, (C u).card ≤ out.card := calc
    _ = ∑ y : β, (U.filter fun u => y ∈ C u).card := by
        simp only [card_eq_sum_ones, C, sum_filter, mem_filter, mem_univ, true_and]; rw [sum_comm]
    _ ≤ ∑ y : β, (out.filter fun p => p.2 = y).card := sum_le_sum fun y _ => row y
    _ = _ := (card_eq_sum_card_fiberwise fun p _ => mem_univ p.2).symm
  exact (sum_le_sum fun u _ => card_union_le (P u) (C u)).trans (by rw [sum_add_distrib]; exact Nat.add_le_add hP hC)

theorem OMA.solution : type_of% @VizingConjecture.vizing_conjecture.variants.suen_tarr := by
  intro α β _ _ _ _ G H; classical
  obtain ⟨D, hD, hDc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  obtain ⟨U, hU⟩ := exists_isNDominatingSet_dominationNumber G
  obtain ⟨W, hW, hsum⟩ := cell_count G H D hD U hU
  have := min_le_left G.dominationNumber H.dominationNumber
  have := min_le_right G.dominationNumber H.dominationNumber
  by_cases hex : ∃ u ∈ U, (W u).card ≤ H.dominationNumber
  · obtain ⟨u, hu, hle⟩ := hex
    let T := W u
    have hT : H.IsNDominatingSet H.dominationNumber T :=
      ⟨(hW u hu).1, le_antisymm hle (dominationNumber_le_of_isDominating H T (hW u hu).1)⟩
    let E := D.image Prod.swap
    have hE : (H □ G).IsDominating (E : Set (β × α)) := fun ⟨y, x⟩ =>
      (hD (x, y)).elim (fun h => .inl (mem_image_of_mem _ h))
        fun ⟨p, hp, ha⟩ => .inr ⟨p.swap, mem_image_of_mem _ hp, (boxProdComm G H).map_adj_iff.2 ha⟩
    obtain ⟨Z, hZ, hsum'⟩ := cell_count H G E hE T hT
    have hcnt : T.card ≤ (E.filter fun p => p.1 ∈ T).card := card_le_card_of_surjOn Prod.fst fun v hv => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ((hW u hu).2 hv)
      exact ⟨p.swap, mem_filter.2 ⟨mem_image_of_mem _ hp, hv⟩, rfl⟩
    have hlo : T.card * G.dominationNumber ≤ ∑ y ∈ T, (Z y).card := by
      simpa [sum_const] using sum_le_sum fun y hy => dominationNumber_le_of_isDominating G _ (hZ y hy).1
    have hsp := card_filter_add_card_filter_not (s := E) (p := fun p => p.1 ∈ T)
    have hEc : E.card = D.card := card_image_of_injective _ Prod.swap_injective
    have := hT.card_eq; rw [this, Nat.mul_comm] at hlo; rw [hEc] at hsum' hsp; omega
  · have hlo : U.card * (H.dominationNumber + 1) ≤ ∑ u ∈ U, (W u).card := by
      simpa [sum_const] using sum_le_sum fun u hu => Nat.succ_le_of_lt (lt_of_not_ge fun h => hex ⟨u, hu, h⟩)
    rw [hU.card_eq, Nat.mul_add, Nat.mul_one] at hlo
    have := card_filter_le D (fun p => p.1 ∉ U); omega
