import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2

/-!
# Proof of Erdos101.erdos_101.R9.H2.R5.H2.R1.H1.R2.H3

Ordered linear hypergraph block splitting: partition `V` along `x` into `K`
balanced consecutive blocks, charge every hyperedge with a repeated block to a
within-block unordered pair, and pigeonhole the surviving hyperedges by 4
distinct blocks they meet.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2.H3 := by
  classical
  intro δ hδ
  let K : ℕ := max 4 ⌈4 / δ⌉₊
  have hK4 : 4 ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_ge : 4 / δ ≤ (K : ℝ) :=
    (Nat.le_ceil (4 / δ)).trans (by exact_mod_cast le_max_right 4 ⌈4 / δ⌉₊)
  let η : ℝ := δ / (2 * (K : ℝ) ^ 4)
  have hη : 0 < η := by positivity
  let N : ℕ := max 4 ⌈4 / δ⌉₊
  have hN4 : 4 ≤ N := le_max_left _ _
  have hN_ge : 4 / δ ≤ (N : ℝ) :=
    (Nat.le_ceil (4 / δ)).trans (by exact_mod_cast le_max_right 4 ⌈4 / δ⌉₊)
  refine ⟨η, hη, N, ?_⟩
  intro α β V W x I hNV hx_inj hW4 hlin hWcard
  have hV_pos : 0 < V.card := by omega
  have hV_ne : V.Nonempty := Finset.card_pos.mp hV_pos
  obtain ⟨v₀, _⟩ := hV_ne
  -- Step 1: Sort V by x via rank(v) = (V.filter (fun u => x u < x v)).card ∈ [0, V.card).
  let rnk : α → ℕ := fun v => (V.filter (fun u => x u < x v)).card
  have hrnk_lt : ∀ v ∈ V, rnk v < V.card := by
    intro v hv
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ V)]
    exact ⟨v, hv, by simp⟩
  have hrnk_mono : ∀ u ∈ V, ∀ v ∈ V, x u < x v → rnk u < rnk v := by
    intro u hu v hv hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, Finset.mem_filter.mpr ⟨hu, hlt⟩, by simp⟩
    · intro z hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hlt⟩
  have hrnk_inj : Set.InjOn rnk (V : Set α) := by
    intro u hu v hv hEq
    have huV := Finset.mem_coe.mp hu
    have hvV := Finset.mem_coe.mp hv
    rcases lt_trichotomy (x u) (x v) with hlt | heq | hgt
    · exact absurd hEq (ne_of_lt (hrnk_mono u huV v hvV hlt))
    · exact hx_inj hu hv heq
    · exact absurd hEq.symm (ne_of_lt (hrnk_mono v hvV u huV hgt))
  -- Step 2: Assign each v ∈ V to block blk(v) = (K * rnk v) / V.card ∈ Fin K.
  let blk : α → Fin K := fun v =>
    ⟨min (K - 1) ((K * rnk v) / V.card), by omega⟩
  have hblk_val : ∀ v ∈ V, (blk v).val = (K * rnk v) / V.card := by
    intro v hv
    dsimp only [blk]
    have hlt : (K * rnk v) / V.card < K := by
      rw [Nat.div_lt_iff_lt_mul hV_pos]
      have := hrnk_lt v hv
      nlinarith
    exact min_eq_right (by omega)
  have hblk_mono : ∀ u ∈ V, ∀ v ∈ V, (blk u).val < (blk v).val → x u < x v := by
    intro u hu v hv hlt
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hgt | heq
    · have hrlt := hrnk_mono v hv u hu hgt
      have hdiv : (K * rnk v) / V.card ≤ (K * rnk u) / V.card :=
        Nat.div_le_div_right (Nat.mul_le_mul_left K hrlt.le)
      rw [hblk_val u hu, hblk_val v hv] at hlt
      omega
    · have huv := hx_inj (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) heq.symm
      subst huv; omega
  let B : Fin K → Finset α := fun i => V.filter (fun v => blk v = i)
  have hB_card : ∀ i : Fin K, ((B i).card : ℝ) ≤ (V.card : ℝ) / (K : ℝ) + 1 := by
    intro i
    -- rnk maps B i injectively into {r | i.val * V.card ≤ K * r ∧ K * r < (i.val + 1) * V.card}.
    let lo := (i.val * V.card + K - 1) / K
    let hi := ((i.val + 1) * V.card + K - 1) / K
    have hsub : (B i).image rnk ⊆ Finset.Ico lo hi := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨v, hvB, rfl⟩
      rcases Finset.mem_filter.mp hvB with ⟨hvV, hbv⟩
      have hdiv : (K * rnk v) / V.card = i.val := by
        rw [← hblk_val v hvV, hbv]
      have h1 : i.val * V.card ≤ K * rnk v := by
        have := Nat.div_mul_le_self (K * rnk v) V.card
        rw [hdiv] at this; exact this
      have h2 : K * rnk v < (i.val + 1) * V.card := by
        have := Nat.lt_mul_div_succ (K * rnk v) hV_pos
        rw [hdiv] at this; linarith
      rw [Finset.mem_Ico]
      constructor
      · dsimp only [lo]
        rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < K)]
        omega
      · dsimp only [hi]
        rw [Nat.lt_div_iff_mul_lt (by omega : 0 < K), mul_comm]
        omega
    have hcard_le : (B i).card ≤ hi - lo := by
      have hinj := hrnk_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset (fun v => blk v = i) V))
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico])
    have hhi_lo : K * (hi - lo) ≤ V.card + K - 1 := by
      have hhi_le : K * hi ≤ (i.val + 1) * V.card + K - 1 :=
        Nat.mul_div_le ((i.val + 1) * V.card + K - 1) K
      have hlo_ge : i.val * V.card ≤ K * lo := by
        have hlt := Nat.lt_mul_div_succ (i.val * V.card + K - 1) (by omega : 0 < K)
        have hmul_add : K * ((i.val * V.card + K - 1) / K + 1) = K * ((i.val * V.card + K - 1) / K) + K := by ring
        dsimp only [lo]
        omega
      have hdiff : K * (hi - lo) = K * hi - K * lo := Nat.mul_sub_left_distrib K hi lo
      rw [hdiff]
      have : (i.val + 1) * V.card = i.val * V.card + V.card := by ring
      omega
    have hmulR : (K : ℝ) * ((B i).card : ℝ) ≤ (V.card : ℝ) + (K : ℝ) := by
      have hnat : K * (B i).card ≤ V.card + K := by
        have := Nat.mul_le_mul_left K hcard_le
        omega
      exact_mod_cast hnat
    have hdivR : ((B i).card : ℝ) ≤ ((V.card : ℝ) + (K : ℝ)) / (K : ℝ) := by
      rw [le_div_iff₀ hK_pos]; linarith
    have hsimp : ((V.card : ℝ) + (K : ℝ)) / (K : ℝ) = (V.card : ℝ) / (K : ℝ) + 1 := by
      rw [add_div, div_self hK_pos.ne']
    linarith
  have hB_sum : ∑ i : Fin K, (B i).card = V.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B, Finset.mem_filter]
      exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨blk v, hv, rfl⟩⟩
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hvi hvj
      exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
  -- Step 3: Split W into Wbad (has two distinct vertices in same block) and Wgood.
  let Wbad : Finset β :=
    W.filter (fun w => ∃ i : Fin K, ∃ u ∈ B i, ∃ v ∈ B i, u ≠ v ∧ I w u ∧ I w v)
  let Wgood : Finset β :=
    W.filter (fun w => ¬ ∃ i : Fin K, ∃ u ∈ B i, ∃ v ∈ B i, u ≠ v ∧ I w u ∧ I w v)
  have hW_split : Wbad.card + Wgood.card = W.card :=
    Finset.card_filter_add_card_filter_not _
  have hWbad_le : (Wbad.card : ℝ) ≤ (δ / 2) * (V.card : ℝ) ^ 2 := by
    have hsub : Wbad ⊆ Finset.univ.biUnion (fun i : Fin K =>
        W.filter (fun w => ∃ u ∈ B i, ∃ v ∈ B i, u ≠ v ∧ I w u ∧ I w v)) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwW, ⟨i, u, hu, v, hv, huv, hwu, hwv⟩⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hwW, u, hu, v, hv, huv, hwu, hwv⟩⟩
    have hbi_le : ∀ i : Fin K,
        (W.filter (fun w => ∃ u ∈ B i, ∃ v ∈ B i, u ≠ v ∧ I w u ∧ I w v)).card ≤
          (B i).card * (B i).card := by
      intro i
      let Wi := W.filter (fun w => ∃ u ∈ B i, ∃ v ∈ B i, u ≠ v ∧ I w u ∧ I w v)
      have hex : ∀ w ∈ Wi, ∃ p : α × α, p ∈ B i ×ˢ B i ∧ p.1 ≠ p.2 ∧ I w p.1 ∧ I w p.2 := by
        intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, v, hv, huv, hwu, hwv⟩
        exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, huv, hwu, hwv⟩
      let f : β → α × α := fun w =>
        if hw : w ∈ Wi then Classical.choose (hex w hw) else (v₀, v₀)
      rw [← Finset.card_product]
      apply Finset.card_le_card_of_injOn f
      · intro w hw
        have hw' : w ∈ Wi := Finset.mem_coe.mp hw
        dsimp only [f]
        rw [dif_pos hw']
        exact Finset.mem_coe.mpr (Classical.choose_spec (hex w hw')).1
      · intro a ha b hb hEq
        have ha' : a ∈ Wi := Finset.mem_coe.mp ha
        have hb' : b ∈ Wi := Finset.mem_coe.mp hb
        have hsa := Classical.choose_spec (hex a ha')
        have hsb := Classical.choose_spec (hex b hb')
        dsimp only [f] at hEq
        rw [dif_pos ha', dif_pos hb'] at hEq
        let p := Classical.choose (hex a ha')
        have hp1V : p.1 ∈ V := (Finset.mem_filter.mp (Finset.mem_product.mp hsa.1).1).1
        have hp2V : p.2 ∈ V := (Finset.mem_filter.mp (Finset.mem_product.mp hsa.1).2).1
        have haW : a ∈ W := (Finset.mem_filter.mp ha').1
        have hbW : b ∈ W := (Finset.mem_filter.mp hb').1
        have hbp1 : I b p.1 := by dsimp only [p]; rw [hEq]; exact hsb.2.2.1
        have hbp2 : I b p.2 := by dsimp only [p]; rw [hEq]; exact hsb.2.2.2
        by_contra hab
        exact hlin p.1 hp1V p.2 hp2V hsa.2.1 a haW b hbW hab ⟨hsa.2.2.1, hsa.2.2.2, hbp1, hbp2⟩
    have hnat : Wbad.card ≤ ∑ i : Fin K, (B i).card * (B i).card :=
      ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
        (Finset.sum_le_sum (fun i _ => hbi_le i))
    have hsumR : (Wbad.card : ℝ) ≤ ∑ i : Fin K, ((B i).card : ℝ) * ((B i).card : ℝ) := by
      exact_mod_cast hnat
    have hbound1 : ∑ i : Fin K, ((B i).card : ℝ) * ((B i).card : ℝ) ≤
        ((V.card : ℝ) / (K : ℝ) + 1) * ∑ i : Fin K, ((B i).card : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (hB_card i) (Nat.cast_nonneg _)
    have hB_sumR : ∑ i : Fin K, ((B i).card : ℝ) = (V.card : ℝ) := by
      exact_mod_cast hB_sum
    have hinvK : (V.card : ℝ) / (K : ℝ) ≤ (δ / 4) * (V.card : ℝ) := by
      rw [div_le_iff₀ hK_pos]
      have hδK : 4 ≤ δ * (K : ℝ) := by
        have := (div_le_iff₀ hδ).mp hK_ge
        linarith
      nlinarith
    have h1le : (1 : ℝ) ≤ (δ / 4) * (V.card : ℝ) := by
      have hNleV : (N : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hNV
      have hδN : 4 ≤ δ * (N : ℝ) := by
        have := (div_le_iff₀ hδ).mp hN_ge
        linarith
      nlinarith
    rw [hB_sumR] at hbound1
    nlinarith
  -- Step 4: Every w ∈ Wgood meets ≥ 4 distinct blocks; pigeonhole over tuples in (Fin 4 → Fin K).
  have hWgood_ge : (δ / 2) * (V.card : ℝ) ^ 2 ≤ (Wgood.card : ℝ) := by
    have hsplitR : (Wbad.card : ℝ) + (Wgood.card : ℝ) = (W.card : ℝ) := by
      exact_mod_cast hW_split
    linarith
  let Tuples : Finset (Fin 4 → Fin K) := Finset.univ.filter StrictMono
  have hWgood_sub : Wgood ⊆ Tuples.biUnion (fun t =>
      Wgood.filter (fun w => ∀ j : Fin 4, ∃ v ∈ B (t j), I w v)) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwW, hnorep⟩
    let Sblk : Finset (Fin K) := (V.filter (I w)).image blk
    have hblk_inj_w : Set.InjOn blk ((V.filter (I w)) : Set α) := by
      intro u hu v hv hEq
      have hu' := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
      have hv' := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
      by_contra huv
      exact hnorep ⟨blk u, u, Finset.mem_filter.mpr ⟨hu'.1, rfl⟩,
        v, Finset.mem_filter.mpr ⟨hv'.1, hEq.symm⟩, huv, hu'.2, hv'.2⟩
    have hSblk_card : 4 ≤ Sblk.card := by
      rw [Finset.card_image_of_injOn hblk_inj_w]
      exact hW4 w hwW
    obtain ⟨T4, hT4sub, hT4card⟩ := Finset.exists_subset_card_eq hSblk_card
    let emb := T4.orderEmbOfFin hT4card
    let t : Fin 4 → Fin K := fun j => emb j
    have ht_strict : StrictMono t := emb.strictMono
    refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_strict⟩,
      Finset.mem_filter.mpr ⟨hw, ?_⟩⟩
    intro j
    have hmem_Sblk : t j ∈ Sblk := hT4sub (Finset.orderEmbOfFin_mem T4 hT4card j)
    rcases Finset.mem_image.mp hmem_Sblk with ⟨v, hv, hbv⟩
    rcases Finset.mem_filter.mp hv with ⟨hvV, hwv⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hvV, hbv⟩, hwv⟩
  have hTuples_card : Tuples.card ≤ K ^ 4 := by
    calc Tuples.card ≤ (Finset.univ : Finset (Fin 4 → Fin K)).card := Finset.card_filter_le _ _
      _ = K ^ 4 := by simp [Fintype.card_fun]
  have hex_tuple : ∃ t ∈ Tuples,
      η * (V.card : ℝ) ^ 2 ≤ ((Wgood.filter (fun w => ∀ j : Fin 4, ∃ v ∈ B (t j), I w v)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hWgood_pos : 0 < Wgood.card := by
      have hposR : (0 : ℝ) < (Wgood.card : ℝ) := by
        have : 0 < (δ / 2) * (V.card : ℝ) ^ 2 := by positivity
        linarith
      exact_mod_cast hposR
    have hTne : Tuples.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.biUnion_empty] at hWgood_sub
      have hle0 := Finset.card_le_card hWgood_sub
      rw [Finset.card_empty] at hle0
      omega
    have hsum_lt : ∑ t ∈ Tuples,
        ((Wgood.filter (fun w => ∀ j : Fin 4, ∃ v ∈ B (t j), I w v)).card : ℝ) <
        ∑ _t ∈ Tuples, (η * (V.card : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hTne hall
    have hnat : Wgood.card ≤ ∑ t ∈ Tuples,
        (Wgood.filter (fun w => ∀ j : Fin 4, ∃ v ∈ B (t j), I w v)).card :=
      (Finset.card_le_card hWgood_sub).trans Finset.card_biUnion_le
    have hR : (Wgood.card : ℝ) ≤ ∑ t ∈ Tuples,
        ((Wgood.filter (fun w => ∀ j : Fin 4, ∃ v ∈ B (t j), I w v)).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr hnat
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
    have hTR : (Tuples.card : ℝ) ≤ (K : ℝ) ^ 4 := by exact_mod_cast hTuples_card
    have hK4pos : (0 : ℝ) < (K : ℝ) ^ 4 := by positivity
    have hK4mul : (K : ℝ) ^ 4 * η = δ / 2 := by
      dsimp only [η]
      rw [div_mul_eq_div_div, mul_div_cancel₀ _ hK4pos.ne']
    have hnn : 0 ≤ η * (V.card : ℝ) ^ 2 := mul_nonneg hη.le (sq_nonneg _)
    have hbound : (Tuples.card : ℝ) * (η * (V.card : ℝ) ^ 2) ≤ (δ / 2) * (V.card : ℝ) ^ 2 := by
      calc (Tuples.card : ℝ) * (η * (V.card : ℝ) ^ 2)
          ≤ (K : ℝ) ^ 4 * (η * (V.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hTR hnn
        _ = ((K : ℝ) ^ 4 * η) * (V.card : ℝ) ^ 2 := (mul_assoc _ _ _).symm
        _ = (δ / 2) * (V.card : ℝ) ^ 2 := by rw [hK4mul]
    linarith
  obtain ⟨t, htT, hScard⟩ := hex_tuple
  have ht_strict : StrictMono t := (Finset.mem_filter.mp htT).2
  let S : Finset β := Wgood.filter (fun w => ∀ j : Fin 4, ∃ v ∈ B (t j), I w v)
  have hS_ne : S.Nonempty := by
    have hposR : (0 : ℝ) < (S.card : ℝ) := by
      have : 0 < η * (V.card : ℝ) ^ 2 := by positivity
      linarith
    exact Finset.card_pos.mp (by exact_mod_cast hposR)
  obtain ⟨w₀, hw₀⟩ := hS_ne
  have hB_ne : ∀ j : Fin 4, ((B (t j)).image x).Nonempty := by
    intro j
    obtain ⟨v, hv, _⟩ := (Finset.mem_filter.mp hw₀).2 j
    exact ⟨x v, Finset.mem_image_of_mem x hv⟩
  let mx : Fin 4 → ℝ := fun j => ((B (t j)).image x).max' (hB_ne j)
  let mn : Fin 4 → ℝ := fun j => ((B (t j)).image x).min' (hB_ne j)
  have hmn_le_mx : ∀ j : Fin 4, mn j ≤ mx j := fun j =>
    Finset.min'_le _ _ (Finset.max'_mem _ (hB_ne j))
  have hmx_lt_mn : ∀ j : Fin 3, mx j.castSucc < mn j.succ := by
    intro j
    rcases Finset.mem_image.mp (Finset.max'_mem _ (hB_ne j.castSucc)) with ⟨u, hu, hu_eq⟩
    rcases Finset.mem_image.mp (Finset.min'_mem _ (hB_ne j.succ)) with ⟨v, hv, hv_eq⟩
    dsimp only [mx, mn]
    rw [← hu_eq, ← hv_eq]
    have hlt_blk : (blk u).val < (blk v).val := by
      rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
      exact ht_strict Fin.castSucc_lt_succ
    exact hblk_mono u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hlt_blk
  let c : Fin 5 → ℝ := fun i =>
    match i with
    | 0 => mn 0 - 1
    | 1 => (mx 0 + mn 1) / 2
    | 2 => (mx 1 + mn 2) / 2
    | 3 => (mx 2 + mn 3) / 2
    | 4 => mx 3 + 1
  have hc_strict : StrictMono c := by
    refine Fin.strictMono_iff_lt_succ.mpr ?_
    intro i
    have h01 : mx 0 < mn 1 := hmx_lt_mn 0
    have h12 : mx 1 < mn 2 := hmx_lt_mn 1
    have h23 : mx 2 < mn 3 := hmx_lt_mn 2
    have hm0 := hmn_le_mx 0
    have hm1 := hmn_le_mx 1
    have hm2 := hmn_le_mx 2
    have hm3 := hmn_le_mx 3
    match i with
    | 0 => dsimp [c]; linarith
    | 1 => dsimp [c]; linarith
    | 2 => dsimp [c]; linarith
    | 3 => dsimp [c]; linarith
  refine ⟨S, (Finset.filter_subset _ Wgood).trans (Finset.filter_subset _ W), c, hc_strict, hScard, ?_⟩
  intro w hw j
  obtain ⟨v, hvB, hwv⟩ := (Finset.mem_filter.mp hw).2 j
  have hvV : v ∈ V := (Finset.mem_filter.mp hvB).1
  have hv_ge : mn j ≤ x v := Finset.min'_le _ _ (Finset.mem_image_of_mem x hvB)
  have hv_le : x v ≤ mx j := Finset.le_max' _ _ (Finset.mem_image_of_mem x hvB)
  have h01 : mx 0 < mn 1 := hmx_lt_mn 0
  have h12 : mx 1 < mn 2 := hmx_lt_mn 1
  have h23 : mx 2 < mn 3 := hmx_lt_mn 2
  refine ⟨v, hvV, hwv, ?_⟩
  match j with
  | 0 => dsimp [c] at hv_ge hv_le ⊢; constructor <;> linarith
  | 1 => dsimp [c] at hv_ge hv_le ⊢; constructor <;> linarith
  | 2 => dsimp [c] at hv_ge hv_le ⊢; constructor <;> linarith
  | 3 => dsimp [c] at hv_ge hv_le ⊢; constructor <;> linarith
