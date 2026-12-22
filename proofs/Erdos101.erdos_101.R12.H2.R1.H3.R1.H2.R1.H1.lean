import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1.H1 := by
  classical
  intro ε hε
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (2 / ε)
  have hk_pos : 0 < k := by
    have h0 : (0 : ℝ) < 2 / ε := by positivity
    exact_mod_cast h0.trans hk_gt
  refine ⟨k, k, hk_pos, hk_pos, ?_⟩
  intro α β _ L P key B hM hinj hblock hpack
  set n := L.card
  have hn_pos : 0 < n := hk_pos.trans_le hM
  obtain ⟨a0, _⟩ := Finset.card_pos.mp hn_pos
  let rank : α → ℕ := fun a => (L.filter (fun x => key x < key a)).card
  have hrank_lt : ∀ a ∈ L, rank a < n := by
    intro a ha
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨a, ha, ?_⟩
    simp [Finset.mem_filter]
  have hrank_mono : ∀ a ∈ L, ∀ b ∈ L, rank a < rank b → key a < key b := by
    intro a ha b hb hlt
    by_contra hle
    push Not at hle
    have hsub : L.filter (fun x => key x < key b) ⊆ L.filter (fun x => key x < key a) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_of_lt_of_le hx.2 hle⟩
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hlt)
  have hrank_inj : Set.InjOn rank (L : Set α) := by
    intro a ha b hb heq
    by_contra hne
    have hkey_ne : key a ≠ key b := fun h => hne (hinj ha hb h)
    rcases lt_or_gt_of_ne hkey_ne with hlt | hlt
    · have hss : L.filter (fun x => key x < key a) ⊂ L.filter (fun x => key x < key b) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨a, Finset.mem_filter.mpr ⟨ha, hlt⟩, ?_⟩
          simp [Finset.mem_filter]
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.trans hlt⟩
      exact absurd heq (ne_of_lt (Finset.card_lt_card hss))
    · have hss : L.filter (fun x => key x < key b) ⊂ L.filter (fun x => key x < key a) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨b, Finset.mem_filter.mpr ⟨hb, hlt⟩, ?_⟩
          simp [Finset.mem_filter]
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.trans hlt⟩
      exact absurd heq.symm (ne_of_lt (Finset.card_lt_card hss))
  let c : α → Fin k := fun a =>
    if ha : a ∈ L then
      ⟨(k * rank a) / n, Nat.div_lt_of_lt_mul (by
        rw [mul_comm n k]
        exact Nat.mul_lt_mul_of_pos_left (hrank_lt a ha) hk_pos)⟩
    else ⟨0, hk_pos⟩
  refine ⟨c, ?_, ?_⟩
  · intro a ha b hb hlt
    apply hrank_mono a ha b hb
    have hlt' : (k * rank a) / n < (k * rank b) / n := by
      simpa [c, ha, hb, Fin.lt_def] using hlt
    by_contra hle
    push Not at hle
    exact absurd (Nat.div_le_div_right (Nat.mul_le_mul_left k hle)) (not_le_of_gt hlt')
  · let Q := P.filter (fun p => Set.InjOn c (B p : Set α))
    have hPQ : P.card = (P \ Q).card + Q.card :=
      (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).symm
    have hbin_card : ∀ i : Fin k, (L.filter (fun b => c b = i)).card ≤ n / k + 1 := by
      intro i
      let S := L.filter (fun b => c b = i)
      have hS_eq : S.card = (S.image rank).card :=
        (Finset.card_image_of_injOn (hrank_inj.mono (by
          intro b hb
          exact (Finset.mem_filter.mp hb).1))).symm
      rw [hS_eq]
      by_cases hne : (S.image rank).Nonempty
      · let r0 := (S.image rank).min' hne
        have hr0_mem : r0 ∈ S.image rank := Finset.min'_mem _ hne
        obtain ⟨b0, hb0S, hb0_rank⟩ := Finset.mem_image.mp hr0_mem
        obtain ⟨hb0L, hb0c⟩ := Finset.mem_filter.mp hb0S
        have hr0_div : (k * r0) / n = i.val := by
          have := congr_arg Fin.val hb0c
          simpa [c, hb0L, hb0_rank] using this
        have hr0_le : i.val * n ≤ k * r0 := by
          rw [← hr0_div]
          exact Nat.div_mul_le_self (k * r0) n
        have hsub : S.image rank ⊆ Finset.Ico r0 (r0 + (n / k + 1)) := by
          intro r hr
          rw [Finset.mem_Ico]
          refine ⟨Finset.min'_le _ _ hr, ?_⟩
          obtain ⟨b, hbS, hb_rank⟩ := Finset.mem_image.mp hr
          obtain ⟨hbL, hbc⟩ := Finset.mem_filter.mp hbS
          have hr_div : (k * r) / n = i.val := by
            have := congr_arg Fin.val hbc
            simpa [c, hbL, hb_rank] using this
          have hr_lt : k * r < (i.val + 1) * n := by
            rw [← Nat.div_lt_iff_lt_mul hn_pos, hr_div]
            exact Nat.lt_succ_self i.val
          have hr_lt2 : k * r < k * r0 + n := by
            calc k * r < (i.val + 1) * n := hr_lt
              _ = i.val * n + n := by ring
              _ ≤ k * r0 + n := Nat.add_le_add_right hr0_le n
          have hdiff_mul : k * (r - r0) < n := by
            have hle_r0 : r0 ≤ r := Finset.min'_le _ _ hr
            have hmul_eq : k * r0 + k * (r - r0) = k * r := by
              rw [← Nat.mul_add, Nat.add_sub_cancel' hle_r0]
            omega
          have hdiff_lt : r - r0 < n / k + 1 := by
            by_contra hnot
            push Not at hnot
            have h1 : n < k * (n / k + 1) := by
              have := Nat.div_add_mod n k
              have hmod : n % k < k := Nat.mod_lt n hk_pos
              nlinarith
            have h2 : k * (n / k + 1) ≤ k * (r - r0) := Nat.mul_le_mul_left k hnot
            omega
          omega
        calc (S.image rank).card
            ≤ (Finset.Ico r0 (r0 + (n / k + 1))).card := Finset.card_le_card hsub
          _ = n / k + 1 := by simp
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    let T := (L ×ˢ L).filter (fun ab : α × α => c ab.1 = c ab.2)
    have hP_diff_le_T : (P \ Q).card ≤ T.card := by
      have hex : ∀ p ∈ P \ Q, ∃ ab : α × α,
          ab.1 ∈ B p ∧ ab.2 ∈ B p ∧ ab.1 ≠ ab.2 ∧ c ab.1 = c ab.2 := by
        intro p hp
        obtain ⟨hpP, hpQ⟩ := Finset.mem_sdiff.mp hp
        have hnot : ¬ Set.InjOn c (B p : Set α) := by
          intro hinj_p
          exact hpQ (Finset.mem_filter.mpr ⟨hpP, hinj_p⟩)
        unfold Set.InjOn at hnot
        push Not at hnot
        obtain ⟨a, ha, b, hb, hcab, hne⟩ := hnot
        exact ⟨(a, b), ha, hb, hne, hcab⟩
      let f : β → α × α := fun p =>
        if hp : p ∈ P \ Q then Classical.choose (hex p hp) else (a0, a0)
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro p hp
        have hp' : p ∈ P \ Q := hp
        obtain ⟨hpP, _⟩ := Finset.mem_sdiff.mp hp'
        have hspec := Classical.choose_spec (hex p hp')
        have hf : f p = Classical.choose (hex p hp') := dif_pos hp'
        rw [hf]
        dsimp only [T]
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨(hblock p hpP).1 hspec.1, (hblock p hpP).1 hspec.2.1⟩, hspec.2.2.2⟩
      · intro p hp q hq heq
        have hp' : p ∈ P \ Q := hp
        have hq' : q ∈ P \ Q := hq
        have hpP : p ∈ P := (Finset.mem_sdiff.mp hp').1
        have hqP : q ∈ P := (Finset.mem_sdiff.mp hq').1
        have hsp := Classical.choose_spec (hex p hp')
        have hsq := Classical.choose_spec (hex q hq')
        have hfp : f p = Classical.choose (hex p hp') := dif_pos hp'
        have hfq : f q = Classical.choose (hex q hq') := dif_pos hq'
        rw [hfp, hfq] at heq
        have haq : (Classical.choose (hex p hp')).1 ∈ B q := by
          rw [heq]; exact hsq.1
        have hbq : (Classical.choose (hex p hp')).2 ∈ B q := by
          rw [heq]; exact hsq.2.1
        have hsub : {(Classical.choose (hex p hp')).1,
            (Classical.choose (hex p hp')).2} ⊆ B p ∩ B q := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_inter]
          rcases hx with rfl | rfl
          · exact ⟨hsp.1, haq⟩
          · exact ⟨hsp.2.1, hbq⟩
        have hcard2 : 2 ≤ (B p ∩ B q).card := by
          have hpair : ({(Classical.choose (hex p hp')).1,
              (Classical.choose (hex p hp')).2} : Finset α).card = 2 :=
            Finset.card_pair hsp.2.2.1
          exact hpair ▸ Finset.card_le_card hsub
        exact hpack p hpP q hqP hcard2
    have hT_le : T.card ≤ n * (n / k + 1) := by
      have hT_eq : T.card = ∑ a ∈ L, (L.filter (fun b => c b = c a)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [eq_comm]
      rw [hT_eq]
      calc ∑ a ∈ L, (L.filter (fun b => c b = c a)).card
          ≤ ∑ _a ∈ L, (n / k + 1) := Finset.sum_le_sum fun a _ => hbin_card (c a)
        _ = n * (n / k + 1) := by simp [n]
    have hdiff_real : ((P \ Q).card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
      have hle_nat : ((P \ Q).card : ℝ) ≤ ((n * (n / k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hP_diff_le_T.trans hT_le
      have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hk_bound : 2 / ε ≤ (k : ℝ) := hk_gt.le
      have hn_bound : 2 / ε ≤ (n : ℝ) := hk_bound.trans (by exact_mod_cast hM)
      have h1 : 1 / (k : ℝ) ≤ ε / 2 := by
        rw [div_le_div_iff₀ hk_real (by norm_num)]
        have : 2 ≤ ε * (k : ℝ) := (div_le_iff₀' hε).mp hk_bound
        linarith
      have h2 : 1 ≤ ε / 2 * (n : ℝ) := by
        have : 2 ≤ ε * (n : ℝ) := (div_le_iff₀' hε).mp hn_bound
        linarith
      have hdiv_le : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := Nat.cast_div_le
      calc ((P \ Q).card : ℝ)
          ≤ (n : ℝ) * (((n / k : ℕ) : ℝ) + 1) := by
            push_cast at hle_nat; exact hle_nat
        _ ≤ (n : ℝ) * ((n : ℝ) / (k : ℝ) + 1) := by
            gcongr
        _ = (n : ℝ) ^ 2 * (1 / (k : ℝ)) + (n : ℝ) * 1 := by ring
        _ ≤ (n : ℝ) ^ 2 * (ε / 2) + (n : ℝ) * (ε / 2 * (n : ℝ)) := by
            gcongr
        _ = ε * (n : ℝ) ^ 2 := by ring
    have hPQ_real : (P.card : ℝ) = ((P \ Q).card : ℝ) + (Q.card : ℝ) := by
      exact_mod_cast hPQ
    linarith
