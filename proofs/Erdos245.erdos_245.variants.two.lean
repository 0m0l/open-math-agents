import FormalConjectures.ErdosProblems.«245»

open Filter Finset
open scoped Pointwise Topology

namespace OMA.E245

private noncomputable def trunc (A : Set ℕ) (n : ℕ) : Finset ℕ := @filter ℕ (· ∈ A) (Classical.decPred _) (Ioc 0 n)
private noncomputable def cnt (A : Set ℕ) (n : ℕ) : ℕ := (trunc A n).card
private def sh (A : Set ℕ) (m : ℕ) : Set ℕ := {x | m + x ∈ A}

private lemma mem_tr {A : Set ℕ} {n x : ℕ} : x ∈ trunc A n ↔ x ∈ A ∧ 0 < x ∧ x ≤ n := by
  simp [trunc, and_left_comm, and_comm]

private lemma cnt_eq (A : Set ℕ) (n : ℕ) : cnt A n = (A ∩ Set.Icc 1 n).ncard := by
  rw [cnt, ← Set.ncard_coe_finset]; congr 1; ext x
  simp only [mem_coe, mem_tr, Set.mem_inter_iff, Set.mem_Icc]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, Nat.succ_le_of_lt h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, Nat.lt_of_succ_le h2, h3⟩⟩

private lemma cnt_mono (A : Set ℕ) : Monotone (cnt A) := fun _ _ hmn =>
  card_le_card fun _ hx => let ⟨a, b, c⟩ := mem_tr.1 hx; mem_tr.2 ⟨a, b, c.trans hmn⟩

private lemma cnt_le_add (A : Set ℕ) (m n : ℕ) : cnt A n ≤ cnt A m + (n - m) :=
  (card_le_card (t := trunc A m ∪ Ioc m n) fun x hx => by
    obtain ⟨a, b, c⟩ := mem_tr.1 hx
    by_cases h : x ≤ m
    · exact mem_union_left _ (mem_tr.2 ⟨a, b, h⟩)
    · exact mem_union_right _ (mem_Ioc.2 ⟨lt_of_not_ge h, c⟩)).trans ((card_union_le _ _).trans_eq (by rw [Nat.card_Ioc, cnt]))

private lemma cnt_succ {A : Set ℕ} {n : ℕ} (hn : n + 1 ∈ A) : cnt A (n + 1) = cnt A n + 1 := by
  have hp : trunc A (n + 1) = insert (n + 1) (trunc A n) := by
    ext x; rw [mem_tr, mem_insert, mem_tr]
    exact ⟨fun ⟨a, b, c⟩ => if h : x = n + 1 then Or.inl h else Or.inr ⟨a, b, by omega⟩,
      fun h => h.elim (fun h => h.symm ▸ ⟨hn, by omega, le_rfl⟩) fun ⟨a, b, c⟩ => ⟨a, b, by omega⟩⟩
  rw [cnt, hp, card_insert_of_notMem fun h => by have := (mem_tr.1 h).2.2; omega]; rfl

private lemma cnt_pos {A : Set ℕ} {k n : ℕ} (hk : k ∈ A) (h0 : 0 < k) (hkn : k ≤ n) : 0 < cnt A n :=
  card_pos.2 ⟨k, mem_tr.2 ⟨hk, h0, hkn⟩⟩

private lemma gap_bd {B : Set ℕ} [DecidablePred (· ∈ B)] {α : ℝ} {k N : ℕ} (h0 : 0 ∈ B) (hα : 0 ≤ α)
    (hp : ∀ n ≤ N, α * n ≤ (cnt B n : ℝ) + α * k) :
    ∀ n ≤ N, (cnt B n : ℝ) + α * (n - cnt B n) ≤ (cnt (B + B) n : ℝ) + α * k * (cnt B n + if n ∈ B then 0 else 1) := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn; have hαk : 0 ≤ α * (k : ℝ) := by positivity
    rcases n with _ | n
    · simp [cnt_eq, h0]
    · by_cases hb : n + 1 ∈ B
      · have hh := ih n (by omega) (by omega)
        rw [if_pos hb, cnt_succ hb, cnt_succ (by simpa only [zero_add] using Set.add_mem_add h0 hb)]
        push_cast; split_ifs at hh <;> nlinarith only [hh, hαk]
      · let P := (Icc 0 (n + 1)).filter (· ∈ B)
        have hP : P.Nonempty := ⟨0, by simp [P, h0]⟩
        let b := P.max' hP
        have hbP : b ∈ P := max'_mem _ _
        have hbB : b ∈ B := (mem_filter.1 hbP).2
        have hbn : b ≤ n + 1 := (mem_Icc.1 (mem_filter.1 hbP).1).2
        have hblt : b < n + 1 := lt_of_le_of_ne hbn fun he => hb (he ▸ hbB)
        have hEq : cnt B (n + 1) = cnt B b := le_antisymm
          (card_le_card fun x hx => by
            obtain ⟨hxb, hx0, hxl⟩ := mem_tr.1 hx
            exact mem_tr.2 ⟨hxb, hx0, le_max' _ _ (mem_filter.2 ⟨mem_Icc.2 ⟨Nat.zero_le x, hxl⟩, hxb⟩)⟩) (cnt_mono B hbn)
        have hsumN : cnt (B + B) b + cnt B (n + 1 - b) ≤ cnt (B + B) (n + 1) := by
          let G := (trunc B (n + 1 - b)).image (b + ·)
          have hG : G.card = cnt B (n + 1 - b) := card_image_of_injective _ fun _ _ h => Nat.add_left_cancel h
          have hdj : Disjoint (trunc (B + B) b) G := disjoint_left.2 fun a ha hu => by
            have := (mem_tr.1 ha).2.2; obtain ⟨x, hx, hax⟩ := mem_image.1 hu; have := (mem_tr.1 hx).2.1; omega
          have hsub : trunc (B + B) b ∪ G ⊆ trunc (B + B) (n + 1) := fun a ha => (mem_union.1 ha).elim
            (fun h => let ⟨m, h1, h2⟩ := mem_tr.1 h; mem_tr.2 ⟨m, h1, h2.trans hbn⟩)
            (fun h => by obtain ⟨x, hx, rfl⟩ := mem_image.1 h; obtain ⟨m, h1, h2⟩ := mem_tr.1 hx; exact mem_tr.2 ⟨Set.add_mem_add hbB m, by omega, by omega⟩)
          have h := card_le_card hsub; rw [card_union_of_disjoint hdj, hG] at h; exact h
        have hsum : (cnt (B + B) b : ℝ) + cnt B (n + 1 - b) ≤ cnt (B + B) (n + 1) := by exact_mod_cast hsumN
        have hgap := hp (n + 1 - b) (by omega); rw [Nat.cast_sub hbn] at hgap
        have hh := ih b hblt (by omega); rw [if_pos hbB] at hh; rw [if_neg hb, hEq]
        nlinarith only [hh, hsum, hgap]

private lemma arb_ratio {A : Set ℕ} (hA : A.Infinite) (hf : Tendsto (fun n : ℕ => (cnt A n : ℝ) / n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (T : ℕ) :
    ∃ n ≥ T, 0 < cnt A n ∧ (2 - ε) * cnt A n ≤ cnt (A + A) n := by
  classical
  let m := Nat.find hA.nonempty
  have hm : m ∈ A := Nat.find_spec hA.nonempty
  have hm_min a (ha : a ∈ A) : m ≤ a := Nat.find_min' hA.nonempty ha
  let B := sh A m
  have hB : B.Infinite := fun hBf => hA <| (hBf.image (m + ·)).subset fun x hx => by
    have := hm_min x hx; exact ⟨x - m, by change m + (x - m) ∈ A; rwa [show m + (x - m) = x by omega], by dsimp; omega⟩
  have h0 : 0 ∈ B := by change m + 0 ∈ A; simpa using hm
  obtain ⟨k, hk, hk0⟩ := (hB.sdiff (Set.finite_singleton 0)).nonempty
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  have hBden : Tendsto (fun n : ℕ => (cnt B n : ℝ) / n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hf.add ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (m : ℝ)))
      (fun _ => by positivity) fun n => by
        change (cnt B n : ℝ) / n ≤ (cnt A n : ℝ) / n + m / n; rw [← add_div]
        have hsh : cnt B n ≤ cnt A (n + m) := (card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)).symm.le.trans <|
          card_le_card fun y hy => by obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; obtain ⟨a, b, c⟩ := mem_tr.1 hx; exact mem_tr.2 ⟨a, by omega, by omega⟩
        have := cnt_le_add A n (n + m)
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : cnt B n ≤ cnt A n + m)) (by positivity)
  let δ : ℝ := ε / (2 * (2 * (k : ℝ) + 1)); have hδ : 0 < δ := by positivity
  obtain ⟨H, hH⟩ := exists_nat_ge (4 * ((m : ℝ) + 1) / ε)
  obtain ⟨L, hL⟩ : ∃ L, H ≤ cnt B L := by
    obtain ⟨S, hS, hSf, hSc⟩ := (hB.sdiff (Set.finite_singleton 0)).exists_subset_ncard_eq H
    obtain ⟨L, hL⟩ := hSf.bddAbove
    refine ⟨L, ?_⟩; rw [cnt_eq, ← hSc]
    exact Set.ncard_le_ncard (fun x hx => ⟨(hS hx).1, by have h0 : x ≠ 0 := (hS hx).2; have h1 : x ≤ L := hL hx; exact ⟨by omega, h1⟩⟩)
      ((Set.finite_Icc 1 L).subset Set.inter_subset_right)
  let M := max (max T L) k; let q (n : ℕ) := (cnt B n : ℝ) / n
  obtain ⟨U, hU⟩ := eventually_atTop.1 ((tendsto_order.1 hBden).2 _ (lt_min hδ (by positivity : 0 < 1 / ((M : ℝ) + 1))))
  let t := max U M; have hkt : k ≤ t := (le_max_right _ k).trans (le_max_right U M)
  obtain ⟨n, hnI, hmin⟩ := exists_min_image (Icc k t) q ⟨t, mem_Icc.2 ⟨hkt, le_rfl⟩⟩
  obtain ⟨hkn, hnt⟩ := mem_Icc.1 hnI
  have hsmall := (hmin t (mem_Icc.2 ⟨hkt, le_rfl⟩)).trans_lt (hU t (le_max_left U M))
  have hMn : M ≤ n := by
    by_contra hnM
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hkpos.trans_le hkn
    have hv : 1 / ((M : ℝ) + 1) ≤ q n :=
      (div_le_div_of_nonneg_left (by norm_num) hnpos (by exact_mod_cast (show n ≤ M + 1 by omega))).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast cnt_pos hk hkpos hkn : (1 : ℝ) ≤ cnt B n) hnpos.le)
    exact (hsmall.trans_le (min_le_right _ _)).not_ge hv
  let α : ℝ := q n; have hnpos : 0 < (n : ℝ) := by exact_mod_cast hkpos.trans_le hkn
  have hα : 0 ≤ α := by positivity
  have hαn : α * n = cnt B n := div_mul_cancel₀ _ hnpos.ne'
  have h1 : (1 : ℝ) ≤ cnt B n := by exact_mod_cast cnt_pos hk hkpos hkn
  have hp i (hin : i ≤ n) : α * i ≤ cnt B i + α * k := by
    by_cases hki : k ≤ i
    · have := (le_div_iff₀ (by exact_mod_cast hkpos.trans_le hki : 0 < (i : ℝ))).1 (hmin i (mem_Icc.2 ⟨hki, hin.trans hnt⟩))
      exact this.trans (le_add_of_nonneg_right (by positivity))
    · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (show i ≤ k by omega) : (i : ℝ) ≤ k) hα).trans (le_add_of_nonneg_left (by positivity))
  have hgap := gap_bd h0 hα hp n le_rfl; have hαk : 0 ≤ α * (k : ℝ) := by positivity
  have hBb : (2 - α) * cnt B n ≤ cnt (B + B) n + α * k * (cnt B n + 1) := by split_ifs at hgap <;> nlinarith only [hgap, hαn, hαk]
  have hαkc : α * k ≤ α * k * cnt B n := by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hαk
  have hαs : α * (2 * (k : ℝ) + 1) ≤ ε / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * (2 * (k : ℝ) + 1))).1 (hsmall.trans_le (min_le_left _ _)); linarith only [this]
  have hbl : (2 - ε / 2) * cnt B n ≤ cnt (B + B) n :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hαs _) (by positivity)).trans (by nlinarith only [hBb, hαkc])
  have hHn : (H : ℝ) ≤ cnt B n := by exact_mod_cast hL.trans (cnt_mono B ((le_max_right T L).trans ((le_max_left _ k).trans hMn)))
  have herr : 2 * ((m : ℝ) + 1) ≤ (ε / 2) * cnt B n := by have := (div_le_iff₀ hε).1 (hH.trans hHn); nlinarith only [this]
  have hun : cnt A (n + 2 * m) ≤ cnt B n + (m + 1) := by
    have hsub : trunc A (n + m) ⊆ insert m ((trunc B n).image (m + ·)) := fun x hx => by
      obtain ⟨hxA, _, hxn⟩ := mem_tr.1 hx
      by_cases hxm : x = m
      · exact mem_insert.2 (Or.inl hxm)
      · have := hm_min x hxA
        exact mem_insert.2 (Or.inr (mem_image.2 ⟨x - m, mem_tr.2 ⟨by change m + (x - m) ∈ A; rwa [show m + (x - m) = x by omega], by omega, by omega⟩, by omega⟩))
    have hc := (card_le_card hsub).trans (card_insert_le _ _); rw [card_image_of_injective _ fun _ _ h => Nat.add_left_cancel h] at hc
    have := cnt_le_add A (n + m) (n + 2 * m); unfold cnt at *; omega
  have hsum : cnt (B + B) n ≤ cnt (A + A) (n + 2 * m) :=
    (card_image_of_injective (s := trunc (B + B) n) (f := (2 * m + ·)) fun _ _ h => Nat.add_left_cancel h).symm.le.trans <|
      card_le_card fun y hy => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; obtain ⟨hxB, _, hxn⟩ := mem_tr.1 hx
        obtain ⟨a, ha, b, hb, he⟩ := Set.mem_add.1 hxB
        exact mem_tr.2 ⟨Set.mem_add.2 ⟨m + a, ha, m + b, hb, by omega⟩, by omega, by omega⟩
  have hshR : (cnt A (n + 2 * m) : ℝ) ≤ cnt B n + (m + 1) := by exact_mod_cast hun
  have hsuR : (cnt (B + B) n : ℝ) ≤ cnt (A + A) (n + 2 * m) := by exact_mod_cast hsum
  refine ⟨n + 2 * m, (le_max_left T L).trans (((le_max_left _ k).trans hMn).trans (by omega)), cnt_pos hk (by omega) (by omega), ?_⟩
  have := mul_le_mul_of_nonneg_left hshR (by linarith : 0 ≤ 2 - ε)
  have : 0 ≤ ε * ((m : ℝ) + 1) := by positivity
  nlinarith only [this, herr, hbl, hsuR, ‹(2 - ε) * cnt A (n + 2 * m) ≤ _›]

end OMA.E245

open Filter OMA.E245 in
theorem OMA.solution : type_of% @Erdos245.erdos_245.variants.two := fun A hA hf => by
  have hf_nat : Tendsto (fun n : ℕ => (cnt A n : ℝ) / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.floor_natCast, ← cnt_eq] using hf.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let f (x : ℝ) : EReal := (((A + A) ∩ Set.Icc 1 ⌊x⌋₊).ncard : EReal) / (A ∩ Set.Icc 1 ⌊x⌋₊).ncard
  change (2 : EReal) ≤ limsup f atTop
  by_contra h
  obtain ⟨b, hb1, hb2⟩ := EReal.exists_between_coe_real (lt_of_not_ge h)
  have hblt : b < 2 := EReal.coe_lt_coe_iff.1 hb2
  let ε : ℝ := min 1 ((2 - b) / 2)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hfreq : ∃ᶠ x : ℝ in atTop, (b : EReal) ≤ f x := frequently_atTop.2 fun R => by
    obtain ⟨T, hRT⟩ := exists_nat_ge R
    obtain ⟨n, hTn, hn, hrat⟩ := arb_ratio hA hf_nat hε (min_le_left _ _) T
    have hle : b ≤ (cnt (A + A) n : ℝ) / cnt A n :=
      (by linarith [min_le_right 1 ((2 - b) / 2)] : b ≤ 2 - ε).trans ((le_div_iff₀ (by exact_mod_cast hn)).2 hrat)
    have hcast : (((cnt (A + A) n : ℝ) / cnt A n : ℝ) : EReal) = f (n : ℝ) := by
      simp only [f, Nat.floor_natCast, EReal.coe_div, EReal.coe_coe_eq_natCast, cnt_eq]
    exact ⟨n, hRT.trans (by exact_mod_cast hTn), (EReal.coe_le_coe_iff.2 hle).trans_eq hcast⟩
  exact (not_le_of_gt hb1) (le_limsup_of_frequently_le hfreq)
