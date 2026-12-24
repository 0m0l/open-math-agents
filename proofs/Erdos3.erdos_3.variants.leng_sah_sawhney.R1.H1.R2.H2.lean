import OMAReductions.R_Erdos3_erdos_3_variants_leng_sah_sawhney_R1_H1_R2

-- Credit: @mikkolaaks0
-- Fix a difference d. For each of the k positions, every exceptional
-- point forbids at most one start. Count the remaining starts in [1,N/k].

open Finset

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_leng_sah_sawhney_R1_H1_R2.H2 := by
  intro k hk
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  let c : ℝ := 1 / (8 * (k : ℝ)^2 * 2^k)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  intro N g δ hN hg hδ hdense
  let M := N / k
  have hM : 1 ≤ M := (Nat.le_div_iff_mul_le hk0).mpr (by simpa using hN)
  have hm : k * M ≤ N := Nat.mul_div_le N k
  have hbox : (N : ℝ) ≤ 2 * (k : ℝ) * M := by
    have h := Nat.div_add_mod N k
    have := Nat.mod_lt N hk0
    have h' : k * 1 ≤ k * M := Nat.mul_le_mul_left k hM
    have : N ≤ 2 * k * M := by
      rw [mul_assoc]
      change k * M + N % k = N at h
      rw [mul_one] at h'
      omega
    exact_mod_cast this
  let B := (Icc 1 N).filter (fun x => ¬ δ / 2 ≤ g x)
  have hb : (B.card : ℝ) ≤ c * N := by
    have eq := card_filter_add_card_filter_not (s := Icc 1 N) (fun x => δ / 2 ≤ g x)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at eq
    have h : (((Icc 1 N).filter (fun x => δ / 2 ≤ g x)).card : ℝ) + B.card = N := by
      exact_mod_cast eq
    linarith only [h, hdense]
  have hsmall : 2 * (k : ℝ) * B.card ≤ M := by
    have h2 : (1 : ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    have h : c ≤ 1 / (8 * (k : ℝ)^2) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact le_mul_of_one_le_right (by positivity) h2
    have a := hb.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg N))
    rw [one_div, le_inv_mul_iff₀ (by positivity)] at a
    apply (mul_le_mul_iff_right₀ hkR).mp
    nlinarith only [a, hbox, show 0 ≤ (k : ℝ) * M by positivity]
  let w (a d : ℕ) := ∏ i ∈ range k, g (a + i * d)
  have hn (a d) : 0 ≤ w a d := prod_nonneg fun _ _ => hg _
  have bound (d : ℕ) (hd : d ∈ Icc 1 M) :
      (M : ℝ) / 2 * (δ / 2)^k ≤ ∑ a ∈ Icc 1 N, w a d := by
    let bad := (range k).biUnion fun i => B.image (fun x => x - i*d)
    let good := Icc 1 M \ bad
    have hbad : bad.card ≤ k * B.card := by
      simpa only [card_range] using card_biUnion_le_card_mul (range k)
        (fun i => B.image (fun x => x - i*d)) B.card (fun _ _ => card_image_le)
    have hgood : (M : ℝ) / 2 ≤ good.card := by
      have u : M ≤ good.card + k * B.card := by
        have e := card_le_card_sdiff_add_card (s := Icc 1 M) (t := bad)
        rw [Nat.card_Icc, Nat.add_sub_cancel] at e
        exact e.trans (Nat.add_le_add_left hbad _)
      have v : (M : ℝ) ≤ good.card + (k : ℝ) * B.card := by exact_mod_cast u
      linarith only [v,hsmall]
    have incl : good ⊆ Icc 1 N := by
      intro a ha
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_sdiff.mp ha).1).1,
        (mem_Icc.mp (mem_sdiff.mp ha).1).2.trans (Nat.div_le_self N k)⟩
    calc
      _ ≤ (good.card : ℝ) * (δ / 2)^k :=
        mul_le_mul_of_nonneg_right hgood (by positivity)
      _ = ∑ _a ∈ good, (δ / 2)^k := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ good, w a d := by
        refine sum_le_sum fun a ha => ?_
        have ⟨ha', hnot⟩ := mem_sdiff.mp ha
        obtain ⟨ha0, haM⟩ := mem_Icc.mp ha'
        rw [← card_range k, ← prod_const]
        refine prod_le_prod (fun _ _ => by positivity) fun i hi => ?_
        by_contra hlo
        have htop : a + i*d ≤ N := calc
          _ ≤ M + i*M := Nat.add_le_add haM (Nat.mul_le_mul_left _ (mem_Icc.mp hd).2)
          _ = (i+1)*M := by ring
          _ ≤ k*M := Nat.mul_le_mul_right M (mem_range.mp hi)
          _ ≤ N := hm
        have he : a + i*d ∈ B := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, htop⟩, hlo⟩
        exact hnot (mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨_, he, Nat.add_sub_cancel _ _⟩⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg incl fun _ _ _ => hn _ _
  calc
    _ ≤ c * δ^k * (2 * (k : ℝ) * M)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg N) hbox 2) (by positivity)
    _ = (M : ℝ) * ((M : ℝ) / 2 * (δ / 2)^k) := by
      unfold c
      rw [div_pow]
      field_simp
      ring
    _ = ∑ _d ∈ Icc 1 M, (M : ℝ) / 2 * (δ / 2)^k := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ ∑ d ∈ Icc 1 M, ∑ a ∈ Icc 1 N, w a d := sum_le_sum bound
    _ ≤ ∑ d ∈ Icc 1 N, ∑ a ∈ Icc 1 N, w a d :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.div_le_self N k))
        fun d _ _ => sum_nonneg fun a _ => hn a d
    _ = _ := sum_comm
