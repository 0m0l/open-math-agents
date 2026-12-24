import OMAStatements.S_mo_456377
open Bool renaming and_eq_true → 𝓈
open Filter renaming atTop → 𝔔,Tendsto → 𝔖,tendsto_add_atTop_nat → 𝖅
open Finset renaming mem_filter → 𝒠,mem_powersetCard → 𝒡,Ioc → 𝒣,sum_le_sum_of_subset_of_nonneg → 𝒨,mem_Ioc → 𝒩,mem_singleton → 𝒬,mem_product → 𝒲,sum_insert → 𝒴,sum_le_sum → 𝒶,Ico → 𝒺,sum_congr → 𝒻,mem_Icc → 𝒾,mem_insert → 𝓁,sum_nonneg → 𝓆,card_pos → 𝓇,mul_sum → 𝓉,mem_sigma → 𝓋,mem_sort → 𝓍,length_sort → 𝓏,sum_div → 𝓑,mem_Ico → 𝓒,disjoint_left → 𝓓,mem_union → 𝓖,mem_insert_self → 𝓗,eq_empty_iff_forall_notMem → 𝓚,sum_filter → 𝓛,erase_insert → 𝓜,sum_range_succ → 𝓢,sum_bij → 𝓦,single_le_sum → 𝓧,mem_of_mem_erase → 𝓪,card_le_card → 𝓫,sum_sub_distrib → 𝓬,sum_singleton → 𝓯,sum_sigma → 𝓴,sum_const → 𝓵,mem_sdiff → 𝓶,prod_insert → 𝓺,card_insert_of_notMem → 𝓻,prod_union → 𝔁,insert_erase → 𝔃,sum_filter_add_sum_filter_not → 𝔄,sum_nonpos → 𝔊,sum_union → 𝔋,sum_empty → 𝔌,prod_const → 𝔗,mem_insert_of_mem → 𝔘,card_erase_of_mem → 𝔙,prod_pair → 𝔚,sum_Ico_succ_top → 𝔛,prod_singleton → 𝔢,disjoint_right → 𝔣,inter_eq_left → 𝔦,insert_subset → 𝔧,filter_subset → 𝔨,erase_subset → 𝔫,card_sdiff → 𝔲,sum_subset_zero_on_sdiff → 𝔶,powersetCard_succ_insert → 𝔷,sum_image → 𝔹,mem_image → 𝔺,card_union_of_disjoint → 𝕀,sum_comm → 𝕃,sum_mul → 𝕅,powersetCard_zero → 𝕇,prod_div_distrib → 𝕈,sum_neg_distrib → 𝕊,mul_prod_erase → 𝕌,prod_le_prod' → 𝕏,prod_empty → 𝕑,induction → 𝕓,union_subset → 𝕩,sum_range_zero → 𝕪,sum_product' → 𝕫,sum_product → 𝕬,sum_pos → 𝕭,sum_mul_sum → 𝕮,sum_eq_sum_Ico_succ_bot → 𝕯,sum_add_distrib → 𝕰,subset_empty → 𝕱,sdiff_subset → 𝕲,prod_pos → 𝕳,prod_nonneg → 𝕴,prod_lt_prod_of_nonempty → 𝕵,prod_const_one → 𝕶,prod_congr → 𝕷,notMem_erase → 𝕸,min'_mem → 𝕹,min'_le → 𝕺,mem_singleton_self → 𝕻,max'_mem → 𝕼,le_max' → 𝕽,filter_eq_empty_iff → 𝕾,card_singleton → 𝕿,card_powersetCard → 𝖀,card_pair → 𝖁,card → 𝖂,Ico_subset_Ico_left → 𝖃,Icc → 𝖄
open List renaming mem_toFinset → 𝒹,all_eq_true → 𝒼,mem_filter → 𝓄,nodup_cons → 𝓔,toFinset_cons → 𝓙,toFinset_card_of_nodup → 𝓭,length_take → 𝓷,mem_of_mem_take → 𝔂,pairwise_cons → 𝔉,sum_cons → 𝔎,map_cons → 𝔏,pairwise_append → 𝔐,mem_cons_of_mem → 𝔑,length_drop → 𝔝,take_append_drop → 𝔥,prod_cons → 𝔪,mem_cons → 𝔯,prod_append → 𝕂,mem_of_mem_filter → 𝕎,append_assoc → 𝕖,foldr_cons → 𝕙,foldr → 𝕣,take_zero → 𝖍,take_succ_cons → 𝖎,take_left' → 𝖏,sum_append → 𝖐,prod_singleton → 𝖑,prod_pos → 𝖒,prod_nil → 𝖓,perm_ext_iff_of_nodup → 𝖔,pairwise_singleton → 𝖕,pairwise_iff_getElem → 𝖖,not_mem_nil → 𝖗,nodup_append → 𝖘,mem_singleton → 𝖙,mem_of_mem_drop → 𝖚,mem_append_right → 𝖛,mem_append → 𝖜,map_append → 𝖝,length_cons → 𝖞,getLast? → 𝖟,getElem_take → Ā,getElem_mem → ā,getElem_drop → Ă,getElem?_eq_getElem → ă,getElem?_drop → Ą,getElem?_cons_zero → ą,flatten_cons → Ć,filter_cons → ć,filter_append → Ĉ,drop_drop → ĉ,contains_iff_mem → Ċ,append_inj_right → ċ,append_inj_left' → Č,append_inj_left → č,Perm → Ď
open List.Pairwise renaming imp_of_mem → 𝔵,nil → 𝕡
open Nat renaming primesBelow → 𝒞,primeCounting → 𝒢,Prime → 𝒥,prime_of_mem_primesBelow → 𝒧,cast_nonneg → 𝒭,mem_primesLE → 𝒯,primesLE → 𝒰,prod_primeFactors_of_squarefree → 𝒱,prime_of_mem_primeFactors → 𝒵,primesLE_card_eq_primeCounting → 𝒸,mem_primesBelow → 𝒿,factorial → 𝓃,lt_floor_add_one → 𝓅,monotone_primeCounting → 𝓊,le_mul_of_pos_left → 𝓌,mul_le_mul_left → 𝓐,lt_of_mem_primesBelow → 𝓘,floor_le → 𝓨,mul_le_mul → 𝓩,le_floor → 𝓮,mul_pos → 𝓲,cast_ofNat → 𝓸,le_mul_of_pos_right → 𝓹,cast_sub → 𝓼,cast_add → 𝓽,min_le_left → 𝓿,cast_div_le → 𝔀,le_of_not_lt → 𝔅,primesBelow_mono → 𝔒,floor_div_eq_div → 𝔓,prime_two → 𝔜,cast_mul → 𝔤,le_div_iff_mul_le → 𝔩,mul_div_le → 𝔬,floor_mono → 𝔭,mul_le_mul_right → 𝔮,pow_le_pow_left → 𝔰,primesBelow_eq_primesLE_sub_one → 𝔳,factorial_succ → 𝔴,cast_pow → 𝔾,primesLE_mono → 𝔿,le_induction → 𝕄,two_pow_pos → 𝕆,dvd_of_mod_eq_zero → 𝕐,notMem_primesLE → 𝕒,add_sub_cancel → 𝕕,primesLE_succ → 𝕗,succ_lt_succ → 𝕘,cast_zero → 𝕛,cast_prod → 𝕝,succ_pos → 𝕞,cast_pos → 𝕟,cast_one → 𝕠,zero_le → 𝕢
open Nat.Prime renaming eq_two_or_odd → 𝓳,coprime_iff_not_dvd → 𝕥
open Real renaming log → 𝒜,sqrt → 𝒝,exp → 𝒤,log_two_lt_d9 → 𝒦,log_le_log → 𝒪,log_pos → 𝒳,log_le_sub_one_of_pos → 𝒷,log_two_gt_d9 → 𝒽,log_nonneg → 𝓀,sqrt_pos → 𝓂,log_div → 𝓎,log_pow → 𝓠,exp_add → 𝓡,exp_nat_mul → 𝓣,exp_one_gt_d9 → 𝓥,exp_pos → 𝓰,sqrt_le_sqrt → 𝓱,exp_le_exp → 𝓾,sum_le_exp_of_nonneg → 𝔆,add_one_le_exp → 𝔇,mul_self_sqrt → 𝔈,log_sqrt → 𝔍,sqrt_sq → 𝔕,exp_log → 𝔞,lt_log_iff_exp_lt → 𝔟,log_lt_iff_lt_exp → 𝔡,exp_one_lt_d9 → 𝔱,log_mul → 𝔸,sqrt_nonneg → 𝕁,sq_sqrt → 𝕍,sqrt_lt_sqrt → 𝕔,one_le_exp → 𝖇,log_zero → 𝖈,log_nonpos → 𝖉,exp_sum → 𝖊,exp_sub → 𝖋,continuousAt_log → 𝖌


namespace MO456377

open scoped BigOperators
open Finset Real

/-! ### Section 1: Elementary prime bounds from Mathlib Chebyshev -/

lemma sum_Ico_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ 𝒺 a b, (f (m + 1) - f m) = f b - f a := by
  induction b, hab using 𝕄 with
  | base => simp
  | succ k hk ih => rw [𝔛 hk, ih]; ring

lemma log_four_eq : 𝒜 4 = 2 * 𝒜 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, 𝓠]; ring

lemma log_four_lt : 𝒜 4 < 1.387 := by
  rw [log_four_eq]
  linarith [𝒦]

lemma log_le_sqrt (x : ℝ) (hx : 0 < x) : 𝒜 x ≤ 𝒝 x := by
  have hsq : 0 < 𝒝 x := 𝓂.mpr hx
  have h1 := 𝒷 (show 0 < 𝒝 x / 2 by positivity)
  rw [𝓎 hsq.ne' (by norm_num), 𝔍 hx.le] at h1
  linarith [𝒦]

lemma pi_le_four {x : ℝ} (hx : 1 < x) :
    (𝒢 ⌊x⌋₊ : ℝ) ≤ 4 * x / 𝒜 x := by
  have hlog : 0 < 𝒜 x := 𝒳 hx
  have h1 := Chebyshev.pi_le_log4_mul_div hx
  rw [𝔍 (by linarith)] at h1
  have h2 : 𝒜 4 * x / (𝒜 x / 2) = 2 * 𝒜 4 * x / 𝒜 x := by ring
  rw [h2] at h1
  have h3 : 𝒝 x ≤ x / 𝒜 x := by
    rw [le_div_iff₀ hlog]
    have h4 := log_le_sqrt x (by linarith)
    calc 𝒝 x * 𝒜 x ≤ 𝒝 x * 𝒝 x := by gcongr
      _ = x := 𝔈 (by linarith)
  have h4 : 2 * 𝒜 4 * x / 𝒜 x + x / 𝒜 x ≤ 4 * x / 𝒜 x := by
    have : 2 * 𝒜 4 + 1 ≤ 4 := by linarith [log_four_lt]
    calc 2 * 𝒜 4 * x / 𝒜 x + x / 𝒜 x
        = (2 * 𝒜 4 + 1) * (x / 𝒜 x) := by ring
      _ ≤ 4 * (x / 𝒜 x) := by gcongr
      _ = 4 * x / 𝒜 x := by ring
  linarith

lemma log_add_two_le {x : ℝ} (hx : 32 ≤ x) :
    𝒜 (x + 2) ≤ 3.55 + (x - 32) / 34 := by
  have h1 := 𝒷 (show 0 < (x + 2) / 34 by linarith)
  rw [𝓎 (by linarith) (by norm_num)] at h1
  have h34 : 𝒜 34 ≤ 3.55 := by
    have h17 := 𝒷 (show 0 < (17 : ℝ) / 16 by norm_num)
    rw [show (34 : ℝ) = 2 ^ (5 : ℕ) * (17 / 16) by norm_num, 𝔸 (by norm_num) (by norm_num), 𝓠]
    linarith [𝒦]
  linarith

lemma pi_ge_half_of_ge_32 {x : ℝ} (hx : 32 ≤ x) :
    (1 / 2 : ℝ) * x / 𝒜 x ≤ 𝒢 ⌊x⌋₊ := by
  have h1 := Chebyshev.pi_ge' (show 1 < x by linarith)
  have hlog : 0 < 𝒜 x := 𝒳 (by linarith)
  refine le_trans ?_ h1
  rw [div_le_div_iff_of_pos_right hlog]
  have h2 := log_add_two_le hx
  have h3 := 𝒽
  nlinarith

lemma pi_ge_half {x : ℝ} (hx : 5 ≤ x) :
    (1 / 2 : ℝ) * x / 𝒜 x ≤ 𝒢 ⌊x⌋₊ := by
  by_cases h32 : 32 ≤ x
  · exact pi_ge_half_of_ge_32 h32
  have h32' : x < 32 := not_le.mp h32
  have hlog_pos : 0 < 𝒜 x := 𝒳 (by linarith)
  rw [div_le_iff₀ hlog_pos]
  by_cases h7 : x < 7
  · have hm : 5 ≤ ⌊x⌋₊ := 𝓮 (by norm_num; linarith)
    have hpi : 3 ≤ 𝒢 ⌊x⌋₊ :=
      le_trans (by decide : 3 ≤ 𝒢 5) (𝓊 hm)
    have hlog : 2 * 𝒜 2 ≤ 𝒜 x := by
      rw [← log_four_eq]; exact 𝒪 (by norm_num) (by linarith)
    have hpiR : (3 : ℝ) ≤ 𝒢 ⌊x⌋₊ := by exact_mod_cast hpi
    have := 𝒽
    nlinarith
  have h7' : 7 ≤ x := not_lt.mp h7
  by_cases h11 : x < 11
  · have hm : 7 ≤ ⌊x⌋₊ := 𝓮 (by norm_num; linarith)
    have hpi : 4 ≤ 𝒢 ⌊x⌋₊ :=
      le_trans (by decide : 4 ≤ 𝒢 7) (𝓊 hm)
    have hlog : 2 * 𝒜 2 ≤ 𝒜 x := by
      rw [← log_four_eq]; exact 𝒪 (by norm_num) (by linarith)
    have hpiR : (4 : ℝ) ≤ 𝒢 ⌊x⌋₊ := by exact_mod_cast hpi
    have := 𝒽
    nlinarith
  have h11' : 11 ≤ x := not_lt.mp h11
  by_cases h17 : x < 17
  · have hm : 11 ≤ ⌊x⌋₊ := 𝓮 (by norm_num; linarith)
    have hpi : 5 ≤ 𝒢 ⌊x⌋₊ :=
      le_trans (by decide : 5 ≤ 𝒢 11) (𝓊 hm)
    have hlog : 3 * 𝒜 2 ≤ 𝒜 x := by
      calc 3 * 𝒜 2 = 𝒜 (2 ^ (3 : ℕ)) := by rw [𝓠]; ring
        _ ≤ 𝒜 x := 𝒪 (by norm_num) (by linarith)
    have hpiR : (5 : ℝ) ≤ 𝒢 ⌊x⌋₊ := by exact_mod_cast hpi
    have := 𝒽
    nlinarith
  have h17' : 17 ≤ x := not_lt.mp h17
  have hm : 17 ≤ ⌊x⌋₊ := 𝓮 (by norm_num; linarith)
  have hpi : 7 ≤ 𝒢 ⌊x⌋₊ :=
    le_trans (by decide : 7 ≤ 𝒢 17) (𝓊 hm)
  have hlog : 4 * 𝒜 2 ≤ 𝒜 x := by
    calc 4 * 𝒜 2 = 𝒜 (2 ^ (4 : ℕ)) := by rw [𝓠]; ring
      _ ≤ 𝒜 x := 𝒪 (by norm_num) (by linarith)
  have hpiR : (7 : ℝ) ≤ 𝒢 ⌊x⌋₊ := by exact_mod_cast hpi
  have := 𝒽
  nlinarith

lemma pi_nat_ge_half_succ {m : ℕ} (hm : 5 ≤ m) :
    (1 / 2 : ℝ) * (m + 1 : ℕ) / 𝒜 (m + 1 : ℕ) ≤ 𝒢 m := by
  have hmR : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hle : ∀ n : ℕ,
      (1 / 2 : ℝ) * (((m + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) / 𝒜 (((m + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) ≤ 𝒢 m := by
    intro n
    have hε0 : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
    have hε1 : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; push_cast; linarith
    have hx5 : 5 ≤ ((m + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
      have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      linarith
    have hfl : ⌊((m + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)⌋₊ = m := by
      have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [Nat.floor_eq_iff (by linarith)]
      constructor <;> linarith
    have h := pi_ge_half hx5
    rwa [hfl] at h
  have h0 : 𝔖 (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) 𝔔 (nhds 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : 𝔖 (fun n : ℕ => n + 1) 𝔔 𝔔 := 𝖅 1
    have h3 := h1.comp h2
    refine h3.congr fun n => ?_
    simp [Function.comp_apply, 𝓽]; ring
  have hsub : 𝔖 (fun n : ℕ => ((m + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))
      𝔔 (nhds ((m + 1 : ℕ) : ℝ)) := by
    simpa using tendsto_const_nhds.sub h0
  have hlog : 𝔖 (fun n : ℕ => 𝒜 (((m + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)))
      𝔔 (nhds (𝒜 (m + 1 : ℕ))) :=
    (𝖌 (by positivity)).tendsto.comp hsub
  have hlogne : 𝒜 (m + 1 : ℕ) ≠ 0 := by
    apply ne_of_gt; apply 𝒳; push_cast; linarith
  have htend : 𝔖 (fun n : ℕ =>
      (1 / 2 : ℝ) * (((m + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) / 𝒜 (((m + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)))
      𝔔 (nhds ((1 / 2 : ℝ) * (m + 1 : ℕ) / 𝒜 (m + 1 : ℕ))) :=
    (tendsto_const_nhds.mul hsub).div hlog hlogne
  exact le_of_tendsto htend (Filter.Eventually.of_forall hle)

lemma log_succ_sub_log_ge {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / (m + 1 : ℕ) ≤ 𝒜 (m + 1 : ℕ) - 𝒜 m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have h := 𝒷 (show 0 < (m                          : ℝ) / (m + 1 : ℕ) by positivity)
  rw [𝓎 hm0.ne' hm1.ne'] at h
  have hdiff : (m : ℝ) / (m + 1 : ℕ) - 1 = -(1 / (m + 1 : ℕ)) := by
    push_cast; field_simp; ring
  linarith

lemma log_log_succ_sub_ge {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) / ((m + 1 : ℕ) * 𝒜 (m + 1 : ℕ)) ≤ 𝒜 (𝒜 (m + 1 : ℕ)) - 𝒜 (𝒜 m) := by
  have hlm : 0 < 𝒜 (m : ℝ) := 𝒳 (by exact_mod_cast (show 1 < m by omega))
  have hlm1 : 0 < 𝒜 ((m + 1 : ℕ) : ℝ) := 𝒳 (by exact_mod_cast (show 1 < m + 1 by omega))
  have h1 := 𝒷 (show 0 < 𝒜 m / 𝒜 (m + 1 : ℕ) by positivity)
  rw [𝓎 hlm.ne' hlm1.ne'] at h1
  have h2 : (𝒜 (m + 1 : ℕ) - 𝒜 m) / 𝒜 (m + 1 : ℕ) ≤ 𝒜 (𝒜 (m + 1 : ℕ)) - 𝒜 (𝒜 m) := by
    have : 𝒜 m / 𝒜 (m + 1 : ℕ) - 1 =
        -((𝒜 (m + 1 : ℕ) - 𝒜 m) / 𝒜 (m + 1 : ℕ)) := by
      field_simp; ring
    linarith
  have h3 := log_succ_sub_log_ge (show 1 ≤ m by omega)
  calc (1 : ℝ) / ((m + 1 : ℕ) * 𝒜 (m + 1 : ℕ))
      = (1 / (m + 1 : ℕ)) / 𝒜 (m + 1 : ℕ) := by ring
    _ ≤ (𝒜 (m + 1        : ℕ) - 𝒜 m) / 𝒜 (m + 1 : ℕ) := by gcongr
    _ ≤ 𝒜 (𝒜 (m + 1               : ℕ)) - 𝒜 (𝒜 m) := h2

lemma theta_succ_sub_theta (m : ℕ) :
    Chebyshev.theta (m + 1 : ℕ) - Chebyshev.theta m =
      if (m + 1).Prime then 𝒜 (m + 1 : ℕ) else 0 := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, 𝕗]
  split_ifs with h
  · rw [𝒴 (𝕒 m)]; ring
  · ring

lemma sum_inv_primes_Ioc_le_nat {B X : ℕ} (hB : 2 ≤ B) (hBX : B < X) :
    ∑ p ∈ (𝒣 B X).filter 𝒥, (1 : ℝ) / p ≤ 𝒜 4 * (1 / 𝒜 (B + 1 : ℕ) + 𝒜 (𝒜 X / 𝒜 (B + 1 : ℕ))) := by
  let g : ℕ → ℝ := fun m => 1 / ((m : ℝ) * 𝒜 m)
  have hrew : ∑ p ∈ (𝒣 B X).filter 𝒥, (1 : ℝ) / p =
      ∑ m ∈ 𝒺 B X, (Chebyshev.theta (m + 1 : ℕ) - Chebyshev.theta m) * g (m + 1) := by
    rw [𝓛]
    refine 𝓦 (fun p _ => p - 1) ?_ ?_ ?_ ?_
    · intro p hp; simp only [𝒩, 𝓒] at hp ⊢; omega
    · intro p₁ hp₁ p₂ hp₂ h; simp only [𝒩] at hp₁ hp₂; omega
    · intro m hm; simp only [𝓒] at hm
      exact ⟨m + 1, by simp only [𝒩]; omega, by omega⟩
    · intro p hp
      simp only [𝒩] at hp
      have hp1 : p - 1 + 1 = p := by omega
      rw [theta_succ_sub_theta (p - 1)]
      simp only [hp1, g]
      split_ifs with hpr
      · have hppos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
        have hlogne : 𝒜 p ≠ 0 :=
          ne_of_gt (𝒳 (by exact_mod_cast (show 1 < p by omega)))
        field_simp
      · ring
  rw [hrew]
  have hsbp : ∑ m ∈ 𝒺 B X, (Chebyshev.theta (m + 1 : ℕ) - Chebyshev.theta m) * g (m + 1) =
      Chebyshev.theta X * g X - Chebyshev.theta B * g (B + 1) +
        ∑ m ∈ 𝒺 (B + 1) X, Chebyshev.theta m * (g m - g (m + 1)) := by
    have hsplit : ∑ m ∈ 𝒺 B X,
        (Chebyshev.theta (m + 1 : ℕ) - Chebyshev.theta m) * g (m + 1) =
        ∑ m ∈ 𝒺 B X, Chebyshev.theta (m + 1 : ℕ) * g (m + 1) -
        ∑ m ∈ 𝒺 B X, Chebyshev.theta m * g (m + 1) := by
      rw [← 𝓬]; congr 1; ext m; ring
    rw [hsplit]
    have h1 : ∑ m ∈ 𝒺 B X, Chebyshev.theta (m + 1 : ℕ) * g (m + 1) =
        ∑ m ∈ 𝒺 (B + 1) X, Chebyshev.theta m * g m + Chebyshev.theta X * g X := by
      have hshift : ∑ m ∈ 𝒺 B X, Chebyshev.theta (m + 1 : ℕ) * g (m + 1) =
          ∑ m ∈ 𝒺 (B + 1) (X + 1), Chebyshev.theta m * g m := by
        refine 𝓦 (fun m _ => m + 1) ?_ ?_ ?_ ?_
        · intro m hm; simp only [𝓒] at hm ⊢; omega
        · intro a _ b _ h; omega
        · intro m hm; simp only [𝓒] at hm
          exact ⟨m - 1, by simp only [𝓒]; omega, by omega⟩
        · intro m _; rfl
      rw [hshift, 𝔛 (by omega)]
    have h2 : ∑ m ∈ 𝒺 B X, Chebyshev.theta m * g (m + 1) =
        Chebyshev.theta B * g (B + 1) +
        ∑ m ∈ 𝒺 (B + 1) X, Chebyshev.theta m * g (m + 1) := by
      exact 𝕯 hBX (fun m => Chebyshev.theta m * g (m + 1))
    rw [h1, h2]
    have h3 : ∑ m ∈ 𝒺 (B + 1) X, Chebyshev.theta m * (g m - g (m + 1)) =
        ∑ m ∈ 𝒺 (B + 1) X, Chebyshev.theta m * g m -
        ∑ m ∈ 𝒺 (B + 1) X, Chebyshev.theta m * g (m + 1) := by
      rw [← 𝓬]; congr 1; ext m; ring
    linarith
  rw [hsbp]
  have hthB : 0 ≤ Chebyshev.theta B * g (B + 1) := by
    have h1 := Chebyshev.theta_nonneg (B : ℝ)
    have h2 : 0 ≤ g (B + 1) := by
      dsimp only [g]
      have : 0 < 𝒜 ((B + 1 : ℕ) : ℝ) := 𝒳 (by exact_mod_cast (by omega : 1 < B + 1))
      positivity
    exact mul_nonneg h1 h2
  have hthX : Chebyshev.theta X * g X ≤ 𝒜 4 / 𝒜 X := by
    have h1 := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ X by positivity)
    have h2 : 0 ≤ g X := by
      dsimp only [g]
      have : 0 < 𝒜 (X : ℝ) := 𝒳 (by exact_mod_cast (by omega : 1 < X))
      positivity
    calc Chebyshev.theta X * g X ≤ (𝒜 4 * X) * g X := by gcongr
      _ = 𝒜 4 / 𝒜 X := by
          dsimp only [g]
          have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
          field_simp
  have hlog4nn : 0 ≤ 𝒜 4 := 𝓀 (by norm_num)
  have hsum : ∑ m ∈ 𝒺 (B + 1) X, Chebyshev.theta m * (g m - g (m + 1)) ≤ 𝒜 4 * ((1 / 𝒜 (B + 1 : ℕ) - 1 / 𝒜 X) +
        (𝒜 (𝒜 X) - 𝒜 (𝒜 (B + 1 : ℕ)))) := by
    calc ∑ m ∈ 𝒺 (B + 1) X, Chebyshev.theta m * (g m - g (m + 1))
        ≤ ∑ m ∈ 𝒺 (B + 1) X, (𝒜 4 * m) * (g m - g (m + 1)) := by
          refine 𝒶 fun m hm => ?_
          simp only [𝓒] at hm
          have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
          have hg : g (m + 1) ≤ g m := by
            dsimp only [g]
            have hlm : 0 < 𝒜 (m : ℝ) := 𝒳 (by exact_mod_cast (by omega : 1 < m))
            have hlm1 : 𝒜 (m : ℝ) ≤ 𝒜 ((m + 1 : ℕ) : ℝ) := 𝒪 hmpos (by exact_mod_cast (by omega : m ≤ m + 1))
            have hmle : (m : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (by omega : m ≤ m + 1)
            have hprod : (m : ℝ) * 𝒜 m ≤ (m + 1 : ℕ) * 𝒜 (m + 1 : ℕ) :=
              mul_le_mul hmle hlm1 hlm.le (by positivity)
            exact one_div_le_one_div_of_le (mul_pos hmpos hlm) hprod
          have hth := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ m by positivity)
          exact mul_le_mul_of_nonneg_right hth (sub_nonneg.mpr hg)
      _ = 𝒜 4 * ∑ m ∈ 𝒺 (B + 1) X,
            ((1 / 𝒜 m - 1 / 𝒜 (m + 1 : ℕ)) +
             1 / ((m + 1 : ℕ) * 𝒜 (m + 1 : ℕ))) := by
          rw [𝓉]
          refine 𝒻 rfl fun m hm => ?_
          simp only [𝓒] at hm
          dsimp only [g]
          have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hlm : 𝒜 (m : ℝ) ≠ 0 :=
            ne_of_gt (𝒳 (by exact_mod_cast (by omega            : 1 < m)))
          have hlm1 : 𝒜 ((m + 1 : ℕ) : ℝ) ≠ 0 :=
            ne_of_gt (𝒳 (by exact_mod_cast (by omega : 1 < m + 1)))
          push_cast
          field_simp
          ring
      _ ≤ 𝒜 4 * ∑ m ∈ 𝒺 (B + 1) X,
            ((1 / 𝒜 m - 1 / 𝒜 (m + 1 : ℕ)) +
             (𝒜 (𝒜 (m + 1 : ℕ)) - 𝒜 (𝒜 m))) := by
          refine mul_le_mul_of_nonneg_left (𝒶 fun m hm => ?_) hlog4nn
          simp only [𝓒] at hm
          linarith [log_log_succ_sub_ge (by omega : 2 ≤ m)]
      _ = 𝒜 4 * ((1 / 𝒜 (B + 1 : ℕ) - 1 / 𝒜 X) +
            (𝒜 (𝒜 X) - 𝒜 (𝒜 (B + 1 : ℕ)))) := by
          rw [𝕰]
          have ht1 : ∑ m ∈ 𝒺 (B + 1) X, (1 / 𝒜 (m : ℝ) - 1 / 𝒜 (m + 1 : ℕ)) =
              1 / 𝒜 (B + 1 : ℕ) - 1 / 𝒜 X := by
            have h := sum_Ico_telescope (fun m => -(1 / 𝒜 (m : ℝ))) (show B + 1 ≤ X by omega)
            have hEq : ∑ m ∈ 𝒺 (B + 1) X, (1 / 𝒜 (m : ℝ) - 1 / 𝒜 (m + 1 : ℕ)) =
                ∑ m ∈ 𝒺 (B + 1) X, (-(1 / 𝒜 (m + 1 : ℕ)) - -(1 / 𝒜 (m : ℝ))) := by
              congr 1; ext m; ring
            rw [hEq, h]; ring
          have ht2 : ∑ m ∈ 𝒺 (B + 1) X,
              (𝒜 (𝒜 (m + 1 : ℕ)) - 𝒜 (𝒜 (m : ℝ))) = 𝒜 (𝒜 X) - 𝒜 (𝒜 (B + 1 : ℕ)) :=
            sum_Ico_telescope (fun m => 𝒜 (𝒜 (m : ℝ))) (show B + 1 ≤ X by omega)
          rw [ht1, ht2]
  have hlogdiv : 𝒜 (𝒜 X / 𝒜 (B + 1 : ℕ)) = 𝒜 (𝒜 X) - 𝒜 (𝒜 (B + 1 : ℕ)) := 𝓎 (ne_of_gt (𝒳 (by exact_mod_cast (by omega : 1 < X))))
      (ne_of_gt (𝒳 (by exact_mod_cast (by omega : 1 < B + 1))))
  rw [hlogdiv]
  have hcancel : 𝒜 4 / 𝒜 X + 𝒜 4 * ((1 / 𝒜 (B + 1 : ℕ) - 1 / 𝒜 X) +
        (𝒜 (𝒜 X) - 𝒜 (𝒜 (B + 1 : ℕ)))) = 𝒜 4 * (1 / 𝒜 (B + 1 : ℕ) +
        (𝒜 (𝒜 X) - 𝒜 (𝒜 (B + 1 : ℕ)))) := by ring
  linarith

lemma sum_inv_primes_Ioc_le {B : ℕ} {x : ℝ} (hB : 2 ≤ B) (hBx : (B : ℝ) < x) :
    ∑ p ∈ (𝒣 B ⌊x⌋₊).filter 𝒥, (1 : ℝ) / p ≤ 𝒜 4 * (1 / 𝒜 B + 𝒜 (𝒜 x / 𝒜 B)) := by
  have hlog4nn : 0 ≤ 𝒜 4 := 𝓀 (by norm_num)
  have hlogB : 0 < 𝒜 (B : ℝ) := 𝒳 (by exact_mod_cast (by omega : 1 < B))
  by_cases hfl : B < ⌊x⌋₊
  · have h1 := sum_inv_primes_Ioc_le_nat hB hfl
    have hlogB1 : 𝒜 (B : ℝ) ≤ 𝒜 (B + 1 : ℕ) := 𝒪 (by exact_mod_cast (show 0 < B by omega))
        (by exact_mod_cast (by omega : B ≤ B + 1))
    have hlogXpos : 0 < 𝒜 (⌊x⌋₊ : ℝ) := 𝒳 (by exact_mod_cast (by omega : 1 < ⌊x⌋₊))
    have hlogX : 𝒜 (⌊x⌋₊ : ℝ) ≤ 𝒜 x := 𝒪 (by exact_mod_cast (by omega : 0 < ⌊x⌋₊)) (𝓨 (by linarith))
    have hdiv : 𝒜 (⌊x⌋₊ : ℝ) / 𝒜 (B + 1 : ℕ) ≤ 𝒜 x / 𝒜 B :=
      div_le_div₀ (le_trans hlogXpos.le hlogX) hlogX hlogB hlogB1
    have hdivpos : 0 < 𝒜 (⌊x⌋₊ : ℝ) / 𝒜 (B + 1 : ℕ) :=
      div_pos hlogXpos (lt_of_lt_of_le hlogB hlogB1)
    have h1' : 1 / 𝒜 (B + 1 : ℕ) ≤ 1 / 𝒜 B :=
      one_div_le_one_div_of_le hlogB hlogB1
    have h2' : 𝒜 (𝒜 (⌊x⌋₊ : ℝ) / 𝒜 (B + 1 : ℕ)) ≤ 𝒜 (𝒜 x / 𝒜 B) := 𝒪 hdivpos hdiv
    refine le_trans h1 (mul_le_mul_of_nonneg_left (add_le_add h1' h2') hlog4nn)
  · have hemp : (𝒣 B ⌊x⌋₊).filter 𝒥 = ∅ := by
      rw [𝕾]
      intro p hp; simp only [𝒩] at hp; omega
    rw [hemp, 𝔌]
    have hlogx : 𝒜 (B : ℝ) ≤ 𝒜 x := 𝒪 (by exact_mod_cast (show 0 < B by omega)) hBx.le
    have h1 : 1 ≤ 𝒜 x / 𝒜 B := (one_le_div hlogB).mpr hlogx
    have h2 : 0 ≤ 𝒜 (𝒜 x / 𝒜 B) := 𝓀 h1
    positivity

lemma sum_deficit_Ioo_le {B : ℕ} {x : ℝ} (hB : 2 ≤ B) (hBx : (B : ℝ) < x) :
    ∑ q ∈ (𝒣 B ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x),
        ((1 : ℝ) / q - 1 / x) ≤ 𝒜 4 * (x / B - 1) / 𝒜 B := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hxpos : 0 < x := by linarith
  have hlogB : 0 < 𝒜 (B : ℝ) := 𝒳 (by exact_mod_cast (by omega : 1 < B))
  have hstep1 : ∑ q ∈ (𝒣 B ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x),
        ((1 : ℝ) / q - 1 / x) ≤
      ∑ q ∈ (𝒣 B ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x),
        ((x / B - 1) / (x * 𝒜 B)) * 𝒜 q := by
    refine 𝒶 fun q hq => ?_
    simp only [𝒠, 𝒩] at hq
    have hqB : (B : ℝ) < q := by exact_mod_cast hq.1.1
    have hlogq : 𝒜 (B : ℝ) ≤ 𝒜 q := 𝒪 hBpos hqB.le
    have h1 : (1 : ℝ) / q - 1 / x ≤ 1 / B - 1 / x := by
      gcongr
    have h2 : (1 : ℝ) / B - 1 / x = (x / B - 1) / x := by field_simp
    have hcoeff : 0 ≤ (x / B - 1) / (x * 𝒜 B) :=
      div_nonneg (sub_nonneg.mpr ((one_le_div hBpos).mpr hBx.le)) (by positivity)
    calc (1 : ℝ) / q - 1 / x ≤ (x / B - 1) / x := by linarith
      _ = ((x / B - 1) / (x * 𝒜 B)) * 𝒜 B := by field_simp
      _ ≤ ((x / B - 1) / (x * 𝒜 B)) * 𝒜 q :=
          mul_le_mul_of_nonneg_left hlogq hcoeff
  refine le_trans hstep1 ?_
  rw [← 𝓉]
  have hsub : (𝒣 B ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x) ⊆
      𝒰 ⌊x⌋₊ := by
    intro q hq
    simp only [𝒠, 𝒩, 𝒯] at hq ⊢
    exact ⟨hq.1.2, hq.2.1⟩
  have hth : ∑ q ∈ (𝒣 B ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x), 𝒜 q ≤
      Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_theta_coe_floor, Chebyshev.theta_eq_sum_primesLE_log]
    exact 𝒨 hsub fun p hp _ => 𝓀 (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
  have hthle := Chebyshev.theta_le_log4_mul_x hxpos.le
  have hcoeff : 0 ≤ (x / B - 1) / (x * 𝒜 B) :=
    div_nonneg (sub_nonneg.mpr ((one_le_div hBpos).mpr hBx.le)) (by positivity)
  calc ((x / B - 1) / (x * 𝒜 B)) *
        ∑ q ∈ (𝒣 B ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x), 𝒜 q
      ≤ ((x / B - 1) / (x * 𝒜 B)) * (𝒜 4 * x) :=
        mul_le_mul_of_nonneg_left (hth.trans hthle) hcoeff
    _ = 𝒜 4 * (x / B - 1) / 𝒜 B := by field_simp

lemma sum_log_div_primesBelow_eq {a : ℕ} (ha : 3 ≤ a) :
    ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p) =
      ∑ m ∈ 𝒺 2 a, (𝒢 m : ℝ) * (𝒜 (m + 1 : ℕ) - 𝒜 m) := by
  have h1 : ∀ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p) = ∑ m ∈ 𝒺 p a, (𝒜 (m + 1 : ℕ) - 𝒜 m) := by
    intro p hp
    have hpa : p < a := 𝓘 hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (𝒧 hp).pos
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    rw [𝓎 ha0.ne' hp0.ne']
    exact (sum_Ico_telescope (fun m => 𝒜 (m : ℝ)) hpa.le).symm
  rw [𝒻 rfl h1]
  trans ∑ p ∈ 𝒞 a, ∑ m ∈ 𝒺 2 a,
      if p ≤ m then (𝒜 (m + 1 : ℕ) - 𝒜 m) else 0
  · refine 𝒻 rfl fun p hp => ?_
    have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesBelow hp
    have hpa : p < a := 𝓘 hp
    rw [← 𝓛]
    congr 1; ext m; simp only [𝒠, 𝓒]; omega
  rw [𝕃]
  refine 𝒻 rfl fun m hm => ?_
  simp only [𝓒] at hm
  rw [← 𝓛, 𝓵, nsmul_eq_mul]
  congr 1
  have hfilt : (𝒞 a).filter (fun p => p ≤ m) = 𝒰 m := by
    ext p; simp only [𝒠, 𝒿, 𝒯]
    constructor
    · rintro ⟨⟨_, hpr⟩, hpm⟩; exact ⟨hpm, hpr⟩
    · rintro ⟨hpm, hpr⟩; exact ⟨⟨lt_of_le_of_lt hpm hm.2, hpr⟩, hpm⟩
  rw [hfilt, 𝒸]

lemma log_succ_sub_log_ge_two_div {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) / (2 * m + 1 : ℕ) ≤ 𝒜 (m + 1 : ℕ) - 𝒜 m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  let u : ℝ := 1 / (2 * m + 1 : ℕ)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by
    dsimp only [u]; rw [div_lt_one (by positivity)]; push_cast; linarith
  have hrat : ((m + 1 : ℕ) : ℝ) / m = (1 + u) / (1 - u) := by
    dsimp only [u]; push_cast
    have h2m : (2 : ℝ) * m + 1 ≠ 0 := by positivity
    have h1u : 1 - 1 / (2 * (m : ℝ) + 1) ≠ 0 := by
      have : 1 - 1 / (2 * (m : ℝ) + 1) = (2 * m) / (2 * m + 1) := by field_simp; ring
      rw [this]; positivity
    field_simp; ring
  have hmono : MonotoneOn (fun t : ℝ => 𝒜 (1 + t) - 𝒜 (1 - t) - 2 * t) (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro t ht
      have h1 : 1 + t ≠ 0 := by linarith [ht.1]
      have h2 : 1 - t ≠ 0 := by linarith [ht.2]
      exact (((continuousAt_const.add continuousAt_id).log h1).sub
        ((continuousAt_const.sub continuousAt_id).log h2)).sub
        (continuousAt_const.mul continuousAt_id) |>.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have h1 : 1 + t ≠ 0 := by linarith [ht.1]
      have h2 : 1 - t ≠ 0 := by linarith [ht.2]
      exact ((((hasDerivAt_id t).const_add 1).log h1).sub
        (((hasDerivAt_id t).const_sub 1).log h2)).sub
        ((hasDerivAt_id t).const_mul 2) |>.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ => 𝒜 (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log h1.ne'
      have hd2 : HasDerivAt (fun s : ℝ => 𝒜 (1 - s)) ((-1) / (1 - t)) t := by
        simpa using ((hasDerivAt_id t).const_sub 1).log h2.ne'
      have hd3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      have hd : HasDerivAt (fun s : ℝ => 𝒜 (1 + s) - 𝒜 (1 - s) - 2 * s)
          (1 / (1 + t) - (-1) / (1 - t) - 2) t := (hd1.sub hd2).sub hd3
      rw [hd.deriv]
      have hcalc : 1 / (1 + t) - (-1) / (1 - t) - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
        field_simp; ring
      rw [hcalc]
      positivity
  have h0 : (0 : ℝ) ≤ 𝒜 (1 + u) - 𝒜 (1 - u) - 2 * u := by
    have := hmono (Set.left_mem_Ico.mpr zero_lt_one) ⟨hu0, hu1⟩ hu0
    simpa using this
  have hlog : 𝒜 ((m + 1 : ℕ) : ℝ) - 𝒜 m = 𝒜 (1 + u) - 𝒜 (1 - u) := by
    rw [← 𝓎 hm1.ne' hm0.ne', hrat, 𝓎 (by linarith) (by linarith)]
  rw [hlog]
  have h2u : (2 : ℝ) * u = 2 / (2 * m + 1 : ℕ) := by dsimp only [u]; ring
  linarith

lemma sum_log_div_primesBelow_ge_rat {a : ℕ} (ha : 3 ≤ a) :
    ∑ m ∈ 𝒺 2 a, (2 : ℝ) * (𝒢 m : ℝ) / (2 * m + 1 : ℕ) ≤
      ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p) := by
  rw [sum_log_div_primesBelow_eq ha]
  refine 𝒶 fun m hm => ?_
  simp only [𝓒] at hm
  have h := log_succ_sub_log_ge_two_div (by omega : 1 ≤ m)
  calc (2 : ℝ) * (𝒢 m : ℝ) / (2 * m + 1 : ℕ)
      = (𝒢 m : ℝ) * (2 / (2 * m + 1 : ℕ)) := by ring
    _ ≤ (𝒢 m                 : ℝ) * (𝒜 (m + 1 : ℕ) - 𝒜 m) := by gcongr

lemma g_ge_one_ninth {a : ℕ} (ha : 46 ≤ a) :
    (1 / 9 : ℝ) * (𝒞 a).card ≤
      ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p) := by
  rw [sum_log_div_primesBelow_eq (by omega)]
  have hsub : 𝒺 5 a ⊆ 𝒺 2 a := 𝖃 (by omega)
  have hge1 : ∑ m ∈ 𝒺 5 a,
        (𝒢 m : ℝ) * (𝒜 (m + 1 : ℕ) - 𝒜 m) ≤
      ∑ m ∈ 𝒺 2 a,
        (𝒢 m : ℝ) * (𝒜 (m + 1 : ℕ) - 𝒜 m) := by
    refine 𝒨 hsub fun m hm _ => ?_
    simp only [𝓒] at hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have h1 : 0 ≤ 𝒜 (m + 1 : ℕ) - 𝒜 m :=
      sub_nonneg.mpr (𝒪 hmpos (by exact_mod_cast (by omega : m ≤ m + 1)))
    positivity
  have hlogA : 0 < 𝒜 (a : ℝ) := 𝒳 (by exact_mod_cast (by omega : 1 < a))
  have hge2 : ((a - 5 : ℕ) : ℝ) / (2 * 𝒜 a) ≤
      ∑ m ∈ 𝒺 5 a,
        (𝒢 m : ℝ) * (𝒜 (m + 1 : ℕ) - 𝒜 m) := by
    calc ((a - 5 : ℕ) : ℝ) / (2 * 𝒜 a)
        = ∑ _m ∈ 𝒺 5 a, (1 : ℝ) / (2 * 𝒜 a) := by
          rw [𝓵, Nat.card_Ico, nsmul_eq_mul]; ring
      _ ≤ ∑ m ∈ 𝒺 5 a,
            (𝒢 m : ℝ) * (𝒜 (m + 1 : ℕ) - 𝒜 m) := by
          refine 𝒶 fun m hm => ?_
          simp only [𝓒] at hm
          have h1 := pi_nat_ge_half_succ hm.1
          have h2 := log_succ_sub_log_ge (by omega : 1 ≤ m)
          have hlm1 : 0 < 𝒜 ((m + 1 : ℕ) : ℝ) := 𝒳 (by exact_mod_cast (by omega : 1 < m + 1))
          have hlmA : 𝒜 ((m + 1 : ℕ) : ℝ) ≤ 𝒜 a := 𝒪 (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ a))
          have h3 : (1 : ℝ) / (2 * 𝒜 a) ≤ 1 / (2 * 𝒜 (m + 1 : ℕ)) := by
            gcongr
          have h4 : (1 : ℝ) / (2 * 𝒜 (m + 1 : ℕ)) =
              ((1 / 2 : ℝ) * (m + 1 : ℕ) / 𝒜 (m + 1 : ℕ)) * (1 / (m + 1 : ℕ)) := by
            have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
          calc (1 : ℝ) / (2 * 𝒜 a)
              ≤ ((1 / 2 : ℝ) * (m + 1 : ℕ) / 𝒜 (m + 1 : ℕ)) * (1 / (m + 1 : ℕ)) := by linarith
            _ ≤ (𝒢 m                 : ℝ) * (𝒜 (m + 1 : ℕ) - 𝒜 m) := by
                exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hpi : ((𝒞 a).card : ℝ) ≤ 4 * (a : ℝ) / 𝒜 a := by
    rw [𝔳, 𝒸]
    have hle : 𝒢 (a - 1) ≤ 𝒢 ⌊(a : ℝ)⌋₊ := by
      apply 𝓊
      rw [Nat.floor_natCast]; omega
    exact le_trans (by exact_mod_cast hle) (pi_le_four (by exact_mod_cast (by omega : 1 < a)))
  have hfin : (1 / 9 : ℝ) * (4 * (a : ℝ) / 𝒜 a) ≤ ((a - 5 : ℕ) : ℝ) / (2 * 𝒜 a) := by
    have haR : (46 : ℝ) ≤ a := by exact_mod_cast ha
    have hsubR : ((a - 5 : ℕ) : ℝ) = (a : ℝ) - 5 := by rw [𝓼 (by omega)]; norm_num
    rw [hsubR, show (1 / 9 : ℝ) * (4 * (a : ℝ) / 𝒜 a) = (4 * a) / (9 * 𝒜 a) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc (1 / 9 : ℝ) * (𝒞 a).card
      ≤ (1 / 9 : ℝ) * (4 * (a : ℝ) / 𝒜 a) := by gcongr
    _ ≤ ((a - 5 : ℕ) : ℝ) / (2 * 𝒜 a) := hfin
    _ ≤ ∑ m ∈ 𝒺 5 a,
          (𝒢 m : ℝ) * (𝒜 (m + 1 : ℕ) - 𝒜 m) := hge2
    _ ≤ ∑ m ∈ 𝒺 2 a,
          (𝒢 m : ℝ) * (𝒜 (m + 1 : ℕ) - 𝒜 m) := hge1

/-! ### Section 2: Combinatorics of `A k n`, `smallHalf`, and Fiber Decompositions -/

def smallHalf (k N : ℕ) : ℕ :=
  ((N.primeFactors.sort (· ≤ ·)).take k).prod

def largeHalf (k N : ℕ) : ℕ :=
  ((N.primeFactors.sort (· ≤ ·)).drop k).prod

lemma prod_pos_of_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : 0 < ∏ p ∈ S, p := 𝕳 fun p hp => (hS p hp).pos

lemma primeFactors_prod_of_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using 𝕓 with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (𝓗 p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (𝔘 hq)
    rw [𝓺 hps, Nat.primeFactors_mul hp.ne_zero (prod_pos_of_primes hs).ne',
      hp.primeFactors, ih hs]
    rfl

lemma squarefree_prod_of_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using 𝕓 with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (𝓗 p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (𝔘 hq)
    rw [𝓺 hps, Nat.squarefree_mul_iff]
    refine ⟨?_, hp.squarefree, ih hs⟩
    rw [𝕥 hp]
    intro hdvd
    have hmem : p ∈ (∏ q ∈ s, q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hdvd, (prod_pos_of_primes hs).ne'⟩
    rw [primeFactors_prod_of_primes hs] at hmem
    exact hps hmem

lemma list_prod_eq_toFinset_prod {l : List ℕ} (hnd : l.Nodup) :
    l.prod = ∏ p ∈ l.toFinset, p := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [𝓔] at hnd
    rw [𝔪, 𝓙, 𝓺 (by simp [hnd.1]), ih hnd.2]

lemma sort_prod_eq_finset_prod (S : Finset ℕ) :
    (S.sort (· ≤ ·)).prod = ∏ p ∈ S, p := by
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  rw [list_prod_eq_toFinset_prod hnd]
  congr 1
  ext x
  simp

lemma list_prod_lt_of_pairwise {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (hne : 0 < l₁.length)
    (hpos : ∀ x ∈ l₁, 0 < x)
    (hlt : ∀ i (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i] < l₂[i]) :
    l₁.prod < l₂.prod := by
  induction l₁ generalizing l₂ with
  | nil => simp at hne
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b t₂ =>
      simp only [𝖞, Nat.succ.injEq] at hlen
      simp only [𝔪]
      have hab : a < b := hlt 0 (by simp) (by simp)
      have ha : 0 < a := hpos a (by simp)
      have hb : 0 < b := lt_trans ha hab
      cases t₁ with
      | nil =>
        cases t₂ with
        | nil => simpa using hab
        | cons _ _ => simp at hlen
      | cons c r₁ =>
        have htlt : (c :: r₁).prod < t₂.prod := by
          apply ih hlen (by simp)
          · intro x hx; exact hpos x (𝔑 a hx)
          · intro i h1 h2
            simpa using hlt (i + 1) (𝕘 h1) (𝕘 h2)
        have hpos2 : 0 < (c :: r₁).prod := 𝖒 fun x hx => hpos x (𝔑 a hx)
        exact mul_lt_mul hab (le_of_lt htlt) hpos2 (le_of_lt hb)

lemma smallHalf_mul_largeHalf {N : ℕ} (hsq : Squarefree N) (k : ℕ) :
    smallHalf k N * largeHalf k N = N := by
  dsimp only [smallHalf, largeHalf]
  rw [← 𝕂, 𝔥, sort_prod_eq_finset_prod]
  exact 𝒱 hsq

lemma smallHalf_spec {k n N : ℕ} (hk : 1 ≤ k) (hN : N ∈ OMA.S_mo_456377.A k n) :
    smallHalf k N ∣ N ∧ (smallHalf k N).primeFactors.card = k ∧
      smallHalf k N < N / smallHalf k N ∧ smallHalf k N * largeHalf k N = N := by
  simp only [OMA.S_mo_456377.A, 𝒠, 𝒾] at hN
  rcases hN with ⟨⟨hN1, _⟩, hsq, hcard⟩
  have hmul : smallHalf k N * largeHalf k N = N := smallHalf_mul_largeHalf hsq k
  set L := N.primeFactors.sort (· ≤ ·)
  have hLlen : L.length = 2 * k := by
    rw [𝓏, hcard]
  have hLnd : L.Nodup := N.primeFactors.sort_nodup (· ≤ ·)
  have hLsorted : L.Pairwise (· ≤ ·) := N.primeFactors.pairwise_sort (· ≤ ·)
  have hLstrict : L.Pairwise (· < ·) := by
    refine 𝔵 ?_ (hLsorted.and hLnd)
    intro a b _ _ ⟨hle, hne⟩; exact lt_of_le_of_ne hle hne
  have hLprime : ∀ p ∈ L, p.Prime := fun p hp => 𝒵 ((𝓍 (· ≤ ·)).mp hp)
  have htake_nd : (L.take k).Nodup := hLnd.take
  have htake_pr : ∀ p ∈ (L.take k).toFinset, p.Prime := fun p hp =>
    hLprime p (𝔂 (𝒹.mp hp))
  have hPeq : smallHalf k N = ∏ p ∈ (L.take k).toFinset, p := by
    dsimp only [smallHalf]
    exact list_prod_eq_toFinset_prod htake_nd
  have hPpos : 0 < smallHalf k N := by
    rw [hPeq]; exact prod_pos_of_primes htake_pr
  have hPcard : (smallHalf k N).primeFactors.card = k := by
    rw [hPeq, primeFactors_prod_of_primes htake_pr, 𝓭 htake_nd, 𝓷, hLlen]
    omega
  have hdiv : N / smallHalf k N = largeHalf k N := by
    calc N / smallHalf k N = (smallHalf k N * largeHalf k N) / smallHalf k N := by rw [hmul]
      _ = largeHalf k N := Nat.mul_div_cancel_left _ hPpos
  have hlt : smallHalf k N < largeHalf k N := by
    dsimp only [smallHalf, largeHalf]
    apply list_prod_lt_of_pairwise
    · rw [𝓷, 𝔝, hLlen]; omega
    · rw [𝓷, hLlen]; omega
    · intro x hx; exact (hLprime x (𝔂 hx)).pos
    · intro i h1 h2
      have hik : i < k := by rw [𝓷, hLlen] at h1; omega
      have h1' : i < L.length := by omega
      have h2' : k + i < L.length := by omega
      rw [Ā, Ă]
      exact (𝖖.mp hLstrict) i (k + i) h1' h2' (by omega)
  refine ⟨⟨largeHalf k N, hmul.symm⟩, hPcard, ?_, hmul⟩
  rw [hdiv]; exact hlt

lemma sort_union_primes {S₁ S₂ : Finset ℕ}
    (hsep : ∀ p ∈ S₁, ∀ q ∈ S₂, p < q) :
    (S₁ ∪ S₂).sort (· ≤ ·) = S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·) := by
  have hdisj : Disjoint S₁ S₂ := 𝓓.mpr fun p hp1 hp2 =>
    lt_irrefl p (hsep p hp1 p hp2)
  have hsorted : (S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·)).Pairwise (· ≤ ·) := by
    rw [𝔐]
    refine ⟨S₁.pairwise_sort (· ≤ ·), S₂.pairwise_sort (· ≤ ·), fun a ha b hb => ?_⟩
    exact le_of_lt (hsep a ((𝓍 (· ≤ ·)).mp ha) b ((𝓍 (· ≤ ·)).mp hb))
  have hnd : (S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·)).Nodup := by
    rw [𝖘]
    refine ⟨S₁.sort_nodup (· ≤ ·), S₂.sort_nodup (· ≤ ·), fun a ha b hb h => ?_⟩
    subst h
    exact lt_irrefl a (hsep a ((𝓍 (· ≤ ·)).mp ha) a ((𝓍 (· ≤ ·)).mp hb))
  have hmem : ∀ x, x ∈ S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·) ↔ x ∈ (S₁ ∪ S₂).sort (· ≤ ·) := by
    intro x
    simp [𝓍, 𝖜, 𝓖]
  have hperm : Ď ((S₁ ∪ S₂).sort (· ≤ ·)) (S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·)) :=
    (𝖔 ((S₁ ∪ S₂).sort_nodup (· ≤ ·)) hnd).mpr fun x => (hmem x).symm
  exact hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) ((S₁ ∪ S₂).pairwise_sort (· ≤ ·)) hsorted

-- Bijection for k = 1
def pairs1 (n : ℕ) : Finset (ℕ × ℕ) :=
  ((𝒰 n) ×ˢ (𝒰 n)).filter fun pq => pq.1 < pq.2 ∧ pq.1 * pq.2 ≤ n

lemma sum_A_one_eq (n : ℕ) :
    ∑ N ∈ OMA.S_mo_456377.A 1 n, ((1 : ℝ) / N - 1 / (𝒝 n * smallHalf 1 N)) =
      ∑ pq ∈ pairs1 n, (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ) - 1 / 𝒝 n) := by
  symm
  refine 𝓦 (fun pq _ => pq.1 * pq.2) ?_ ?_ ?_ ?_
  · intro pq hpq
    simp only [pairs1, 𝒠, 𝒲, 𝒯] at hpq
    rcases hpq with ⟨⟨⟨_, hp⟩, ⟨_, hq⟩⟩, hlt, hmul⟩
    have hS : ∀ r ∈ ({pq.1, pq.2} : Finset ℕ), r.Prime := by
      intro r hr; simp only [𝓁, 𝒬] at hr
      rcases hr with rfl | rfl <;> assumption
    have hprod : ∏ r ∈ ({pq.1, pq.2} : Finset ℕ), r = pq.1 * pq.2 := by
      rw [𝔚 hlt.ne]
    simp only [OMA.S_mo_456377.A, 𝒠, 𝒾]
    refine ⟨⟨𝓲 hp.pos hq.pos, hmul⟩, ?_, ?_⟩
    · rw [← hprod]; exact squarefree_prod_of_primes hS
    · rw [← hprod, primeFactors_prod_of_primes hS, 𝖁 hlt.ne]
  · intro pq₁ hpq₁ pq₂ hpq₂ heq
    simp only [pairs1, 𝒠, 𝒲, 𝒯] at hpq₁ hpq₂
    have hpf1 : (pq₁.1 * pq₁.2).primeFactors = {pq₁.1, pq₁.2} := by
      have hp1 : ∏ r ∈ ({pq₁.1, pq₁.2} : Finset ℕ), r = pq₁.1 * pq₁.2 := 𝔚 hpq₁.2.1.ne
      rw [← hp1]
      exact primeFactors_prod_of_primes (by intro r hr; simp at hr; rcases hr with rfl | rfl; exact hpq₁.1.1.2; exact hpq₁.1.2.2)
    have hpf2 : (pq₂.1 * pq₂.2).primeFactors = {pq₂.1, pq₂.2} := by
      have hp2 : ∏ r ∈ ({pq₂.1, pq₂.2} : Finset ℕ), r = pq₂.1 * pq₂.2 := 𝔚 hpq₂.2.1.ne
      rw [← hp2]
      exact primeFactors_prod_of_primes (by intro r hr; simp at hr; rcases hr with rfl | rfl; exact hpq₂.1.1.2; exact hpq₂.1.2.2)
    have hset : ({pq₁.1, pq₁.2} : Finset ℕ) = {pq₂.1, pq₂.2} := by
      rw [← hpf1, ← hpf2, heq]
    have h1 : pq₁.1 ∈ ({pq₂.1, pq₂.2} : Finset ℕ) := hset ▸ 𝓗 _ _
    have h2 : pq₁.2 ∈ ({pq₂.1, pq₂.2} : Finset ℕ) := hset ▸ 𝔘 (𝕻 _)
    simp only [𝓁, 𝒬] at h1 h2
    ext <;> omega
  · intro N hN
    simp only [OMA.S_mo_456377.A, 𝒠, 𝒾] at hN
    rcases hN with ⟨⟨hN1, hNn⟩, hsq, hcard⟩
    set L := N.primeFactors.sort (· ≤ ·)
    have hLlen : L.length = 2 := by rw [𝓏, hcard]
    match hL : L with
    | [p, q] =>
      have hpL : p ∈ L := by rw [hL]; simp
      have hqL : q ∈ L := by rw [hL]; simp
      have hp : p.Prime := 𝒵 ((𝓍 (· ≤ ·)).mp hpL)
      have hq : q.Prime := 𝒵 ((𝓍 (· ≤ ·)).mp hqL)
      have hnd : ([p, q] : List ℕ).Nodup := hL ▸ N.primeFactors.sort_nodup (· ≤ ·)
      have hst : ([p, q] : List ℕ).Pairwise (· ≤ ·) := hL ▸ N.primeFactors.pairwise_sort (· ≤ ·)
      have hlt : p < q := by
        simp only [𝓔, 𝖙, 𝔉] at hnd hst
        exact lt_of_le_of_ne (hst.1 q (by simp)) hnd.1
      have hmul : p * q = N := by
        have h1 : L.prod = N := by rw [sort_prod_eq_finset_prod, 𝒱 hsq]
        rw [hL] at h1; simpa using h1
      refine ⟨(p, q), ?_, hmul⟩
      simp only [pairs1, 𝒠, 𝒲, 𝒯]
      refine ⟨⟨⟨?_, hp⟩, ⟨?_, hq⟩⟩, hlt, hmul.le.trans hNn⟩
      · exact le_trans (𝓹 p hq.pos) (hmul.le.trans hNn)
      · exact le_trans (𝓌 q hp.pos) (hmul.le.trans hNn)
    | [] | [_] | _ :: _ :: _ :: _ => simp at hLlen
  · intro pq hpq
    simp only [pairs1, 𝒠, 𝒲, 𝒯] at hpq
    rcases hpq with ⟨⟨⟨_, hp⟩, ⟨_, hq⟩⟩, hlt, _⟩
    have hpf : (pq.1 * pq.2).primeFactors = {pq.1} ∪ {pq.2} := by
      have hpr : ∀ r ∈ ({pq.1, pq.2} : Finset ℕ), r.Prime := by
        intro r hr; simp at hr; rcases hr with rfl | rfl <;> assumption
      have hprod : ∏ r ∈ ({pq.1, pq.2} : Finset ℕ), r = pq.1 * pq.2 := 𝔚 hlt.ne
      rw [← hprod, primeFactors_prod_of_primes hpr]
      ext x; simp
    have hsort : (pq.1 * pq.2).primeFactors.sort (· ≤ ·) = [pq.1, pq.2] := by
      rw [hpf, sort_union_primes (by intro a ha b hb; simp at ha hb; subst ha; subst hb; exact hlt)]
      simp
    have hsh : smallHalf 1 (pq.1 * pq.2) = pq.1 := by
      dsimp only [smallHalf]; rw [hsort]; simp
    rw [hsh]
    push_cast
    ring

-- Bijection for k >= 2
def QMSet (k n : ℕ) : Finset ℕ :=
  (𝖄 1 n).filter fun Qm => Squarefree Qm ∧ Qm.primeFactors.card = k - 1

def qmMin (Qm : ℕ) : ℕ :=
  if h : Qm.primeFactors.Nonempty then Qm.primeFactors.min' h else 0

def qmMax (Qm : ℕ) : ℕ :=
  if h : Qm.primeFactors.Nonempty then Qm.primeFactors.max' h else 0

def fiber (k n Qm : ℕ) : Finset (Finset ℕ × ℕ) :=
  ((𝒞 (qmMin Qm)).powersetCard k ×ˢ
    (𝒰 n).filter (fun q => qmMax Qm < q)).filter fun Sq =>
      (∏ p ∈ Sq.1, p) * Qm * Sq.2 ≤ n

lemma qmMin_mem {Qm : ℕ} (h : Qm.primeFactors.Nonempty) : qmMin Qm ∈ Qm.primeFactors := by
  simp only [qmMin, dif_pos h]; exact 𝕹 _ h

lemma qmMax_mem {Qm : ℕ} (h : Qm.primeFactors.Nonempty) : qmMax Qm ∈ Qm.primeFactors := by
  simp only [qmMax, dif_pos h]; exact 𝕼 _ h

lemma qmMin_le {Qm p : ℕ} (hp : p ∈ Qm.primeFactors) : qmMin Qm ≤ p := by
  have h : Qm.primeFactors.Nonempty := ⟨p, hp⟩
  simp only [qmMin, dif_pos h]; exact 𝕺 _ p hp

lemma le_qmMax {Qm p : ℕ} (hp : p ∈ Qm.primeFactors) : p ≤ qmMax Qm := by
  have h : Qm.primeFactors.Nonempty := ⟨p, hp⟩
  simp only [qmMax, dif_pos h]; exact 𝕽 _ p hp

lemma sum_A_ge_two_eq {k n : ℕ} (hk : 2 ≤ k) :
    ∑ N ∈ OMA.S_mo_456377.A k n, ((1 : ℝ) / N - 1 / (𝒝 n * smallHalf k N)) =
      ∑ Qm ∈ QMSet k n, (1 / (Qm : ℝ)) *
        ∑ Sq ∈ fiber k n Qm,
          (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n) := by
  have hsigma :
      ∑ Qm ∈ QMSet k n, (1 / (Qm : ℝ)) *
        ∑ Sq ∈ fiber k n Qm,
          (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n) =
      ∑ x ∈ (QMSet k n).sigma (fiber k n),
        (1 / (x.1 : ℝ)) *
          ((1 / ((∏ p ∈ x.2.1, p : ℕ) : ℝ)) * (1 / (x.2.2 : ℝ) - (x.1 : ℝ) / 𝒝 n)) := by
    rw [𝓴]
    refine 𝒻 rfl fun Qm _ => ?_
    rw [𝓉]
  rw [hsigma]
  symm
  refine 𝓦 (fun x _ => (∏ p ∈ x.2.1, p) * x.1 * x.2.2) ?_ ?_ ?_ ?_
  · intro ⟨Qm, ⟨S, q⟩⟩ hx
    simp only [𝓋, QMSet, fiber, 𝒠, 𝒾, 𝒲, 𝒡, 𝒯] at hx
    rcases hx with ⟨⟨⟨hQm1, _⟩, hQmsq, hQmcard⟩, ⟨⟨⟨hSsub, hScard⟩, ⟨_, hqpr⟩, hqgt⟩, hle⟩⟩
    have hQmne : Qm.primeFactors.Nonempty := 𝓇.mp (by omega)
    have hSpr : ∀ p ∈ S, p.Prime := fun p hp => 𝒧 (hSsub hp)
    have hSltQm : ∀ p ∈ S, ∀ r ∈ Qm.primeFactors, p < r := fun p hp r hr =>
      lt_of_lt_of_le (𝓘 (hSsub hp)) (qmMin_le hr)
    have hQmltq : ∀ r ∈ Qm.primeFactors, r < q := fun r hr =>
      lt_of_le_of_lt (le_qmMax hr) hqgt
    have hSltq : ∀ p ∈ S, p < q := fun p hp =>
      lt_trans (hSltQm p hp (qmMin Qm) (qmMin_mem hQmne)) (hQmltq (qmMin Qm) (qmMin_mem hQmne))
    have hUpr : ∀ r ∈ (S ∪ Qm.primeFactors ∪ {q}), r.Prime := by
      intro r hr
      simp only [𝓖, 𝒬] at hr
      rcases hr with (hr | hr) | rfl
      · exact hSpr r hr
      · exact 𝒵 hr
      · exact hqpr
    have hdisj1 : Disjoint S Qm.primeFactors := 𝓓.mpr fun p hp1 hp2 =>
      lt_irrefl p (hSltQm p hp1 p hp2)
    have hdisj2 : Disjoint (S ∪ Qm.primeFactors) {q} := 𝔣.mpr fun r hr hmem => by
      simp only [𝒬] at hr; subst hr
      simp only [𝓖] at hmem
      rcases hmem with h1 | h2
      · exact lt_irrefl r (hSltq r h1)
      · exact lt_irrefl r (hQmltq r h2)
    have hprod : ∏ r ∈ (S ∪ Qm.primeFactors ∪ {q}), r = (∏ p ∈ S, p) * Qm * q := by
      rw [𝔁 hdisj2, 𝔁 hdisj1, 𝔢, 𝒱 hQmsq]
    simp only [OMA.S_mo_456377.A, 𝒠, 𝒾]
    refine ⟨⟨𝓲 (𝓲 (prod_pos_of_primes hSpr) (by omega)) hqpr.pos, hle⟩, ?_, ?_⟩
    · rw [← hprod]; exact squarefree_prod_of_primes hUpr
    · rw [← hprod, primeFactors_prod_of_primes hUpr, 𝕀 hdisj2, 𝕀 hdisj1, 𝕿, hScard, hQmcard]
      omega
  · intro ⟨Qm₁, ⟨S₁, q₁⟩⟩ hx₁ ⟨Qm₂, ⟨S₂, q₂⟩⟩ hx₂ heq
    simp only [𝓋, QMSet, fiber, 𝒠, 𝒾, 𝒲, 𝒡, 𝒯] at hx₁ hx₂
    have getSort : ∀ Qm S q,
        Squarefree Qm → Qm.primeFactors.card = k - 1 →
        S ⊆ 𝒞 (qmMin Qm) → S.card = k →
        q.Prime → qmMax Qm < q →
        (((∏ p ∈ S, p) * Qm * q).primeFactors.sort (· ≤ ·)) =
          S.sort (· ≤ ·) ++ Qm.primeFactors.sort (· ≤ ·) ++ [q] := by
      intro Qm S q hQmsq hQmcard hSsub _ hqpr hqgt
      have hQmne : Qm.primeFactors.Nonempty := 𝓇.mp (by omega)
      have hSpr : ∀ p ∈ S, p.Prime := fun p hp => 𝒧 (hSsub hp)
      have hSltQm : ∀ p ∈ S, ∀ r ∈ Qm.primeFactors, p < r := fun p hp r hr =>
        lt_of_lt_of_le (𝓘 (hSsub hp)) (qmMin_le hr)
      have hQmltq : ∀ r ∈ Qm.primeFactors, r < q := fun r hr =>
        lt_of_le_of_lt (le_qmMax hr) hqgt
      have hSltq : ∀ p ∈ S, p < q := fun p hp =>
        lt_trans (hSltQm p hp (qmMin Qm) (qmMin_mem hQmne)) (hQmltq (qmMin Qm) (qmMin_mem hQmne))
      have hdisj1 : Disjoint S Qm.primeFactors := 𝓓.mpr fun p hp1 hp2 =>
        lt_irrefl p (hSltQm p hp1 p hp2)
      have hdisj2 : Disjoint (S ∪ Qm.primeFactors) {q} := 𝔣.mpr fun r hr hmem => by
        simp only [𝒬] at hr; subst hr
        simp only [𝓖] at hmem
        rcases hmem with h1 | h2
        · exact lt_irrefl r (hSltq r h1)
        · exact lt_irrefl r (hQmltq r h2)
      have hUpr : ∀ r ∈ (S ∪ Qm.primeFactors ∪ {q}), r.Prime := by
        intro r hr; simp only [𝓖, 𝒬] at hr
        rcases hr with (hr | hr) | rfl
        · exact hSpr r hr
        · exact 𝒵 hr
        · exact hqpr
      have hpf : ((∏ p ∈ S, p) * Qm * q).primeFactors = S ∪ Qm.primeFactors ∪ {q} := by
        have hprod : ∏ r ∈ (S ∪ Qm.primeFactors ∪ {q}), r = (∏ p ∈ S, p) * Qm * q := by
          rw [𝔁 hdisj2, 𝔁 hdisj1, 𝔢, 𝒱 hQmsq]
        rw [← hprod, primeFactors_prod_of_primes hUpr]
      rw [hpf, sort_union_primes, sort_union_primes hSltQm]
      · simp
      · intro r hr t ht
        simp only [𝒬] at ht; subst ht
        simp only [𝓖] at hr
        rcases hr with h1 | h2
        · exact hSltq r h1
        · exact hQmltq r h2
    have hs1 := getSort Qm₁ S₁ q₁ hx₁.1.2.1 hx₁.1.2.2 hx₁.2.1.1.1 hx₁.2.1.1.2 hx₁.2.1.2.1.2 hx₁.2.1.2.2
    have hs2 := getSort Qm₂ S₂ q₂ hx₂.1.2.1 hx₂.1.2.2 hx₂.2.1.1.1 hx₂.2.1.1.2 hx₂.2.1.2.1.2 hx₂.2.1.2.2
    have heqL : S₁.sort (· ≤ ·) ++ Qm₁.primeFactors.sort (· ≤ ·) ++ [q₁] =
        S₂.sort (· ≤ ·) ++ Qm₂.primeFactors.sort (· ≤ ·) ++ [q₂] := by
      rw [← hs1, ← hs2, heq]
    have hlenS1 : (S₁.sort (· ≤ ·)).length = k := by rw [𝓏, hx₁.2.1.1.2]
    have hlenS2 : (S₂.sort (· ≤ ·)).length = k := by rw [𝓏, hx₂.2.1.1.2]
    have hlenQ1 : (Qm₁.primeFactors.sort (· ≤ ·)).length = k - 1 := by
      rw [𝓏, hx₁.1.2.2]
    have hlenQ2 : (Qm₂.primeFactors.sort (· ≤ ·)).length = k - 1 := by
      rw [𝓏, hx₂.1.2.2]
    have hq_eq : q₁ = q₂ := by
      have hlast := congrArg 𝖟 heqL
      simpa using hlast
    have hpre_eq : S₁.sort (· ≤ ·) ++ Qm₁.primeFactors.sort (· ≤ ·) =
        S₂.sort (· ≤ ·) ++ Qm₂.primeFactors.sort (· ≤ ·) := by
      rw [hq_eq] at heqL
      exact Č heqL rfl
    have hS_sort : S₁.sort (· ≤ ·) = S₂.sort (· ≤ ·) := č hpre_eq (hlenS1.trans hlenS2.symm)
    have hQ_sort : Qm₁.primeFactors.sort (· ≤ ·) = Qm₂.primeFactors.sort (· ≤ ·) := ċ hpre_eq (hlenS1.trans hlenS2.symm)
    have hS_eq : S₁ = S₂ := by
      ext p; rw [← 𝓍 (· ≤ ·), ← 𝓍 (· ≤ ·), hS_sort]
    have hQ_eq : Qm₁ = Qm₂ := by
      rw [← 𝒱 hx₁.1.2.1,
        ← 𝒱 hx₂.1.2.1,
        ← sort_prod_eq_finset_prod, ← sort_prod_eq_finset_prod, hQ_sort]
    subst hQ_eq hS_eq hq_eq
    rfl
  · intro N hN
    simp only [OMA.S_mo_456377.A, 𝒠, 𝒾] at hN
    rcases hN with ⟨⟨hN1, hNn⟩, hsq, hcard⟩
    set L := N.primeFactors.sort (· ≤ ·)
    have hLlen : L.length = 2 * k := by rw [𝓏, hcard]
    have hLnd : L.Nodup := N.primeFactors.sort_nodup (· ≤ ·)
    have hLstrict : L.Pairwise (· < ·) := by
      refine 𝔵 ?_ ((N.primeFactors.pairwise_sort (· ≤ ·)).and hLnd)
      intro a b _ _ ⟨hle, hne⟩; exact lt_of_le_of_ne hle hne
    have hLpr : ∀ p ∈ L, p.Prime := fun p hp => 𝒵 ((𝓍 (· ≤ ·)).mp hp)
    let L1 := L.take k
    let L2 := (L.drop k).take (k - 1)
    let q := L[2 * k - 1]'(by omega)
    have hLsplit : L = L1 ++ L2 ++ [q] := by
      have h1 : L.drop k = L2 ++ [q] := by
        have hlen : (L.drop k).length = k := by rw [𝔝, hLlen]; omega
        have hdrop : (L.drop k).drop (k - 1) = [q] := by
          rw [ĉ]
          have hidx : k + (k - 1) = 2 * k - 1 := by omega
          rw [hidx]
          have hlen1 : (L.drop (2 * k - 1)).length = 1 := by rw [𝔝, hLlen]; omega
          cases hdl : L.drop (2 * k - 1) with
          | nil => simp [hdl] at hlen1
          | cons x xs =>
            cases xs with
            | nil =>
              have hx : x = q := by
                have := congrArg (fun l => l[0]?) hdl
                simp only [Ą, add_zero, ą] at this
                rw [ă (by omega)] at this
                exact Option.some.inj this.symm
              rw [hx]
            | cons _ _ => simp [hdl] at hlen1
        rw [← hdrop, 𝔥]
      rw [𝕖, ← h1, 𝔥]
    let S := L1.toFinset
    let T := L2.toFinset
    let Qm := ∏ p ∈ T, p
    have hL1nd : L1.Nodup := hLnd.take
    have hL2nd : L2.Nodup := hLnd.drop.take
    have hSpr : ∀ p ∈ S, p.Prime := fun p hp =>
      hLpr p (𝔂 (𝒹.mp hp))
    have hTpr : ∀ p ∈ T, p.Prime := fun p hp =>
      hLpr p (𝖚 (𝔂 (𝒹.mp hp)))
    have hqpr : q.Prime := hLpr q (ā _)
    have hScard : S.card = k := by
      rw [𝓭 hL1nd, 𝓷, hLlen]; omega
    have hTcard : T.card = k - 1 := by
      rw [𝓭 hL2nd, 𝓷, 𝔝, hLlen]; omega
    have hQmsq : Squarefree Qm := squarefree_prod_of_primes hTpr
    have hQmpf : Qm.primeFactors = T := primeFactors_prod_of_primes hTpr
    have hmul : (∏ p ∈ S, p) * Qm * q = N := by
      have h1 : L.prod = N := by rw [sort_prod_eq_finset_prod, 𝒱 hsq]
      rw [hLsplit, 𝕂, 𝕂, 𝖑,
        list_prod_eq_toFinset_prod hL1nd, list_prod_eq_toFinset_prod hL2nd] at h1
      exact h1
    have hQmne : Qm.primeFactors.Nonempty := by rw [hQmpf]; exact 𝓇.mp (by omega)
    have hSltT : ∀ p ∈ S, ∀ r ∈ T, p < r := by
      intro p hp r hr
      have hp' : p ∈ L1 := 𝒹.mp hp
      have hr' : r ∈ L2 := 𝒹.mp hr
      have hpw : (L1 ++ L2 ++ [q]).Pairwise (· < ·) := hLsplit ▸ hLstrict
      rw [𝔐, 𝔐] at hpw
      exact hpw.1.2.2 p hp' r hr'
    have hTltq : ∀ r ∈ T, r < q := by
      intro r hr
      have hr' : r ∈ L2 := 𝒹.mp hr
      have hpw : (L1 ++ L2 ++ [q]).Pairwise (· < ·) := hLsplit ▸ hLstrict
      rw [𝔐] at hpw
      exact hpw.2.2 r (𝖛 L1 hr') q (by simp)
    refine ⟨⟨Qm, (S, q)⟩, ?_, hmul⟩
    simp only [𝓋, QMSet, fiber, 𝒠, 𝒾, 𝒲, 𝒡, 𝒯]
    refine ⟨⟨⟨prod_pos_of_primes hTpr, ?_⟩, hQmsq, by rw [hQmpf, hTcard]⟩,
      ⟨⟨⟨?_, hScard⟩, ⟨?_, hqpr⟩, ?_⟩, hmul.le.trans hNn⟩⟩
    · calc Qm ≤ (∏ p ∈ S, p) * Qm := 𝓌 Qm (prod_pos_of_primes hSpr)
        _ ≤ (∏ p ∈ S, p) * Qm * q := 𝓹 _ hqpr.pos
        _ ≤ n := hmul.le.trans hNn
    · intro p hp
      rw [𝒿]
      have hmin : qmMin Qm ∈ T := hQmpf ▸ qmMin_mem hQmne
      exact ⟨hSltT p hp (qmMin Qm) hmin, hSpr p hp⟩
    · calc q ≤ (∏ p ∈ S, p) * Qm * q := 𝓌 q (𝓲 (prod_pos_of_primes hSpr) (prod_pos_of_primes hTpr))
        _ ≤ n := hmul.le.trans hNn
    · have hmax : qmMax Qm ∈ T := hQmpf ▸ qmMax_mem hQmne
      exact hTltq (qmMax Qm) hmax
  · intro ⟨Qm, ⟨S, q⟩⟩ hx
    simp only [𝓋, QMSet, fiber, 𝒠, 𝒾, 𝒲, 𝒡, 𝒯] at hx
    rcases hx with ⟨⟨⟨hQm1, _⟩, hQmsq, hQmcard⟩, ⟨⟨⟨hSsub, hScard⟩, ⟨_, hqpr⟩, hqgt⟩, _⟩⟩
    have hQmne : Qm.primeFactors.Nonempty := 𝓇.mp (by omega)
    have hSpr : ∀ p ∈ S, p.Prime := fun p hp => 𝒧 (hSsub hp)
    have hSltQm : ∀ p ∈ S, ∀ r ∈ Qm.primeFactors, p < r := fun p hp r hr =>
      lt_of_lt_of_le (𝓘 (hSsub hp)) (qmMin_le hr)
    have hQmltq : ∀ r ∈ Qm.primeFactors, r < q := fun r hr =>
      lt_of_le_of_lt (le_qmMax hr) hqgt
    have hSltq : ∀ p ∈ S, p < q := fun p hp =>
      lt_trans (hSltQm p hp (qmMin Qm) (qmMin_mem hQmne)) (hQmltq (qmMin Qm) (qmMin_mem hQmne))
    have hdisj1 : Disjoint S Qm.primeFactors := 𝓓.mpr fun p hp1 hp2 =>
      lt_irrefl p (hSltQm p hp1 p hp2)
    have hdisj2 : Disjoint (S ∪ Qm.primeFactors) {q} := 𝔣.mpr fun r hr hmem => by
      simp only [𝒬] at hr; subst hr
      simp only [𝓖] at hmem
      rcases hmem with h1 | h2
      · exact lt_irrefl r (hSltq r h1)
      · exact lt_irrefl r (hQmltq r h2)
    have hUpr : ∀ r ∈ (S ∪ Qm.primeFactors ∪ {q}), r.Prime := by
      intro r hr; simp only [𝓖, 𝒬] at hr
      rcases hr with (hr | hr) | rfl
      · exact hSpr r hr
      · exact 𝒵 hr
      · exact hqpr
    have hpf : ((∏ p ∈ S, p) * Qm * q).primeFactors = S ∪ Qm.primeFactors ∪ {q} := by
      have hprod : ∏ r ∈ (S ∪ Qm.primeFactors ∪ {q}), r = (∏ p ∈ S, p) * Qm * q := by
        rw [𝔁 hdisj2, 𝔁 hdisj1, 𝔢, 𝒱 hQmsq]
      rw [← hprod, primeFactors_prod_of_primes hUpr]
    have hsort : ((∏ p ∈ S, p) * Qm * q).primeFactors.sort (· ≤ ·) =
        S.sort (· ≤ ·) ++ (Qm.primeFactors.sort (· ≤ ·) ++ [q]) := by
      rw [hpf, sort_union_primes, sort_union_primes hSltQm, 𝕖]
      · simp
      · intro r hr t ht
        simp only [𝒬] at ht; subst ht
        simp only [𝓖] at hr
        rcases hr with h1 | h2
        · exact hSltq r h1
        · exact hQmltq r h2
    have hsh : smallHalf k ((∏ p ∈ S, p) * Qm * q) = ∏ p ∈ S, p := by
      dsimp only [smallHalf]
      rw [hsort, 𝖏 (by rw [𝓏, hScard]), sort_prod_eq_finset_prod]
    rw [hsh]
    have hQm0 : (Qm : ℝ) ≠ 0 := by exact_mod_cast (show Qm ≠ 0 by omega)
    push_cast
    field_simp

/-! ### Section 3: Elementary Symmetric Polynomials `e1`, `e2` and Lower Bounds on `R_k(a)` -/

noncomputable def e1 (k a : ℕ) : ℝ :=
  ∑ S ∈ (𝒞 a).powersetCard k, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)

noncomputable def e2 (k a : ℕ) : ℝ :=
  ∑ S ∈ (𝒞 a).powersetCard k, (1 : ℝ) / (((∏ p ∈ S, p : ℕ) : ℝ) ^ 2)

lemma e1_pos {k a : ℕ} (hka : k ≤ (𝒞 a).card) : 0 < e1 k a := by
  dsimp only [e1]
  have hne : ((𝒞 a).powersetCard k).Nonempty := by
    rw [← 𝓇, 𝖀]
    exact Nat.choose_pos hka
  refine 𝕭 (fun S hS => ?_) hne
  have hSpr : ∀ p ∈ S, p.Prime := fun p hp => 𝒧 ((𝒡.mp hS).1 hp)
  have hpos : 0 < ∏ p ∈ S, p := prod_pos_of_primes hSpr
  positivity

lemma jensen_chebyshev_Rk {k a : ℕ} (hk : 1 ≤ k) (hka : k ≤ (𝒞 a).card) :
    𝒤 ((k : ℝ) / (𝒞 a).card *
        ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p)) * e1 k a ≤
      (a : ℝ) ^ k * e2 k a := by
  have ha0 : (0 : ℝ) < a := by
    have hne : (𝒞 a).Nonempty := 𝓇.mp (by omega)
    rcases hne with ⟨p, hp⟩
    exact_mod_cast lt_trans (𝒧 hp).pos (𝓘 hp)
  have hWpos : 0 < e1 k a := e1_pos hka
  let T := (𝒞 a).powersetCard k
  let w : Finset ℕ → ℝ := fun S => (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) / e1 k a
  let z : Finset ℕ → ℝ := fun S => ∑ p ∈ S, 𝒜 ((a : ℝ) / p)
  have hw0 : ∀ S ∈ T, 0 ≤ w S := fun S hS => by
    dsimp only [w]
    have hSpr : ∀ p ∈ S, p.Prime := fun p hp => 𝒧 ((𝒡.mp hS).1 hp)
    have hpos : 0 < ∏ p ∈ S, p := prod_pos_of_primes hSpr
    positivity
  have hwsum : ∑ S ∈ T, w S = 1 := by
    dsimp only [w]
    rw [← 𝓑]
    exact div_self hWpos.ne'
  have hjensen : 𝒤 (∑ S ∈ T, w S * z S) ≤ ∑ S ∈ T, w S * 𝒤 (z S) := by
    have hconv := convexOn_exp.map_sum_le (t := T) (w := w) (p := z) hw0 hwsum (fun _ _ => Set.mem_univ _)
    simpa [smul_eq_mul] using hconv
  have hrhs : ∑ S ∈ T, w S * 𝒤 (z S) = (a : ℝ) ^ k * e2 k a / e1 k a := by
    dsimp only [w, z, e2]
    rw [𝓉, 𝓑]
    refine 𝒻 rfl fun S hS => ?_
    have hScard : S.card = k := (𝒡.mp hS).2
    have hSpr : ∀ p ∈ S, p.Prime := fun p hp => 𝒧 ((𝒡.mp hS).1 hp)
    have hexp : 𝒤 (∑ p ∈ S, 𝒜 ((a : ℝ) / p)) = (a : ℝ) ^ k / ((∏ p ∈ S, p : ℕ) : ℝ) := by
      rw [𝖊]
      have h1 : ∏ p ∈ S, 𝒤 (𝒜 ((a : ℝ) / p)) = ∏ p ∈ S, ((a : ℝ) / p) := by
        refine 𝕷 rfl fun p hp => ?_
        have hppos : (0 : ℝ) < p := by exact_mod_cast (hSpr p hp).pos
        exact 𝔞 (div_pos ha0 hppos)
      rw [h1, 𝕈, 𝔗, hScard, 𝕝]
    rw [hexp]
    have hPne : ((∏ p ∈ S, p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (prod_pos_of_primes hSpr).ne'
    field_simp
  -- Swap sum in exponent
  let c : ℕ → ℝ := fun p => ∑ S ∈ T.filter (fun S => p ∈ S), w S
  have hswap : ∑ S ∈ T, w S * z S = ∑ p ∈ 𝒞 a, c p * 𝒜 ((a : ℝ) / p) := by
    dsimp only [z, c]
    simp_rw [𝓉, 𝕅]
    trans ∑ S ∈ T, ∑ p ∈ 𝒞 a, if p ∈ S then w S * 𝒜 ((a : ℝ) / p) else 0
    · refine 𝒻 rfl fun S hS => ?_
      rw [← 𝓛]
      congr 1; ext p; simp only [𝒠]
      exact ⟨fun hp => ⟨(𝒡.mp hS).1 hp, hp⟩, fun h => h.2⟩
    rw [𝕃]
    refine 𝒻 rfl fun p _ => ?_
    rw [𝓛]
  have hcsum : ∑ p ∈ 𝒞 a, c p = k := by
    dsimp only [c]
    trans ∑ p ∈ 𝒞 a, ∑ S ∈ T, if p ∈ S then w S else 0
    · refine 𝒻 rfl fun p _ => by rw [𝓛]
    rw [𝕃]
    trans ∑ S ∈ T, (k : ℝ) * w S
    · refine 𝒻 rfl fun S hS => ?_
      rw [← 𝓛, 𝓵, nsmul_eq_mul]
      have hfilt : (𝒞 a).filter (fun p => p ∈ S) = S := by
        ext p; simp only [𝒠]
        exact ⟨fun h => h.2, fun hp => ⟨(𝒡.mp hS).1 hp, hp⟩⟩
      rw [hfilt, (𝒡.mp hS).2]
    rw [← 𝓉, hwsum, mul_one]
  -- c is antitone on primesBelow a
  have hc_anti : AntitoneOn c (𝒞 a : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    have hp1pr : p₁.Prime := 𝒧 hp₁
    have hp2pr : p₂.Prime := 𝒧 hp₂
    -- Split T.filter (p1 in S) into those with p2 and those without p2
    have hsplit : ∀ p q : ℕ,
        ∑ S ∈ T.filter (fun S => p ∈ S), w S =
        ∑ S ∈ T.filter (fun S => p ∈ S ∧ q ∈ S), w S +
        ∑ S ∈ T.filter (fun S => p ∈ S ∧ q ∉ S), w S := by
      intro p q
      have := 𝔄 (T.filter (fun S => p ∈ S)) (fun S => q ∈ S) w
      rw [← this]
      have hf1 : (T.filter (fun S => p ∈ S)).filter (fun S => q ∈ S) =
          T.filter (fun S => p ∈ S ∧ q ∈ S) := by ext S; simp [and_assoc]
      have hf2 : (T.filter (fun S => p ∈ S)).filter (fun S => q ∉ S) =
          T.filter (fun S => p ∈ S ∧ q ∉ S) := by ext S; simp [and_assoc]
      rw [hf1, hf2]
    dsimp only [c]
    rw [hsplit p₁ p₂, hsplit p₂ p₁]
    have hboth : T.filter (fun S => p₁ ∈ S ∧ p₂ ∈ S) = T.filter (fun S => p₂ ∈ S ∧ p₁ ∈ S) := by
      ext S; simp [and_comm]
    rw [hboth]
    suffices hdiff : ∑ S ∈ T.filter (fun S => p₂ ∈ S ∧ p₁ ∉ S), w S ≤
        ∑ S ∈ T.filter (fun S => p₁ ∈ S ∧ p₂ ∉ S), w S by linarith
    have hbij : ∑ S ∈ T.filter (fun S => p₂ ∈ S ∧ p₁ ∉ S), w (insert p₁ (S.erase p₂)) =
        ∑ S ∈ T.filter (fun S => p₁ ∈ S ∧ p₂ ∉ S), w S := by
      refine 𝓦 (fun S _ => insert p₁ (S.erase p₂)) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [T, 𝒠, 𝒡] at hS ⊢
        rcases hS with ⟨⟨hSsub, hScard⟩, hp2S, hp1S⟩
        have hp1not : p₁ ∉ S.erase p₂ := fun h => hp1S (𝓪 h)
        refine ⟨⟨𝔧 hp₁ ((𝔫 p₂ S).trans hSsub), ?_⟩, 𝓗 p₁ _, ?_⟩
        · rw [𝓻 hp1not, 𝔙 hp2S, hScard]
          omega
        · simp [hlt.ne']
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [T, 𝒠, 𝒡] at hS₁ hS₂
        have h1 : p₁ ∉ S₁.erase p₂ := fun h => hS₁.2.2 (𝓪 h)
        have h2 : p₁ ∉ S₂.erase p₂ := fun h => hS₂.2.2 (𝓪 h)
        have herase : S₁.erase p₂ = S₂.erase p₂ := by
          have := congrArg (fun X => X.erase p₁) heq
          simpa [𝓜 h1, 𝓜 h2] using this
        rw [← 𝔃 hS₁.2.1, ← 𝔃 hS₂.2.1, herase]
      · intro S' hS'
        simp only [T, 𝒠, 𝒡] at hS'
        rcases hS' with ⟨⟨hS'sub, hS'card⟩, hp1S', hp2S'⟩
        have hp2not : p₂ ∉ S'.erase p₁ := fun h => hp2S' (𝓪 h)
        refine ⟨insert p₂ (S'.erase p₁), ?_, ?_⟩
        · simp only [T, 𝒠, 𝒡]
          refine ⟨⟨𝔧 hp₂ ((𝔫 p₁ S').trans hS'sub), ?_⟩, 𝓗 p₂ _, ?_⟩
          · rw [𝓻 hp2not, 𝔙 hp1S', hS'card]
            omega
          · simp [hlt.ne]
        · rw [𝓜 hp2not, 𝔃 hp1S']
      · intro _ _; rfl
    rw [← hbij]
    refine 𝒶 fun S hS => ?_
    simp only [T, 𝒠, 𝒡] at hS
    rcases hS with ⟨⟨hSsub, _⟩, hp2S, hp1S⟩
    have hp1not : p₁ ∉ S.erase p₂ := fun h => hp1S (𝓪 h)
    have hRpr : ∀ r ∈ S.erase p₂, r.Prime := fun r hr => 𝒧 (hSsub (𝓪 hr))
    have hRpos : 0 < ∏ r ∈ S.erase p₂, r := prod_pos_of_primes hRpr
    have hprod1 : ∏ r ∈ insert p₁ (S.erase p₂), r = p₁ * ∏ r ∈ S.erase p₂, r := 𝓺 hp1not
    have hprod2 : ∏ r ∈ S, r = p₂ * ∏ r ∈ S.erase p₂, r :=
      (𝕌 S id hp2S).symm
    dsimp only [w]
    rw [hprod1, hprod2]
    have hleP : (p₁ * ∏ r ∈ S.erase p₂, r : ℕ) ≤ p₂ * ∏ r ∈ S.erase p₂, r := 𝔮 _ hlt.le
    have hpos1 : (0 : ℝ) < (p₁ * ∏ r ∈ S.erase p₂, r : ℕ) := by
      exact_mod_cast 𝓲 hp1pr.pos hRpos
    exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le hpos1 (by exact_mod_cast hleP)) hWpos.le
  have hlog_anti : AntitoneOn (fun p : ℕ => 𝒜 ((a : ℝ) / p)) (𝒞 a : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ hle
    have hp1pos : (0 : ℝ) < p₁ := by exact_mod_cast (𝒧 hp₁).pos
    have hp2pos : (0 : ℝ) < p₂ := by exact_mod_cast (𝒧 hp₂).pos
    exact 𝒪 (div_pos ha0 hp2pos) (div_le_div_of_nonneg_left ha0.le hp1pos (by exact_mod_cast hle))
  have hcheb : ((𝒞 a).card : ℝ) * ∑ p ∈ 𝒞 a, c p * 𝒜 ((a : ℝ) / p) ≥
      (∑ p ∈ 𝒞 a, c p) * ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p) := by
    have hmv : MonovaryOn c (fun p : ℕ => 𝒜 ((a : ℝ) / p)) (𝒞 a : Set ℕ) :=
      hc_anti.monovaryOn hlog_anti
    have h := hmv.sum_mul_sum_le_card_mul_sum
    simpa [nsmul_eq_mul] using h
  have hcard_pos : (0 : ℝ) < (𝒞 a).card := by exact_mod_cast (show 0 < (𝒞 a).card by omega)
  have hexp_le : (k : ℝ) / (𝒞 a).card *
      ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p) ≤ ∑ S ∈ T, w S * z S := by
    rw [hswap]
    rw [hcsum] at hcheb
    have : (k : ℝ) * ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p) ≤
        ((𝒞 a).card : ℝ) * ∑ p ∈ 𝒞 a, c p * 𝒜 ((a : ℝ) / p) := hcheb
    rw [div_mul_eq_mul_div, div_le_iff₀ hcard_pos]
    linarith
  have hfinal : 𝒤 ((k : ℝ) / (𝒞 a).card *
      ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p)) ≤ (a : ℝ) ^ k * e2 k a / e1 k a := by
    calc 𝒤 ((k : ℝ) / (𝒞 a).card *
            ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p))
        ≤ 𝒤 (∑ S ∈ T, w S * z S) := 𝓾.mpr hexp_le
      _ ≤ ∑ S ∈ T, w S * 𝒤 (z S) := hjensen
      _ = (a : ℝ) ^ k * e2 k a / e1 k a := hrhs
  rwa [le_div_iff₀ hWpos] at hfinal

lemma factorial_mul_elem_symm_le (U : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ x ∈ U, 0 ≤ f x) :
    ∀ k : ℕ, (k.factorial : ℝ) * ∑ S ∈ U.powersetCard k, ∏ x ∈ S, f x ≤ (∑ x ∈ U, f x) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hdouble : ((k + 1 : ℕ) : ℝ) * ∑ S ∈ U.powersetCard (k + 1), ∏ x ∈ S, f x =
        ∑ S ∈ U.powersetCard k, (∏ x ∈ S, f x) * ∑ y ∈ U \ S, f y := by
      have h1 : ∀ S ∈ U.powersetCard (k + 1),
          ((k + 1 : ℕ) : ℝ) * ∏ x ∈ S, f x =
            ∑ y ∈ S, (∏ x ∈ S.erase y, f x) * f y := by
        intro S hS
        have hcard : S.card = k + 1 := (𝒡.mp hS).2
        calc ((k + 1 : ℕ) : ℝ) * ∏ x ∈ S, f x
            = ∑ _y ∈ S, ∏ x ∈ S, f x := by rw [𝓵, hcard, nsmul_eq_mul]
          _ = ∑ y ∈ S, (∏ x ∈ S.erase y, f x) * f y := by
              refine 𝒻 rfl fun y hy => ?_
              rw [mul_comm, 𝕌 _ _ hy]
      rw [𝓉, 𝒻 rfl h1]
      have hsig1 : ∑ S ∈ U.powersetCard (k + 1), ∑ y ∈ S, (∏ x ∈ S.erase y, f x) * f y =
          ∑ p ∈ (U.powersetCard (k + 1)).sigma (fun S => S), (∏ x ∈ p.1.erase p.2, f x) * f p.2 :=
        (𝓴 (U.powersetCard (k + 1)) (fun S => S)
          (fun p => (∏ x ∈ p.1.erase p.2, f x) * f p.2)).symm
      rw [hsig1]
      trans ∑ p ∈ (U.powersetCard k).sigma (fun S => U \ S), (∏ x ∈ p.1, f x) * f p.2
      · refine 𝓦 (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨S, y⟩ hp
          simp only [𝓋, 𝒡, 𝓶] at hp ⊢
          refine ⟨⟨(𝔫 y S).trans hp.1.1, by rw [𝔙 hp.2, hp.1.2]; omega⟩,
            hp.1.1 hp.2, 𝕸 y S⟩
        · intro ⟨S₁, y₁⟩ hp₁ ⟨S₂, y₂⟩ hp₂ h
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          rcases h with ⟨hS, rfl⟩
          simp only [𝓋] at hp₁ hp₂
          have : S₁ = S₂ := by
            rw [← 𝔃 hp₁.2, ← 𝔃 hp₂.2, hS]
          subst this; rfl
        · intro ⟨T, y⟩ hp
          simp only [𝓋, 𝒡, 𝓶] at hp
          refine ⟨⟨insert y T, y⟩, ?_, ?_⟩
          · simp only [𝓋, 𝒡]
            refine ⟨⟨𝔧 hp.2.1 hp.1.1, by rw [𝓻 hp.2.2, hp.1.2]⟩, 𝓗 y T⟩
          · simp [𝓜 hp.2.2]
        · intro ⟨S, y⟩ _; rfl
      · rw [𝓴]; refine 𝒻 rfl fun S _ => by simpa using (𝓉 _ _ _).symm
    have hle : ∑ S ∈ U.powersetCard k, (∏ x ∈ S, f x) * ∑ y ∈ U \ S, f y ≤
        (∑ S ∈ U.powersetCard k, ∏ x ∈ S, f x) * ∑ y ∈ U, f y := by
      rw [𝕅]
      refine 𝒶 fun S hS => ?_
      have hprodnn : 0 ≤ ∏ x ∈ S, f x := 𝕴 fun x hx =>
        hf x ((𝒡.mp hS).1 hx)
      exact mul_le_mul_of_nonneg_left
        (𝒨 𝕲 fun y hy _ => hf y hy) hprodnn
    have hsum_nn : 0 ≤ ∑ y ∈ U, f y := 𝓆 hf
    calc (((k + 1).factorial : ℕ) : ℝ) * ∑ S ∈ U.powersetCard (k + 1), ∏ x ∈ S, f x
        = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ S ∈ U.powersetCard (k + 1), ∏ x ∈ S, f x) := by
          rw [𝔴]; push_cast; ring
      _ = (k.factorial : ℝ) * ∑ S ∈ U.powersetCard k, (∏ x ∈ S, f x) * ∑ y ∈ U \ S, f y := by
          rw [hdouble]
      _ ≤ (k.factorial : ℝ) * ((∑ S ∈ U.powersetCard k, ∏ x ∈ S, f x) * ∑ y ∈ U, f y) := by
          gcongr
      _ = ((k.factorial : ℝ) * ∑ S ∈ U.powersetCard k, ∏ x ∈ S, f x) * ∑ y ∈ U, f y := by ring
      _ ≤ (∑ x ∈ U, f x) ^ k * ∑ y ∈ U, f y := by gcongr
      _ = (∑ x ∈ U, f x) ^ (k + 1) := by rw [pow_succ]

lemma single_term_Rk {k a : ℕ} {S0 : Finset ℕ}
    (hS0 : S0 ∈ (𝒞 a).powersetCard k)
    (hHpos : 0 < ∑ p ∈ 𝒞 a, (1 : ℝ) / p) :
    ((k.factorial : ℝ) / (((∏ p ∈ S0, p : ℕ) : ℝ) ^ 2)) *
        ((a : ℝ) / (∑ p ∈ 𝒞 a, (1 : ℝ) / p)) ^ k * e1 k a ≤
      (a : ℝ) ^ k * e2 k a := by
  have he2 : (1 : ℝ) / (((∏ p ∈ S0, p : ℕ) : ℝ) ^ 2) ≤ e2 k a := by
    dsimp only [e2]
    exact 𝓧 (f := fun S => (1 : ℝ) / (((∏ p ∈ S, p : ℕ) : ℝ) ^ 2))
      (fun S _ => by positivity) hS0
  have he1 : (k.factorial : ℝ) * e1 k a ≤ (∑ p ∈ 𝒞 a, (1 : ℝ) / p) ^ k := by
    have h := factorial_mul_elem_symm_le (𝒞 a) (fun p => (1 : ℝ) / p)
      (fun _ _ => by positivity) k
    have heq : ∑ S ∈ (𝒞 a).powersetCard k, ∏ p ∈ S, (1 : ℝ) / p = e1 k a := by
      dsimp only [e1]
      refine 𝒻 rfl fun S _ => ?_
      rw [𝕈, 𝕶, 𝕝]
    rwa [heq] at h
  have h1 : (k.factorial : ℝ) * e1 k a / (∑ p ∈ 𝒞 a, (1 : ℝ) / p) ^ k ≤ 1 :=
    (div_le_one (pow_pos hHpos k)).mpr he1
  have hP0pos : 0 < ((∏ p ∈ S0, p : ℕ) : ℝ) ^ 2 := by
    have hSpr : ∀ p ∈ S0, p.Prime := fun p hp => 𝒧 ((𝒡.mp hS0).1 hp)
    have hpos : 0 < ∏ p ∈ S0, p := prod_pos_of_primes hSpr
    positivity
  calc ((k.factorial : ℝ) / (((∏ p ∈ S0, p : ℕ) : ℝ) ^ 2)) *
          ((a : ℝ) / (∑ p ∈ 𝒞 a, (1 : ℝ) / p)) ^ k * e1 k a
      = ((a : ℝ) ^ k * (1 / (((∏ p ∈ S0, p : ℕ) : ℝ) ^ 2))) *
          ((k.factorial : ℝ) * e1 k a / (∑ p ∈ 𝒞 a, (1 : ℝ) / p) ^ k) := by
        rw [div_pow]; ring
    _ ≤ ((a : ℝ) ^ k * (1 / (((∏ p ∈ S0, p : ℕ) : ℝ) ^ 2))) * 1 := by gcongr
    _ ≤ (a : ℝ) ^ k * e2 k a := by rw [mul_one]; gcongr

/-! ### Section 4: Unified Fixed-`Qm` Fiber Theorem and Complete Proofs for `k ≥ 4` -/

lemma qmMin_ge_five {k n Qm : ℕ} (hk : 2 ≤ k) (hQm : Qm ∈ QMSet k n)
    (hka : k ≤ (𝒞 (qmMin Qm)).card) :
    5 ≤ qmMin Qm := by
  simp only [QMSet, 𝒠, 𝒾] at hQm
  have hne : Qm.primeFactors.Nonempty := 𝓇.mp (by omega)
  have hapr : (qmMin Qm).Prime := 𝒵 (qmMin_mem hne)
  by_contra hlt
  have ha4 : qmMin Qm ≤ 4 := by omega
  have h2le := hapr.two_le
  have h4np : ¬ 𝒥 4 := by decide
  have hpr : qmMin Qm = 2 ∨ qmMin Qm = 3 := by
    rcases (show qmMin Qm = 2 ∨ qmMin Qm = 3 ∨ qmMin Qm = 4 by omega) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at hapr; exact absurd hapr h4np
  rcases hpr with h2 | h3
  · rw [h2] at hka; have h0 : (𝒞 2).card = 0 := by decide
    omega
  · rw [h3] at hka; have h1 : (𝒞 3).card = 1 := by decide
    omega

lemma qm_le_max_pow {k n Qm : ℕ} (hQm : Qm ∈ QMSet k n) :
    Qm ≤ (qmMax Qm) ^ (k - 1) := by
  simp only [QMSet, 𝒠, 𝒾] at hQm
  calc Qm = ∏ p ∈ Qm.primeFactors, p := (𝒱 hQm.2.1).symm
    _ ≤ ∏ _p ∈ Qm.primeFactors, qmMax Qm := 𝕏 fun p hp => le_qmMax hp
    _ = (qmMax Qm) ^ (k - 1) := by rw [𝔗, hQm.2.2]

lemma min_pow_le_qm {k n Qm : ℕ} (hQm : Qm ∈ QMSet k n) :
    (qmMin Qm) ^ (k - 1) ≤ Qm := by
  simp only [QMSet, 𝒠, 𝒾] at hQm
  calc (qmMin Qm) ^ (k - 1)
      = ∏ _p ∈ Qm.primeFactors, qmMin Qm := by rw [𝔗, hQm.2.2]
    _ ≤ ∏ p ∈ Qm.primeFactors, p := 𝕏 fun p hp => qmMin_le hp
    _ = Qm := 𝒱 hQm.2.1

lemma prod_lt_a_pow {k a : ℕ} {S : Finset ℕ} (hk : 1 ≤ k)
    (hS : S ∈ (𝒞 a).powersetCard k) :
    ∏ p ∈ S, p < a ^ k := by
  rcases 𝒡.mp hS with ⟨hsub, hcard⟩
  have hne : S.Nonempty := 𝓇.mp (by omega)
  have hlt : ∏ p ∈ S, p < ∏ _p ∈ S, a := by
    apply 𝕵 (fun p hp => (𝒧 (hsub hp)).pos)
      (fun p hp => 𝓘 (hsub hp)) hne
  rwa [𝔗, hcard] at hlt

-- Core decomposition of a single Qm-fiber into Deficit and Surplus
lemma fiber_sum_split {k n Qm : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hQm : Qm ∈ QMSet k n)
    (hbx : (qmMax Qm : ℝ) < 𝒝 n / Qm) :
    let a := qmMin Qm
    let b := qmMax Qm
    let x := 𝒝 n / Qm
    ∑ Sq ∈ fiber k n Qm,
        (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n) =
      e1 k a * ∑ q ∈ (𝒣 b ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x),
        ((1 : ℝ) / q - 1 / x) -
      ∑ S ∈ (𝒞 a).powersetCard k,
        (1 / ((∏ p ∈ S, p : ℕ) : ℝ)) *
          ∑ q ∈ (𝒣 ⌊x⌋₊ (n / ((∏ p ∈ S, p) * Qm))).filter 𝒥,
            (1 / x - 1 / (q : ℝ)) := by
  intro a b x
  have hQm' := hQm
  simp only [QMSet, 𝒠, 𝒾] at hQm'
  have hQmpos : (0 : ℝ) < Qm := by exact_mod_cast (show 0 < Qm by omega)
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by exact_mod_cast (show 0 < n by omega))
  have hxpos : 0 < x := div_pos hsqn hQmpos
  have hinvx : 1 / x = (Qm : ℝ) / 𝒝 n := by
    dsimp only [x]; field_simp
  have hQmne : Qm.primeFactors.Nonempty := 𝓇.mp (by omega)
  have hab : a ≤ b := qmMin_le (qmMax_mem hQmne)
  -- Express fiber sum as double sum over S then q
  have hdouble :
      ∑ Sq ∈ fiber k n Qm,
        (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n) =
      ∑ S ∈ (𝒞 a).powersetCard k,
        (1 / ((∏ p ∈ S, p : ℕ) : ℝ)) *
          ∑ q ∈ ((𝒰 n).filter (fun q => b < q ∧ (∏ p ∈ S, p) * Qm * q ≤ n)),
            (1 / (q : ℝ) - 1 / x) := by
    dsimp only [fiber]
    rw [𝓛, 𝕬]
    refine 𝒻 rfl fun S _ => ?_
    rw [𝓉, ← 𝓛]
    have hfilt : ((𝒰 n).filter (fun q => b < q)).filter (fun q => (∏ p ∈ S, p) * Qm * q ≤ n) =
        (𝒰 n).filter (fun q => b < q ∧ (∏ p ∈ S, p) * Qm * q ≤ n) := by
      ext q; simp [and_assoc]
    rw [hfilt]
    refine 𝒻 rfl fun q _ => by rw [hinvx]
  rw [hdouble]
  -- For each S in powersetCard k (primesBelow a), split q into q < x and q >= x
  -- Note: if q = x (only possible when x is an integer), 1/q - 1/x = 0!
  have hterm : ∀ S ∈ (𝒞 a).powersetCard k,
      ∑ q ∈ (𝒰 n).filter (fun q => b < q ∧ (∏ p ∈ S, p) * Qm * q ≤ n),
        (1 / (q : ℝ) - 1 / x) =
      ∑ q ∈ (𝒣 b ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x),
        (1 / (q : ℝ) - 1 / x) -
      ∑ q ∈ (𝒣 ⌊x⌋₊ (n / ((∏ p ∈ S, p) * Qm))).filter 𝒥,
        (1 / x - 1 / (q : ℝ)) := by
    intro S hS
    set P := ∏ p ∈ S, p
    have hSpr : ∀ p ∈ S, p.Prime := fun p hp => 𝒧 ((𝒡.mp hS).1 hp)
    have hPpos : 0 < P := prod_pos_of_primes hSpr
    have hPQpos : 0 < P * Qm := 𝓲 hPpos (by omega)
    have hPlt : P < a ^ k := prod_lt_a_pow (by omega) hS
    have hPlt_bQm : P < b * Qm := by
      have haQm : a ^ (k - 1) ≤ Qm := min_pow_le_qm hQm
      have h1 : a ^ k = a * a ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      calc P < a ^ k := hPlt
        _ = a * a ^ (k - 1) := h1
        _ ≤ b * Qm := 𝓩 hab haQm
    have hP_lt_sqn : (P : ℝ) < 𝒝 n := by
      have h1 : (P : ℝ) < (b : ℝ) * Qm := by exact_mod_cast hPlt_bQm
      have h2 : (b : ℝ) * Qm < 𝒝 n := (lt_div_iff₀ hQmpos).mp hbx
      linarith
    -- Split the filter set at (q : ℝ) < x
    set Qset := (𝒰 n).filter (fun q => b < q ∧ P * Qm * q ≤ n)
    rw [← 𝔄 Qset (fun q : ℕ => (q : ℝ) < x)]
    -- First part: Qset.filter (q < x) = (Ioc b ⌊x⌋₊).filter (q.Prime ∧ q < x)
    have hpart1 : Qset.filter (fun q : ℕ => (q : ℝ) < x) =
        (𝒣 b ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x) := by
      ext q
      simp only [Qset, 𝒠, 𝒯, 𝒩]
      constructor
      · rintro ⟨⟨⟨_, hqpr⟩, hqb, _⟩, hqx⟩
        exact ⟨⟨hqb, 𝓮 hqx.le⟩, hqpr, hqx⟩
      · rintro ⟨⟨hqb, _⟩, hqpr, hqx⟩
        have hmulR : ((P * Qm * q : ℕ) : ℝ) < n := by
          push_cast
          have h1 : (Qm : ℝ) * q < 𝒝 n := by
            have := (lt_div_iff₀ hQmpos).mp hqx
            linarith
          have h2 : (P : ℝ) * ((Qm : ℝ) * q) < 𝒝 n * 𝒝 n :=
            mul_lt_mul'' hP_lt_sqn h1 (by positivity) (by positivity)
          rw [𝔈 (by exact_mod_cast (show 0 ≤ n by omega))] at h2
          linarith
        have hmul : P * Qm * q ≤ n := by
          have : (P * Qm * q : ℕ) < n := by exact_mod_cast hmulR
          omega
        have hqn : q ≤ n := le_trans (𝓌 q hPQpos) hmul
        exact ⟨⟨⟨hqn, hqpr⟩, hqb, hmul⟩, hqx⟩
    -- Second part: Qset.filter (¬ q < x), drop any q = x (since 1/q - 1/x = 0)
    have hpart2 : ∑ q ∈ Qset.filter (fun q : ℕ => ¬ (q : ℝ) < x), (1 / (q : ℝ) - 1 / x) =
        - ∑ q ∈ (𝒣 ⌊x⌋₊ (n / (P * Qm))).filter 𝒥, (1 / x - 1 / (q : ℝ)) := by
      rw [← 𝕊]
      refine (𝔶 ?_ ?_ ?_).symm
      · -- (Ioc ⌊x⌋₊ (n/(P*Qm))).filter Prime ⊆ Qset.filter (¬ q < x)
        intro q hq
        simp only [𝒠, 𝒩, Qset, 𝒯] at hq ⊢
        rcases hq with ⟨⟨hgt, hle⟩, hqpr⟩
        have hqx : x < (q : ℝ) := by
          have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ q := by exact_mod_cast (show ⌊x⌋₊ + 1 ≤ q by omega)
          have h2 := 𝓅 x
          linarith
        have hqb : b < q := by
          have : (b : ℝ) < q := lt_trans hbx hqx
          exact_mod_cast this
        have hmul : P * Qm * q ≤ n := by
          calc P * Qm * q ≤ P * Qm * (n / (P * Qm)) := 𝓐 _ hle
            _ ≤ n := 𝔬 n (P * Qm)
        have hqn : q ≤ n := le_trans (𝓌 q hPQpos) hmul
        exact ⟨⟨⟨hqn, hqpr⟩, hqb, hmul⟩, not_lt.mpr hqx.le⟩
      · -- On sdiff, q must equal x so 1/q - 1/x = 0!
        intro q hq
        simp only [𝓶, 𝒠, 𝒩, Qset, 𝒯] at hq
        rcases hq with ⟨⟨⟨⟨_, hqpr⟩, _, hmul⟩, hnotlt⟩, hnot⟩
        have hle : q ≤ n / (P * Qm) := (𝔩 hPQpos).mpr (by rwa [mul_comm])
        have hqle_fl : q ≤ ⌊x⌋₊ := by
          by_contra hgt
          exact hnot ⟨⟨Nat.lt_of_not_le hgt, hle⟩, hqpr⟩
        have hq_ge_x : x ≤ (q : ℝ) := not_lt.mp hnotlt
        have hq_le_x : (q : ℝ) ≤ x := le_trans (by exact_mod_cast hqle_fl) (𝓨 hxpos.le)
        have hqeq : (q : ℝ) = x := le_antisymm hq_le_x hq_ge_x
        rw [hqeq]; ring
      · intro q _; ring
    rw [hpart1, hpart2]; ring
  rw [𝒻 rfl (fun S hS => by rw [hterm S hS])]
  simp_rw [mul_sub]
  rw [𝓬, ← 𝕅]
  rfl

-- Unified Surplus lower bound per S
lemma surplus_per_S_ge {k n Qm : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hQm : Qm ∈ QMSet k n)
    (hka : k ≤ (𝒞 (qmMin Qm)).card)
    (hbx : (qmMax Qm : ℝ) < 𝒝 n / Qm)
    {S : Finset ℕ} (hS : S ∈ (𝒞 (qmMin Qm)).powersetCard k) :
    let x := 𝒝 n / Qm
    let P := ∏ p ∈ S, p
    (𝒝 n / ((P : ℝ) * (4 * (k + 1 : ℕ) * 𝒜 x)) - 4 / 𝒜 x) ≤
      ∑ q ∈ (𝒣 ⌊x⌋₊ (n / (P * Qm))).filter 𝒥, (1 / x - 1 / (q : ℝ)) := by
  intro x P
  have hQm' := hQm
  simp only [QMSet, 𝒠, 𝒾] at hQm'
  have hQmpos : (0 : ℝ) < Qm := by exact_mod_cast (show 0 < Qm by omega)
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by exact_mod_cast (show 0 < n by omega))
  have hxpos : 0 < x := div_pos hsqn hQmpos
  have ha5 : 5 ≤ qmMin Qm := qmMin_ge_five hk hQm hka
  have hQmne : Qm.primeFactors.Nonempty := 𝓇.mp (by omega)
  have hb5 : 5 ≤ qmMax Qm := le_trans ha5 (qmMin_le (qmMax_mem hQmne))
  have hx5 : 5 < x := lt_of_le_of_lt (by exact_mod_cast hb5) hbx
  have hlogx : 0 < 𝒜 x := 𝒳 (by linarith)
  have hSpr : ∀ p ∈ S, p.Prime := fun p hp => 𝒧 ((𝒡.mp hS).1 hp)
  have hPpos : 0 < P := prod_pos_of_primes hSpr
  have hPposR : (0 : ℝ) < P := by exact_mod_cast hPpos
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hPpos
  have hsum_nn : 0 ≤ ∑ q ∈ (𝒣 ⌊x⌋₊ (n / (P * Qm))).filter 𝒥, (1 / x - 1 / (q : ℝ)) := by
    refine 𝓆 fun q hq => ?_
    simp only [𝒠, 𝒩] at hq
    have hqx : x < (q : ℝ) := by
      have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ q := by exact_mod_cast (show ⌊x⌋₊ + 1 ≤ q by omega)
      linarith [𝓅 x]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hxpos hqx.le)
  let y : ℝ := (𝒝 n / P) * x
  by_cases hy2 : y < 2 * x
  · -- Subcase: √n / P < 2 => LHS < 0 <= RHS!
    have hrat : 𝒝 n / P < 2 := lt_of_mul_lt_mul_right hy2 hxpos.le
    have hlhs_neg : 𝒝 n / ((P : ℝ) * (4 * (k + 1 : ℕ) * 𝒜 x)) - 4 / 𝒜 x ≤ 0 := by
      have h1 : 𝒝 n / ((P : ℝ) * (4 * (k + 1 : ℕ) * 𝒜 x)) =
          (𝒝 n / P) / (4 * (k + 1 : ℕ) * 𝒜 x) := by ring
      rw [h1]
      have h2 : (𝒝 n / P) / (4 * (k + 1 : ℕ) * 𝒜 x) ≤
          2 / (4 * (k + 1 : ℕ) * 𝒜 x) := by gcongr
      have h3 : 2 / (4 * ((k + 1 : ℕ) : ℝ) * 𝒜 x) ≤ 4 / 𝒜 x := by
        rw [div_le_div_iff₀ (by positivity) hlogx]
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
        nlinarith
      linarith
    exact le_trans hlhs_neg hsum_nn
  · -- Subcase: y >= 2 * x
    have hy2' : 2 * x ≤ y := not_lt.mp hy2
    have hyeq : y = (n : ℝ) / ((P * Qm : ℕ) : ℝ) := by
      dsimp only [y, x]
      push_cast
      have : 𝒝 n * 𝒝 n = (n : ℝ) := 𝔈 (by positivity)
      field_simp; linarith
    have hfl_y : ⌊y⌋₊ = n / (P * Qm) := by
      rw [hyeq, 𝔓]
    have h2x_le_y_fl : ⌊2 * x⌋₊ ≤ n / (P * Qm) := by
      rw [← hfl_y]; exact 𝔭 hy2'
    have hfl_x_le : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := 𝔭 (by linarith)
    -- Restrict sum to q in (Ioc ⌊2*x⌋₊ (n/(P*Qm))).filter Prime
    have hsub : (𝒣 ⌊2 * x⌋₊ (n / (P * Qm))).filter 𝒥 ⊆
        (𝒣 ⌊x⌋₊ (n / (P * Qm))).filter 𝒥 := by
      intro q hq; simp only [𝒠, 𝒩] at hq ⊢
      exact ⟨⟨lt_of_le_of_lt hfl_x_le hq.1.1, hq.1.2⟩, hq.2⟩
    have hstep1 :
        (((𝒣 ⌊2 * x⌋₊ (n / (P * Qm))).filter 𝒥).card : ℝ) * (1 / (2 * x)) ≤
        ∑ q ∈ (𝒣 ⌊x⌋₊ (n / (P * Qm))).filter 𝒥, (1 / x - 1 / (q : ℝ)) := by
      calc (((𝒣 ⌊2 * x⌋₊ (n / (P * Qm))).filter 𝒥).card : ℝ) * (1 / (2 * x))
          = ∑ _q ∈ (𝒣 ⌊2 * x⌋₊ (n / (P * Qm))).filter 𝒥, (1 / (2 * x)) := by
            rw [𝓵, nsmul_eq_mul]
        _ ≤ ∑ q ∈ (𝒣 ⌊2 * x⌋₊ (n / (P * Qm))).filter 𝒥, (1 / x - 1 / (q : ℝ)) := by
            refine 𝒶 fun q hq => ?_
            simp only [𝒠, 𝒩] at hq
            have hq2x : 2 * x < (q : ℝ) := by
              have h1 : (⌊2 * x⌋₊ : ℝ) + 1 ≤ q := by exact_mod_cast (show ⌊2 * x⌋₊ + 1 ≤ q by omega)
              linarith [𝓅 (2 * x)]
            have hinv : 1 / (q : ℝ) ≤ 1 / (2 * x) := one_div_le_one_div_of_le (by positivity) hq2x.le
            have hhalf : 1 / x - 1 / (2 * x) = 1 / (2 * x) := by field_simp; ring
            linarith
        _ ≤ ∑ q ∈ (𝒣 ⌊x⌋₊ (n / (P * Qm))).filter 𝒥, (1 / x - 1 / (q                  : ℝ)) := by
            refine 𝒨 hsub fun q hq _ => ?_
            simp only [𝒠, 𝒩] at hq
            have hqx : x < (q : ℝ) := by
              have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ q := by exact_mod_cast (show ⌊x⌋₊ + 1 ≤ q by omega)
              linarith [𝓅 x]
            exact sub_nonneg.mpr (one_div_le_one_div_of_le hxpos hqx.le)
    -- Express card as pi(⌊y⌋₊) - pi(⌊2*x⌋₊)
    have hcard : (((𝒣 ⌊2 * x⌋₊ (n / (P * Qm))).filter 𝒥).card : ℝ) =
        (𝒢 ⌊y⌋₊ : ℝ) - (𝒢 ⌊2 * x⌋₊ : ℝ) := by
      have hset : (𝒣 ⌊2 * x⌋₊ (n / (P * Qm))).filter 𝒥 = 𝒰 (n / (P * Qm)) \ 𝒰 ⌊2 * x⌋₊ := by
        ext q; simp only [𝒠, 𝒩, 𝓶, 𝒯]
        constructor
        · rintro ⟨⟨h1, h2⟩, hpr⟩; exact ⟨⟨h2, hpr⟩, fun h => by omega⟩
        · rintro ⟨⟨h2, hpr⟩, hnot⟩
          refine ⟨⟨?_, h2⟩, hpr⟩
          by_contra hle; exact hnot ⟨𝔅 hle, hpr⟩
      rw [hset, 𝔲, 𝔦.mpr (𝔿 h2x_le_y_fl), 𝒸, 𝒸, ← hfl_y, 𝓼 (𝓊 (𝔭 hy2'))]
    -- Upper bound log y <= (k + 1) * log x
    have hy_le_pow : y ≤ x ^ (k + 1) := by
      have hQm_le : (Qm : ℝ) ≤ (qmMax Qm : ℝ) ^ (k - 1) := by exact_mod_cast qm_le_max_pow hQm
      have hQm_lt : (Qm : ℝ) ≤ x ^ (k - 1) :=
        le_trans hQm_le (pow_le_pow_left₀ (by positivity) hbx.le (k - 1))
      have hsqn_le : 𝒝 n ≤ x ^ k := by
        have h1 : 𝒝 n = x * Qm := by dsimp only [x]; field_simp
        rw [h1]
        calc x * Qm ≤ x * x ^ (k - 1) := by gcongr
          _ = x ^ k := by rw [← pow_succ', show (k - 1) + 1 = k by omega]
      calc y = (𝒝 n / P) * x := rfl
        _ ≤ 𝒝 n * x := by gcongr; exact div_le_self hsqn.le hP1
        _ ≤ x ^ k * x := by gcongr
        _ = x ^ (k + 1) := by rw [pow_succ]
    have hy5 : 5 ≤ y := by linarith
    have hlogy_pos : 0 < 𝒜 y := 𝒳 (by linarith)
    have hlogy_le : 𝒜 y ≤ (k + 1 : ℕ) * 𝒜 x := by
      calc 𝒜 y ≤ 𝒜 (x ^ (k + 1)) := 𝒪 (by linarith) hy_le_pow
        _ = (k + 1 : ℕ) * 𝒜 x := 𝓠 x (k + 1)
    have hpi_y : (1 / 2 : ℝ) * y / ((k + 1 : ℕ) * 𝒜 x) ≤ 𝒢 ⌊y⌋₊ := by
      have h1 := pi_ge_half hy5
      refine le_trans ?_ h1
      exact div_le_div_of_nonneg_left (by positivity) hlogy_pos hlogy_le
    have hpi_2x : (𝒢 ⌊2 * x⌋₊ : ℝ) ≤ 8 * x / 𝒜 x := by
      have h1 := pi_le_four (show 1 < 2 * x by linarith)
      have hlog2x : 𝒜 x ≤ 𝒜 (2 * x) := 𝒪 hxpos (by linarith)
      calc (𝒢 ⌊2 * x⌋₊ : ℝ) ≤ 4 * (2 * x) / 𝒜 (2 * x) := h1
        _ ≤ 4 * (2 * x) / 𝒜 x := div_le_div_of_nonneg_left (by positivity) hlogx hlog2x
        _ = 8 * x / 𝒜 x := by ring
    refine le_trans ?_ hstep1
    rw [hcard]
    have hdiff : ((1 / 2 : ℝ) * y / ((k + 1 : ℕ) * 𝒜 x) - 8 * x / 𝒜 x) * (1 / (2 * x)) = 𝒝 n / ((P : ℝ) * (4 * (k + 1 : ℕ) * 𝒜 x)) - 4 / 𝒜 x := by
      dsimp only [y]
      field_simp
      ring
    rw [← hdiff]
    gcongr

-- Combined fiber bound
lemma fiber_sum_le_general {k n Qm : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hQm : Qm ∈ QMSet k n)
    (hka : k ≤ (𝒞 (qmMin Qm)).card)
    (hbx : (qmMax Qm : ℝ) < 𝒝 n / Qm) :
    let a := qmMin Qm
    let b := qmMax Qm
    let x := 𝒝 n / Qm
    let D := ∑ q ∈ (𝒣 b ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x),
      ((1 : ℝ) / q - 1 / x)
    ∑ Sq ∈ fiber k n Qm,
        (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n) ≤
      (4 + D * 𝒜 x) / 𝒜 x * e1 k a - 𝒝 n / (4 * (k + 1 : ℕ) * 𝒜 x) * e2 k a := by
  intro a b x D
  have ha5 : 5 ≤ a := qmMin_ge_five hk hQm hka
  have hQm' := hQm
  simp only [QMSet, 𝒠, 𝒾] at hQm'
  have hQmne : Qm.primeFactors.Nonempty := 𝓇.mp (by omega)
  have hb5 : 5 ≤ b := le_trans ha5 (qmMin_le (qmMax_mem hQmne))
  have hx5 : 5 < x := lt_of_le_of_lt (by exact_mod_cast hb5) hbx
  have hlogx : 0 < 𝒜 x := 𝒳 (by linarith)
  rw [fiber_sum_split hk hn hQm hbx]
  have hsurp :
      𝒝 n / (4 * (k + 1 : ℕ) * 𝒜 x) * e2 k a - (4 / 𝒜 x) * e1 k a ≤
      ∑ S ∈ (𝒞 a).powersetCard k,
        (1 / ((∏ p ∈ S, p : ℕ) : ℝ)) *
          ∑ q ∈ (𝒣 ⌊x⌋₊ (n / ((∏ p ∈ S, p) * Qm))).filter 𝒥,
            (1 / x - 1 / (q : ℝ)) := by
    have hterm : ∑ S ∈ (𝒞 a).powersetCard k,
        (1 / ((∏ p ∈ S, p : ℕ) : ℝ)) *
          (𝒝 n / (((∏ p ∈ S, p : ℕ) : ℝ) * (4 * (k + 1 : ℕ) * 𝒜 x)) - 4 / 𝒜 x) = 𝒝 n / (4 * (k + 1 : ℕ) * 𝒜 x) * e2 k a - (4 / 𝒜 x) * e1 k a := by
      dsimp only [e1, e2]
      simp_rw [mul_sub]
      rw [𝓬, 𝓉, 𝓉]
      congr 1
      · refine 𝒻 rfl fun S _ => by ring
      · refine 𝒻 rfl fun S _ => by ring
    rw [← hterm]
    refine 𝒶 fun S hS => ?_
    exact mul_le_mul_of_nonneg_left (surplus_per_S_ge hk hn hQm hka hbx hS) (by positivity)
  have hrew : (4 + D * 𝒜 x) / 𝒜 x * e1 k a = e1 k a * D + (4 / 𝒜 x) * e1 k a := by
    field_simp; ring
  change e1 k a * D -
      ∑ S ∈ (𝒞 a).powersetCard k,
        (1 / ((∏ p ∈ S, p : ℕ) : ℝ)) *
          ∑ q ∈ (𝒣 ⌊x⌋₊ (n / ((∏ p ∈ S, p) * Qm))).filter 𝒥,
            (1 / x - 1 / (q : ℝ)) ≤ _
  linarith

-- Key universal bound: (4 + D * log x) / C <= 5 for ALL b >= 5 and ALL x > b!
lemma four_add_D_log_div_C_le_five {b : ℕ} {x : ℝ} (hb : 5 ≤ b) (hbx : (b : ℝ) < x) :
    let D := ∑ q ∈ (𝒣 b ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x),
      ((1 : ℝ) / q - 1 / x)
    (4 + D * 𝒜 x) ≤ 5 * (x / b) := by
  intro D
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hxpos : 0 < x := by linarith
  have hC1 : 1 < x / b := (one_lt_div hbpos).mpr hbx
  have hlogb_ge : (3 / 2 : ℝ) < 𝒜 b := by
    -- log 5 > 3/2 since exp(3/2) = exp(1)*sqrt(exp 1) < 2.72 * 1.65 = 4.49 < 5!
    -- Even simpler: 5 > 4 = 2^2, Wait: log 4 = 1.386 < 1.5!
    -- Use Real.exp(3/2) < 5 <=> Real.exp 3 < 25!
    -- Real.exp 3 = (Real.exp 1)^3 < (2.7183)^3 = 20.086 < 25!!
    have hexp1 : 𝒤 1 < 2.72 := by linarith [𝔱]
    have h3 : 𝒤 3 < 25 := by
      have : 𝒤 3 = (𝒤 1) ^ (3 : ℕ) := by rw [← 𝓣]; norm_num
      rw [this]
      have hpos : 0 ≤ 𝒤 1 := (𝓰 1).le
      nlinarith [sq_nonneg (𝒤 1)]
    have h32 : 𝒤 (3 / 2 : ℝ) < 5 := by
      have hsq : (𝒤 (3 / 2 : ℝ)) ^ 2 = 𝒤 3 := by
        rw [sq, ← 𝓡]; norm_num
      have hpos : 0 ≤ 𝒤 (3 / 2 : ℝ) := (𝓰 _).le
      nlinarith
    have hb5 : (5 : ℝ) ≤ b := by exact_mod_cast hb
    rw [𝔟 hbpos]
    linarith
  have hlogb_pos : 0 < 𝒜 (b : ℝ) := by linarith
  have hlogx_pos : 0 < 𝒜 x := 𝒳 (by linarith [show (5 : ℝ) ≤ b by exact_mod_cast hb])
  by_cases hC2 : x / b ≤ 2
  · -- Subregime 1 < C <= 2: use sum_deficit_Ioo_le!
    have hD : D ≤ 𝒜 4 * (x / b - 1) / 𝒜 b := sum_deficit_Ioo_le (by omega) hbx
    have hlogx_le : 𝒜 x ≤ 𝒜 b + 𝒜 2 := by
      have hx2b : x ≤ 2 * b := by
        have := (div_le_iff₀ hbpos).mp hC2; linarith
      calc 𝒜 x ≤ 𝒜 (2 * b) := 𝒪 hxpos hx2b
        _ = 𝒜 2 + 𝒜 b := 𝔸 (by norm_num) hbpos.ne'
        _ = 𝒜 b + 𝒜 2 := by ring
    have h1 : D * 𝒜 x ≤ (𝒜 4 * (x / b - 1) / 𝒜 b) * (𝒜 b + 𝒜 2) :=
      mul_le_mul hD hlogx_le hlogx_pos.le (div_nonneg (mul_nonneg (𝓀 (by norm_num)) (by linarith)) hlogb_pos.le)
    have h2 : (𝒜 4 * (x / b - 1) / 𝒜 b) * (𝒜 b + 𝒜 2) = 𝒜 4 * (x / b - 1) * (1 + 𝒜 2 / 𝒜 b) := by
      field_simp
    have h3 : 𝒜 2 / 𝒜 b < 0.5 := by
      rw [div_lt_iff₀ hlogb_pos]
      linarith [𝒦]
    have h4 : 𝒜 4 * (1 + 𝒜 2 / 𝒜 b) ≤ 2.1 := by
      nlinarith [log_four_lt, 𝓀 (show (1 : ℝ) ≤ 4 by norm_num)]
    have h5 : D * 𝒜 x ≤ 2.1 * (x / b - 1) := by
      have : 𝒜 4 * (x / b - 1) * (1 + 𝒜 2 / 𝒜 b) =
          (x / b - 1) * (𝒜 4 * (1 + 𝒜 2 / 𝒜 b)) := by ring
      nlinarith
    linarith
  · -- Subregime C > 2: use sum_inv_primes_Ioc_le!
    have hC2' : 2 < x / b := not_le.mp hC2
    have hD1 : D ≤ ∑ q ∈ (𝒣 b ⌊x⌋₊).filter 𝒥, (1 : ℝ) / q := by
      have hsub : (𝒣 b ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x) ⊆
          (𝒣 b ⌊x⌋₊).filter 𝒥 := by
        intro q hq; simp only [𝒠] at hq ⊢; exact ⟨hq.1, hq.2.1⟩
      calc D ≤ ∑ q ∈ (𝒣 b ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x), (1 : ℝ) / q := by
            refine 𝒶 fun q _ => by linarith [show (0 : ℝ) < 1 / x by positivity]
        _ ≤ ∑ q ∈ (𝒣 b ⌊x⌋₊).filter 𝒥, (1                  : ℝ) / q := 𝒨 hsub fun _ _ _ => by positivity
    have hD2 : D ≤ 𝒜 4 * (1 / 𝒜 b + 𝒜 (𝒜 x / 𝒜 b)) :=
      hD1.trans (sum_inv_primes_Ioc_le (by omega) hbx)
    set u := 𝒜 (x / b)
    have hu : 0 < u := 𝒳 hC1
    have hCeq : x / b = 𝒤 u := (𝔞 (by linarith)).symm
    have hlogxeq : 𝒜 x = 𝒜 b + u := by
      dsimp only [u]; rw [𝓎 hxpos.ne' hbpos.ne']; ring
    have hlograt : 𝒜 (𝒜 x / 𝒜 b) ≤ u / 𝒜 b := by
      have h1 := 𝒷 (div_pos hlogx_pos hlogb_pos)
      have h2 : 𝒜 x / 𝒜 b - 1 = u / 𝒜 b := by
        rw [hlogxeq]; field_simp; ring
      linarith
    have hDlog : D * 𝒜 x ≤ 𝒜 4 * (1 + u) * (1 + 2 / 3 * u) := by
      have h1 : 1 / 𝒜 b + 𝒜 (𝒜 x / 𝒜 b) ≤ (1 + u) / 𝒜 b := by
        have : 1 / 𝒜 b + u / 𝒜 b = (1 + u) / 𝒜 b := by ring
        linarith
      have h2 : D ≤ 𝒜 4 * ((1 + u) / 𝒜 b) :=
        le_trans hD2 (mul_le_mul_of_nonneg_left h1 (𝓀 (by norm_num)))
      have h3 : (𝒜 4 * ((1 + u) / 𝒜 b)) * 𝒜 x = 𝒜 4 * (1 + u) * (1 + u / 𝒜 b) := by
        rw [hlogxeq]; field_simp
      have h4 : u / 𝒜 b ≤ 2 / 3 * u := by
        rw [div_le_iff₀ hlogb_pos]; nlinarith
      have h5 : D * 𝒜 x ≤ 𝒜 4 * (1 + u) * (1 + u / 𝒜 b) := by
        rw [← h3]; exact mul_le_mul_of_nonneg_right h2 hlogx_pos.le
      have hlog4nn : 0 ≤ 𝒜 4 := 𝓀 (by norm_num)
      have h6 : 𝒜 4 * (1 + u) * (1 + u / 𝒜 b) ≤ 𝒜 4 * (1 + u) * (1 + 2 / 3 * u) := by
        gcongr
      exact h5.trans h6
    have hexp_ge : 1 + u + u ^ 2 / 2 ≤ x / b := by
      rw [hCeq]
      have h := 𝔆 hu.le 3
      simp [𝓢, 𝓃] at h
      linarith
    -- Since C > 2, 4 + D*log x <= 2*C + 1.39*(5/3)*(1 + u + u^2/2) <= 2*C + 2.32*C < 5*C!
    have hpoly : (1 + u) * (1 + 2 / 3 * u) ≤ (5 / 3 : ℝ) * (1 + u + u ^ 2 / 2) := by nlinarith
    have hlog4nn : 0 ≤ 𝒜 4 := 𝓀 (by norm_num)
    have hDlog2 : D * 𝒜 x ≤ 𝒜 4 * (5 / 3 : ℝ) * (x / b) := by
      calc D * 𝒜 x ≤ 𝒜 4 * ((1 + u) * (1 + 2 / 3 * u)) := by linarith
        _ ≤ 𝒜 4 * ((5 / 3        : ℝ) * (1 + u + u ^ 2 / 2)) := by gcongr
        _ ≤ 𝒜 4 * ((5 / 3        : ℝ) * (x / b)) := by gcongr
        _ = 𝒜 4 * (5 / 3        : ℝ) * (x / b) := by ring
    nlinarith [log_four_lt]

-- Wait: fix Subregime 1 < C <= 2 cleanly (no intermediate false hDlog <= C)!
lemma fiber_le_zero_of_Radj_ge {k n Qm : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hQm : Qm ∈ QMSet k n)
    (hRadj : k ≤ (𝒞 (qmMin Qm)).card →
      20 * ((k + 1 : ℕ) : ℝ) * e1 k (qmMin Qm) ≤ ((qmMax Qm * Qm : ℕ) : ℝ) * e2 k (qmMin Qm)) :
    ∑ Sq ∈ fiber k n Qm,
      (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n) ≤ 0 := by
  by_cases hka : k ≤ (𝒞 (qmMin Qm)).card
  · by_cases hbx : (qmMax Qm : ℝ) < 𝒝 n / Qm
    · have hgen := fiber_sum_le_general hk hn hQm hka hbx
      have ha5 : 5 ≤ qmMin Qm := qmMin_ge_five hk hQm hka
      have hQm' := hQm
      simp only [QMSet, 𝒠, 𝒾] at hQm'
      have hQmne : Qm.primeFactors.Nonempty := 𝓇.mp (by omega)
      have hb5 : 5 ≤ qmMax Qm := le_trans ha5 (qmMin_le (qmMax_mem hQmne))
      have hx5 : 5 < 𝒝 n / Qm := lt_of_le_of_lt (by exact_mod_cast hb5) hbx
      have hlogx : 0 < 𝒜 (𝒝 n / Qm) := 𝒳 (by linarith)
      have h45 := four_add_D_log_div_C_le_five hb5 hbx
      have hRadj' := hRadj hka
      have he1nn : 0 ≤ e1 k (qmMin Qm) := (e1_pos hka).le
      have hQmpos : (0 : ℝ) < Qm := by exact_mod_cast (show 0 < Qm by omega)
      have hbpos : (0 : ℝ) < qmMax Qm := by exact_mod_cast (show 0 < qmMax Qm by omega)
      have hC_mul : (𝒝 n / Qm / qmMax Qm) * ((qmMax Qm * Qm : ℕ) : ℝ) = 𝒝 n := by
        push_cast; field_simp
      set D := ∑ q ∈ (𝒣 (qmMax Qm) ⌊𝒝 n / Qm⌋₊).filter
          (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n / Qm),
        ((1 : ℝ) / q - 1 / (𝒝 n / Qm))
      have hkey : (4 + D * 𝒜 (𝒝 n / Qm)) * e1 k (qmMin Qm) ≤ 𝒝 n / (4 * (k + 1 : ℕ)) * e2 k (qmMin Qm) := by
        have hCpos : 0 < 𝒝 n / Qm / qmMax Qm := by positivity
        calc (4 + D * 𝒜 (𝒝 n / Qm)) * e1 k (qmMin Qm)
            ≤ (5 * (𝒝 n / Qm / qmMax Qm)) * e1 k (qmMin Qm) := by gcongr
          _ = (𝒝 n / Qm / qmMax Qm) / (4 * (k + 1         : ℕ)) *
                (20 * ((k + 1 : ℕ) : ℝ) * e1 k (qmMin Qm)) := by field_simp; ring
          _ ≤ (𝒝 n / Qm / qmMax Qm) / (4 * (k + 1         : ℕ)) *
                (((qmMax Qm * Qm : ℕ) : ℝ) * e2 k (qmMin Qm)) := by gcongr
          _ = 𝒝 n / (4 * (k + 1         : ℕ)) * e2 k (qmMin Qm) := by
                have : (𝒝 n / Qm / qmMax Qm) / (4 * (k + 1 : ℕ)) *
                    (((qmMax Qm * Qm : ℕ) : ℝ) * e2 k (qmMin Qm)) =
                  ((𝒝 n / Qm / qmMax Qm) * ((qmMax Qm * Qm : ℕ) : ℝ)) /
                    (4 * (k + 1 : ℕ)) * e2 k (qmMin Qm) := by ring
                rw [this, hC_mul]
      have hdiv : (4 + D * 𝒜 (𝒝 n / Qm)) / 𝒜 (𝒝 n / Qm) * e1 k (qmMin Qm) ≤ 𝒝 n / (4 * (k + 1 : ℕ) * 𝒜 (𝒝 n / Qm)) * e2 k (qmMin Qm) := by
        have h1 : 𝒝 n / (4 * (k + 1 : ℕ) * 𝒜 (𝒝 n / Qm)) * e2 k (qmMin Qm) =
            (𝒝 n / (4 * (k + 1 : ℕ)) * e2 k (qmMin Qm)) / 𝒜 (𝒝 n / Qm) := by ring
        have h2 : (4 + D * 𝒜 (𝒝 n / Qm)) / 𝒜 (𝒝 n / Qm) * e1 k (qmMin Qm) =
            ((4 + D * 𝒜 (𝒝 n / Qm)) * e1 k (qmMin Qm)) / 𝒜 (𝒝 n / Qm) := by ring
        rw [h1, h2]
        exact div_le_div_of_nonneg_right hkey hlogx.le
      dsimp only at hgen
      change ∑ Sq ∈ fiber k n Qm,
          (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n) ≤
        (4 + D * 𝒜 (𝒝 n / Qm)) / 𝒜 (𝒝 n / Qm) * e1 k (qmMin Qm) - 𝒝 n / (4 * (k + 1 : ℕ) * 𝒜 (𝒝 n / Qm)) * e2 k (qmMin Qm) at hgen
      linarith
    · -- Case b >= x: every term is <= 0!
      have hbx' : 𝒝 n / Qm ≤ qmMax Qm := not_lt.mp hbx
      refine 𝔊 fun Sq hSq => ?_
      simp only [fiber, 𝒠, 𝒲] at hSq
      have hqgt : (qmMax Qm : ℝ) < Sq.2 := by exact_mod_cast hSq.1.2.2
      have hQm' := hQm
      simp only [QMSet, 𝒠, 𝒾] at hQm'
      have hQmpos : (0 : ℝ) < Qm := by exact_mod_cast (show 0 < Qm by omega)
      have hsqn : 0 < 𝒝 n := 𝓂.mpr (by exact_mod_cast (show 0 < n by omega))
      have hqx : 𝒝 n / Qm < Sq.2 := lt_of_le_of_lt hbx' hqgt
      have hterm : 1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n ≤ 0 := by
        have h1 : (Qm : ℝ) / 𝒝 n = 1 / (𝒝 n / Qm) := by field_simp
        rw [h1]
        exact sub_nonpos.mpr (one_div_le_one_div_of_le (div_pos hsqn hQmpos) hqx.le)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hterm
  · -- Empty fiber!
    have hemp : fiber k n Qm = ∅ := by
      rw [𝓚]
      intro Sq hSq
      simp only [fiber, 𝒠, 𝒲, 𝒡] at hSq
      have := 𝓫 hSq.1.1.1
      omega
    rw [hemp, 𝔌]

-- Helper: log 5 > 3 / 2
lemma three_half_lt_log_five : (3 / 2 : ℝ) < 𝒜 5 := by
  have hexp1 : 𝒤 1 < 2.72 := by linarith [𝔱]
  have h3 : 𝒤 3 < 25 := by
    have : 𝒤 3 = (𝒤 1) ^ (3 : ℕ) := by rw [← 𝓣]; norm_num
    rw [this]
    have hpos : 0 ≤ 𝒤 1 := (𝓰 1).le
    nlinarith [sq_nonneg (𝒤 1)]
  have h32 : 𝒤 (3 / 2 : ℝ) < 5 := by
    have hsq : (𝒤 (3 / 2 : ℝ)) ^ 2 = 𝒤 3 := by
      rw [sq, ← 𝓡]; norm_num
    have hpos : 0 ≤ 𝒤 (3 / 2 : ℝ) := (𝓰 _).le
    nlinarith
  rw [𝔟 (by norm_num)]
  exact h32

-- Monotonicity of (4 + log 4 * (1/log b + log(log(C*b)/log b)) * log(C*b)) / C for C >= C0 >= 1, b >= 5!
lemma deficit_over_C_anti {b : ℕ} {C0 C : ℝ} (hb : 5 ≤ b) (hC0 : 1 ≤ C0) (hC : C0 ≤ C) :
    (4 + 𝒜 4 * (1 / 𝒜 b + 𝒜 (𝒜 (C * b) / 𝒜 b)) * 𝒜 (C * b)) / C ≤
    (4 + 𝒜 4 * (1 / 𝒜 b + 𝒜 (𝒜 (C0 * b) / 𝒜 b)) * 𝒜 (C0 * b)) / C0 := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hL : (3 / 2 : ℝ) < 𝒜 b := lt_of_lt_of_le three_half_lt_log_five
    (𝒪 (by norm_num) (by exact_mod_cast hb))
  have hLpos : 0 < 𝒜 (b : ℝ) := by linarith
  have hC0pos : 0 < C0 := by linarith
  have hCpos : 0 < C := by linarith
  have hlogC0b : 𝒜 b ≤ 𝒜 (C0 * b) := 𝒪 hbpos (by nlinarith)
  set L := 𝒜 (b        : ℝ)
  set M := 𝒜 (C0 * b) / L
  have hM1 : 1 ≤ M := (one_le_div hLpos).mpr hlogC0b
  have hMpos : 0 < M := by linarith
  have hML : M * L = 𝒜 (C0 * b) := div_mul_cancel₀ _ hLpos.ne'
  set v := 𝒜 (C / C0)
  have hv0 : 0 ≤ v := 𝓀 ((one_le_div hC0pos).mpr hC)
  have hrat : C / C0 = 𝒤 v := (𝔞 (div_pos hCpos hC0pos)).symm
  have hexp : 1 + v + v ^ 2 / 2 ≤ C / C0 := by
    rw [hrat]
    have h := 𝔆 hv0 3
    simp [𝓢, 𝓃] at h
    linarith
  have hlogCb : 𝒜 (C * b) = M * L + v := by
    have h1 : C * b = (C / C0) * (C0 * b) := by field_simp
    rw [h1, 𝔸 (div_pos hCpos hC0pos).ne' (mul_pos hC0pos hbpos).ne', hML]
    ring
  have hlograt : 𝒜 (𝒜 (C * b) / L) ≤ 𝒜 M + v / (M * L) := by
    have h1 : 𝒜 (C * b) / L = M * (1 + v / (M * L)) := by
      rw [hlogCb]; field_simp
    have hpos1 : 0 < 1 + v / (M * L) := by positivity
    rw [h1, 𝔸 hMpos.ne' hpos1.ne']
    have h2 := 𝒷 hpos1
    linarith
  have hlog4nn : 0 ≤ 𝒜 4 := 𝓀 (by norm_num)
  have hlogMnn : 0 ≤ 𝒜 M := 𝓀 hM1
  have hlogCbpos : 0 < 𝒜 (C * b) := by rw [hlogCb]; positivity
  -- Expand LHS numerator <= A + B * v + D * v^2
  have hnum :
      4 + 𝒜 4 * (1 / L + 𝒜 (𝒜 (C * b) / L)) * 𝒜 (C * b) ≤
      (4 + 𝒜 4 * (1 / L + 𝒜 M) * (M * L)) +
      (𝒜 4 * (1 + 1 / L + 𝒜 M)) * v +
      (𝒜 4 / (M * L)) * v ^ 2 := by
    have h1 : 𝒜 4 * (1 / L + 𝒜 (𝒜 (C * b) / L)) * 𝒜 (C * b) ≤ 𝒜 4 * (1 / L + 𝒜 M + v / (M * L)) * (M * L + v) := by
      have hinner : 1 / L + 𝒜 (𝒜 (C * b) / L) ≤ 1 / L + 𝒜 M + v / (M * L) := by
        linarith
      have hmlv : 0 ≤ M * L + v := by positivity
      calc 𝒜 4 * (1 / L + 𝒜 (𝒜 (C * b) / L)) * 𝒜 (C * b)
          = 𝒜 4 * (1 / L + 𝒜 (𝒜 (C * b) / L)) * (M * L + v) := by rw [hlogCb]
        _ ≤ 𝒜 4 * (1 / L + 𝒜 M + v / (M * L)) * (M * L + v) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hlog4nn) hmlv
    have h2 : 𝒜 4 * (1 / L + 𝒜 M + v / (M * L)) * (M * L + v) = 𝒜 4 * (1 / L + 𝒜 M) * (M * L) + 𝒜 4 * (1 + 1 / L + 𝒜 M) * v +
        (𝒜 4 / (M * L)) * v ^ 2 := by
      have hMne : M ≠ 0 := hMpos.ne'
      have hLne : L ≠ 0 := hLpos.ne'
      field_simp; ring
    linarith
  set A := 4 + 𝒜 4 * (1 / L + 𝒜 M) * (M * L)
  have hApos : 0 < A := by dsimp only [A]; positivity
  have hlin : 𝒜 4 * (1 + 1 / L + 𝒜 M) ≤ A := by
    dsimp only [A]
    have h1L : 1 / L ≤ 2 / 3 := by rw [div_le_iff₀ hLpos]; linarith
    have h4 : 𝒜 4 * (1 + 1 / L) ≤ 4 := by
      have := log_four_lt; nlinarith
    have hMlog : 𝒜 M ≤ (1 / L + 𝒜 M) * (M * L) := by
      have hML1 : 1 ≤ M * L := by nlinarith
      have : 𝒜 M ≤ 𝒜 M * (M * L) := le_mul_of_one_le_right hlogMnn hML1
      have : 0 ≤ (1 / L) * (M * L) := by positivity
      linarith
    have h5 : 𝒜 4 * 𝒜 M ≤ 𝒜 4 * ((1 / L + 𝒜 M) * (M * L)) :=
      mul_le_mul_of_nonneg_left hMlog hlog4nn
    nlinarith
  have hquad : 𝒜 4 / (M * L) ≤ A / 2 := by
    have hML15 : (3 / 2 : ℝ) ≤ M * L := by nlinarith
    have h1 : 𝒜 4 / (M * L) ≤ 𝒜 4 / (3 / 2 : ℝ) :=
      div_le_div_of_nonneg_left hlog4nn (by norm_num) hML15
    have h2 : 4 ≤ A := by dsimp only [A]; linarith [show 0 ≤ 𝒜 4 * (1 / L + 𝒜 M) * (M * L) by positivity]
    linarith [log_four_lt]
  have hbound : 4 + 𝒜 4 * (1 / L + 𝒜 (𝒜 (C * b) / L)) * 𝒜 (C * b) ≤
      A * (C / C0) := by
    calc 4 + 𝒜 4 * (1 / L + 𝒜 (𝒜 (C * b) / L)) * 𝒜 (C * b)
        ≤ A + (𝒜 4 * (1 + 1 / L + 𝒜 M)) * v + (𝒜 4 / (M * L)) * v ^ 2 := hnum
      _ ≤ A + A * v + (A / 2) * v ^ 2 := by
          gcongr
      _ = A * (1 + v + v ^ 2 / 2) := by ring
      _ ≤ A * (C / C0) := mul_le_mul_of_nonneg_left hexp hApos.le
  rw [div_le_div_iff₀ hCpos hC0pos]
  have hmul : (A * (C / C0)) * C0 = A * C := by field_simp
  have : (4 + 𝒜 4 * (1 / L + 𝒜 (𝒜 (C * b) / L)) * 𝒜 (C * b)) * C0 ≤
      (A * (C / C0)) * C0 := mul_le_mul_of_nonneg_right hbound hC0pos.le
  rw [hmul] at this
  have hAeq : A = 4 + 𝒜 4 * (1 / 𝒜 b + 𝒜 (𝒜 (C0 * b) / 𝒜 b)) * 𝒜 (C0 * b) := by
    dsimp only [A, M, L]; rw [hML]
  rwa [← hAeq]

lemma fiber_le_zero_of_C_ge {k n Qm : ℕ} {C0 : ℝ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hQm : Qm ∈ QMSet k n) (hka : k ≤ (𝒞 (qmMin Qm)).card)
    (hC0 : 2 ≤ C0) (hC : C0 * qmMax Qm ≤ 𝒝 n / Qm)
    (hpt : 4 * ((k + 1 : ℕ) : ℝ) *
        (4 + 𝒜 4 * (1 / 𝒜 (qmMax Qm) + 𝒜 (𝒜 (C0 * qmMax Qm) / 𝒜 (qmMax Qm))) * 𝒜 (C0 * qmMax Qm)) * e1 k (qmMin Qm) ≤
      C0 * ((qmMax Qm * Qm : ℕ) : ℝ) * e2 k (qmMin Qm)) :
    ∑ Sq ∈ fiber k n Qm,
      (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n) ≤ 0 := by
  have ha5 : 5 ≤ qmMin Qm := qmMin_ge_five hk hQm hka
  have hQm' := hQm
  simp only [QMSet, 𝒠, 𝒾] at hQm'
  have hQmne : Qm.primeFactors.Nonempty := 𝓇.mp (by omega)
  have hb5 : 5 ≤ qmMax Qm := le_trans ha5 (qmMin_le (qmMax_mem hQmne))
  have hbpos : (0 : ℝ) < qmMax Qm := by exact_mod_cast (show 0 < qmMax Qm by omega)
  have hQmpos : (0 : ℝ) < Qm := by exact_mod_cast (show 0 < Qm by omega)
  set x := 𝒝 n / Qm
  have hbx : (qmMax Qm : ℝ) < x := by nlinarith
  have hx5 : 5 < x := lt_of_le_of_lt (by exact_mod_cast hb5) hbx
  have hlogx : 0 < 𝒜 x := 𝒳 (by linarith)
  have hgen := fiber_sum_le_general hk hn hQm hka hbx
  dsimp only at hgen
  set b := qmMax Qm
  set C := x / b
  have hCge : C0 ≤ C := (le_div_iff₀ hbpos).mpr hC
  have hCpos : 0 < C := by linarith
  have hCb : C * b = x := div_mul_cancel₀ x hbpos.ne'
  set D := ∑ q ∈ (𝒣 b ⌊x⌋₊).filter (fun q          : ℕ => q.Prime ∧ (q : ℝ) < x),
    ((1 : ℝ) / q - 1 / x)
  have hDle : D ≤ 𝒜 4 * (1 / 𝒜 b + 𝒜 (𝒜 x / 𝒜 b)) := by
    have hsub : (𝒣 b ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x) ⊆
        (𝒣 b ⌊x⌋₊).filter 𝒥 := by
      intro q hq; simp only [𝒠] at hq ⊢; exact ⟨hq.1, hq.2.1⟩
    calc D ≤ ∑ q ∈ (𝒣 b ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x), (1 : ℝ) / q := by
          refine 𝒶 fun q _ => by linarith [show (0 : ℝ) < 1 / x by positivity]
      _ ≤ ∑ q ∈ (𝒣 b ⌊x⌋₊).filter 𝒥, (1                  : ℝ) / q := 𝒨 hsub fun _ _ _ => by positivity
      _ ≤ 𝒜 4 * (1 / 𝒜 b + 𝒜 (𝒜 x / 𝒜 b)) :=
          sum_inv_primes_Ioc_le (by omega) hbx
  have hanti := deficit_over_C_anti hb5 (by linarith) hCge
  rw [hCb] at hanti
  have h4D : (4 + D * 𝒜 x) / C ≤
      (4 + 𝒜 4 * (1 / 𝒜 b + 𝒜 (𝒜 (C0 * b) / 𝒜 b)) * 𝒜 (C0 * b)) / C0 := by
    have h1 : 4 + D * 𝒜 x ≤
        4 + 𝒜 4 * (1 / 𝒜 b + 𝒜 (𝒜 x / 𝒜 b)) * 𝒜 x := by
      gcongr
    exact le_trans (div_le_div_of_nonneg_right h1 hCpos.le) hanti
  have he1nn : 0 ≤ e1 k (qmMin Qm) := (e1_pos hka).le
  have hC0pos : 0 < C0 := by linarith
  have hC_mul : C * ((b * Qm : ℕ) : ℝ) = 𝒝 n := by
    have hbne : ((qmMax Qm : ℕ) : ℝ) ≠ 0 := hbpos.ne'
    have hQne : (Qm : ℝ) ≠ 0 := hQmpos.ne'
    dsimp only [C, x, b]; push_cast; field_simp
  have hkey : (4 + D * 𝒜 x) * e1 k (qmMin Qm) ≤ 𝒝 n / (4 * (k + 1 : ℕ)) * e2 k (qmMin Qm) := by
    have hk1pos : (0 : ℝ) < 4 * ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep1 : 4 * ((k + 1 : ℕ) : ℝ) * ((4 + D * 𝒜 x) / C) * e1 k (qmMin Qm) ≤
        ((b * Qm : ℕ) : ℝ) * e2 k (qmMin Qm) := by
      calc 4 * ((k + 1 : ℕ) : ℝ) * ((4 + D * 𝒜 x) / C) * e1 k (qmMin Qm)
          ≤ 4 * ((k + 1 : ℕ) : ℝ) *
              ((4 + 𝒜 4 * (1 / 𝒜 b + 𝒜 (𝒜 (C0 * b) / 𝒜 b)) * 𝒜 (C0 * b)) / C0) * e1 k (qmMin Qm) := by gcongr
        _ = (4 * ((k + 1 : ℕ) : ℝ) *
              (4 + 𝒜 4 * (1 / 𝒜 b + 𝒜 (𝒜 (C0 * b) / 𝒜 b)) * 𝒜 (C0 * b)) * e1 k (qmMin Qm)) / C0 := by ring
        _ ≤ (C0 * ((b * Qm : ℕ) : ℝ) * e2 k (qmMin Qm)) / C0 := by gcongr
        _ = ((b * Qm : ℕ) : ℝ) * e2 k (qmMin Qm) := by field_simp
    have hstep2 : 4 * ((k + 1 : ℕ) : ℝ) * (4 + D * 𝒜 x) * e1 k (qmMin Qm) ≤ 𝒝 n * e2 k (qmMin Qm) := by
      have hmul := mul_le_mul_of_nonneg_left hstep1 hCpos.le
      have hl : C * (4 * ((k + 1 : ℕ) : ℝ) * ((4 + D * 𝒜 x) / C) * e1 k (qmMin Qm)) =
          4 * ((k + 1 : ℕ) : ℝ) * (4 + D * 𝒜 x) * e1 k (qmMin Qm) := by field_simp
      have hr : C * (((b * Qm : ℕ) : ℝ) * e2 k (qmMin Qm)) = 𝒝 n * e2 k (qmMin Qm) := by
        rw [← mul_assoc, hC_mul]
      linarith
    have hdiv : (4 + D * 𝒜 x) * e1 k (qmMin Qm) =
        (4 * ((k + 1 : ℕ) : ℝ) * (4 + D * 𝒜 x) * e1 k (qmMin Qm)) / (4 * (k + 1 : ℕ)) := by
      field_simp
    rw [hdiv, show 𝒝 n / (4 * (k + 1 : ℕ)) * e2 k (qmMin Qm) =
        (𝒝 n * e2 k (qmMin Qm)) / (4 * (k + 1 : ℕ)) by ring]
    exact div_le_div_of_nonneg_right hstep2 hk1pos.le
  have hdiv : (4 + D * 𝒜 x) / 𝒜 x * e1 k (qmMin Qm) ≤ 𝒝 n / (4 * (k + 1 : ℕ) * 𝒜 x) * e2 k (qmMin Qm) := by
    rw [show (4 + D * 𝒜 x) / 𝒜 x * e1 k (qmMin Qm) =
        ((4 + D * 𝒜 x) * e1 k (qmMin Qm)) / 𝒜 x by ring,
      show 𝒝 n / (4 * (k + 1         : ℕ) * 𝒜 x) * e2 k (qmMin Qm) =
        (𝒝 n / (4 * (k + 1         : ℕ)) * e2 k (qmMin Qm)) / 𝒜 x by ring]
    exact div_le_div_of_nonneg_right hkey hlogx.le
  linarith

/-! ### Section 4B: Fast Computable Primality, `g_rat2` Check, and Complete Proofs for `k ≥ 4` -/

def checkPrimeAux (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else checkPrimeAux n (d + 1) fuel

def checkPrime (n : ℕ) : Bool :=
  if n < 2 then false else checkPrimeAux n 2 n

lemma checkPrimeAux_iff (n d fuel : ℕ) (hd : 2 ≤ d) (hfuel : n ≤ d + fuel) :
    checkPrimeAux n d fuel = true ↔ ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [checkPrimeAux, true_iff]
    intro m hdm hmsq
    have : d * d ≤ m * m := 𝓩 hdm hdm
    have : 2 * d ≤ d * d := 𝔮 d hd
    omega
  | succ fuel ih =>
    simp only [checkPrimeAux]
    split_ifs with hgt hdvd
    · simp only [true_iff]
      intro m hdm hmsq
      have : d * d ≤ m * m := 𝓩 hdm hdm
      omega
    · simp only [false_iff, not_forall, not_not]
      have hmod : n % d = 0 := by simpa using hdvd
      exact ⟨d, le_rfl, 𝔅 hgt, 𝕐 hmod⟩
    · rw [ih (d + 1) (by omega) (by omega)]
      have hndvd : ¬ d ∣ n := by
        intro h; have : n % d = 0 := Nat.mod_eq_zero_of_dvd h; simp [this] at hdvd
      constructor
      · intro h m hdm hmsq
        rcases eq_or_lt_of_le hdm with rfl | hlt
        · exact hndvd
        · exact h m hlt hmsq
      · intro h m hdm hmsq
        exact h m (by omega) hmsq

lemma checkPrime_iff (n : ℕ) : checkPrime n = true ↔ n.Prime := by
  dsimp only [checkPrime]
  split_ifs with hlt
  · simp only [false_iff]
    intro hp; have := hp.two_le; omega
  · rw [checkPrimeAux_iff n 2 n le_rfl (by omega)]
    rw [Nat.prime_def_lt']
    have hn2 : 2 ≤ n := 𝔅 hlt
    constructor
    · intro h
      refine ⟨hn2, fun m hm2 hmn hdvd => ?_⟩
      rcases le_or_gt (m * m) n with hmsq | hmsq
      · exact h m hm2 hmsq hdvd
      · rcases hdvd with ⟨q, hq⟩
        have hq2 : 2 ≤ q := by
          rcases (show q = 0 ∨ q = 1 ∨ 2 ≤ q by omega) with rfl | rfl | hq2
          · simp at hq; omega
          · simp at hq; omega
          · exact hq2
        have hqsq : q * q ≤ n := by nlinarith
        exact h q hq2 hqsq ⟨m, by linarith⟩
    · intro ⟨_, h⟩ m hm2 hmsq hdvd
      have hmn : m < n := by nlinarith
      exact h m hm2 hmn hdvd

-- Binary-tree pass (recursion depth 11 for 2048 steps!) verifying g_rat2 bounds for all primes a in [11, 2000]
def checkGOk (a pi' acc' : ℕ) : Bool :=
  if checkPrime a then
    (if 13 ≤ a then 10100 * pi' ≤ acc' else true) &&
    (if 29 ≤ a && a ≤ 100 then 11700 * pi' ≤ acc' else true) &&
    (if 11 ≤ a && a ≤ 23 && a != 13 then 10500 * pi' ≤ acc' else true)
  else true

def runGStep (m pi acc : ℕ) : ℕ × ℕ × Bool :=
  let pi' := if checkPrime m then pi + 1 else pi
  let acc' := acc + (20000 * pi') / (2 * m + 1)
  (pi', acc', checkGOk (m + 1) pi' acc')

def runGTree (m pi acc : ℕ) : ℕ → ℕ × ℕ × Bool
  | 0 => runGStep m pi acc
  | d + 1 =>
    let r1 := runGTree m pi acc d
    if r1.2.2 then runGTree (m + 2 ^ d) r1.1 r1.2.1 d else r1

lemma runGStep_sound (m pi acc : ℕ)
    (hm2 : 2 ≤ m)
    (hpi : pi = 𝒢 (m - 1))
    (hacc : (acc : ℝ) / 10000 ≤
      ∑ j ∈ 𝒺 2 m, (2 : ℝ) * (𝒢 j : ℝ) / (2 * j + 1 : ℕ))
    (hok : (runGStep m pi acc).2.2 = true) :
    (runGStep m pi acc).1 = 𝒢 m ∧
    ((runGStep m pi acc).2.1 : ℝ) / 10000 ≤
      ∑ j ∈ 𝒺 2 (m + 1), (2 : ℝ) * (𝒢 j : ℝ) / (2 * j + 1 : ℕ) ∧
    ∀ a, a = m + 1 → a.Prime →
      (13 ≤ a → (101 / 100 : ℝ) * (𝒞 a).card ≤
        ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p)) ∧
      (29 ≤ a → a ≤ 100 → (117 / 100 : ℝ) * (𝒞 a).card ≤
        ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p)) ∧
      (11 ≤ a → a ≤ 23 → a ≠ 13 → (105 / 100 : ℝ) * (𝒞 a).card ≤
        ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p)) := by
  simp only [runGStep] at hok ⊢
  set pi' := if checkPrime m then pi + 1 else pi
  set acc' := acc + (20000 * pi') / (2 * m + 1)
  have hpi' : pi' = 𝒢 m := by
    dsimp only [pi']
    have hsucc : 𝒢 m =
        (if m.Prime then 𝒢 (m - 1) + 1 else 𝒢 (m - 1)) := by
      have hm1 : m - 1 + 1 = m := by omega
      conv_lhs => rw [← hm1]
      rw [← 𝒸, ← 𝒸, 𝕗, hm1]
      split_ifs with hpr
      · rw [𝓻 (by rw [← hm1]; exact 𝕒 (m - 1))]
      · rfl
    rw [hsucc, hpi]
    by_cases hpr : m.Prime
    · simp [(checkPrime_iff m).mpr hpr, hpr]
    · have hcf : checkPrime m = false := by
        cases hc : checkPrime m
        · rfl
        · exact absurd ((checkPrime_iff m).mp hc) hpr
      simp [hcf, hpr]
  have hacc' : (acc' : ℝ) / 10000 ≤
      ∑ j ∈ 𝒺 2 (m + 1), (2 : ℝ) * (𝒢 j : ℝ) / (2 * j + 1 : ℕ) := by
    rw [𝔛 hm2]
    dsimp only [acc']
    have hdiv : (((20000 * pi') / (2 * m + 1) : ℕ) : ℝ) / 10000 ≤
        (2 : ℝ) * (𝒢 m : ℝ) / (2 * m + 1 : ℕ) := by
      have h1 : (((20000 * pi') / (2 * m + 1) : ℕ) : ℝ) ≤
          ((20000 * pi' : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := 𝔀
      have h2 : ((20000 * pi' : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) / 10000 =
          (2 : ℝ) * (𝒢 m : ℝ) / (2 * m + 1 : ℕ) := by
        rw [hpi']; push_cast; ring
      have h3 := div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 10000)
      linarith
    have hsplit : ((acc + (20000 * pi') / (2 * m + 1) : ℕ) : ℝ) / 10000 =
        (acc : ℝ) / 10000 + (((20000 * pi') / (2 * m + 1) : ℕ) : ℝ) / 10000 := by
      push_cast; ring
    rw [hsplit]
    linarith
  refine ⟨hpi', hacc', ?_⟩
  intro a ha hapr
  subst ha
  have hcp : checkPrime (m + 1) = true := (checkPrime_iff (m + 1)).mpr hapr
  dsimp only [checkGOk] at hok
  simp only [hcp, ite_true, 𝓈] at hok
  have hcard_eq : (𝒞 (m + 1)).card = pi' := by
    rw [𝔳, 𝕕, 𝒸, hpi']
  have hlog_ge := sum_log_div_primesBelow_ge_rat (show 3 ≤ m + 1 by omega)
  have hsum_le : (acc' : ℝ) / 10000 ≤
      ∑ p ∈ 𝒞 (m + 1), 𝒜 (((m + 1 : ℕ) : ℝ) / p) :=
    hacc'.trans hlog_ge
  refine ⟨?_, ?_, ?_⟩
  · intro h13
    have hle : 10100 * pi' ≤ acc' := by
      have := hok.1.1; simp [h13] at this; exact this
    have hleR : (10100 : ℝ) * pi' ≤ acc' := by exact_mod_cast hle
    rw [hcard_eq]; linarith
  · intro h29 h100
    have hle : 11700 * pi' ≤ acc' := by
      have := hok.1.2; simp [h29, h100] at this; exact this
    have hleR : (11700 : ℝ) * pi' ≤ acc' := by exact_mod_cast hle
    rw [hcard_eq]; linarith
  · intro h11 h23 hne13
    have hle : 10500 * pi' ≤ acc' := by
      have := hok.2; simp [h11, h23] at this
      rcases this with hm12 | hok'
      · exfalso; omega
      · exact hok'
    have hleR : (10500 : ℝ) * pi' ≤ acc' := by exact_mod_cast hle
    rw [hcard_eq]; linarith

lemma runGTree_sound (d m pi acc : ℕ)
    (hm2 : 2 ≤ m)
    (hpi : pi = 𝒢 (m - 1))
    (hacc : (acc : ℝ) / 10000 ≤
      ∑ j ∈ 𝒺 2 m, (2 : ℝ) * (𝒢 j : ℝ) / (2 * j + 1 : ℕ))
    (hok : (runGTree m pi acc d).2.2 = true) :
    (runGTree m pi acc d).1 = 𝒢 (m + 2 ^ d - 1) ∧
    ((runGTree m pi acc d).2.1 : ℝ) / 10000 ≤
      ∑ j ∈ 𝒺 2 (m + 2 ^ d), (2 : ℝ) * (𝒢 j : ℝ) / (2 * j + 1 : ℕ) ∧
    ∀ a, m + 1 ≤ a → a ≤ m + 2 ^ d → a.Prime →
      (13 ≤ a → (101 / 100 : ℝ) * (𝒞 a).card ≤
        ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p)) ∧
      (29 ≤ a → a ≤ 100 → (117 / 100 : ℝ) * (𝒞 a).card ≤
        ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p)) ∧
      (11 ≤ a → a ≤ 23 → a ≠ 13 → (105 / 100 : ℝ) * (𝒞 a).card ≤
        ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p)) := by
  induction d generalizing m pi acc with
  | zero =>
    simp only [runGTree, pow_zero, 𝕕] at hok ⊢
    have h := runGStep_sound m pi acc hm2 hpi hacc hok
    exact ⟨h.1, h.2.1, fun a h1 h2 hapr => h.2.2 a (by omega) hapr⟩
  | succ d ih =>
    simp only [runGTree] at hok ⊢
    set r1 := runGTree m pi acc d
    have hr1 : r1.2.2 = true := by
      cases hc : r1.2.2
      · simp [hc] at hok
      · rfl
    simp only [hr1, ite_true] at hok ⊢
    have h1 := ih m pi acc hm2 hpi hacc hr1
    have h2pos : 0 < 2 ^ d := 𝕆 d
    have h2 := ih (m + 2 ^ d) r1.1 r1.2.1 (by omega) (by rw [show m + 2 ^ d - 1 = m + 2 ^ d - 1 from rfl]; exact h1.1) h1.2.1 hok
    have hpow : m + 2 ^ d + 2 ^ d = m + 2 ^ (d + 1) := by ring
    rw [hpow] at h2
    refine ⟨h2.1, h2.2.1, ?_⟩
    intro a hlo hhi hapr
    by_cases hmid : a ≤ m + 2 ^ d
    · exact h1.2.2 a hlo hmid hapr
    · exact h2.2.2 a (by omega) hhi hapr

lemma runGTree_true : (runGTree 2 0 0 11).2.2 = true := by decide

lemma g_bounds_small {a : ℕ} (ha : a ≤ 2000) (hapr : a.Prime) :
    (13 ≤ a → (101 / 100 : ℝ) * (𝒞 a).card ≤
      ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p)) ∧
    (29 ≤ a → a ≤ 100 → (117 / 100 : ℝ) * (𝒞 a).card ≤
      ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p)) ∧
    (11 ≤ a → a ≤ 23 → a ≠ 13 → (105 / 100 : ℝ) * (𝒞 a).card ≤
      ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p)) := by
  by_cases ha3 : 3 ≤ a
  · have h := runGTree_sound 11 2 0 0 le_rfl (by decide) (by simp) runGTree_true
    exact h.2.2 a ha3 (by omega) hapr
  · refine ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩

-- Harmonic sum upper bound for a >= 100 and a >= 2000
lemma sum_inv_primesBelow_le {a : ℕ} (ha : 4 ≤ a) :
    ∑ p ∈ 𝒞 a, (1 : ℝ) / p ≤
      1 / 2 + 𝒜 4 * (1 / 𝒜 3 + 𝒜 (𝒜 a / 𝒜 3)) := by
  have hsplit : 𝒞 a = insert 2 ((𝒣 2 (a - 1)).filter 𝒥) := by
    ext p
    simp only [𝒿, 𝓁, 𝒠, 𝒩]
    constructor
    · rintro ⟨hpa, hpr⟩
      have h2 := hpr.two_le
      rcases eq_or_lt_of_le h2 with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hgt, by omega⟩, hpr⟩
    · rintro (rfl | ⟨⟨_, hle⟩, hpr⟩)
      · exact ⟨by omega, 𝔜⟩
      · exact ⟨by omega, hpr⟩
  rw [hsplit, 𝒴 (by simp)]
  have h1 := sum_inv_primes_Ioc_le_nat (B := 2) (X := a - 1) le_rfl (by omega)
  have hlog3 : 0 < 𝒜 (3 : ℝ) := 𝒳 (by norm_num)
  have hlogam1 : 0 < 𝒜 ((a - 1 : ℕ) : ℝ) := 𝒳 (by exact_mod_cast (show 1 < a - 1 by omega))
  have hloga : 𝒜 ((a - 1 : ℕ) : ℝ) ≤ 𝒜 (a : ℝ) := 𝒪 (by exact_mod_cast (show 0 < a - 1 by omega))
      (by exact_mod_cast (show a - 1 ≤ a by omega))
  have hlog4nn : 0 ≤ 𝒜 4 := 𝓀 (by norm_num)
  have h2 : 𝒜 (𝒜 ((a - 1 : ℕ) : ℝ) / 𝒜 (2 + 1 : ℕ)) ≤ 𝒜 (𝒜 a / 𝒜 3) := by
    rw [show ((2 + 1 : ℕ) : ℝ) = 3 by norm_num]
    exact 𝒪 (div_pos hlogam1 hlog3) (div_le_div_of_nonneg_right hloga hlog3.le)
  rw [show ((2 + 1 : ℕ) : ℝ) = 3 by norm_num] at h1
  have h3 : 𝒜 4 * (1 / 𝒜 3 + 𝒜 (𝒜 ((a - 1 : ℕ) : ℝ) / 𝒜 3)) ≤ 𝒜 4 * (1 / 𝒜 3 + 𝒜 (𝒜 a / 𝒜 3)) :=
    mul_le_mul_of_nonneg_left (by linarith) hlog4nn
  have h2eq : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [h2eq]
  linarith

-- Clean elementary helper: log 3 > 1.09
lemma log_three_gt : (1.09 : ℝ) < 𝒜 3 := by
  -- exp(1.09) < 3 <=> exp(1) * exp(0.09) < 3; exp(1) < 2.7183, exp(0.09) < 1/(1 - 0.09) = 100/91 < 1.099!
  -- 2.7183 * 1.099 = 2.987 < 3!
  have h1 : 𝒤 1 < 2.7183 := by linarith [𝔱]
  have h2 : 𝒤 (0.09 : ℝ) ≤ 100 / 91 := by
    have := 𝔇 (-0.09                   : ℝ)
    have hmul : 𝒤 (0.09 : ℝ) * 𝒤 (-0.09 : ℝ) = 1 := by
      rw [← 𝓡]; norm_num
    have hpos : 0 < 𝒤 (0.09 : ℝ) := 𝓰 _
    nlinarith
  have h3 : 𝒤 (1.09 : ℝ) = 𝒤 1 * 𝒤 (0.09 : ℝ) := by
    rw [← 𝓡]; norm_num
  rw [𝔟 (by norm_num), h3]
  nlinarith [𝓰 (0.09 : ℝ)]

lemma H_le_div_430 {a : ℕ} (ha : 2000 ≤ a) :
    ∑ p ∈ 𝒞 a, (1 : ℝ) / p ≤ (a : ℝ) / 430 := by
  have h1 := sum_inv_primesBelow_le (by omega : 4 ≤ a)
  have haR : (2000 : ℝ) ≤ a := by exact_mod_cast ha
  have hlog3 : (1.09 : ℝ) < 𝒜 3 := log_three_gt
  -- log 2000 < 7.61 since 2000 < 2048 = 2^11 => log 2000 < 11 * log 2 < 7.63!
  have hlog2000_lt : 𝒜 2000 < 7.63 := by
    calc 𝒜 (2000 : ℝ) ≤ 𝒜 (2 ^ (11 : ℕ)) := 𝒪 (by norm_num) (by norm_num)
      _ = 11 * 𝒜 2 := 𝓠 2 11
      _ < 7.63 := by linarith [𝒦]
  -- log 2000 > 7 since exp 7 = (exp 1)^7 < 2.72^7 = 1102 < 2000! Wait: 7.5: 2.7183^7.5... use 2000 > 1024 = 2^10 => log 2000 > 10*0.693 = 6.93!
  have hlog2000_gt : (6.93 : ℝ) < 𝒜 2000 := by
    calc (6.93 : ℝ) < 10 * 𝒜 2 := by linarith [𝒽]
      _ = 𝒜 (2 ^ (10        : ℕ)) := (𝓠 2 10).symm
      _ ≤ 𝒜 (2000        : ℝ) := 𝒪 (by norm_num) (by norm_num)
  -- Bound log a <= log 2000 + (a / 2000 - 1)
  have hloga : 𝒜 (a : ℝ) ≤ 𝒜 2000 + ((a : ℝ) / 2000 - 1) := by
    have h := 𝒷 (show 0 < (a : ℝ) / 2000 by positivity)
    rw [𝓎 (by positivity) (by norm_num)] at h
    linarith
  -- Bound log(log a / log 3) <= log(7.63 / 1.09) + (log a / 7.63 - 1)
  -- Wait: 7.63 / 1.09 = 7! And log 7 < 1.95 since 7 < 8 = 2^3 => log 7 < 3*log 2 = 2.08 (check: 2.08 gives 0.5 + 1.387*(0.918 + 2.08) = 4.658; 2000 / 4.658 = 429.3! Too close! Use log 7 < 1.95 via 7 < exp 1.95? Or 7^2 = 49 < 64 = 2^6? No, 7^3 = 343 < 512, 7 < 7.389 = e^2 => log 7 < 2.00!!)
  -- Check log 7 < 2: exp 2 = (exp 1)^2 > 2.718^2 = 7.387 > 7!
  -- With log 7 < 2: 0.5 + 1.387 * (1/1.09 + 2) = 0.5 + 1.387 * 2.9175 = 4.547, and 2000 / 4.547 = 439.8 > 430!!
  have hlog7 : 𝒜 7 < 2 := by
    rw [𝔡 (by norm_num)]
    have h1 : (2.718 : ℝ) < 𝒤 1 := by linarith [𝓥]
    have h2 : 𝒤 2 = 𝒤 1 * 𝒤 1 := by rw [← 𝓡]; norm_num
    nlinarith
  have hloglog : 𝒜 (𝒜 (a : ℝ) / 𝒜 3) ≤ 2 + ((a : ℝ) / 2000 - 1) / 7.63 := by
    have hpos : 0 < 𝒜 (a : ℝ) / 𝒜 3 := by
      have : 0 < 𝒜 (a : ℝ) := 𝒳 (by linarith)
      positivity
    have hstep := 𝒷 (show 0 < (𝒜 (a : ℝ) / 𝒜 3) / 7 by positivity)
    rw [𝓎 hpos.ne' (by norm_num)] at hstep
    have h7 : 𝒜 (a : ℝ) / 𝒜 3 / 7 - 1 ≤ ((a : ℝ) / 2000 - 1) / 7.63 := by
      have h1 : 𝒜 (a : ℝ) / 𝒜 3 / 7 = 𝒜 (a : ℝ) / (7 * 𝒜 3) := by ring
      rw [h1]
      have h73 : (7.63 : ℝ) < 7 * 𝒜 3 := by linarith
      have h2 : 𝒜 (a : ℝ) / (7 * 𝒜 3) ≤ 𝒜 (a : ℝ) / 7.63 :=
        div_le_div_of_nonneg_left (𝓀 (by linarith)) (by norm_num) h73.le
      have h3 : 𝒜 (a : ℝ) / 7.63 - 1 ≤ ((a : ℝ) / 2000 - 1) / 7.63 := by
        rw [div_sub_one (by norm_num : (7.63 : ℝ) ≠ 0)]
        have : 𝒜 (a : ℝ) - 7.63 ≤ (a : ℝ) / 2000 - 1 := by linarith
        exact div_le_div_of_nonneg_right this (by norm_num)
      linarith
    linarith
  have h13 : (1 : ℝ) / 𝒜 3 < 0.918 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hlog4nn : 0 ≤ 𝒜 4 := 𝓀 (by norm_num)
  have h4 : 1 / 2 + 𝒜 4 * (1 / 𝒜 3 + 𝒜 (𝒜 a / 𝒜 3)) ≤
      (a : ℝ) / 430 := by
    have hsum : 1 / 𝒜 3 + 𝒜 (𝒜 a / 𝒜 3) ≤
        2.918 + ((a : ℝ) / 2000 - 1) / 7.63 := by linarith
    have hnn : 0 ≤ 2.918 + ((a : ℝ) / 2000 - 1) / 7.63 := by
      have : 0 ≤ (a : ℝ) / 2000 - 1 := by linarith
      positivity
    have hmul : 𝒜 4 * (1 / 𝒜 3 + 𝒜 (𝒜 a / 𝒜 3)) ≤
        1.387 * (2.918 + ((a : ℝ) / 2000 - 1) / 7.63) := by
      have := log_four_lt
      nlinarith
    have hlin : (1 / 2 : ℝ) + 1.387 * (2.918 + ((a : ℝ) / 2000 - 1) / 7.63) ≤ (a : ℝ) / 430 := by
      have hrew : (a : ℝ) / 430 - ((1 / 2 : ℝ) + 1.387 * (2.918 + ((a : ℝ) / 2000 - 1) / 7.63)) =
          (a : ℝ) * (1 / 430 - 1.387 / (2000 * 7.63)) - (1 / 2 + 1.387 * (2.918 - 1 / 7.63)) := by ring
      have hnum : (0 : ℝ) ≤ (2000 : ℝ) * (1 / 430 - 1.387 / (2000 * 7.63)) -
          (1 / 2 + 1.387 * (2.918 - 1 / 7.63)) := by norm_num
      have hpos : (0 : ℝ) ≤ 1 / 430 - 1.387 / (2000 * 7.63) := by norm_num
      nlinarith
    linarith
  linarith

lemma H_le_div_25 {a : ℕ} (ha : 100 ≤ a) :
    ∑ p ∈ 𝒞 a, (1 : ℝ) / p ≤ (a : ℝ) / 25 := by
  have h1 := sum_inv_primesBelow_le (by omega : 4 ≤ a)
  have haR : (100 : ℝ) ≤ a := by exact_mod_cast ha
  have hlog3 : (1.09 : ℝ) < 𝒜 3 := log_three_gt
  -- log 100 < 4.86 since 100 < 128 = 2^7 => log 100 < 7 * 0.6932 < 4.86!
  have hlog100_lt : 𝒜 100 < 4.86 := by
    calc 𝒜 (100 : ℝ) ≤ 𝒜 (2 ^ (7 : ℕ)) := 𝒪 (by norm_num) (by norm_num)
      _ = 7 * 𝒜 2 := 𝓠 2 7
      _ < 4.86 := by linarith [𝒦]
  have hloga : 𝒜 (a : ℝ) ≤ 𝒜 100 + ((a : ℝ) / 100 - 1) := by
    have h := 𝒷 (show 0 < (a                          : ℝ) / 100 by positivity)
    rw [𝓎 (by positivity) (by norm_num)] at h
    linarith
  -- 4.86 / 1.09 = 4.458 < 4.46 < exp(1.5) = 4.48! (Earlier: exp(3/2) < 5; wait exp(3/2) = sqrt(e^3) > sqrt(20.08) = 4.481 > 4.46!!)
  have hlog446 : 𝒜 4.46 < 1.5 := by
    rw [𝔡 (by norm_num)]
    have h1 : (2.718 : ℝ) < 𝒤 1 := by linarith [𝓥]
    have h3 : (20 : ℝ) < 𝒤 3 := by
      have : 𝒤 3 = (𝒤 1) ^ (3 : ℕ) := by rw [← 𝓣]; norm_num
      rw [this]; nlinarith [sq_nonneg (𝒤 1)]
    have hsq : (𝒤 (1.5 : ℝ)) ^ 2 = 𝒤 3 := by
      rw [sq, ← 𝓡]; norm_num
    have hpos : 0 ≤ 𝒤 (1.5 : ℝ) := (𝓰 _).le
    nlinarith
  have hloglog : 𝒜 (𝒜 (a : ℝ) / 𝒜 3) ≤ 1.5 + ((a : ℝ) / 100 - 1) / 4.86 := by
    have hpos : 0 < 𝒜 (a : ℝ) / 𝒜 3 := by
      have : 0 < 𝒜 (a : ℝ) := 𝒳 (by linarith)
      positivity
    have hstep := 𝒷 (show 0 < (𝒜 (a : ℝ) / 𝒜 3) / 4.46 by positivity)
    rw [𝓎 hpos.ne' (by norm_num)] at hstep
    have h446 : 𝒜 (a : ℝ) / 𝒜 3 / 4.46 - 1 ≤ ((a : ℝ) / 100 - 1) / 4.86 := by
      have h1 : 𝒜 (a : ℝ) / 𝒜 3 / 4.46 = 𝒜 (a : ℝ) / (4.46 * 𝒜 3) := by ring
      rw [h1]
      have h486 : (4.86 : ℝ) < 4.46 * 𝒜 3 := by linarith
      have h2 : 𝒜 (a : ℝ) / (4.46 * 𝒜 3) ≤ 𝒜 (a : ℝ) / 4.86 :=
        div_le_div_of_nonneg_left (𝓀 (by linarith)) (by norm_num) h486.le
      have h3 : 𝒜 (a : ℝ) / 4.86 - 1 ≤ ((a : ℝ) / 100 - 1) / 4.86 := by
        rw [div_sub_one (by norm_num : (4.86 : ℝ) ≠ 0)]
        exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
      linarith
    linarith
  have h13 : (1 : ℝ) / 𝒜 3 < 0.918 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have h4 : 1 / 2 + 𝒜 4 * (1 / 𝒜 3 + 𝒜 (𝒜 a / 𝒜 3)) ≤
      (a : ℝ) / 25 := by
    have hsum : 1 / 𝒜 3 + 𝒜 (𝒜 a / 𝒜 3) ≤
        2.418 + ((a : ℝ) / 100 - 1) / 4.86 := by linarith
    have hnn : 0 ≤ 2.418 + ((a : ℝ) / 100 - 1) / 4.86 := by
      have : 0 ≤ (a : ℝ) / 100 - 1 := by linarith
      positivity
    have hlog4nn : 0 ≤ 𝒜 4 := 𝓀 (by norm_num)
    have hmul : 𝒜 4 * (1 / 𝒜 3 + 𝒜 (𝒜 a / 𝒜 3)) ≤
        1.387 * (2.418 + ((a : ℝ) / 100 - 1) / 4.86) := by
      have := log_four_lt; nlinarith
    have hlin : (1 / 2 : ℝ) + 1.387 * (2.418 + ((a : ℝ) / 100 - 1) / 4.86) ≤ (a : ℝ) / 25 := by
      have hrew : (a : ℝ) / 25 - ((1 / 2 : ℝ) + 1.387 * (2.418 + ((a : ℝ) / 100 - 1) / 4.86)) =
          (a : ℝ) * (1 / 25 - 1.387 / (100 * 4.86)) - (1 / 2 + 1.387 * (2.418 - 1 / 4.86)) := by ring
      have hnum : (0 : ℝ) ≤ (100 : ℝ) * (1 / 25 - 1.387 / (100 * 4.86)) -
          (1 / 2 + 1.387 * (2.418 - 1 / 4.86)) := by norm_num
      have hpos : (0 : ℝ) ≤ 1 / 25 - 1.387 / (100 * 4.86) := by norm_num
      nlinarith
    linarith
  linarith

-- First 64 primes for 5 <= k <= 64, a >= 2000
def first64Primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
   137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
   227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]

def checkFirst64Ok (k' fact' prod' : ℕ) : Bool :=
  if 5 ≤ k' then 20 * (k' + 1) * (prod' * prod') ≤ fact' * (430 ^ k') else true

def checkFirst64Step : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | p :: ps, k, fact, prod =>
    let k' := k + 1
    let fact' := fact * k'
    let prod' := prod * p
    if checkFirst64Ok k' fact' prod' then checkFirst64Step ps k' fact' prod' else false

lemma first64Primes_len : first64Primes.length = 64 := by decide
lemma first64Primes_nodup : first64Primes.Nodup := by decide
lemma first64Primes_prime : first64Primes.all checkPrime = true := by decide
lemma first64Primes_lt : first64Primes.all (fun p => p < 2000) = true := by decide
lemma checkFirst64Step_run : checkFirst64Step first64Primes 0 1 1 = true := by decide

lemma checkFirst64Step_sound (l : List ℕ) (k fact prod : ℕ)
    (hfact : fact = k.factorial)
    (hrun : checkFirst64Step l k fact prod = true) :
    ∀ j, 1 ≤ j → j ≤ l.length → 5 ≤ k + j →
      20 * (k + j + 1) * ((prod * (l.take j).prod) ^ 2) ≤ (k + j).factorial * 430 ^ (k + j) := by
  induction l generalizing k fact prod with
  | nil => intro j h1 h2; simp at h2; omega
  | cons p ps ih =>
    simp only [checkFirst64Step] at hrun
    have hchk : checkFirst64Ok (k + 1) (fact * (k + 1)) (prod * p) = true := by
      cases hc : checkFirst64Ok (k + 1) (fact * (k + 1)) (prod * p)
      · simp [hc] at hrun
      · rfl
    simp only [hchk, ite_true] at hrun
    intro j hj1 hjlen h5
    cases j with
    | zero => omega
    | succ j' =>
      cases j' with
      | zero =>
        simp only [𝖎, 𝖍, 𝔪, 𝖓, mul_one]
        dsimp only [checkFirst64Ok] at hchk
        simp only [h5, ite_true, decide_eq_true_eq] at hchk
        have hfact1 : fact * (k + 1) = (k + 1).factorial := by
          rw [hfact, 𝔴, mul_comm]
        rw [hfact1] at hchk
        simpa [sq] using hchk
      | succ j'' =>
        have hfact1 : fact * (k + 1) = (k + 1).factorial := by
          rw [hfact, 𝔴, mul_comm]
        have hrec := ih (k + 1) (fact * (k + 1)) (prod * p) hfact1 hrun (j'' + 1)
          (by omega) (by simp at hjlen; omega) (by omega)
        have htake : (p :: ps).take (j'' + 1 + 1) = p :: ps.take (j'' + 1) := rfl
        rw [htake, 𝔪]
        have hidx : k + (j'' + 1 + 1) = k + 1 + (j'' + 1) := by omega
        rw [hidx]
        simpa [mul_assoc] using hrec

-- Exponential growth lemmas
lemma exp_div_nine_ge {k : ℕ} (hk : 65 ≤ k) :
    20 * ((k + 1 : ℕ) : ℝ) ≤ 𝒤 ((k : ℝ) / 9) := by
  induction k, hk using 𝕄 with
  | base =>
    -- exp(65/9) = (exp 1)^7 * exp(2/9) > 2.71828^7 * (1 + 2/9 + 2/81) > 1096.6 * 1.246 > 1366 > 1320
    have h1 : (2.71828 : ℝ) < 𝒤 1 := by linarith [𝓥]
    have h7 : (1096 : ℝ) ≤ (𝒤 1) ^ (7 : ℕ) := by
      have : (1096 : ℝ) ≤ (2.71828 : ℝ) ^ (7 : ℕ) := by norm_num
      exact le_trans this (pow_le_pow_left₀ (by norm_num) h1.le 7)
    have h29 : (1.22 : ℝ) ≤ 𝒤 (2 / 9 : ℝ) := by
      have := 𝔇 (2 / 9 : ℝ); linarith
    have heq : 𝒤 ((65 : ℕ) / (9 : ℝ)) = (𝒤 1) ^ (7 : ℕ) * 𝒤 (2 / 9 : ℝ) := by
      rw [← 𝓣, ← 𝓡]; congr 1; norm_num
    rw [heq, show 20 * ((65 + 1 : ℕ) : ℝ) = 1320 by norm_num]; nlinarith
  | succ k hk ih =>
    have hstep : (10 / 9 : ℝ) ≤ 𝒤 (1 / 9 : ℝ) := by
      have := 𝔇 (1 / 9 : ℝ); linarith
    have heq : 𝒤 (((k + 1 : ℕ) : ℝ) / 9) = 𝒤 ((k : ℝ) / 9) * 𝒤 (1 / 9 : ℝ) := by
      rw [← 𝓡]; congr 1; push_cast; ring
    rw [heq]
    have hkR : (65 : ℝ) ≤ k := by exact_mod_cast hk
    have hstep2 : 20 * ((k + 1 + 1 : ℕ) : ℝ) ≤ 20 * ((k + 1 : ℕ) : ℝ) * (10 / 9 : ℝ) := by
      push_cast; linarith
    calc 20 * ((k + 1 + 1 : ℕ) : ℝ)
        ≤ 20 * ((k + 1 : ℕ) : ℝ) * (10 / 9 : ℝ) := hstep2
      _ ≤ 𝒤 ((k : ℝ) / 9) * 𝒤 (1 / 9 : ℝ) :=
          mul_le_mul ih hstep (by norm_num) (𝓰 _).le

lemma exp_101_ge {k : ℕ} (hk : 5 ≤ k) :
    20 * ((k + 1 : ℕ) : ℝ) ≤ 𝒤 ((101 / 100 : ℝ) * k) := by
  induction k, hk using 𝕄 with
  | base =>
    have h1 : (2.718 : ℝ) < 𝒤 1 := by linarith [𝓥]
    have h5 : (148 : ℝ) ≤ (𝒤 1) ^ (5 : ℕ) := by
      have : (148 : ℝ) ≤ (2.718 : ℝ) ^ (5 : ℕ) := by norm_num
      exact le_trans this (pow_le_pow_left₀ (by norm_num) h1.le 5)
    have h05 : (1 : ℝ) ≤ 𝒤 (5 / 100 : ℝ) := 𝖇 (by norm_num)
    have heq : 𝒤 ((101 / 100 : ℝ) * (5 : ℕ)) = (𝒤 1) ^ (5 : ℕ) * 𝒤 (5 / 100 : ℝ) := by
      rw [← 𝓣, ← 𝓡]; congr 1; norm_num
    rw [heq, show 20 * ((5 + 1 : ℕ) : ℝ) = 120 by norm_num]; nlinarith
  | succ k hk ih =>
    have hstep : (2 : ℝ) ≤ 𝒤 (101 / 100 : ℝ) := by
      have := 𝔇 (101 / 100 : ℝ); linarith
    have heq : 𝒤 ((101 / 100 : ℝ) * (k + 1 : ℕ)) = 𝒤 ((101 / 100 : ℝ) * k) * 𝒤 (101 / 100 : ℝ) := by
      rw [← 𝓡]; congr 1; push_cast; ring
    rw [heq]
    have hkR : (5 : ℝ) ≤ k := by exact_mod_cast hk
    have hstep2 : 20 * ((k + 1 + 1 : ℕ) : ℝ) ≤ 20 * ((k + 1 : ℕ) : ℝ) * 2 := by
      push_cast; linarith
    calc 20 * ((k + 1 + 1 : ℕ) : ℝ)
        ≤ 20 * ((k + 1 : ℕ) : ℝ) * 2 := hstep2
      _ ≤ 𝒤 ((101 / 100 : ℝ) * k) * 𝒤 (101 / 100 : ℝ) :=
          mul_le_mul ih hstep (by norm_num) (𝓰 _).le

-- Complete theorem for ALL k >= 5!
lemma Rk_ge_20_mul_of_ge_five {k a : ℕ} (hk : 5 ≤ k) (hapr : a.Prime)
    (hka : k ≤ (𝒞 a).card) :
    20 * ((k + 1 : ℕ) : ℝ) * e1 k a ≤ (a : ℝ) ^ k * e2 k a := by
  have he1pos : 0 < e1 k a := e1_pos hka
  have ha13 : 13 ≤ a := by
    by_contra hlt
    have ha11 : a ≤ 11 := by
      have h12np : ¬ 𝒥 12 := by decide
      by_contra h
      have heq : a = 12 := by omega
      rw [heq] at hapr; exact h12np hapr
    have h11 : (𝒞 11).card = 4 := by decide
    have := 𝓫 (𝔒 ha11)
    omega
  by_cases hk65 : 65 ≤ k
  · -- k >= 65: use g_ge_one_ninth!
    have ha46 : 46 ≤ a := by
      by_contra hlt
      have h45 : (𝒞 46).card = 14 := by decide
      have := 𝓫 (𝔒 (show a ≤ 46 by omega))
      omega
    have hj := jensen_chebyshev_Rk (by omega) hka
    have hg := g_ge_one_ninth ha46
    have hcard_pos : (0 : ℝ) < (𝒞 a).card := by exact_mod_cast (show 0 < (𝒞 a).card by omega)
    have hexp_arg : (k : ℝ) / 9 ≤
        (k : ℝ) / (𝒞 a).card * ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p) := by
      calc (k : ℝ) / 9 = (k : ℝ) / (𝒞 a).card * ((1 / 9 : ℝ) * (𝒞 a).card) := by
            field_simp
        _ ≤ (k : ℝ) / (𝒞 a).card * ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p) := by
            gcongr
    calc 20 * ((k + 1 : ℕ) : ℝ) * e1 k a
        ≤ 𝒤 ((k : ℝ) / 9) * e1 k a := mul_le_mul_of_nonneg_right (exp_div_nine_ge hk65) he1pos.le
      _ ≤ 𝒤 ((k : ℝ) / (𝒞 a).card *
            ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p)) * e1 k a :=
          mul_le_mul_of_nonneg_right (𝓾.mpr hexp_arg) he1pos.le
      _ ≤ (a : ℝ) ^ k * e2 k a := hj
  · -- 5 <= k <= 64
    have hk64 : k ≤ 64 := by omega
    by_cases ha2000 : a ≤ 2000
    · -- a <= 2000: use g_bounds_small (101/100)!
      have hj := jensen_chebyshev_Rk (by omega) hka
      have hg := (g_bounds_small ha2000 hapr).1 ha13
      have hcard_pos : (0 : ℝ) < (𝒞 a).card := by exact_mod_cast (show 0 < (𝒞 a).card by omega)
      have hexp_arg : (101 / 100 : ℝ) * k ≤
          (k : ℝ) / (𝒞 a).card * ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p) := by
        calc (101 / 100 : ℝ) * k
            = (k : ℝ) / (𝒞 a).card * ((101 / 100 : ℝ) * (𝒞 a).card) := by
              field_simp
          _ ≤ (k : ℝ) / (𝒞 a).card * ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p) := by
              gcongr
      calc 20 * ((k + 1 : ℕ) : ℝ) * e1 k a
          ≤ 𝒤 ((101 / 100 : ℝ) * k) * e1 k a :=
            mul_le_mul_of_nonneg_right (exp_101_ge hk) he1pos.le
        _ ≤ 𝒤 ((k : ℝ) / (𝒞 a).card *
              ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p)) * e1 k a :=
            mul_le_mul_of_nonneg_right (𝓾.mpr hexp_arg) he1pos.le
        _ ≤ (a : ℝ) ^ k * e2 k a := hj
    · -- a > 2000: use single_term_Rk + first64Primes!
      have ha2000' : 2000 ≤ a := by omega
      let L0 := first64Primes.take k
      let S0 := L0.toFinset
      have hL0nd : L0.Nodup := first64Primes_nodup.take
      have hS0mem : S0 ∈ (𝒞 a).powersetCard k := by
        rw [𝒡]
        refine ⟨?_, ?_⟩
        · intro p hp
          have hpin : p ∈ first64Primes := 𝔂 (𝒹.mp hp)
          rw [𝒿]
          have hpr : p.Prime := (checkPrime_iff p).mp ((𝒼.mp first64Primes_prime) p hpin)
          have hlt : p < 2000 := by
            have := (𝒼.mp first64Primes_lt) p hpin
            simpa using this
          exact ⟨by omega, hpr⟩
        · rw [𝓭 hL0nd, 𝓷, first64Primes_len]
          omega
      have hHpos : 0 < ∑ p ∈ 𝒞 a, (1 : ℝ) / p := by
        have h2mem : 2 ∈ 𝒞 a := by rw [𝒿]; exact ⟨by omega, 𝔜⟩
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / (2 : ℕ))
          (𝓧 (f := fun p                    : ℕ => (1 : ℝ) / p) (fun _ _ => by positivity) h2mem)
      have hHle : ∑ p ∈ 𝒞 a, (1 : ℝ) / p ≤ (a : ℝ) / 430 := H_le_div_430 ha2000'
      have h430 : (430 : ℝ) ≤ (a : ℝ) / (∑ p ∈ 𝒞 a, (1 : ℝ) / p) := by
        rw [le_div_iff₀ hHpos]; linarith
      have hst := single_term_Rk hS0mem hHpos
      have hprod_eq : ∏ p ∈ S0, p = L0.prod := (list_prod_eq_toFinset_prod hL0nd).symm
      have hnat := checkFirst64Step_sound first64Primes 0 1 1 rfl checkFirst64Step_run k
        (by omega) (by rw [first64Primes_len]; omega) (by omega)
      simp only [zero_add, one_mul] at hnat
      have hP0pos : (0 : ℝ) < ((∏ p ∈ S0, p : ℕ) : ℝ) ^ 2 := by
        have hSpr : ∀ p ∈ S0, p.Prime := fun p hp => 𝒧 ((𝒡.mp hS0mem).1 hp)
        have := prod_pos_of_primes hSpr; positivity
      have hP0ne : ((∏ p ∈ S0, p : ℕ) : ℝ) ≠ 0 := by
        have hSpr : ∀ p ∈ S0, p.Prime := fun p hp => 𝒧 ((𝒡.mp hS0mem).1 hp)
        exact_mod_cast (prod_pos_of_primes hSpr).ne'
      have hnatR : 20 * ((k + 1 : ℕ) : ℝ) * (((∏ p ∈ S0, p : ℕ) : ℝ) ^ 2) ≤
          (k.factorial : ℝ) * (430 : ℝ) ^ k := by
        rw [hprod_eq]
        exact_mod_cast hnat
      have hcoeff : 20 * ((k + 1 : ℕ) : ℝ) ≤
          ((k.factorial : ℝ) / (((∏ p ∈ S0, p : ℕ) : ℝ) ^ 2)) *
            ((a : ℝ) / (∑ p ∈ 𝒞 a, (1 : ℝ) / p)) ^ k := by
        calc 20 * ((k + 1 : ℕ) : ℝ)
            = (20 * ((k + 1 : ℕ) : ℝ) * (((∏ p ∈ S0, p : ℕ) : ℝ) ^ 2)) /
                (((∏ p ∈ S0, p : ℕ) : ℝ) ^ 2) := by
              rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hP0ne)]
          _ ≤ ((k.factorial : ℝ) * (430 : ℝ) ^ k) / (((∏ p ∈ S0, p : ℕ) : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right hnatR hP0pos.le
          _ = ((k.factorial : ℝ) / (((∏ p ∈ S0, p : ℕ) : ℝ) ^ 2)) * (430 : ℝ) ^ k := by ring
          _ ≤ ((k.factorial : ℝ) / (((∏ p ∈ S0, p : ℕ) : ℝ) ^ 2)) *
                ((a : ℝ) / (∑ p ∈ 𝒞 a, (1 : ℝ) / p)) ^ k := by
              gcongr
      calc 20 * ((k + 1 : ℕ) : ℝ) * e1 k a
          ≤ ((k.factorial : ℝ) / (((∏ p ∈ S0, p : ℕ) : ℝ) ^ 2)) *
              ((a : ℝ) / (∑ p ∈ 𝒞 a, (1 : ℝ) / p)) ^ k * e1 k a :=
            mul_le_mul_of_nonneg_right hcoeff he1pos.le
        _ ≤ (a : ℝ) ^ k * e2 k a := hst

lemma fiber_le_zero_of_k_ge_five {k n Qm : ℕ} (hk : 5 ≤ k) (hn : 1 ≤ n) (hQm : Qm ∈ QMSet k n) :
    ∑ Sq ∈ fiber k n Qm,
      (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n) ≤ 0 := by
  apply fiber_le_zero_of_Radj_ge (by omega) hn hQm
  intro hka
  have hQm' := hQm
  simp only [QMSet, 𝒠, 𝒾] at hQm'
  have hne : Qm.primeFactors.Nonempty := 𝓇.mp (by omega)
  have hapr : (qmMin Qm).Prime := 𝒵 (qmMin_mem hne)
  have h1 := Rk_ge_20_mul_of_ge_five hk hapr hka
  have hpow : (qmMin Qm) ^ k ≤ qmMax Qm * Qm := by
    have hab : qmMin Qm ≤ qmMax Qm := qmMin_le (qmMax_mem hne)
    have hmin := min_pow_le_qm hQm
    calc (qmMin Qm) ^ k = qmMin Qm * (qmMin Qm) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      _ ≤ qmMax Qm * Qm := 𝓩 hab hmin
  have hpowR : ((qmMin Qm : ℝ) ^ k) ≤ ((qmMax Qm * Qm : ℕ) : ℝ) := by exact_mod_cast hpow
  have he2nn : 0 ≤ e2 k (qmMin Qm) := 𝓆 fun _ _ => by positivity
  exact le_trans h1 (mul_le_mul_of_nonneg_right hpowR he2nn)

-- Complete theorem for k = 4!
lemma three_primes_gap {a q b : ℕ} (ha5 : 5 ≤ a) (ha : a.Prime) (hq : q.Prime) (hb : b.Prime)
    (haq : a < q) (hqb : q < b) :
    a + 2 ≤ q ∧ a + 6 ≤ b := by
  have ha_odd : a % 2 = 1 := by
    rcases 𝓳 ha with rfl | hodd
    · omega
    · exact hodd
  have hq_odd : q % 2 = 1 := by
    rcases 𝓳 hq with rfl | hodd
    · omega
    · exact hodd
  have hb_odd : b % 2 = 1 := by
    rcases 𝓳 hb with rfl | hodd
    · omega
    · exact hodd
  have haq2 : a + 2 ≤ q := by omega
  have hqb2 : q + 2 ≤ b := by omega
  have h3not : ∀ p : ℕ, 5 ≤ p → p.Prime → p % 3 ≠ 0 := by
    intro p hp5 hpr hmod
    have h3dvd : 3 ∣ p := 𝕐 hmod
    rcases (Nat.dvd_prime hpr).mp h3dvd with h1 | h3
    · omega
    · omega
  have ha3 := h3not a ha5 ha
  have hq3 := h3not q (by omega) hq
  have hb3 := h3not b (by omega) hb
  refine ⟨haq2, ?_⟩
  by_contra hlt
  have h1 : q = a + 2 ∧ b = a + 4 := by omega
  have hmod : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hmod with h | h <;> omega

lemma k4_bound_ge_100 {a b Qm : ℕ} (ha100 : 100 ≤ a)
    (hka : 4 ≤ (𝒞 a).card) (ha4_le : a ^ 4 ≤ b * Qm) :
    20 * ((4 + 1 : ℕ) : ℝ) * e1 4 a ≤ ((b * Qm : ℕ) : ℝ) * e2 4 a := by
  have he1pos : 0 < e1 4 a := e1_pos hka
  have he2nn : 0 ≤ e2 4 a := 𝓆 fun _ _ => by positivity
  let S0 : Finset ℕ := {2, 3, 5, 7}
  have hS0 : S0 ∈ (𝒞 a).powersetCard 4 := by
    rw [𝒡]
    refine ⟨?_, by decide⟩
    intro p hp
    simp only [S0, 𝓁, 𝒬] at hp
    rw [𝒿]
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by omega, by decide⟩
    · exact ⟨by omega, by decide⟩
    · exact ⟨by omega, by decide⟩
    · exact ⟨by omega, by decide⟩
  have hHpos : 0 < ∑ p ∈ 𝒞 a, (1 : ℝ) / p := by
    have h2mem : 2 ∈ 𝒞 a := by rw [𝒿]; exact ⟨by omega, 𝔜⟩
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / (2 : ℕ))
      (𝓧 (f := fun p                    : ℕ => (1 : ℝ) / p) (fun _ _ => by positivity) h2mem)
  have hHle := H_le_div_25 ha100
  have h25 : (25 : ℝ) ≤ (a : ℝ) / (∑ p ∈ 𝒞 a, (1 : ℝ) / p) := by
    rw [le_div_iff₀ hHpos]; linarith
  have hst := single_term_Rk hS0 hHpos
  have hP0 : ∏ p ∈ S0, p = 210 := by decide
  rw [hP0] at hst
  have hfact4 : (𝓃 4 : ℝ) = 24 := by norm_num [𝓃]
  have h100 : (100 : ℝ) ≤ ((𝓃 4 : ℝ) / ((210 : ℕ) : ℝ) ^ 2) *
      ((a : ℝ) / (∑ p ∈ 𝒞 a, (1 : ℝ) / p)) ^ 4 := by
    have hbase : (100 : ℝ) ≤ ((24 : ℝ) / (210 : ℝ) ^ 2) * (25 : ℝ) ^ 4 := by norm_num
    rw [hfact4]; push_cast
    exact le_trans hbase (by gcongr)
  have ha4R : (a : ℝ) ^ 4 ≤ ((b * Qm : ℕ) : ℝ) := by exact_mod_cast ha4_le
  calc 20 * ((4 + 1 : ℕ) : ℝ) * e1 4 a = 100 * e1 4 a := by norm_num
    _ ≤ ((𝓃 4             : ℝ) / ((210 : ℕ) : ℝ) ^ 2) *
          ((a : ℝ) / (∑ p ∈ 𝒞 a, (1 : ℝ) / p)) ^ 4 * e1 4 a :=
        mul_le_mul_of_nonneg_right h100 he1pos.le
    _ ≤ (a : ℝ) ^ 4 * e2 4 a := hst
    _ ≤ ((b * Qm : ℕ) : ℝ) * e2 4 a := mul_le_mul_of_nonneg_right ha4R he2nn

lemma k4_bound_lt_100 {a b Qm : ℕ} (ha11 : 11 ≤ a) (ha99 : a ≤ 100) (hapr : a.Prime)
    (hka : 4 ≤ (𝒞 a).card)
    (hbQm_ge : a * (a + 2) * (a + 6) ^ 2 ≤ b * Qm) :
    20 * ((4 + 1 : ℕ) : ℝ) * e1 4 a ≤ ((b * Qm : ℕ) : ℝ) * e2 4 a := by
  have he1pos : 0 < e1 4 a := e1_pos hka
  have he2nn : 0 ≤ e2 4 a := 𝓆 fun _ _ => by positivity
  have ha4_le : a ^ 4 ≤ b * Qm := by
    have h1 : a ^ 4 ≤ a * (a + 2) * (a + 6) ^ 2 := by
      have : a ^ 4 = a * a * a ^ 2 := by ring
      rw [this]
      exact 𝓩 (𝓐 a (by omega)) (𝔰 (by omega) 2)
    exact le_trans h1 hbQm_ge
  have hj := jensen_chebyshev_Rk (by norm_num : 1 ≤ 4) hka
  have hcard_pos : (0 : ℝ) < (𝒞 a).card := by
    exact_mod_cast (show 0 < (𝒞 a).card by omega)
  by_cases ha29 : 29 ≤ a
  · have hg := (g_bounds_small (by omega) hapr).2.1 ha29 ha99
    have hexp_arg : (468 / 100 : ℝ) ≤
        (4 : ℝ) / (𝒞 a).card * ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p) := by
      calc (468 / 100 : ℝ)
          = (4 : ℝ) / (𝒞 a).card * ((117 / 100 : ℝ) * (𝒞 a).card) := by
            field_simp; ring
        _ ≤ (4 : ℝ) / (𝒞 a).card * ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p) := by
            gcongr
    have hexp100 : (100 : ℝ) ≤ 𝒤 (468 / 100 : ℝ) := by
      have h1 : (2.718 : ℝ) < 𝒤 1 := by linarith [𝓥]
      have h4 : (54.5 : ℝ) ≤ (𝒤 1) ^ (4 : ℕ) := by
        have : (54.5 : ℝ) ≤ (2.718 : ℝ) ^ (4 : ℕ) := by norm_num
        exact le_trans this (pow_le_pow_left₀ (by norm_num) h1.le 4)
      have h68 : (1.91 : ℝ) ≤ 𝒤 (68 / 100 : ℝ) := by
        have h := 𝔆 (by norm_num : (0 : ℝ) ≤ 68 / 100) 3
        simp [𝓢, 𝓃] at h
        linarith
      have heq : 𝒤 (468 / 100 : ℝ) = (𝒤 1) ^ (4 : ℕ) * 𝒤 (68 / 100 : ℝ) := by
        rw [← 𝓣, ← 𝓡]; congr 1; norm_num
      rw [heq]; nlinarith
    have ha4R : (a : ℝ) ^ 4 ≤ ((b * Qm : ℕ) : ℝ) := by exact_mod_cast ha4_le
    calc 20 * ((4 + 1 : ℕ) : ℝ) * e1 4 a = 100 * e1 4 a := by norm_num
      _ ≤ 𝒤 (468 / 100        : ℝ) * e1 4 a := mul_le_mul_of_nonneg_right hexp100 he1pos.le
      _ ≤ 𝒤 ((4        : ℝ) / (𝒞 a).card *
            ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p)) * e1 4 a :=
          mul_le_mul_of_nonneg_right (𝓾.mpr hexp_arg) he1pos.le
      _ ≤ (a : ℝ) ^ 4 * e2 4 a := hj
      _ ≤ ((b * Qm : ℕ) : ℝ) * e2 4 a := mul_le_mul_of_nonneg_right ha4R he2nn
  · have ha23 : a ≤ 23 := by
      have h24 : ¬ 𝒥 24 := by decide
      have h25 : ¬ 𝒥 25 := by decide
      have h26 : ¬ 𝒥 26 := by decide
      have h27 : ¬ 𝒥 27 := by decide
      have h28 : ¬ 𝒥 28 := by decide
      rcases (show a ≤ 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 28 by omega)
        with h | h | h | h | h | h
      · exact h
      · rw [h] at hapr; exact absurd hapr h24
      · rw [h] at hapr; exact absurd hapr h25
      · rw [h] at hapr; exact absurd hapr h26
      · rw [h] at hapr; exact absurd hapr h27
      · rw [h] at hapr; exact absurd hapr h28
    have hapos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hbQmR : (a : ℝ) * (a + 2) * (a + 6) ^ 2 ≤ ((b * Qm : ℕ) : ℝ) := by exact_mod_cast hbQm_ge
    by_cases ha13 : a = 13
    · have hg := (g_bounds_small (by omega) hapr).1 (by omega)
      have hexp_arg : (404 / 100 : ℝ) ≤
          (4 : ℝ) / (𝒞 a).card * ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p) := by
        calc (404 / 100 : ℝ)
            = (4 : ℝ) / (𝒞 a).card * ((101 / 100 : ℝ) * (𝒞 a).card) := by
              field_simp; ring
          _ ≤ (4 : ℝ) / (𝒞 a).card * ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p) := by
              gcongr
      have hexp54 : (54.5 : ℝ) ≤ 𝒤 (404 / 100 : ℝ) := by
        have h1 : (2.718 : ℝ) < 𝒤 1 := by linarith [𝓥]
        have h4 : (54.5 : ℝ) ≤ (𝒤 1) ^ (4 : ℕ) := by
          have : (54.5 : ℝ) ≤ (2.718 : ℝ) ^ (4 : ℕ) := by norm_num
          exact le_trans this (pow_le_pow_left₀ (by norm_num) h1.le 4)
        have heq : (𝒤 1) ^ (4 : ℕ) = 𝒤 4 := by rw [← 𝓣]; norm_num
        exact le_trans h4 (by rw [heq]; exact 𝓾.mpr (by norm_num))
      have h1 : (54.5 : ℝ) * e1 4 a ≤ (a : ℝ) ^ 4 * e2 4 a :=
        le_trans (mul_le_mul_of_nonneg_right hexp54 he1pos.le)
          (le_trans (mul_le_mul_of_nonneg_right (𝓾.mpr hexp_arg) he1pos.le) hj)
      have hmul : (2 : ℝ) * (a : ℝ) ^ 4 ≤ ((b * Qm : ℕ) : ℝ) := by
        have : (a : ℝ) = 13 := by exact_mod_cast ha13
        rw [this] at hbQmR ⊢; linarith
      calc 20 * ((4 + 1 : ℕ) : ℝ) * e1 4 a = 100 * e1 4 a := by norm_num
        _ ≤ 2 * ((54.5 : ℝ) * e1 4 a) := by linarith
        _ ≤ 2 * ((a : ℝ) ^ 4 * e2 4 a) := by linarith
        _ = (2 * (a : ℝ) ^ 4) * e2 4 a := by ring
        _ ≤ ((b * Qm : ℕ) : ℝ) * e2 4 a := mul_le_mul_of_nonneg_right hmul he2nn
    · have hg := (g_bounds_small (by omega) hapr).2.2 ha11 ha23 ha13
      have hexp_arg : (420 / 100 : ℝ) ≤
          (4 : ℝ) / (𝒞 a).card * ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p) := by
        calc (420 / 100 : ℝ)
            = (4 : ℝ) / (𝒞 a).card * ((105 / 100 : ℝ) * (𝒞 a).card) := by
              field_simp; ring
          _ ≤ (4 : ℝ) / (𝒞 a).card * ∑ p ∈ 𝒞 a, 𝒜 ((a : ℝ) / p) := by
              gcongr
      have hexp65 : (65 : ℝ) ≤ 𝒤 (420 / 100 : ℝ) := by
        have h1 : (2.718 : ℝ) < 𝒤 1 := by linarith [𝓥]
        have h4 : (54.5 : ℝ) ≤ (𝒤 1) ^ (4 : ℕ) := by
          have : (54.5 : ℝ) ≤ (2.718 : ℝ) ^ (4 : ℕ) := by norm_num
          exact le_trans this (pow_le_pow_left₀ (by norm_num) h1.le 4)
        have h20 : (1.2 : ℝ) ≤ 𝒤 (20 / 100 : ℝ) := by
          have := 𝔇 (20 / 100 : ℝ); linarith
        have heq : 𝒤 (420 / 100 : ℝ) = (𝒤 1) ^ (4 : ℕ) * 𝒤 (20 / 100 : ℝ) := by
          rw [← 𝓣, ← 𝓡]; congr 1; norm_num
        rw [heq]; nlinarith
      have h1 : (65 : ℝ) * e1 4 a ≤ (a : ℝ) ^ 4 * e2 4 a :=
        le_trans (mul_le_mul_of_nonneg_right hexp65 he1pos.le)
          (le_trans (mul_le_mul_of_nonneg_right (𝓾.mpr hexp_arg) he1pos.le) hj)
      have hmul : (1.6 : ℝ) * (a : ℝ) ^ 4 ≤ ((b * Qm : ℕ) : ℝ) := by
        have haR2 : (a : ℝ) ≤ 23 := by exact_mod_cast ha23
        have hcube : (1.6 : ℝ) * (a : ℝ) ^ 3 ≤ (a + 2) * (a + 6) ^ 2 := by
          have h14 : 0 ≤ (14 : ℝ) - 0.6 * a := by linarith
          have : (a + 2 : ℝ) * (a + 6) ^ 2 - 1.6 * (a : ℝ) ^ 3 =
              (a : ℝ) ^ 2 * (14 - 0.6 * a) + 60 * a + 72 := by ring
          nlinarith [sq_nonneg (a : ℝ)]
        have h4 : (1.6 : ℝ) * (a : ℝ) ^ 4 ≤ (a : ℝ) * ((a + 2) * (a + 6) ^ 2) := by
          have : (1.6 : ℝ) * (a : ℝ) ^ 4 = (a : ℝ) * ((1.6 : ℝ) * (a : ℝ) ^ 3) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hcube hapos.le
        linarith
      calc 20 * ((4 + 1 : ℕ) : ℝ) * e1 4 a = 100 * e1 4 a := by norm_num
        _ ≤ 1.6 * ((65 : ℝ) * e1 4 a) := by linarith
        _ ≤ 1.6 * ((a : ℝ) ^ 4 * e2 4 a) := by linarith
        _ = (1.6 * (a : ℝ) ^ 4) * e2 4 a := by ring
        _ ≤ ((b * Qm : ℕ) : ℝ) * e2 4 a := mul_le_mul_of_nonneg_right hmul he2nn

lemma fiber_le_zero_of_k_eq_four {n Qm : ℕ} (hn : 1 ≤ n) (hQm : Qm ∈ QMSet 4 n) :
    ∑ Sq ∈ fiber 4 n Qm,
      (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n) ≤ 0 := by
  apply fiber_le_zero_of_Radj_ge (by omega) hn hQm
  intro hka
  have hQm' := hQm
  simp only [QMSet, 𝒠, 𝒾] at hQm'
  have hne : Qm.primeFactors.Nonempty := 𝓇.mp (by omega)
  set a := qmMin Qm
  set b := qmMax Qm
  have hapr : a.Prime := 𝒵 (qmMin_mem hne)
  have ha11 : 11 ≤ a := by
    by_contra hlt
    have ha7 : a ≤ 7 := by
      have h8 : ¬ 𝒥 8 := by decide
      have h9 : ¬ 𝒥 9 := by decide
      have h10' : ¬ 𝒥 10 := by decide
      rcases (show a ≤ 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 by omega) with h | h | h | h
      · exact h
      · rw [h] at hapr; exact absurd hapr h8
      · rw [h] at hapr; exact absurd hapr h9
      · rw [h] at hapr; exact absurd hapr h10'
    have h7 : (𝒞 7).card = 3 := by decide
    have := 𝓫 (𝔒 ha7)
    omega
  have hLlen : (Qm.primeFactors.sort (· ≤ ·)).length = 3 := by
    rw [𝓏, hQm'.2.2]
  match hL : Qm.primeFactors.sort (· ≤ ·) with
  | [p1, p2, p3] =>
    have hnd : ([p1, p2, p3] : List ℕ).Nodup := hL ▸ Qm.primeFactors.sort_nodup (· ≤ ·)
    have hst : ([p1, p2, p3] : List ℕ).Pairwise (· ≤ ·) := hL ▸ Qm.primeFactors.pairwise_sort (· ≤ ·)
    simp only [𝓔, 𝔯, not_or, 𝔉] at hnd hst
    have hp12 : p1 < p2 := lt_of_le_of_ne (hst.1 p2 (by simp)) hnd.1.1
    have hp23 : p2 < p3 := lt_of_le_of_ne (hst.2.1 p3 (by simp)) hnd.2.1.1
    have hpf_eq : Qm.primeFactors = {p1, p2, p3} := by
      ext x; rw [← 𝓍 (· ≤ ·), hL]; simp
    have hQm_eq : Qm = p1 * p2 * p3 := by
      have h1 := sort_prod_eq_finset_prod Qm.primeFactors
      rw [hL, 𝒱 hQm'.2.1] at h1
      simpa [mul_assoc] using h1.symm
    have ha_eq : a = p1 := by
      have hm1 : p1 ∈ Qm.primeFactors := by rw [hpf_eq]; simp
      have hle : a ≤ p1 := qmMin_le hm1
      have hge : p1 ≤ a := by
        have hmem := qmMin_mem hne
        rw [hpf_eq] at hmem; simp at hmem
        rcases hmem with h | h | h <;> omega
      omega
    have hb_eq : b = p3 := by
      have hm3 : p3 ∈ Qm.primeFactors := by rw [hpf_eq]; simp
      have hge : p3 ≤ b := le_qmMax hm3
      have hle : b ≤ p3 := by
        have hmem := qmMax_mem hne
        rw [hpf_eq] at hmem; simp at hmem
        rcases hmem with h | h | h <;> omega
      omega
    have hp2pr : p2.Prime := 𝒵 (by rw [hpf_eq]; simp)
    have hp3pr : p3.Prime := 𝒵 (by rw [hpf_eq]; simp)
    have hgap := three_primes_gap (by omega) hapr hp2pr hp3pr (by omega) hp23
    have hbQm_ge : a * (a + 2) * (a + 6) ^ 2 ≤ b * Qm := by
      rw [hQm_eq, ← ha_eq, ← hb_eq]
      have h1 : a + 2 ≤ p2 := hgap.1
      have h2 : a + 6 ≤ b := by rw [hb_eq]; exact hgap.2
      calc a * (a + 2) * (a + 6) ^ 2
          ≤ a * p2 * b ^ 2 := 𝓩 (𝓐 a h1) (𝔰 h2 2)
        _ = b * (a * p2 * b) := by ring
    have ha4_le : a ^ 4 ≤ b * Qm := by
      have h1 : a ^ 4 ≤ a * (a + 2) * (a + 6) ^ 2 := by
        have : a ^ 4 = a * a * a ^ 2 := by ring
        rw [this]
        exact 𝓩 (𝓐 a (by omega)) (𝔰 (by omega) 2)
      exact le_trans h1 hbQm_ge
    by_cases ha100 : 100 ≤ a
    · exact k4_bound_ge_100 ha100 hka ha4_le
    · exact k4_bound_lt_100 ha11 (by omega) hapr hka hbQm_ge
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    rw [hL] at hLlen; simp at hLlen

/-! ### Section 5A & 5B: Shared Prime Table, Fixed-Point DP, and Complete Proofs for `k = 3` and `k = 2` -/

def primesChunks900 : List (List ℕ) :=
  [[2, 3, 5, 7, 11, 13, 17, 19, 23, 29],
   [31, 37, 41, 43, 47, 53, 59, 61, 67, 71],
   [73, 79, 83, 89, 97, 101, 103, 107, 109, 113],
   [127, 131, 137, 139, 149, 151, 157, 163, 167, 173],
   [179, 181, 191, 193, 197, 199, 211, 223, 227, 229],
   [233, 239, 241, 251, 257, 263, 269, 271, 277, 281],
   [283, 293, 307, 311, 313, 317, 331, 337, 347, 349],
   [353, 359, 367, 373, 379, 383, 389, 397, 401, 409],
   [419, 421, 431, 433, 439, 443, 449, 457, 461, 463],
   [467, 479, 487, 491, 499, 503, 509, 521, 523, 541],
   [547, 557, 563, 569, 571, 577, 587, 593, 599, 601],
   [607, 613, 617, 619, 631, 641, 643, 647, 653, 659],
   [661, 673, 677, 683, 691, 701, 709, 719, 727, 733],
   [739, 743, 751, 757, 761, 769, 773, 787, 797, 809],
   [811, 821, 823, 827, 829, 839, 853, 857, 859, 863],
   [877, 881, 883, 887]]

def primesUpTo900 : List ℕ := primesChunks900.flatten

def isStrictlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictlySorted (b :: t)

lemma isStrictlySorted_pairwise : ∀ l : List ℕ, isStrictlySorted l = true → l.Pairwise (· < ·)
  | [], _ => 𝕡
  | [_], _ => 𝖕 _ _
  | a :: b :: t, h => by
    simp only [isStrictlySorted, 𝓈, decide_eq_true_eq] at h
    have ht := isStrictlySorted_pairwise (b :: t) h.2
    rw [𝔉] at ht ⊢
    refine ⟨?_, 𝔉.mpr ht⟩
    intro x hx
    simp only [𝔯] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (ht.1 x hx)

lemma primesUpTo900_sorted : isStrictlySorted primesUpTo900 = true := by decide
lemma primesUpTo900_nodup : primesUpTo900.Nodup :=
  (isStrictlySorted_pairwise _ primesUpTo900_sorted).imp fun h => ne_of_lt h
lemma primesUpTo900_prime : primesUpTo900.all checkPrime = true := by decide

-- Binary-tree check that primesUpTo900 contains ALL primes <= 500
def checkMemPrimeTree (m : ℕ) : ℕ → Bool
  | 0 => if checkPrime m then primesUpTo900.contains m else true
  | d + 1 => checkMemPrimeTree m d && checkMemPrimeTree (m + 2 ^ d) d

lemma checkMemPrimeTree_sound (d m : ℕ) (h : checkMemPrimeTree m d = true) :
    ∀ p, m ≤ p → p < m + 2 ^ d → p.Prime → p ∈ primesUpTo900 := by
  induction d generalizing m with
  | zero =>
    intro p h1 h2 hp
    have hpeq : p = m := by omega
    subst hpeq
    simp only [checkMemPrimeTree, (checkPrime_iff p).mpr hp, ite_true] at h
    exact Ċ.mp h
  | succ d ih =>
    simp only [checkMemPrimeTree, 𝓈] at h
    intro p h1 h2 hp
    have h2pos : 0 < 2 ^ d := 𝕆 d
    by_cases hmid : p < m + 2 ^ d
    · exact ih m h.1 p h1 hmid hp
    · exact ih (m + 2 ^ d) h.2 p (by omega) (by rw [show m + 2 ^ d + 2 ^ d = m + 2 ^ (d + 1) by ring]; exact h2) hp

lemma checkMemPrimeTree_512 : checkMemPrimeTree 0 9 = true := by decide
lemma checkMemPrimeTree_768 : checkMemPrimeTree 512 8 = true := by decide

lemma mem_primesUpTo900_iff_768 {p : ℕ} (hp : p < 768) :
    p ∈ primesUpTo900 ↔ p.Prime := by
  constructor
  · intro hmem
    exact (checkPrime_iff p).mp ((𝒼.mp primesUpTo900_prime) p hmem)
  · intro hpr
    by_cases h512 : p < 512
    · exact checkMemPrimeTree_sound 9 0 checkMemPrimeTree_512 p (𝕢 p) (by simpa using h512) hpr
    · exact checkMemPrimeTree_sound 8 512 checkMemPrimeTree_768 p (by omega) (by omega) hpr

lemma mem_primesUpTo900_iff {p : ℕ} (hp : p < 512) :
    p ∈ primesUpTo900 ↔ p.Prime :=
  mem_primesUpTo900_iff_768 (by omega)

lemma primesBelow_eq_filter_900 {a : ℕ} (ha : a ≤ 512) :
    𝒞 a = (primesUpTo900.filter (· < a)).toFinset := by
  ext p
  simp only [𝒿, 𝒹, 𝓄, decide_eq_true_eq]
  constructor
  · rintro ⟨hpa, hpr⟩
    exact ⟨(mem_primesUpTo900_iff (by omega)).mpr hpr, hpa⟩
  · rintro ⟨hmem, hpa⟩
    exact ⟨hpa, (checkPrime_iff p).mp ((𝒼.mp primesUpTo900_prime) p hmem)⟩

-- Fixed-point DP for e1 and e2 up to degree 3 (scale S_DP = 10^12)
def S_DP : ℕ := 1000000000000

def dpE1Step (p : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (e0, e1v, e2v, e3v) := t
  (e0,
   e1v + (e0 + p - 1) / p,
   e2v + (e1v + p - 1) / p,
   e3v + (e2v + p - 1) / p)

def dpE2Step (p : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (e0, e1v, e2v, e3v) := t
  (e0,
   e1v + e0 / (p * p),
   e2v + e1v / (p * p),
   e3v + e2v / (p * p))

def dpE1List (ps : List ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ps.foldr dpE1Step (S_DP, 0, 0, 0)

def dpE2List (ps : List ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ps.foldr dpE2Step (S_DP, 0, 0, 0)

noncomputable def symE1 (k : ℕ) (U : Finset ℕ) : ℝ :=
  ∑ S ∈ U.powersetCard k, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)

noncomputable def symE2 (k : ℕ) (U : Finset ℕ) : ℝ :=
  ∑ S ∈ U.powersetCard k, (1 : ℝ) / (((∏ p ∈ S, p : ℕ) : ℝ) ^ 2)

lemma symE1_insert {k p : ℕ} {U : Finset ℕ} (hp : p ∉ U) (hp0 : 0 < p) :
    symE1 (k + 1) (insert p U) = symE1 (k + 1) U + symE1 k U / p := by
  dsimp only [symE1]
  rw [𝔷 hp, 𝔋]
  · congr 1
    rw [𝔹, 𝓑]
    · refine 𝒻 rfl fun S hS => ?_
      have hpS : p ∉ S := fun h => hp ((𝒡.mp hS).1 h)
      rw [𝓺 hpS, 𝔤]
      field_simp
    · intro S₁ hS₁ S₂ hS₂ h
      have h1 : p ∉ S₁ := fun hm => hp ((𝒡.mp hS₁).1 hm)
      have h2 : p ∉ S₂ := fun hm => hp ((𝒡.mp hS₂).1 hm)
      have := congrArg (fun X => X.erase p) h
      simpa [𝓜 h1, 𝓜 h2] using this
  · rw [𝓓]
    intro S hS1 hS2
    rw [𝔺] at hS2
    rcases hS2 with ⟨T, _, rfl⟩
    exact hp ((𝒡.mp hS1).1 (𝓗 p T))

lemma symE2_insert {k p : ℕ} {U : Finset ℕ} (hp : p ∉ U) (hp0 : 0 < p) :
    symE2 (k + 1) (insert p U) = symE2 (k + 1) U + symE2 k U / ((p * p : ℕ) : ℝ) := by
  dsimp only [symE2]
  rw [𝔷 hp, 𝔋]
  · congr 1
    rw [𝔹, 𝓑]
    · refine 𝒻 rfl fun S hS => ?_
      have hpS : p ∉ S := fun h => hp ((𝒡.mp hS).1 h)
      rw [𝓺 hpS, 𝔤, 𝔤]
      field_simp
    · intro S₁ hS₁ S₂ hS₂ h
      have h1 : p ∉ S₁ := fun hm => hp ((𝒡.mp hS₁).1 hm)
      have h2 : p ∉ S₂ := fun hm => hp ((𝒡.mp hS₂).1 hm)
      have := congrArg (fun X => X.erase p) h
      simpa [𝓜 h1, 𝓜 h2] using this
  · rw [𝓓]
    intro S hS1 hS2
    rw [𝔺] at hS2
    rcases hS2 with ⟨T, _, rfl⟩
    exact hp ((𝒡.mp hS1).1 (𝓗 p T))

lemma cast_ceil_div_ge {a p : ℕ} (hp : 0 < p) :
    (a : ℝ) / p ≤ (((a + p - 1) / p : ℕ) : ℝ) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_iff₀ hpR]
  have h : a ≤ (a + p - 1) / p * p := by
    have hmod := Nat.div_add_mod (a + p - 1) p
    rw [mul_comm] at hmod
    have hlt := Nat.mod_lt (a + p - 1) hp
    omega
  exact_mod_cast h

lemma dpE1List_fst (ps : List ℕ) : (dpE1List ps).1 = S_DP := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simpa [dpE1List, dpE1Step] using ih

lemma dpE2List_fst (ps : List ℕ) : (dpE2List ps).1 = S_DP := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simpa [dpE2List, dpE2Step] using ih

lemma powersetCard_empty_succ (k : ℕ) : (∅ : Finset ℕ).powersetCard (k + 1) = ∅ := by
  rw [𝓚]
  intro S hS
  have h1 := (𝒡.mp hS).2
  have h2 := 𝕱.mp (𝒡.mp hS).1
  subst h2; simp at h1

lemma dpE1List_sound (ps : List ℕ) (hnd : ps.Nodup) (hpos : ∀ p ∈ ps, 0 < p) :
    symE1 0 ps.toFinset ≤ ((dpE1List ps).1 : ℝ) / S_DP ∧
    symE1 1 ps.toFinset ≤ ((dpE1List ps).2.1 : ℝ) / S_DP ∧
    symE1 2 ps.toFinset ≤ ((dpE1List ps).2.2.1 : ℝ) / S_DP ∧
    symE1 3 ps.toFinset ≤ ((dpE1List ps).2.2.2 : ℝ) / S_DP := by
  induction ps with
  | nil =>
    simp [dpE1List, symE1, S_DP, powersetCard_empty_succ]
  | cons p tl ih =>
    rw [𝓔] at hnd
    have hp0 : 0 < p := hpos p (by simp)
    have htl_pos : ∀ q ∈ tl, 0 < q := fun q hq => hpos q (𝔑 p hq)
    have hih := ih hnd.2 htl_pos
    have hpnot : p ∉ tl.toFinset := by simp [hnd.1]
    have hstep : ∀ {k : ℕ} {x y : ℕ},
        symE1 (k + 1) tl.toFinset ≤ (y : ℝ) / S_DP →
        symE1 k tl.toFinset ≤ (x : ℝ) / S_DP →
        symE1 (k + 1) (insert p tl.toFinset) ≤ ((y + (x + p - 1) / p : ℕ) : ℝ) / S_DP := by
      intro k x y hy hx
      rw [symE1_insert hpnot hp0]
      have hceil : (x : ℝ) / p ≤ (((x + p - 1) / p : ℕ) : ℝ) := cast_ceil_div_ge hp0
      have h1 : symE1 k tl.toFinset / p ≤ ((x : ℝ) / p) / S_DP := by
        have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
        calc symE1 k tl.toFinset / p ≤ ((x : ℝ) / S_DP) / p := div_le_div_of_nonneg_right hx hpR.le
          _ = ((x : ℝ) / p) / S_DP := by ring
      have h2 : ((x : ℝ) / p) / S_DP ≤ (((x + p - 1) / p : ℕ) : ℝ) / S_DP :=
        div_le_div_of_nonneg_right hceil (by positivity)
      push_cast; rw [add_div]; linarith
    simp only [dpE1List, 𝕙, dpE1Step, 𝓙] at hih ⊢
    refine ⟨?_, hstep hih.2.1 hih.1, hstep hih.2.2.1 hih.2.1, hstep hih.2.2.2 hih.2.2.1⟩
    simp only [symE1, 𝕇, 𝓯, 𝕑, 𝕠, div_one]
    have h0 : (𝕣 dpE1Step (S_DP, 0, 0, 0) tl).1 = S_DP := dpE1List_fst tl
    rw [h0]; norm_num [S_DP]

lemma dpE2List_sound (ps : List ℕ) (hnd : ps.Nodup) (hpos : ∀ p ∈ ps, 0 < p) :
    ((dpE2List ps).1 : ℝ) / S_DP ≤ symE2 0 ps.toFinset ∧
    ((dpE2List ps).2.1 : ℝ) / S_DP ≤ symE2 1 ps.toFinset ∧
    ((dpE2List ps).2.2.1 : ℝ) / S_DP ≤ symE2 2 ps.toFinset ∧
    ((dpE2List ps).2.2.2 : ℝ) / S_DP ≤ symE2 3 ps.toFinset := by
  induction ps with
  | nil =>
    simp [dpE2List, symE2, S_DP, powersetCard_empty_succ]
  | cons p tl ih =>
    rw [𝓔] at hnd
    have hp0 : 0 < p := hpos p (by simp)
    have htl_pos : ∀ q ∈ tl, 0 < q := fun q hq => hpos q (𝔑 p hq)
    have hih := ih hnd.2 htl_pos
    have hpnot : p ∉ tl.toFinset := by simp [hnd.1]
    have hstep : ∀ {k : ℕ} {x y : ℕ},
        (y : ℝ) / S_DP ≤ symE2 (k + 1) tl.toFinset →
        (x : ℝ) / S_DP ≤ symE2 k tl.toFinset →
        ((y + x / (p * p) : ℕ) : ℝ) / S_DP ≤ symE2 (k + 1) (insert p tl.toFinset) := by
      intro k x y hy hx
      rw [symE2_insert hpnot hp0]
      have hfl : ((x / (p * p) : ℕ) : ℝ) ≤ (x : ℝ) / ((p * p : ℕ) : ℝ) := 𝔀
      have h1 : ((x / (p * p) : ℕ) : ℝ) / S_DP ≤ ((x : ℝ) / ((p * p : ℕ) : ℝ)) / S_DP :=
        div_le_div_of_nonneg_right hfl (by positivity)
      have h2 : ((x : ℝ) / ((p * p : ℕ) : ℝ)) / S_DP ≤ symE2 k tl.toFinset / ((p * p : ℕ) : ℝ) := by
        have hpp : (0 : ℝ) < (p * p : ℕ) := by exact_mod_cast 𝓲 hp0 hp0
        calc ((x : ℝ) / ((p * p : ℕ) : ℝ)) / S_DP = ((x : ℝ) / S_DP) / ((p * p : ℕ) : ℝ) := by ring
          _ ≤ symE2 k tl.toFinset / ((p * p : ℕ) : ℝ) := div_le_div_of_nonneg_right hx hpp.le
      rw [𝓽, add_div]; linarith
    simp only [dpE2List, 𝕙, dpE2Step, 𝓙] at hih ⊢
    refine ⟨?_, hstep hih.2.1 hih.1, hstep hih.2.2.1 hih.2.1, hstep hih.2.2.2 hih.2.2.1⟩
    simp only [symE2, 𝕇, 𝓯, 𝕑, 𝕠, one_pow, div_one]
    have h0 : (𝕣 dpE2Step (S_DP, 0, 0, 0) tl).1 = S_DP := dpE2List_fst tl
    rw [h0]; norm_num [S_DP]

-- Helpers connecting e1/e2 to dpE1List/dpE2List for a <= 512
lemma e1_le_dpE1 {a : ℕ} (ha : a ≤ 512) :
    e1 2 a ≤ ((dpE1List (primesUpTo900.filter (· < a))).2.2.1 : ℝ) / S_DP ∧
    e1 3 a ≤ ((dpE1List (primesUpTo900.filter (· < a))).2.2.2 : ℝ) / S_DP := by
  have hnd : (primesUpTo900.filter (· < a)).Nodup := primesUpTo900_nodup.filter _
  have hpos : ∀ p ∈ primesUpTo900.filter (· < a), 0 < p := fun p hp =>
    ((checkPrime_iff p).mp ((𝒼.mp primesUpTo900_prime) p (𝕎 hp))).pos
  have h := dpE1List_sound _ hnd hpos
  have heq := primesBelow_eq_filter_900 ha
  dsimp only [e1, symE1] at h ⊢
  rw [heq]
  exact ⟨h.2.2.1, h.2.2.2⟩

lemma dpE2_le_e2 {a : ℕ} (ha : a ≤ 512) :
    ((dpE2List (primesUpTo900.filter (· < a))).2.2.1 : ℝ) / S_DP ≤ e2 2 a ∧
    ((dpE2List (primesUpTo900.filter (· < a))).2.2.2 : ℝ) / S_DP ≤ e2 3 a := by
  have hnd : (primesUpTo900.filter (· < a)).Nodup := primesUpTo900_nodup.filter _
  have hpos : ∀ p ∈ primesUpTo900.filter (· < a), 0 < p := fun p hp =>
    ((checkPrime_iff p).mp ((𝒼.mp primesUpTo900_prime) p (𝕎 hp))).pos
  have h := dpE2List_sound _ hnd hpos
  have heq := primesBelow_eq_filter_900 ha
  dsimp only [e2, symE2] at h ⊢
  rw [heq]
  exact ⟨h.2.2.1, h.2.2.2⟩

-- Generic finite-subset bridge for k = 2 and k = 3 when b <= floor(x) < m_lim!
def S_FIN : ℕ := 1000000000

def checkRangeTree (P : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => P lo
  | d + 1 => checkRangeTree P lo d && checkRangeTree P (lo + 2 ^ d) d

lemma checkRangeTree_sound {P : ℕ → Bool} {d lo : ℕ} (h : checkRangeTree P lo d = true) :
    ∀ m, lo ≤ m → m < lo + 2 ^ d → P m = true := by
  induction d generalizing lo with
  | zero =>
    intro m h1 h2
    have hmeq : m = lo := by omega
    subst hmeq
    exact h
  | succ d ih =>
    simp only [checkRangeTree, 𝓈] at h
    intro m h1 h2
    by_cases hmid : m < lo + 2 ^ d
    · exact ih h.1 m h1 hmid
    · exact ih h.2 m (by omega)
        (by rw [show lo + 2 ^ d + 2 ^ d = lo + 2 ^ (d + 1) by ring]; exact h2)

def sumFilterLoop (pred : ℕ → Bool) (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: qs => (if pred q then f q else 0) + sumFilterLoop pred f qs

lemma sumFilterLoop_eq (pred : ℕ → Bool) (f : ℕ → ℕ) (l : List ℕ) :
    sumFilterLoop pred f l = ((l.filter pred).map f).sum := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    simp only [sumFilterLoop, ć]
    cases hp : pred q <;> simp [ih]

def sumChunks (pred : ℕ → Bool) (f : ℕ → ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | c :: cs => sumFilterLoop pred f c + sumChunks pred f cs

lemma sumChunks_eq (pred : ℕ → Bool) (f : ℕ → ℕ) (cs : List (List ℕ)) :
    sumChunks pred f cs = (((cs.flatten).filter pred).map f).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [sumChunks, Ć, Ĉ, 𝖝, 𝖐,
      sumFilterLoop_eq, ih]

def defUBNat (b m : ℕ) : ℕ :=
  sumChunks (fun q => b < q && q ≤ m)
    (fun q => (S_FIN * (m + 1 - q) + q * (m + 1) - 1) / (q * (m + 1))) primesChunks900

def surpLBNat (P m lim : ℕ) : ℕ :=
  sumChunks (fun q => m + 1 < q && q ≤ lim)
    (fun q => (S_FIN * (q - (m + 1))) / (P * (m + 1) * q)) primesChunks900

lemma defUBNat_sound {b m : ℕ} {x : ℝ} (hfl : ⌊x⌋₊ ≤ m) (hxm1 : x < (m + 1 : ℕ))
    (hxpos : 0 < x) (hm500 : m < 512) :
    ∑ q ∈ (𝒣 b ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x),
        ((1 : ℝ) / q - 1 / x) ≤
      (defUBNat b m : ℝ) / S_FIN := by
  have hsub : (𝒣 b ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x) ⊆
      (primesUpTo900.filter (fun q => b < q && q ≤ m)).toFinset := by
    intro q hq
    simp only [𝒠, 𝒩, 𝒹, 𝓄, 𝓈, decide_eq_true_eq] at hq ⊢
    exact ⟨(mem_primesUpTo900_iff (by omega)).mpr hq.2.1, hq.1.1, by omega⟩
  have h1 : ∑ q ∈ (𝒣 b ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x),
        ((1 : ℝ) / q - 1 / x) ≤
      ∑ q ∈ (primesUpTo900.filter (fun q => b < q && q ≤ m)).toFinset,
        ((1 : ℝ) / q - 1 / (m + 1 : ℕ)) := by
    calc ∑ q ∈ (𝒣 b ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x),
            ((1 : ℝ) / q - 1 / x)
        ≤ ∑ q ∈ (𝒣 b ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x),
            ((1 : ℝ) / q - 1 / (m + 1 : ℕ)) := by
          refine 𝒶 fun q _ => ?_
          have := one_div_le_one_div_of_le hxpos hxm1.le
          linarith
      _ ≤ ∑ q ∈ (primesUpTo900.filter (fun q => b < q && q ≤ m)).toFinset,
            ((1 : ℝ) / q - 1 / (m + 1 : ℕ)) := by
          refine 𝒨 hsub fun q hq _ => ?_
          simp only [𝒹, 𝓄, 𝓈, decide_eq_true_eq] at hq
          have hqpos : (0 : ℝ) < q := by
            exact_mod_cast ((checkPrime_iff q).mp ((𝒼.mp primesUpTo900_prime) q hq.1)).pos
          exact sub_nonneg.mpr (one_div_le_one_div_of_le hqpos (by exact_mod_cast (show q ≤ m + 1 by omega)))
  refine le_trans h1 ?_
  have hnd : (primesUpTo900.filter (fun q => b < q && q ≤ m)).Nodup := primesUpTo900_nodup.filter _
  -- Convert List.sum of map to Finset.sum
  have hlist : ∀ l : List ℕ, l.Nodup →
      ∀ f : ℕ → ℕ, ((l.map f).sum : ℝ) = ∑ q ∈ l.toFinset, (f q : ℝ) := by
    intro l hl f
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [𝓔] at hl
      rw [𝔏, 𝔎, 𝓙, 𝒴 (by simp [hl.1]), 𝓽, ih hl.2]
  dsimp only [defUBNat]
  rw [sumChunks_eq, show primesChunks900.flatten = primesUpTo900 from rfl, hlist _ hnd, 𝓑]
  refine 𝒶 fun q hq => ?_
  simp only [𝒹, 𝓄, 𝓈, decide_eq_true_eq] at hq
  have hqpos : 0 < q := ((checkPrime_iff q).mp ((𝒼.mp primesUpTo900_prime) q hq.1)).pos
  have hden : 0 < q * (m + 1) := 𝓲 hqpos (𝕞 m)
  have hceil : ((S_FIN * (m + 1 - q) : ℕ) : ℝ) / ((q * (m + 1) : ℕ) : ℝ) ≤
      (((S_FIN * (m + 1 - q) + q * (m + 1) - 1) / (q * (m + 1)) : ℕ) : ℝ) :=
    cast_ceil_div_ge hden
  have hsubR : ((m + 1 - q : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - (q : ℝ) := by
    rw [𝓼 (by omega)]
  have hrew : (1 : ℝ) / q - 1 / (m + 1 : ℕ) =
      (((S_FIN * (m + 1 - q) : ℕ) : ℝ) / ((q * (m + 1) : ℕ) : ℝ)) / S_FIN := by
    push_cast [hsubR]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
    have hmR : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hSR : (S_FIN : ℝ) ≠ 0 := by norm_num [S_FIN]
    field_simp
  rw [hrew]
  exact div_le_div_of_nonneg_right hceil (by positivity)

lemma surpLBNat_sound {P m lim n Qm : ℕ} {x : ℝ} (hP : 0 < P) (hQm : 0 < Qm) (hn : 1 ≤ n)
    (hx : x = 𝒝 n / Qm) (hm : m = ⌊x⌋₊) (hlim : lim ≤ (Qm * m * m) / P) :
    (surpLBNat P m lim : ℝ) / S_FIN ≤
      (1 / (P : ℝ)) * ∑ q ∈ (𝒣 ⌊x⌋₊ (n / (P * Qm))).filter 𝒥,
        (1 / x - 1 / (q : ℝ)) := by
  have hQmpos : (0 : ℝ) < Qm := by exact_mod_cast hQm
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by exact_mod_cast (show 0 < n by omega))
  have hxpos : 0 < x := by rw [hx]; exact div_pos hsqn hQmpos
  have hxm1 : x < (m + 1 : ℕ) := by rw [hm]; push_cast; exact 𝓅 x
  have hmle : (m : ℝ) ≤ x := by rw [hm]; exact 𝓨 hxpos.le
  -- Show lim <= n / (P * Qm)
  have hlim_le : lim ≤ n / (P * Qm) := by
    have h1 : (m : ℝ) * Qm ≤ 𝒝 n := by
      have := (le_div_iff₀ hQmpos).mp (hx ▸ hmle); linarith
    have h2 : ((m * Qm) ^ 2 : ℝ) ≤ (n : ℝ) := by
      calc ((m * Qm) ^ 2 : ℝ) = ((m : ℝ) * Qm) ^ 2 := by ring
        _ ≤ (𝒝 n) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = (n : ℝ) := 𝕍 (by exact_mod_cast (show 0 ≤ n by omega))
    have h3 : m * Qm * (m * Qm) ≤ n := by
      have : (m * Qm) ^ 2 ≤ n := by exact_mod_cast h2
      simpa [sq] using this
    have h4 : (Qm * m * m) / P ≤ n / (P * Qm) := by
      rw [𝔩 (𝓲 hP hQm)]
      calc (Qm * m * m) / P * (P * Qm) = ((Qm * m * m) / P * P) * Qm := by ring
        _ ≤ (Qm * m * m) * Qm := 𝔮 Qm (Nat.div_mul_le_self _ P)
        _ = m * Qm * (m * Qm) := by ring
        _ ≤ n := h3
    exact le_trans hlim h4
  have hsub : (primesUpTo900.filter (fun q => m + 1 < q && q ≤ lim)).toFinset ⊆
      (𝒣 ⌊x⌋₊ (n / (P * Qm))).filter 𝒥 := by
    intro q hq
    simp only [𝒹, 𝓄, 𝓈, decide_eq_true_eq, 𝒠, 𝒩] at hq ⊢
    have hpr := (checkPrime_iff q).mp ((𝒼.mp primesUpTo900_prime) q hq.1)
    exact ⟨⟨by rw [← hm]; omega, le_trans hq.2.2 hlim_le⟩, hpr⟩
  have hnd : (primesUpTo900.filter (fun q => m + 1 < q && q ≤ lim)).Nodup :=
    primesUpTo900_nodup.filter _
  have hlist : ∀ l : List ℕ, l.Nodup →
      ∀ f : ℕ → ℕ, ((l.map f).sum : ℝ) = ∑ q ∈ l.toFinset, (f q : ℝ) := by
    intro l hl f
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [𝓔] at hl
      rw [𝔏, 𝔎, 𝓙, 𝒴 (by simp [hl.1]), 𝓽, ih hl.2]
  dsimp only [surpLBNat]
  rw [sumChunks_eq, show primesChunks900.flatten = primesUpTo900 from rfl, hlist _ hnd, 𝓑, 𝓉]
  calc ∑ q ∈ (primesUpTo900.filter (fun q => m + 1 < q && q ≤ lim)).toFinset,
          (((S_FIN * (q - (m + 1))) / (P * (m + 1) * q) : ℕ) : ℝ) / S_FIN
      ≤ ∑ q ∈ (primesUpTo900.filter (fun q => m + 1 < q && q ≤ lim)).toFinset,
          (1 / (P : ℝ)) * (1 / x - 1 / (q : ℝ)) := by
        refine 𝒶 fun q hq => ?_
        simp only [𝒹, 𝓄, 𝓈, decide_eq_true_eq] at hq
        have hqpos : 0 < q := ((checkPrime_iff q).mp ((𝒼.mp primesUpTo900_prime) q hq.1)).pos
        have hfl : (((S_FIN * (q - (m + 1))) / (P * (m + 1) * q) : ℕ) : ℝ) ≤
            ((S_FIN * (q - (m + 1)) : ℕ) : ℝ) / ((P * (m + 1) * q : ℕ) : ℝ) := 𝔀
        have hsubR : ((q - (m + 1) : ℕ) : ℝ) = (q : ℝ) - ((m + 1 : ℕ) : ℝ) := by
          rw [𝓼 (by omega)]
        have hrew : ((S_FIN * (q - (m + 1)) : ℕ) : ℝ) / ((P * (m + 1) * q : ℕ) : ℝ) / S_FIN =
            (1 / (P : ℝ)) * (1 / (m + 1 : ℕ) - 1 / (q : ℝ)) := by
          push_cast [hsubR]
          have hPR : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
          have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
          have hmR : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hSR : (S_FIN : ℝ) ≠ 0 := by norm_num [S_FIN]
          field_simp
        have h1 : (((S_FIN * (q - (m + 1))) / (P * (m + 1) * q) : ℕ) : ℝ) / S_FIN ≤
            (1 / (P : ℝ)) * (1 / (m + 1 : ℕ) - 1 / (q : ℝ)) := by
          rw [← hrew]
          exact div_le_div_of_nonneg_right hfl (by positivity)
        have h2 : (1 : ℝ) / (m + 1 : ℕ) ≤ 1 / x := one_div_le_one_div_of_le hxpos hxm1.le
        have h3 : (1 / (P : ℝ)) * (1 / (m + 1 : ℕ) - 1 / (q : ℝ)) ≤
            (1 / (P : ℝ)) * (1 / x - 1 / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        exact h1.trans h3
    _ ≤ ∑ q ∈ (𝒣 ⌊x⌋₊ (n / (P * Qm))).filter 𝒥,
          (1 / (P : ℝ)) * (1 / x - 1 / (q : ℝ)) := by
        refine 𝒨 hsub fun q hq _ => ?_
        simp only [𝒠, 𝒩] at hq
        have hqx : x < (q : ℝ) := by
          have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ q := by exact_mod_cast (show ⌊x⌋₊ + 1 ≤ q by omega)
          linarith [𝓅 x]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (one_div_le_one_div_of_le hxpos hqx.le))

-- Rational log helpers via powers of 2
lemma log_ge_of_two_pow_le {n r s : ℕ} (hr : 0 < r) (h : 2 ^ s ≤ n ^ r) :
    (s : ℝ) / r * 𝒜 2 ≤ 𝒜 n := by
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n ^ r := lt_of_lt_of_le (𝕆 s) h
    have : 0 < n := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_pow hr.ne'] at this; omega
    exact_mod_cast this
  have h1 : 𝒜 ((2 ^ s : ℕ) : ℝ) ≤ 𝒜 ((n ^ r : ℕ) : ℝ) := 𝒪 (by positivity) (by exact_mod_cast h)
  rw [𝔾, 𝔾, 𝓠, 𝓠, 𝓸] at h1
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  rw [div_mul_eq_mul_div, div_le_iff₀ hrpos]
  linarith

lemma log_le_of_le_two_pow {n r s : ℕ} (hn : 0 < n) (hr : 0 < r) (h : n ^ r ≤ 2 ^ s) :
    𝒜 n ≤ (s : ℝ) / r * 𝒜 2 := by
  have h1 : 𝒜 ((n ^ r : ℕ) : ℝ) ≤ 𝒜 ((2 ^ s : ℕ) : ℝ) := 𝒪 (by exact_mod_cast pow_pos hn r) (by exact_mod_cast h)
  rw [𝔾, 𝔾, 𝓠, 𝓠, 𝓸] at h1
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  rw [div_mul_eq_mul_div, le_div_iff₀ hrpos]
  linarith

lemma ratio_mul_le_of_nat {a b c : ℕ} (h : a * b ≤ S_DP * c) :
    ((a : ℝ) / S_DP) * ((b : ℝ) / S_FIN) ≤ (c : ℝ) / S_FIN := by
  have hR : (a : ℝ) * (b : ℝ) ≤ (S_DP : ℝ) * (c : ℝ) := by exact_mod_cast h
  have hS1 : (0 : ℝ) < S_DP := by norm_num [S_DP]
  have hS2 : (0 : ℝ) < S_FIN := by norm_num [S_FIN]
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS1 hS2) hS2]
  nlinarith

lemma ratio_mul_le_add3_of_nat {a b c1 c2 c3 : ℕ} (h : a * b ≤ S_DP * (c1 + c2 + c3)) :
    ((a : ℝ) / S_DP) * ((b : ℝ) / S_FIN) ≤
      (c1 : ℝ) / S_FIN + (c2 : ℝ) / S_FIN + (c3 : ℝ) / S_FIN := by
  have hR : (a : ℝ) * (b : ℝ) ≤ (S_DP : ℝ) * ((c1 : ℝ) + c2 + c3) := by exact_mod_cast h
  have hS1 : (0 : ℝ) < S_DP := by norm_num [S_DP]
  have hS2 : (0 : ℝ) < S_FIN := by norm_num [S_FIN]
  rw [div_mul_div_comm, ← add_div, ← add_div, div_le_div_iff₀ (mul_pos hS1 hS2) hS2]
  nlinarith

-- Clean helper: if a <= b and e1_ub * def_ub <= S_DP * surp_lb (using 1 or 3 subsets S in powersetCard k)
-- then fiber sum <= 0!
lemma fiber_le_zero_of_one_P {k n Qm m : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hQm : Qm ∈ QMSet k n)
    (hbx : (qmMax Qm : ℝ) < 𝒝 n / Qm)
    (hm : m = ⌊𝒝 n / Qm⌋₊)
    {S0 : Finset ℕ} (hS0 : S0 ∈ (𝒞 (qmMin Qm)).powersetCard k)
    {E1u lim : ℕ} (hE1 : e1 k (qmMin Qm) ≤ (E1u : ℝ) / S_DP)
    (hm500 : m < 512)
    (hlim : lim ≤ (Qm * m * m) / (∏ p ∈ S0, p))
    (hchk : E1u * defUBNat (qmMax Qm) m ≤ S_DP * surpLBNat (∏ p ∈ S0, p) m lim) :
    ∑ Sq ∈ fiber k n Qm,
      (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n) ≤ 0 := by
  rw [fiber_sum_split hk hn hQm hbx]
  have hQm' := hQm
  simp only [QMSet, 𝒠, 𝒾] at hQm'
  have hQmpos : 0 < Qm := by omega
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by exact_mod_cast (show 0 < n by omega))
  have hxpos : 0 < 𝒝 n / Qm := div_pos hsqn (by exact_mod_cast hQmpos)
  have hxm1 : 𝒝 n / Qm < (m + 1 : ℕ) := by rw [hm]; push_cast; exact 𝓅 _
  have hdef := defUBNat_sound (b := qmMax Qm) (m := m) (x := 𝒝 n / Qm) (le_of_eq hm.symm) hxm1 hxpos hm500
  have hSpr : ∀ p ∈ S0, p.Prime := fun p hp => 𝒧 ((𝒡.mp hS0).1 hp)
  have hPpos : 0 < ∏ p ∈ S0, p := prod_pos_of_primes hSpr
  have hsurp1 := surpLBNat_sound hPpos hQmpos hn (x := 𝒝 n / Qm) rfl hm hlim
  have hsurp2 :
      (1 / ((∏ p ∈ S0, p : ℕ) : ℝ)) *
        ∑ q ∈ (𝒣 ⌊𝒝 n / Qm⌋₊ (n / ((∏ p ∈ S0, p) * Qm))).filter 𝒥,
          (1 / (𝒝 n / Qm) - 1 / (q : ℝ)) ≤
      ∑ S ∈ (𝒞 (qmMin Qm)).powersetCard k,
        (1 / ((∏ p ∈ S, p : ℕ) : ℝ)) *
          ∑ q ∈ (𝒣 ⌊𝒝 n / Qm⌋₊ (n / ((∏ p ∈ S, p) * Qm))).filter 𝒥,
            (1 / (𝒝 n / Qm) - 1 / (q : ℝ)) := by
    refine 𝓧 (f := fun S : Finset ℕ =>
        (1 / ((∏ p ∈ S, p : ℕ) : ℝ)) *
          ∑ q ∈ (𝒣 ⌊𝒝 n / Qm⌋₊ (n / ((∏ p ∈ S, p) * Qm))).filter 𝒥,
            (1 / (𝒝 n / Qm) - 1 / (q : ℝ))) (fun S _ => ?_) hS0
    refine mul_nonneg (one_div_nonneg.mpr (𝒭 _)) (𝓆 fun q hq => ?_)
    simp only [𝒠, 𝒩] at hq
    have hqx : 𝒝 n / Qm < (q : ℝ) := by
      have h1 : (⌊𝒝 n / Qm⌋₊ : ℝ) + 1 ≤ q := by
        exact_mod_cast (show ⌊𝒝 n / Qm⌋₊ + 1 ≤ q by omega)
      linarith [𝓅 (𝒝 n / Qm)]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hxpos hqx.le)
  have hdef_nn : 0 ≤ ∑ q ∈ (𝒣 (qmMax Qm) ⌊𝒝 n / Qm⌋₊).filter
      (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n / Qm),
      ((1 : ℝ) / q - 1 / (𝒝 n / Qm)) := by
    refine 𝓆 fun q hq => ?_
    simp only [𝒠] at hq
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.2.1.pos
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hqpos hq.2.2.le)
  have hcomb := ratio_mul_le_of_nat hchk
  have hmul : e1 k (qmMin Qm) * ∑ q ∈ (𝒣 (qmMax Qm) ⌊𝒝 n / Qm⌋₊).filter
        (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n / Qm),
        ((1 : ℝ) / q - 1 / (𝒝 n / Qm)) ≤
      ((E1u : ℝ) / S_DP) * ((defUBNat (qmMax Qm) m : ℝ) / S_FIN) :=
    mul_le_mul hE1 hdef hdef_nn (div_nonneg (𝒭 _) (𝒭 _))
  exact sub_nonpos.mpr (le_trans (le_trans hmul hcomb) (le_trans hsurp1 hsurp2))

lemma fiber_le_zero_of_three_P {k n Qm m : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hQm : Qm ∈ QMSet k n)
    (hbx : (qmMax Qm : ℝ) < 𝒝 n / Qm)
    (hm : m = ⌊𝒝 n / Qm⌋₊)
    {S1 S2 S3 : Finset ℕ}
    (hS1 : S1 ∈ (𝒞 (qmMin Qm)).powersetCard k)
    (hS2 : S2 ∈ (𝒞 (qmMin Qm)).powersetCard k)
    (hS3 : S3 ∈ (𝒞 (qmMin Qm)).powersetCard k)
    (h12 : S1 ≠ S2) (h13 : S1 ≠ S3) (h23 : S2 ≠ S3)
    {E1u l1 l2 l3 : ℕ} (hE1 : e1 k (qmMin Qm) ≤ (E1u : ℝ) / S_DP)
    (hm500 : m < 512)
    (hl1 : l1 ≤ (Qm * m * m) / (∏ p ∈ S1, p))
    (hl2 : l2 ≤ (Qm * m * m) / (∏ p ∈ S2, p))
    (hl3 : l3 ≤ (Qm * m * m) / (∏ p ∈ S3, p))
    (hchk : E1u * defUBNat (qmMax Qm) m ≤
      S_DP * (surpLBNat (∏ p ∈ S1, p) m l1 +
              surpLBNat (∏ p ∈ S2, p) m l2 +
              surpLBNat (∏ p ∈ S3, p) m l3)) :
    ∑ Sq ∈ fiber k n Qm,
      (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n) ≤ 0 := by
  rw [fiber_sum_split hk hn hQm hbx]
  have hQm' := hQm
  simp only [QMSet, 𝒠, 𝒾] at hQm'
  have hQmpos : 0 < Qm := by omega
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by exact_mod_cast (show 0 < n by omega))
  have hxpos : 0 < 𝒝 n / Qm := div_pos hsqn (by exact_mod_cast hQmpos)
  have hxm1 : 𝒝 n / Qm < (m + 1 : ℕ) := by rw [hm]; push_cast; exact 𝓅 _
  have hdef := defUBNat_sound (b := qmMax Qm) (m := m) (x := 𝒝 n / Qm) (le_of_eq hm.symm) hxm1 hxpos hm500
  have hP1 : 0 < ∏ p ∈ S1, p := prod_pos_of_primes fun p hp => 𝒧 ((𝒡.mp hS1).1 hp)
  have hP2 : 0 < ∏ p ∈ S2, p := prod_pos_of_primes fun p hp => 𝒧 ((𝒡.mp hS2).1 hp)
  have hP3 : 0 < ∏ p ∈ S3, p := prod_pos_of_primes fun p hp => 𝒧 ((𝒡.mp hS3).1 hp)
  have hs1 := surpLBNat_sound hP1 hQmpos hn (x := 𝒝 n / Qm) rfl hm hl1
  have hs2 := surpLBNat_sound hP2 hQmpos hn (x := 𝒝 n / Qm) rfl hm hl2
  have hs3 := surpLBNat_sound hP3 hQmpos hn (x := 𝒝 n / Qm) rfl hm hl3
  let f : Finset ℕ → ℝ := fun S => (1 / ((∏ p ∈ S, p : ℕ) : ℝ)) *
    ∑ q ∈ (𝒣 ⌊𝒝 n / Qm⌋₊ (n / ((∏ p ∈ S, p) * Qm))).filter 𝒥,
      (1 / (𝒝 n / Qm) - 1 / (q : ℝ))
  have hfnn : ∀ S ∈ (𝒞 (qmMin Qm)).powersetCard k, 0 ≤ f S := by
    intro S _
    refine mul_nonneg (one_div_nonneg.mpr (𝒭 _)) (𝓆 fun q hq => ?_)
    simp only [𝒠, 𝒩] at hq
    have hqx : 𝒝 n / Qm < (q : ℝ) := by
      have h1 : (⌊𝒝 n / Qm⌋₊ : ℝ) + 1 ≤ q := by
        exact_mod_cast (show ⌊𝒝 n / Qm⌋₊ + 1 ≤ q by omega)
      linarith [𝓅 (𝒝 n / Qm)]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hxpos hqx.le)
  have hsub3 : ({S1, S2, S3} : Finset (Finset ℕ)) ⊆ (𝒞 (qmMin Qm)).powersetCard k := by
    intro S hS; simp only [𝓁, 𝒬] at hS
    rcases hS with rfl | rfl | rfl <;> assumption
  have hsum3 : f S1 + f S2 + f S3 ≤ ∑ S ∈ (𝒞 (qmMin Qm)).powersetCard k, f S := by
    have h1 : ∑ S ∈ ({S1, S2, S3} : Finset (Finset ℕ)), f S = f S1 + f S2 + f S3 := by
      rw [𝒴 (by simp [h12, h13]), 𝒴 (by simp [h23]), 𝓯]; ring
    rw [← h1]
    exact 𝒨 hsub3 fun S hS _ => hfnn S hS
  have hdef_nn : 0 ≤ ∑ q ∈ (𝒣 (qmMax Qm) ⌊𝒝 n / Qm⌋₊).filter
      (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n / Qm),
      ((1 : ℝ) / q - 1 / (𝒝 n / Qm)) := by
    refine 𝓆 fun q hq => ?_
    simp only [𝒠] at hq
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.2.1.pos
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hqpos hq.2.2.le)
  have hcomb := ratio_mul_le_add3_of_nat hchk
  have hmul : e1 k (qmMin Qm) * ∑ q ∈ (𝒣 (qmMax Qm) ⌊𝒝 n / Qm⌋₊).filter
        (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n / Qm),
        ((1 : ℝ) / q - 1 / (𝒝 n / Qm)) ≤
      ((E1u : ℝ) / S_DP) * ((defUBNat (qmMax Qm) m : ℝ) / S_FIN) :=
    mul_le_mul hE1 hdef hdef_nn (div_nonneg (𝒭 _) (𝒭 _))
  dsimp only [f] at hsum3
  exact sub_nonpos.mpr (le_trans (le_trans hmul hcomb) (le_trans (add_le_add (add_le_add hs1 hs2) hs3) hsum3))

/-! ### Complete Proof for `k = 3` -/

def checkK3DP : Bool :=
  (primesUpTo900.filter (fun a => 17 ≤ a && a < 100)).all fun a =>
    let ps := primesUpTo900.filter (· < a)
    80 * (dpE1List ps).2.2.2 ≤ a * (a + 2) * (a + 2) * (dpE2List ps).2.2.2

def checkK3B19 : Bool :=
  ([7, 11, 13] : List ℕ).all fun a =>
    let ps := primesUpTo900.filter (· < a)
    80 * (dpE1List ps).2.2.2 ≤ a * 19 * 19 * (dpE2List ps).2.2.2

def checkK3Pair (a b mmax : ℕ) : Bool :=
  let E1u := (dpE1List (primesUpTo900.filter (· < a))).2.2.2
  checkRangeTree (fun m =>
    if m < mmax then
      let lim := min ((a * b * m * m) / 30) 500
      decide (E1u * defUBNat b m ≤ S_DP * surpLBNat 30 m lim)
    else true) b 7

lemma checkK3DP_true : checkK3DP = true := by decide
lemma checkK3B19_true : checkK3B19 = true := by decide
lemma checkK3_7_11 : checkK3Pair 7 11 77 = true := by decide
lemma checkK3_7_13 : checkK3Pair 7 13 65 = true := by decide
lemma checkK3_7_17 : checkK3Pair 7 17 51 = true := by decide
lemma checkK3_11_13 : checkK3Pair 11 13 52 = true := by decide
lemma checkK3_11_17 : checkK3Pair 11 17 51 = true := by decide
lemma checkK3_13_17 : checkK3Pair 13 17 51 = true := by decide

lemma k3_ge_100 {a b Qm : ℕ} (ha100 : 100 ≤ a) (hka : 3 ≤ (𝒞 a).card)
    (ha3_le : a ^ 3 ≤ b * Qm) :
    20 * ((3 + 1 : ℕ) : ℝ) * e1 3 a ≤ ((b * Qm : ℕ) : ℝ) * e2 3 a := by
  have he1pos : 0 < e1 3 a := e1_pos hka
  have he2nn : 0 ≤ e2 3 a := 𝓆 fun _ _ => by positivity
  let S0 : Finset ℕ := {2, 3, 5}
  have hS0 : S0 ∈ (𝒞 a).powersetCard 3 := by
    rw [𝒡]
    refine ⟨?_, by decide⟩
    intro p hp; simp only [S0, 𝓁, 𝒬] at hp
    rw [𝒿]
    rcases hp with rfl | rfl | rfl <;> exact ⟨by omega, by decide⟩
  have hHpos : 0 < ∑ p ∈ 𝒞 a, (1 : ℝ) / p := by
    have h2mem : 2 ∈ 𝒞 a := by rw [𝒿]; exact ⟨by omega, 𝔜⟩
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / (2 : ℕ))
      (𝓧 (f := fun p                    : ℕ => (1 : ℝ) / p) (fun _ _ => by positivity) h2mem)
  have hHle := H_le_div_25 ha100
  have h25 : (25 : ℝ) ≤ (a : ℝ) / (∑ p ∈ 𝒞 a, (1 : ℝ) / p) := by
    rw [le_div_iff₀ hHpos]; linarith
  have hst := single_term_Rk hS0 hHpos
  have hP0 : ∏ p ∈ S0, p = 30 := by decide
  rw [hP0] at hst
  have hfact3 : (𝓃 3 : ℝ) = 6 := by norm_num [𝓃]
  have h80 : (80 : ℝ) ≤ ((𝓃 3 : ℝ) / ((30 : ℕ) : ℝ) ^ 2) *
      ((a : ℝ) / (∑ p ∈ 𝒞 a, (1 : ℝ) / p)) ^ 3 := by
    have hbase : (80 : ℝ) ≤ ((6 : ℝ) / (30 : ℝ) ^ 2) * (25 : ℝ) ^ 3 := by norm_num
    rw [hfact3]; push_cast
    exact le_trans hbase (by gcongr)
  have ha3R : (a : ℝ) ^ 3 ≤ ((b * Qm : ℕ) : ℝ) := by exact_mod_cast ha3_le
  calc 20 * ((3 + 1 : ℕ) : ℝ) * e1 3 a = 80 * e1 3 a := by norm_num
    _ ≤ ((𝓃 3             : ℝ) / ((30 : ℕ) : ℝ) ^ 2) *
          ((a : ℝ) / (∑ p ∈ 𝒞 a, (1 : ℝ) / p)) ^ 3 * e1 3 a :=
        mul_le_mul_of_nonneg_right h80 he1pos.le
    _ ≤ (a : ℝ) ^ 3 * e2 3 a := hst
    _ ≤ ((b * Qm : ℕ) : ℝ) * e2 3 a := mul_le_mul_of_nonneg_right ha3R he2nn

-- Point check helper for C0 in k = 3 and k = 2
lemma log_log_div_le {b : ℕ} {C0 lb ub rcap ub_rat : ℝ}
    (hC01 : 1 ≤ C0) (hlb : 0 < lb) (h1 : lb ≤ 𝒜 b)
    (h2 : 𝒜 (C0 * b) ≤ ub) (hrcap : ub ≤ rcap * lb) (hrat : 𝒜 rcap ≤ ub_rat) :
    𝒜 (𝒜 (C0 * b) / 𝒜 b) ≤ ub_rat := by
  have hlogb_pos : 0 < 𝒜 (b : ℝ) := lt_of_lt_of_le hlb h1
  have hb_gt1 : (1 : ℝ) < b := by
    by_contra hle
    have hle' : (b : ℝ) ≤ 1 := not_lt.mp hle
    have : 𝒜 (b : ℝ) ≤ 0 := by
      rcases le_or_gt (b : ℝ) 0 with h0 | hp
      · rw [show (b : ℝ) = 0 by linarith [show (0 : ℝ) ≤ b by positivity], 𝖈]
      · exact 𝖉 hp.le hle'
    linarith
  have hlogC0b_ge : 𝒜 b ≤ 𝒜 (C0 * b) := 𝒪 (by linarith) (by nlinarith)
  have hpos : 0 < 𝒜 (C0 * b) / 𝒜 b :=
    div_pos (lt_of_lt_of_le hlogb_pos hlogC0b_ge) hlogb_pos
  have hle : 𝒜 (C0 * b) / 𝒜 b ≤ rcap := by
    rw [div_le_iff₀ hlogb_pos]
    have hrcap_nn : 0 ≤ rcap := by
      have : 0 < ub := lt_of_lt_of_le hlogb_pos (le_trans hlogC0b_ge h2)
      nlinarith
    nlinarith
  exact le_trans (𝒪 hpos hle) hrat

lemma pt_check_of_bounds {k a b Qm : ℕ} {C0 lb_logb ub_logC0b ub_lograt R : ℝ} {E1u E2l : ℕ}
    (hC01 : 1 ≤ C0) (hbpos : 0 < b)
    (hlb : 0 < lb_logb) (h1 : lb_logb ≤ 𝒜 b)
    (h2 : 𝒜 (C0 * b) ≤ ub_logC0b)
    (h3 : 𝒜 (𝒜 (C0 * b) / 𝒜 b) ≤ ub_lograt)
    (he1 : e1 k a ≤ (E1u : ℝ) / S_DP) (he2 : (E2l : ℝ) / S_DP ≤ e2 k a)
    (hR : 4 * ((k + 1 : ℕ) : ℝ) * (4 + 1.387 * (1 / lb_logb + ub_lograt) * ub_logC0b) ≤ C0 * R)
    (hdp : R * (E1u : ℝ) ≤ ((b * Qm : ℕ) : ℝ) * (E2l : ℝ)) :
    4 * ((k + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 b + 𝒜 (𝒜 (C0 * b) / 𝒜 b)) * 𝒜 (C0 * b)) * e1 k a ≤
      C0 * ((b * Qm : ℕ) : ℝ) * e2 k a := by
  have hlogb_pos : 0 < 𝒜 (b : ℝ) := lt_of_lt_of_le hlb h1
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hbpos
  have hlogC0b_ge : 𝒜 b ≤ 𝒜 (C0 * b) := 𝒪 (by positivity) (by nlinarith)
  have hlogC0b_nn : 0 ≤ 𝒜 (C0 * b) := le_trans hlogb_pos.le hlogC0b_ge
  have hlog4nn : 0 ≤ 𝒜 4 := 𝓀 (by norm_num)
  have hinv : 1 / 𝒜 b ≤ 1 / lb_logb := one_div_le_one_div_of_le hlb h1
  have hmid : 1 / 𝒜 b + 𝒜 (𝒜 (C0 * b) / 𝒜 b) ≤ 1 / lb_logb + ub_lograt := by
    linarith
  have hlograt_nn : 0 ≤ 𝒜 (𝒜 (C0 * b) / 𝒜 b) := 𝓀 ((one_le_div hlogb_pos).mpr hlogC0b_ge)
  have hmid_nn : 0 ≤ 1 / 𝒜 b + 𝒜 (𝒜 (C0 * b) / 𝒜 b) := by positivity
  have hprod : 𝒜 4 * (1 / 𝒜 b + 𝒜 (𝒜 (C0 * b) / 𝒜 b)) * 𝒜 (C0 * b) ≤
      1.387 * (1 / lb_logb + ub_lograt) * ub_logC0b := by
    have hlog4lt := log_four_lt
    have ha1 : 𝒜 4 * (1 / 𝒜 b + 𝒜 (𝒜 (C0 * b) / 𝒜 b)) ≤
        1.387 * (1 / lb_logb + ub_lograt) :=
      mul_le_mul hlog4lt.le hmid hmid_nn (by norm_num)
    exact mul_le_mul ha1 h2 hlogC0b_nn (mul_nonneg (by norm_num) (le_trans hmid_nn hmid))
  have he1_nn : 0 ≤ e1 k a := 𝓆 fun _ _ => by positivity
  have hSpos : (0 : ℝ) < S_DP := by norm_num [S_DP]
  have hstep : C0 * R * ((E1u : ℝ) / S_DP) ≤ C0 * ((b * Qm : ℕ) : ℝ) * ((E2l : ℝ) / S_DP) := by
    have h1' : C0 * (R * (E1u : ℝ)) ≤ C0 * (((b * Qm : ℕ) : ℝ) * (E2l : ℝ)) :=
      mul_le_mul_of_nonneg_left hdp (by linarith)
    have h2' := div_le_div_of_nonneg_right h1' hSpos.le
    calc C0 * R * ((E1u : ℝ) / S_DP) = (C0 * (R * (E1u : ℝ))) / S_DP := by ring
      _ ≤ (C0 * (((b * Qm : ℕ) : ℝ) * (E2l : ℝ))) / S_DP := h2'
      _ = C0 * ((b * Qm : ℕ) : ℝ) * ((E2l : ℝ) / S_DP) := by ring
  have hRnn : 0 ≤ C0 * R := by
    have hprod_nn : 0 ≤ 1.387 * (1 / lb_logb + ub_lograt) * ub_logC0b :=
      le_trans (mul_nonneg (mul_nonneg hlog4nn hmid_nn) hlogC0b_nn) hprod
    have : (0 : ℝ) ≤ 4 * ((k + 1 : ℕ) : ℝ) * (4 + 1.387 * (1 / lb_logb + ub_lograt) * ub_logC0b) := by
      positivity
    linarith
  calc 4 * ((k + 1 : ℕ) : ℝ) *
          (4 + 𝒜 4 * (1 / 𝒜 b + 𝒜 (𝒜 (C0 * b) / 𝒜 b)) * 𝒜 (C0 * b)) * e1 k a
      ≤ 4 * ((k + 1 : ℕ) : ℝ) * (4 + 1.387 * (1 / lb_logb + ub_lograt) * ub_logC0b) * e1 k a := by
        gcongr
    _ ≤ (C0 * R) * e1 k a := mul_le_mul_of_nonneg_right hR he1_nn
    _ ≤ (C0 * R) * ((E1u : ℝ) / S_DP) := mul_le_mul_of_nonneg_left he1 hRnn
    _ ≤ C0 * ((b * Qm : ℕ) : ℝ) * ((E2l : ℝ) / S_DP) := hstep
    _ ≤ C0 * ((b * Qm : ℕ) : ℝ) * e2 k a := mul_le_mul_of_nonneg_left he2 (by positivity)

lemma k3_six_pair_fiber {n Qm a b C0 : ℕ} (hn : 1 ≤ n) (hQm : Qm ∈ QMSet 3 n)
    (ha_eq : qmMin Qm = a) (hb_eq : qmMax Qm = b) (hQm_eq : Qm = a * b)
    (hka : 3 ≤ (𝒞 a).card)
    (ha7 : 7 ≤ a) (ha13 : a ≤ 13) (hC02 : 2 ≤ C0) (hCb80 : C0 * b ≤ 77)
    (hchk_pair : checkK3Pair a b (C0 * b) = true)
    (hpt : 4 * ((3 + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 b + 𝒜 (𝒜 ((C0 : ℝ) * b) / 𝒜 b)) * 𝒜 ((C0 : ℝ) * b)) * e1 3 a ≤
      (C0 : ℝ) * ((b * Qm : ℕ) : ℝ) * e2 3 a) :
    ∑ Sq ∈ fiber 3 n Qm,
      (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n) ≤ 0 := by
  by_cases hbx : (b : ℝ) < 𝒝 n / Qm
  · by_cases hC : (C0 : ℝ) * b ≤ 𝒝 n / Qm
    · apply fiber_le_zero_of_C_ge (C0 := (C0 : ℝ)) (by omega) hn hQm (by rwa [ha_eq]) (by exact_mod_cast hC02)
      · rwa [hb_eq]
      · rw [ha_eq, hb_eq]; exact hpt
    · have hClt : 𝒝 n / Qm < (C0 : ℝ) * b := not_le.mp hC
      set m := ⌊𝒝 n / Qm⌋₊
      have hmb : b ≤ m := 𝓮 hbx.le
      have hm_lt : m < C0 * b := by
        have h1 : (m : ℝ) < ((C0 * b : ℕ) : ℝ) := lt_of_le_of_lt (𝓨 (by positivity)) (by push_cast; exact hClt)
        exact_mod_cast h1
      let S0 : Finset ℕ := {2, 3, 5}
      have hS0 : S0 ∈ (𝒞 (qmMin Qm)).powersetCard 3 := by
        rw [ha_eq, 𝒡]
        refine ⟨?_, by decide⟩
        intro p hp; simp only [S0, 𝓁, 𝒬] at hp
        rw [𝒿]
        rcases hp with rfl | rfl | rfl <;> exact ⟨by omega, by decide⟩
      have hP0 : ∏ p ∈ S0, p = 30 := by decide
      have hE1 := (e1_le_dpE1 (show a ≤ 512 by omega)).2
      have hm512 : m < 512 := lt_of_lt_of_le hm_lt (le_trans hCb80 (by decide))
      have hchk_m := checkRangeTree_sound hchk_pair m hmb (by omega)
      simp only [hm_lt, ite_true, decide_eq_true_eq] at hchk_m
      have hlim' : min ((a * b * m * m) / 30) 500 ≤ (Qm * m * m) / (∏ p ∈ S0, p) := by
        rw [hP0, hQm_eq]; exact 𝓿 _ _
      have hchk_m' : (dpE1List (primesUpTo900.filter (· < a))).2.2.2 * defUBNat (qmMax Qm) m ≤
          S_DP * surpLBNat (∏ p ∈ S0, p) m (min ((a * b * m * m) / 30) 500) := by
        rw [hb_eq, hP0]; exact hchk_m
      exact fiber_le_zero_of_one_P (m := m) (E1u := (dpE1List (primesUpTo900.filter (· < a))).2.2.2)
        (lim := min ((a * b * m * m) / 30) 500)
        (by decide) hn hQm (hb_eq.symm ▸ hbx) rfl hS0 (ha_eq.symm ▸ hE1) hm512 hlim' hchk_m'
  · have hbx' : 𝒝 n / Qm ≤ b := not_lt.mp hbx
    refine 𝔊 fun Sq hSq => ?_
    simp only [fiber, 𝒠, 𝒲] at hSq
    have hqgt : (b : ℝ) < Sq.2 := by rw [← hb_eq]; exact_mod_cast hSq.1.2.2
    have hQm' := hQm
    simp only [QMSet, 𝒠, 𝒾] at hQm'
    have hQmpos : (0 : ℝ) < Qm := by exact_mod_cast (show 0 < Qm by omega)
    have hsqn : 0 < 𝒝 n := 𝓂.mpr (by exact_mod_cast (show 0 < n by omega))
    have hqx : 𝒝 n / Qm < Sq.2 := lt_of_le_of_lt hbx' hqgt
    have hterm : 1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n ≤ 0 := by
      have h1 : (Qm : ℝ) / 𝒝 n = 1 / (𝒝 n / Qm) := by field_simp
      rw [h1]
      exact sub_nonpos.mpr (one_div_le_one_div_of_le (div_pos hsqn hQmpos) hqx.le)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hterm

-- Verify the 6 C0 point-checks for k = 3
lemma k3_pt_check_7_11 :
    4 * ((3 + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 (11 : ℕ) + 𝒜 (𝒜 ((7 : ℝ) * (11 : ℕ)) / 𝒜 (11 : ℕ))) * 𝒜 ((7 : ℝ) * (11 : ℕ))) * e1 3 7 ≤
      (7 : ℝ) * ((11 * (7 * 11) : ℕ) : ℝ) * e2 3 7 := by
  have hlb : (2.31 : ℝ) ≤ 𝒜 (11 : ℕ) := by
    have h1 := log_ge_of_two_pow_le (n := 11) (r := 3) (s := 10) (by omega) (by decide)
    linarith [𝒽]
  have hub : 𝒜 ((7 : ℝ) * (11 : ℕ)) ≤ 4.51 := by
    have h1 := log_le_of_le_two_pow (n := 77) (r := 2) (s := 13) (by omega) (by omega) (by decide)
    rw [show ((7 : ℝ) * (11 : ℕ)) = ((77 : ℕ) : ℝ) by norm_num]
    linarith [𝒦]
  have hrat : 𝒜 (𝒜 ((7 : ℝ) * (11 : ℕ)) / 𝒜 (11 : ℕ)) ≤ 0.70 :=
    log_log_div_le (rcap := 2) (by norm_num) (by norm_num) hlb hub (by norm_num) (by linarith [𝒦])
  exact pt_check_of_bounds (R := 26) (by norm_num) (by omega) (by norm_num) hlb hub hrat
    (e1_le_dpE1 (by omega)).2 (dpE2_le_e2 (by omega)).2 (by norm_num)
    (by exact_mod_cast (by decide : 26 * (dpE1List (primesUpTo900.filter (· < 7))).2.2.2 ≤
      (11 * (7 * 11)) * (dpE2List (primesUpTo900.filter (· < 7))).2.2.2))

lemma k3_pt_check_7_13 :
    4 * ((3 + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 (13 : ℕ) + 𝒜 (𝒜 ((5 : ℝ) * (13 : ℕ)) / 𝒜 (13 : ℕ))) * 𝒜 ((5 : ℝ) * (13 : ℕ))) * e1 3 7 ≤
      (5 : ℝ) * ((13 * (7 * 13) : ℕ) : ℝ) * e2 3 7 := by
  have hlb : (2.54 : ℝ) ≤ 𝒜 (13 : ℕ) := by
    have h1 := log_ge_of_two_pow_le (n := 13) (r := 3) (s := 11) (by omega) (by decide)
    linarith [𝒽]
  have hub : 𝒜 ((5 : ℝ) * (13 : ℕ)) ≤ 4.34 := by
    have h1 := log_le_of_le_two_pow (n := 65) (r := 4) (s := 25) (by omega) (by omega) (by decide)
    rw [show ((5 : ℝ) * (13 : ℕ)) = ((65 : ℕ) : ℝ) by norm_num]
    linarith [𝒦]
  have hrat : 𝒜 (𝒜 ((5 : ℝ) * (13 : ℕ)) / 𝒜 (13 : ℕ)) ≤ 0.70 :=
    log_log_div_le (rcap := 2) (by norm_num) (by norm_num) hlb hub (by norm_num) (by linarith [𝒦])
  exact pt_check_of_bounds (R := 35) (by norm_num) (by omega) (by norm_num) hlb hub hrat
    (e1_le_dpE1 (by omega)).2 (dpE2_le_e2 (by omega)).2 (by norm_num)
    (by exact_mod_cast (by decide : 35 * (dpE1List (primesUpTo900.filter (· < 7))).2.2.2 ≤
      (13 * (7 * 13)) * (dpE2List (primesUpTo900.filter (· < 7))).2.2.2))

lemma k3_pt_check_11_13 :
    4 * ((3 + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 (13 : ℕ) + 𝒜 (𝒜 ((4 : ℝ) * (13 : ℕ)) / 𝒜 (13 : ℕ))) * 𝒜 ((4 : ℝ) * (13 : ℕ))) * e1 3 11 ≤
      (4 : ℝ) * ((13 * (11 * 13) : ℕ) : ℝ) * e2 3 11 := by
  have hlb : (2.54 : ℝ) ≤ 𝒜 (13 : ℕ) := by
    have h1 := log_ge_of_two_pow_le (n := 13) (r := 3) (s := 11) (by omega) (by decide)
    linarith [𝒽]
  have hub : 𝒜 ((4 : ℝ) * (13 : ℕ)) ≤ 4.16 := by
    have h1 := log_le_of_le_two_pow (n := 52) (r := 1) (s := 6) (by omega) (by omega) (by decide)
    rw [show ((4 : ℝ) * (13 : ℕ)) = ((52 : ℕ) : ℝ) by norm_num]
    linarith [𝒦]
  have hrat : 𝒜 (𝒜 ((4 : ℝ) * (13 : ℕ)) / 𝒜 (13 : ℕ)) ≤ 0.70 :=
    log_log_div_le (rcap := 2) (by norm_num) (by norm_num) hlb hub (by norm_num) (by linarith [𝒦])
  exact pt_check_of_bounds (R := 42) (by norm_num) (by omega) (by norm_num) hlb hub hrat
    (e1_le_dpE1 (by omega)).2 (dpE2_le_e2 (by omega)).2 (by norm_num)
    (by exact_mod_cast (by decide : 42 * (dpE1List (primesUpTo900.filter (· < 11))).2.2.2 ≤
      (13 * (11 * 13)) * (dpE2List (primesUpTo900.filter (· < 11))).2.2.2))

lemma k3_pt_check_b17 {a : ℕ} (ha512 : a ≤ 512)
    (hdp : 55 * (dpE1List (primesUpTo900.filter (· < a))).2.2.2 ≤
      (17 * (a * 17)) * (dpE2List (primesUpTo900.filter (· < a))).2.2.2) :
    4 * ((3 + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 (17 : ℕ) + 𝒜 (𝒜 ((3 : ℝ) * (17 : ℕ)) / 𝒜 (17 : ℕ))) * 𝒜 ((3 : ℝ) * (17 : ℕ))) * e1 3 a ≤
      (3 : ℝ) * ((17 * (a * 17) : ℕ) : ℝ) * e2 3 a := by
  have hlb : (2.77 : ℝ) ≤ 𝒜 (17 : ℕ) := by
    have h1 := log_ge_of_two_pow_le (n := 17) (r := 1) (s := 4) (by omega) (by decide)
    linarith [𝒽]
  have hub : 𝒜 ((3 : ℝ) * (17 : ℕ)) ≤ 4.16 := by
    have h1 := log_le_of_le_two_pow (n := 51) (r := 1) (s := 6) (by omega) (by omega) (by decide)
    rw [show ((3 : ℝ) * (17 : ℕ)) = ((51 : ℕ) : ℝ) by norm_num]
    linarith [𝒦]
  have hrat : 𝒜 (𝒜 ((3 : ℝ) * (17 : ℕ)) / 𝒜 (17 : ℕ)) ≤ 0.70 :=
    log_log_div_le (rcap := 2) (by norm_num) (by norm_num) hlb hub (by norm_num) (by linarith [𝒦])
  exact pt_check_of_bounds (R := 55) (by norm_num) (by omega) (by norm_num) hlb hub hrat
    (e1_le_dpE1 ha512).2 (dpE2_le_e2 ha512).2 (by norm_num) (by exact_mod_cast hdp)

lemma k3_pt_check_7_17 :
    4 * ((3 + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 (17 : ℕ) + 𝒜 (𝒜 ((3 : ℝ) * (17 : ℕ)) / 𝒜 (17 : ℕ))) * 𝒜 ((3 : ℝ) * (17 : ℕ))) * e1 3 7 ≤
      (3 : ℝ) * ((17 * (7 * 17) : ℕ) : ℝ) * e2 3 7 :=
  k3_pt_check_b17 (by omega) (by decide)

lemma k3_pt_check_11_17 :
    4 * ((3 + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 (17 : ℕ) + 𝒜 (𝒜 ((3 : ℝ) * (17 : ℕ)) / 𝒜 (17 : ℕ))) * 𝒜 ((3 : ℝ) * (17 : ℕ))) * e1 3 11 ≤
      (3 : ℝ) * ((17 * (11 * 17) : ℕ) : ℝ) * e2 3 11 :=
  k3_pt_check_b17 (by omega) (by decide)

lemma k3_pt_check_13_17 :
    4 * ((3 + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 (17 : ℕ) + 𝒜 (𝒜 ((3 : ℝ) * (17 : ℕ)) / 𝒜 (17 : ℕ))) * 𝒜 ((3 : ℝ) * (17 : ℕ))) * e1 3 13 ≤
      (3 : ℝ) * ((17 * (13 * 17) : ℕ) : ℝ) * e2 3 13 :=
  k3_pt_check_b17 (by omega) (by decide)

lemma k3_radj_of_dp {a b Qm M : ℕ} (ha512 : a ≤ 512) (hM : M ≤ b * Qm)
    (hdp : 80 * (dpE1List (primesUpTo900.filter (· < a))).2.2.2 ≤
      M * (dpE2List (primesUpTo900.filter (· < a))).2.2.2) :
    20 * ((3 + 1 : ℕ) : ℝ) * e1 3 a ≤ ((b * Qm : ℕ) : ℝ) * e2 3 a := by
  have he1 := (e1_le_dpE1 ha512).2
  have he2 := (dpE2_le_e2 ha512).2
  have hSpos : (0 : ℝ) < S_DP := by norm_num [S_DP]
  have hdpR : (80 : ℝ) * (dpE1List (primesUpTo900.filter (· < a))).2.2.2 ≤
      (M : ℝ) * (dpE2List (primesUpTo900.filter (· < a))).2.2.2 := by exact_mod_cast hdp
  have hMR : (M : ℝ) ≤ ((b * Qm : ℕ) : ℝ) := by exact_mod_cast hM
  have he2nn : 0 ≤ e2 3 a := 𝓆 fun _ _ => by positivity
  calc 20 * ((3 + 1 : ℕ) : ℝ) * e1 3 a
      = 80 * e1 3 a := by norm_num
    _ ≤ 80 * ((dpE1List (primesUpTo900.filter (· < a))).2.2.2 / S_DP) := by gcongr
    _ = (80 * (dpE1List (primesUpTo900.filter (· < a))).2.2.2) / S_DP := by ring
    _ ≤ ((M : ℝ) * (dpE2List (primesUpTo900.filter (· < a))).2.2.2) / S_DP :=
        div_le_div_of_nonneg_right hdpR hSpos.le
    _ = (M : ℝ) * ((dpE2List (primesUpTo900.filter (· < a))).2.2.2 / S_DP) := by ring
    _ ≤ (M : ℝ) * e2 3 a := by gcongr
    _ ≤ ((b * Qm : ℕ) : ℝ) * e2 3 a := mul_le_mul_of_nonneg_right hMR he2nn

lemma fiber_le_zero_of_k_eq_three {n Qm : ℕ} (hn : 1 ≤ n) (hQm : Qm ∈ QMSet 3 n) :
    ∑ Sq ∈ fiber 3 n Qm,
      (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n) ≤ 0 := by
  by_cases hka : 3 ≤ (𝒞 (qmMin Qm)).card
  · have hQm' := hQm
    simp only [QMSet, 𝒠, 𝒾] at hQm'
    have hne : Qm.primeFactors.Nonempty := 𝓇.mp (by omega)
    set a := qmMin Qm
    set b := qmMax Qm
    have hapr : a.Prime := 𝒵 (qmMin_mem hne)
    have hbpr : b.Prime := 𝒵 (qmMax_mem hne)
    have hLlen : (Qm.primeFactors.sort (· ≤ ·)).length = 2 := by
      rw [𝓏, hQm'.2.2]
    match hL : Qm.primeFactors.sort (· ≤ ·) with
    | [p1, p2] =>
      have hnd : ([p1, p2] : List ℕ).Nodup := hL ▸ Qm.primeFactors.sort_nodup (· ≤ ·)
      have hst : ([p1, p2] : List ℕ).Pairwise (· ≤ ·) := hL ▸ Qm.primeFactors.pairwise_sort (· ≤ ·)
      simp only [𝓔, 𝔯, not_or, 𝔉] at hnd hst
      have hp12 : p1 < p2 := lt_of_le_of_ne (hst.1 p2 (by simp)) hnd.1.1
      have hpf_eq : Qm.primeFactors = {p1, p2} := by
        ext x; rw [← 𝓍 (· ≤ ·), hL]; simp
      have hQm_eq : Qm = p1 * p2 := by
        have h1 := sort_prod_eq_finset_prod Qm.primeFactors
        rw [hL, 𝒱 hQm'.2.1] at h1
        simpa using h1.symm
      have ha_eq : a = p1 := by
        have hle : a ≤ p1 := qmMin_le (by rw [hpf_eq]; simp)
        have hge : p1 ≤ a := by
          have hm := qmMin_mem hne; rw [hpf_eq] at hm; simp at hm
          rcases hm with h | h <;> omega
        omega
      have hb_eq : b = p2 := by
        have hge : p2 ≤ b := le_qmMax (by rw [hpf_eq]; simp)
        have hle : b ≤ p2 := by
          have hm := qmMax_mem hne; rw [hpf_eq] at hm; simp at hm
          rcases hm with h | h <;> omega
        omega
      have hab : a < b := by omega
      have hQm_ab : Qm = a * b := by rw [ha_eq, hb_eq, hQm_eq]
      have ha7 : 7 ≤ a := by
        by_contra hlt
        have ha5 : a ≤ 5 := by
          have h6 : ¬ 𝒥 6 := by decide
          rcases (show a ≤ 5 ∨ a = 6 by omega) with h | h
          · exact h
          · rw [h] at hapr; exact absurd hapr h6
        have h5 : (𝒞 5).card = 2 := by decide
        have := 𝓫 (𝔒 ha5)
        omega
      have ha_odd : a % 2 = 1 := by
        rcases 𝓳 hapr with h2 | ho
        · omega
        · exact ho
      have hb_odd : b % 2 = 1 := by
        rcases 𝓳 hbpr with h2 | ho
        · omega
        · exact ho
      have hab2 : a + 2 ≤ b := by omega
      by_cases ha100 : 100 ≤ a
      · apply fiber_le_zero_of_Radj_ge (by omega) hn hQm
        intro hka'
        have ha3 : a ^ 3 ≤ b * Qm := by
          rw [hQm_ab]
          calc a ^ 3 = a * a * a := by ring
            _ ≤ b * (a * b) := by
              calc a * a * a ≤ a * b * b := 𝓩 (𝓐 a hab.le) hab.le
                _ = b * (a * b) := by ring
        exact k3_ge_100 ha100 hka' ha3
      · by_cases ha17 : 17 ≤ a
        · apply fiber_le_zero_of_Radj_ge (by omega) hn hQm
          intro _
          have ha_mem : a ∈ primesUpTo900.filter (fun a => 17 ≤ a && a < 100) := by
            rw [𝓄, 𝓈, decide_eq_true_eq, decide_eq_true_eq]
            exact ⟨(mem_primesUpTo900_iff (by omega)).mpr hapr, ha17, by omega⟩
          have hdp := (𝒼.mp checkK3DP_true) a ha_mem
          simp only [decide_eq_true_eq] at hdp
          have hbQm : a * (a + 2) * (a + 2) ≤ b * Qm := by
            rw [hQm_ab]
            calc a * (a + 2) * (a + 2) ≤ a * b * b := 𝓩 (𝓐 a hab2) hab2
              _ = b * (a * b) := by ring
          exact k3_radj_of_dp (by omega) hbQm hdp
        · have ha_cases : a = 7 ∨ a = 11 ∨ a = 13 := by
            have h9 : ¬ 𝒥 9 := by decide
            have h15 : ¬ 𝒥 15 := by decide
            rcases (show a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 by omega) with h | h | h | h | h
            · exact Or.inl h
            · rw [h] at hapr; exact absurd hapr h9
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · rw [h] at hapr; exact absurd hapr h15
          by_cases hb19 : 19 ≤ b
          · apply fiber_le_zero_of_Radj_ge (by omega) hn hQm
            intro _
            have ha_mem : a ∈ ([7, 11, 13] : List ℕ) := by simp [ha_cases]
            have hdp := (𝒼.mp checkK3B19_true) a ha_mem
            simp only [decide_eq_true_eq] at hdp
            have hbQm : a * 19 * 19 ≤ b * Qm := by
              rw [hQm_ab]
              calc a * 19 * 19 ≤ a * b * b := 𝓩 (𝓐 a hb19) hb19
                _ = b * (a * b) := by ring
            exact k3_radj_of_dp (by omega) hbQm hdp
          · have hb_cases : b = 11 ∨ b = 13 ∨ b = 17 := by
              have h9 : ¬ 𝒥 9 := by decide
              have h15 : ¬ 𝒥 15 := by decide
              rcases (show b = 9 ∨ b = 11 ∨ b = 13 ∨ b = 15 ∨ b = 17 by omega) with h | h | h | h | h
              · rw [h] at hbpr; exact absurd hbpr h9
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · rw [h] at hbpr; exact absurd hbpr h15
              · exact Or.inr (Or.inr h)
            rcases ha_cases with ha7' | ha11' | ha13'
            · rcases hb_cases with hb11' | hb13' | hb17'
              · have hQm' : Qm = 7 * 11 := by rw [hQm_ab, ha7', hb11']
                exact k3_six_pair_fiber (a := 7) (b := 11) (C0 := 7) hn hQm ha7' hb11' hQm'
                  (by rw [← ha7']; exact hka) (by omega) (by omega) (by omega) (by omega)
                  checkK3_7_11 (by rw [hQm']; exact k3_pt_check_7_11)
              · have hQm' : Qm = 7 * 13 := by rw [hQm_ab, ha7', hb13']
                exact k3_six_pair_fiber (a := 7) (b := 13) (C0 := 5) hn hQm ha7' hb13' hQm'
                  (by rw [← ha7']; exact hka) (by omega) (by omega) (by omega) (by omega)
                  checkK3_7_13 (by rw [hQm']; exact k3_pt_check_7_13)
              · have hQm' : Qm = 7 * 17 := by rw [hQm_ab, ha7', hb17']
                exact k3_six_pair_fiber (a := 7) (b := 17) (C0 := 3) hn hQm ha7' hb17' hQm'
                  (by rw [← ha7']; exact hka) (by omega) (by omega) (by omega) (by omega)
                  checkK3_7_17 (by rw [hQm']; exact k3_pt_check_7_17)
            · rcases hb_cases with hb11' | hb13' | hb17'
              · omega
              · have hQm' : Qm = 11 * 13 := by rw [hQm_ab, ha11', hb13']
                exact k3_six_pair_fiber (a := 11) (b := 13) (C0 := 4) hn hQm ha11' hb13' hQm'
                  (by rw [← ha11']; exact hka) (by omega) (by omega) (by omega) (by omega)
                  checkK3_11_13 (by rw [hQm']; exact k3_pt_check_11_13)
              · have hQm' : Qm = 11 * 17 := by rw [hQm_ab, ha11', hb17']
                exact k3_six_pair_fiber (a := 11) (b := 17) (C0 := 3) hn hQm ha11' hb17' hQm'
                  (by rw [← ha11']; exact hka) (by omega) (by omega) (by omega) (by omega)
                  checkK3_11_17 (by rw [hQm']; exact k3_pt_check_11_17)
            · rcases hb_cases with hb11' | hb13' | hb17'
              · omega
              · omega
              · have hQm' : Qm = 13 * 17 := by rw [hQm_ab, ha13', hb17']
                exact k3_six_pair_fiber (a := 13) (b := 17) (C0 := 3) hn hQm ha13' hb17' hQm'
                  (by rw [← ha13']; exact hka) (by omega) (by omega) (by omega) (by omega)
                  checkK3_13_17 (by rw [hQm']; exact k3_pt_check_13_17)
    | [] | [_] | _ :: _ :: _ :: _ => rw [hL] at hLlen; simp at hLlen
  · have hemp : fiber 3 n Qm = ∅ := by
      rw [𝓚]
      intro Sq hSq
      simp only [fiber, 𝒠, 𝒲, 𝒡] at hSq
      have := 𝓫 hSq.1.1.1
      omega
    rw [hemp, 𝔌]

/-! ### Section 5B: Complete Proof for `k = 2` -/

lemma H_le_div_36 {a : ℕ} (ha : 150 ≤ a) :
    ∑ p ∈ 𝒞 a, (1 : ℝ) / p ≤ (a : ℝ) / 36 := by
  have h1 := sum_inv_primesBelow_le (by omega : 4 ≤ a)
  have haR : (150 : ℝ) ≤ a := by exact_mod_cast ha
  have hlog3 : (1.09 : ℝ) < 𝒜 3 := log_three_gt
  have hlog100_lt : 𝒜 100 < 4.86 := by
    calc 𝒜 (100 : ℝ) ≤ 𝒜 (2 ^ (7 : ℕ)) := 𝒪 (by norm_num) (by norm_num)
      _ = 7 * 𝒜 2 := 𝓠 2 7
      _ < 4.86 := by linarith [𝒦]
  have hloga : 𝒜 (a : ℝ) ≤ 𝒜 100 + ((a : ℝ) / 100 - 1) := by
    have h := 𝒷 (show 0 < (a                          : ℝ) / 100 by positivity)
    rw [𝓎 (by positivity) (by norm_num)] at h
    linarith
  have hlog446 : 𝒜 4.46 < 1.5 := by
    rw [𝔡 (by norm_num)]
    have h1' : (2.718 : ℝ) < 𝒤 1 := by linarith [𝓥]
    have h3 : (20 : ℝ) < 𝒤 3 := by
      have : 𝒤 3 = (𝒤 1) ^ (3 : ℕ) := by rw [← 𝓣]; norm_num
      rw [this]; nlinarith [sq_nonneg (𝒤 1)]
    have hsq : (𝒤 (1.5 : ℝ)) ^ 2 = 𝒤 3 := by
      rw [sq, ← 𝓡]; norm_num
    have hpos : 0 ≤ 𝒤 (1.5 : ℝ) := (𝓰 _).le
    nlinarith
  have hloglog : 𝒜 (𝒜 (a : ℝ) / 𝒜 3) ≤ 1.5 + ((a : ℝ) / 100 - 1) / 4.86 := by
    have hpos : 0 < 𝒜 (a : ℝ) / 𝒜 3 := by
      have : 0 < 𝒜 (a : ℝ) := 𝒳 (by linarith)
      positivity
    have hstep := 𝒷 (show 0 < (𝒜 (a : ℝ) / 𝒜 3) / 4.46 by positivity)
    rw [𝓎 hpos.ne' (by norm_num)] at hstep
    have h446 : 𝒜 (a : ℝ) / 𝒜 3 / 4.46 - 1 ≤ ((a : ℝ) / 100 - 1) / 4.86 := by
      have h1' : 𝒜 (a : ℝ) / 𝒜 3 / 4.46 = 𝒜 (a : ℝ) / (4.46 * 𝒜 3) := by ring
      rw [h1']
      have h486 : (4.86 : ℝ) < 4.46 * 𝒜 3 := by linarith
      have h2 : 𝒜 (a : ℝ) / (4.46 * 𝒜 3) ≤ 𝒜 (a : ℝ) / 4.86 :=
        div_le_div_of_nonneg_left (𝓀 (by linarith)) (by norm_num) h486.le
      have h3 : 𝒜 (a : ℝ) / 4.86 - 1 ≤ ((a : ℝ) / 100 - 1) / 4.86 := by
        rw [div_sub_one (by norm_num : (4.86 : ℝ) ≠ 0)]
        exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
      linarith
    linarith
  have h13 : (1 : ℝ) / 𝒜 3 < 0.918 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hsum : 1 / 𝒜 3 + 𝒜 (𝒜 a / 𝒜 3) ≤
      2.418 + ((a : ℝ) / 100 - 1) / 4.86 := by linarith
  have hnn : 0 ≤ 2.418 + ((a : ℝ) / 100 - 1) / 4.86 := by
    have : 0 ≤ (a : ℝ) / 100 - 1 := by linarith
    positivity
  have hlog4nn : 0 ≤ 𝒜 4 := 𝓀 (by norm_num)
  have hmul : 𝒜 4 * (1 / 𝒜 3 + 𝒜 (𝒜 a / 𝒜 3)) ≤
      1.387 * (2.418 + ((a : ℝ) / 100 - 1) / 4.86) := by
    have := log_four_lt; nlinarith
  have hlin : (1 / 2 : ℝ) + 1.387 * (2.418 + ((a : ℝ) / 100 - 1) / 4.86) ≤ (a : ℝ) / 36 := by
    have hrew : (a : ℝ) / 36 - ((1 / 2 : ℝ) + 1.387 * (2.418 + ((a : ℝ) / 100 - 1) / 4.86)) =
        (a : ℝ) * (1 / 36 - 1.387 / (100 * 4.86)) - (1 / 2 + 1.387 * (2.418 - 1 / 4.86)) := by ring
    have hnum : (0 : ℝ) ≤ (150 : ℝ) * (1 / 36 - 1.387 / (100 * 4.86)) -
        (1 / 2 + 1.387 * (2.418 - 1 / 4.86)) := by norm_num
    have hpos : (0 : ℝ) ≤ 1 / 36 - 1.387 / (100 * 4.86) := by norm_num
    nlinarith
  linarith

lemma k2_ge_150 {a : ℕ} (ha150 : 150 ≤ a) (hka : 2 ≤ (𝒞 a).card) :
    20 * ((2 + 1 : ℕ) : ℝ) * e1 2 a ≤ ((a * a : ℕ) : ℝ) * e2 2 a := by
  have he1pos : 0 < e1 2 a := e1_pos hka
  let S0 : Finset ℕ := {2, 3}
  have hS0 : S0 ∈ (𝒞 a).powersetCard 2 := by
    rw [𝒡]
    refine ⟨?_, by decide⟩
    intro p hp; simp only [S0, 𝓁, 𝒬] at hp
    rw [𝒿]
    rcases hp with rfl | rfl <;> exact ⟨by omega, by decide⟩
  have hHpos : 0 < ∑ p ∈ 𝒞 a, (1 : ℝ) / p := by
    have h2mem : 2 ∈ 𝒞 a := by rw [𝒿]; exact ⟨by omega, 𝔜⟩
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / (2 : ℕ))
      (𝓧 (f := fun p                    : ℕ => (1 : ℝ) / p) (fun _ _ => by positivity) h2mem)
  have hHle := H_le_div_36 ha150
  have h36 : (36 : ℝ) ≤ (a : ℝ) / (∑ p ∈ 𝒞 a, (1 : ℝ) / p) := by
    rw [le_div_iff₀ hHpos]; linarith
  have hst := single_term_Rk hS0 hHpos
  have hP0 : ∏ p ∈ S0, p = 6 := by decide
  rw [hP0] at hst
  have hfact2 : (𝓃 2 : ℝ) = 2 := by norm_num [𝓃]
  have h60 : (60 : ℝ) ≤ ((𝓃 2 : ℝ) / ((6 : ℕ) : ℝ) ^ 2) *
      ((a : ℝ) / (∑ p ∈ 𝒞 a, (1 : ℝ) / p)) ^ 2 := by
    have hbase : (60 : ℝ) ≤ ((2 : ℝ) / (6 : ℝ) ^ 2) * (36 : ℝ) ^ 2 := by norm_num
    rw [hfact2]; push_cast
    exact le_trans hbase (by gcongr)
  have ha2R : (a : ℝ) ^ 2 = ((a * a : ℕ) : ℝ) := by push_cast; ring
  calc 20 * ((2 + 1 : ℕ) : ℝ) * e1 2 a = 60 * e1 2 a := by norm_num
    _ ≤ ((𝓃 2             : ℝ) / ((6 : ℕ) : ℝ) ^ 2) *
          ((a : ℝ) / (∑ p ∈ 𝒞 a, (1 : ℝ) / p)) ^ 2 * e1 2 a :=
        mul_le_mul_of_nonneg_right h60 he1pos.le
    _ ≤ (a : ℝ) ^ 2 * e2 2 a := hst
    _ = ((a * a : ℕ) : ℝ) * e2 2 a := by rw [ha2R]

def checkK2DP : Bool :=
  (primesUpTo900.filter (fun a => 31 ≤ a && a < 150)).all fun a =>
    let ps := primesUpTo900.filter (· < a)
    60 * (dpE1List ps).2.2.1 ≤ a * a * (dpE2List ps).2.2.1

lemma checkK2DP_true : checkK2DP = true := by decide

lemma k2_radj_of_dp {a : ℕ} (ha512 : a ≤ 512)
    (hdp : 60 * (dpE1List (primesUpTo900.filter (· < a))).2.2.1 ≤
      (a * a) * (dpE2List (primesUpTo900.filter (· < a))).2.2.1) :
    20 * ((2 + 1 : ℕ) : ℝ) * e1 2 a ≤ ((a * a : ℕ) : ℝ) * e2 2 a := by
  have he1 := (e1_le_dpE1 ha512).1
  have he2 := (dpE2_le_e2 ha512).1
  have hSpos : (0 : ℝ) < S_DP := by norm_num [S_DP]
  have hdpR : (60 : ℝ) * (dpE1List (primesUpTo900.filter (· < a))).2.2.1 ≤
      ((a * a : ℕ) : ℝ) * (dpE2List (primesUpTo900.filter (· < a))).2.2.1 := by exact_mod_cast hdp
  calc 20 * ((2 + 1 : ℕ) : ℝ) * e1 2 a
      = 60 * e1 2 a := by norm_num
    _ ≤ 60 * ((dpE1List (primesUpTo900.filter (· < a))).2.2.1 / S_DP) := by gcongr
    _ = (60 * (dpE1List (primesUpTo900.filter (· < a))).2.2.1) / S_DP := by ring
    _ ≤ (((a * a : ℕ) : ℝ) * (dpE2List (primesUpTo900.filter (· < a))).2.2.1) / S_DP :=
        div_le_div_of_nonneg_right hdpR hSpos.le
    _ = ((a * a : ℕ) : ℝ) * ((dpE2List (primesUpTo900.filter (· < a))).2.2.1 / S_DP) := by ring
    _ ≤ ((a * a : ℕ) : ℝ) * e2 2 a := by gcongr

-- Middle interval lemma for k = 2 using S0 = {2, 3} (P = 6) and constant log upper bound
lemma k2_middle_arith {E1u D ub_num ax0 : ℕ} (hub : 0 < ub_num) (hax : 288 ≤ ax0)
    (h : 432 * ub_num * E1u * D ≤ 100 * S_DP * S_FIN * (ax0 - 288)) :
    ((E1u : ℝ) / S_DP) * ((D : ℝ) / S_FIN) ≤ ((ax0 : ℝ) - 288) / (432 * ((ub_num : ℝ) / 100)) := by
  have hR : (432 : ℝ) * (ub_num : ℝ) * (E1u : ℝ) * (D : ℝ) ≤
      100 * (S_DP : ℝ) * (S_FIN : ℝ) * ((ax0 - 288 : ℕ) : ℝ) := by exact_mod_cast h
  have hsub : ((ax0 - 288 : ℕ) : ℝ) = (ax0 : ℝ) - 288 := by rw [𝓼 hax]; norm_num
  rw [hsub] at hR
  have hS1 : (0 : ℝ) < S_DP := by norm_num [S_DP]
  have hS2 : (0 : ℝ) < S_FIN := by norm_num [S_FIN]
  have hubR : (0 : ℝ) < ub_num := by exact_mod_cast hub
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS1 hS2) (by positivity)]
  linarith

lemma k2_middle_P6 {n a C0 x0 ub_num : ℕ} (hn : 1 ≤ n) (hQm : a ∈ QMSet 2 n)
    (ha_min : qmMin a = a) (ha_max : qmMax a = a)
    (ha5 : 5 ≤ a) (hka : 2 ≤ (𝒞 a).card)
    (hC0 : 1 ≤ C0) (hCa512 : C0 * a ≤ 512) (hax : 288 ≤ a * x0) (hub : 0 < ub_num)
    (hbx : (a : ℝ) < 𝒝 n / a)
    (hx0 : (x0 : ℝ) ≤ 𝒝 n / a) (hxC : 𝒝 n / a < (C0 : ℝ) * a)
    (hlog_ub : 𝒜 ((C0 : ℝ) * a) ≤ (ub_num : ℝ) / 100)
    (hchk : 432 * ub_num * (dpE1List (primesUpTo900.filter (· < a))).2.2.1 * defUBNat a (C0 * a - 1) ≤
      100 * S_DP * S_FIN * (a * x0 - 288)) :
    ∑ Sq ∈ fiber 2 n a,
      (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (a : ℝ) / 𝒝 n) ≤ 0 := by
  rw [fiber_sum_split (by decide) hn hQm (ha_max.symm ▸ hbx)]
  set x := 𝒝 n / a
  have hapos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by exact_mod_cast (show 0 < n by omega))
  have hxpos : 0 < x := div_pos hsqn hapos
  have hx5 : (5 : ℝ) < x := lt_of_le_of_lt (by exact_mod_cast ha5) hbx
  have hlogx_pos : 0 < 𝒜 x := 𝒳 (by linarith)
  have hlogx_le : 𝒜 x ≤ (ub_num : ℝ) / 100 :=
    le_trans (𝒪 hxpos hxC.le) hlog_ub
  have hCapos : 1 ≤ C0 * a := 𝓲 (by omega) (by omega)
  have hfl_le : ⌊x⌋₊ ≤ C0 * a - 1 := by
    have h1 : ⌊x⌋₊ < C0 * a := by
      have : (⌊x⌋₊ : ℝ) < ((C0 * a : ℕ) : ℝ) :=
        lt_of_le_of_lt (𝓨 hxpos.le) (by push_cast; exact hxC)
      exact_mod_cast this
    omega
  have hxm1 : x < ((C0 * a - 1 + 1 : ℕ) : ℝ) := by
    have : C0 * a - 1 + 1 = C0 * a := by omega
    rw [this]; push_cast; exact hxC
  have hdef := defUBNat_sound (b := a) (m := C0 * a - 1) (x := x) hfl_le hxm1 hxpos (by omega)
  have ha512 : a ≤ 512 := le_trans (𝓌 a (by omega)) hCa512
  have hE1 := (e1_le_dpE1 ha512).1
  let S0 : Finset ℕ := {2, 3}
  have hS0 : S0 ∈ (𝒞 (qmMin a)).powersetCard 2 := by
    rw [ha_min, 𝒡]
    refine ⟨?_, by decide⟩
    intro p hp; simp only [S0, 𝓁, 𝒬] at hp
    rw [𝒿]
    rcases hp with rfl | rfl <;> exact ⟨by omega, by decide⟩
  have hP0 : ∏ p ∈ S0, p = 6 := by decide
  have hsurp0 := surplus_per_S_ge (by decide) hn hQm (ha_min.symm ▸ hka) (ha_max.symm ▸ hbx) hS0
  dsimp only at hsurp0
  rw [hP0] at hsurp0
  have hsurp1 : (1 / (6 : ℝ)) * (𝒝 n / ((6 : ℕ) * (4 * ((2 + 1 : ℕ) : ℝ) * 𝒜 x)) - 4 / 𝒜 x) ≤
      (1 / ((∏ p ∈ S0, p : ℕ) : ℝ)) *
        ∑ q ∈ (𝒣 ⌊x⌋₊ (n / ((∏ p ∈ S0, p) * a))).filter 𝒥, (1 / x - 1 / (q : ℝ)) := by
    rw [hP0]; push_cast
    exact mul_le_mul_of_nonneg_left hsurp0 (by norm_num)
  have hsurp2 :
      (1 / ((∏ p ∈ S0, p : ℕ) : ℝ)) *
        ∑ q ∈ (𝒣 ⌊x⌋₊ (n / ((∏ p ∈ S0, p) * a))).filter 𝒥, (1 / x - 1 / (q : ℝ)) ≤
      ∑ S ∈ (𝒞 (qmMin a)).powersetCard 2,
        (1 / ((∏ p ∈ S, p : ℕ) : ℝ)) *
          ∑ q ∈ (𝒣 ⌊x⌋₊ (n / ((∏ p ∈ S, p) * a))).filter 𝒥, (1 / x - 1 / (q : ℝ)) := by
    refine 𝓧 (f := fun S : Finset ℕ =>
        (1 / ((∏ p ∈ S, p : ℕ) : ℝ)) *
          ∑ q ∈ (𝒣 ⌊x⌋₊ (n / ((∏ p ∈ S, p) * a))).filter 𝒥, (1 / x - 1 / (q : ℝ)))
      (fun S _ => ?_) hS0
    refine mul_nonneg (one_div_nonneg.mpr (𝒭 _)) (𝓆 fun q hq => ?_)
    simp only [𝒠, 𝒩] at hq
    have hqx : x < (q : ℝ) := by
      have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ q := by exact_mod_cast (show ⌊x⌋₊ + 1 ≤ q by omega)
      linarith [𝓅 x]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hxpos hqx.le)
  have hsq_ge : ((a * x0 : ℕ) : ℝ) ≤ 𝒝 n := by
    have h1 : (a : ℝ) * x0 ≤ (a : ℝ) * x := mul_le_mul_of_nonneg_left hx0 hapos.le
    have h2 : (a : ℝ) * x = 𝒝 n := mul_div_cancel₀ (𝒝 n) hapos.ne'
    push_cast; linarith
  have hsurp_lb : (((a * x0 : ℕ) : ℝ) - 288) / (432 * ((ub_num : ℝ) / 100)) ≤
      (1 / (6 : ℝ)) * (𝒝 n / ((6 : ℕ) * (4 * ((2 + 1 : ℕ) : ℝ) * 𝒜 x)) - 4 / 𝒜 x) := by
    have hrew : (1 / (6 : ℝ)) * (𝒝 n / ((6 : ℕ) * (4 * ((2 + 1 : ℕ) : ℝ) * 𝒜 x)) - 4 / 𝒜 x) =
        (𝒝 n - 288) / (432 * 𝒜 x) := by
      push_cast; field_simp; ring
    rw [hrew]
    have hnum_nn : (0 : ℝ) ≤ ((a * x0 : ℕ) : ℝ) - 288 := by
      have : (288 : ℝ) ≤ ((a * x0 : ℕ) : ℝ) := by exact_mod_cast hax
      linarith
    calc (((a * x0 : ℕ) : ℝ) - 288) / (432 * ((ub_num : ℝ) / 100))
        ≤ (((a * x0 : ℕ) : ℝ) - 288) / (432 * 𝒜 x) :=
          div_le_div_of_nonneg_left hnum_nn (by positivity) (by linarith)
      _ ≤ (𝒝 n - 288) / (432 * 𝒜 x) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hdef_nn : 0 ≤ ∑ q ∈ (𝒣 a ⌊x⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < x),
      ((1 : ℝ) / q - 1 / x) := by
    refine 𝓆 fun q hq => ?_
    simp only [𝒠] at hq
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.2.1.pos
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hqpos hq.2.2.le)
  have hcomb := k2_middle_arith hub hax hchk
  have hmul : e1 2 (qmMin a) * ∑ q ∈ (𝒣 (qmMax a) ⌊x⌋₊).filter
        (fun q : ℕ => q.Prime ∧ (q : ℝ) < x), ((1 : ℝ) / q - 1 / x) ≤
      ((dpE1List (primesUpTo900.filter (· < a))).2.2.1 : ℝ) / S_DP *
        ((defUBNat a (C0 * a - 1) : ℝ) / S_FIN) := by
    rw [ha_min, ha_max]
    exact mul_le_mul hE1 hdef hdef_nn (div_nonneg (𝒭 _) (𝒭 _))
  exact sub_nonpos.mpr (le_trans (le_trans (le_trans hmul hcomb) hsurp_lb) (le_trans hsurp1 hsurp2))

def checkK2MidPair (a C0 x0 ub_num : ℕ) : Bool :=
  let E1u := (dpE1List (primesUpTo900.filter (· < a))).2.2.1
  decide (432 * ub_num * E1u * defUBNat a (C0 * a - 1) ≤ 100 * S_DP * S_FIN * (a * x0 - 288))

lemma checkK2Mid_5 : checkK2MidPair 5 66 128 590 = true := by decide
lemma checkK2Mid_7 : checkK2MidPair 7 36 122 555 = true := by decide
lemma checkK2Mid_11 : checkK2MidPair 11 14 78 520 = true := by decide
lemma checkK2Mid_13 : checkK2MidPair 13 12 68 520 = true := by decide
lemma checkK2Mid_17 : checkK2MidPair 17 7 45 486 = true := by decide
lemma checkK2Mid_19 : checkK2MidPair 19 6 37 486 = true := by decide
lemma checkK2Mid_23 : checkK2MidPair 23 5 29 486 = true := by decide
lemma checkK2Mid_29 : checkK2MidPair 29 3 29 451 = true := by decide

-- Small-m binary-tree checks for k = 2 (a in {5, 7, 11, 13, 17, 19, 23})
def checkK2Small5 : Bool :=
  let E1u := (dpE1List (primesUpTo900.filter (· < 5))).2.2.1
  checkRangeTree (fun m =>
    if m < 128 then
      let lim := min ((5 * m * m) / 6) 900
      decide (E1u * defUBNat 5 m ≤ S_DP * surpLBNat 6 m lim)
    else true) 5 7

def checkK2Small3 (a x0 : ℕ) : Bool :=
  let E1u := (dpE1List (primesUpTo900.filter (· < a))).2.2.1
  checkRangeTree (fun m =>
    if m < x0 then
      let l1 := min ((a * m * m) / 6) 900
      let l2 := min ((a * m * m) / 10) 900
      let l3 := min ((a * m * m) / 15) 900
      decide (E1u * defUBNat a m ≤
        S_DP * (surpLBNat 6 m l1 + surpLBNat 10 m l2 + surpLBNat 15 m l3))
    else true) a 7

lemma checkK2Small_5_true : checkK2Small5 = true := by decide
lemma checkK2Small_7_true : checkK2Small3 7 122 = true := by decide
lemma checkK2Small_11_true : checkK2Small3 11 78 = true := by decide
lemma checkK2Small_13_true : checkK2Small3 13 68 = true := by decide
lemma checkK2Small_17_true : checkK2Small3 17 45 = true := by decide
lemma checkK2Small_19_true : checkK2Small3 19 37 = true := by decide
lemma checkK2Small_23_true : checkK2Small3 23 29 = true := by decide

-- Extra log upper bounds for rcap = 3 and rcap = 5/2
lemma log_three_le_111 : 𝒜 3 ≤ 1.11 := by
  have h1 := log_le_of_le_two_pow (n := 3) (r := 5) (s := 8) (by omega) (by omega) (by decide)
  rw [𝓸] at h1
  linarith [𝒦]

lemma log_five_halves_le_093 : 𝒜 ((5 : ℝ) / 2) ≤ 0.93 := by
  have h5 := log_le_of_le_two_pow (n := 5) (r := 3) (s := 7) (by omega) (by omega) (by decide)
  rw [𝓸] at h5
  rw [𝓎 (by norm_num) (by norm_num)]
  linarith [𝒦]

-- Helper for rational R = M / 10 in k = 2 point checks
lemma cast_tenth_mul_le {M a E1u E2l : ℕ} (h : M * E1u ≤ 10 * (a * a) * E2l) :
    ((M : ℝ) / 10) * (E1u : ℝ) ≤ ((a * a : ℕ) : ℝ) * (E2l : ℝ) := by
  have hR : (M : ℝ) * (E1u : ℝ) ≤ 10 * ((a * a : ℕ) : ℝ) * (E2l : ℝ) := by exact_mod_cast h
  linarith

-- The 8 C0 point-checks and log upper bounds for k = 2
lemma log_ub_k2_5 : 𝒜 ((66 : ℝ) * (5 : ℕ)) ≤ 5.90 := by
  have h1 := log_le_of_le_two_pow (n := 330) (r := 2) (s := 17) (by omega) (by omega) (by decide)
  rw [show ((66 : ℝ) * (5 : ℕ)) = ((330 : ℕ) : ℝ) by norm_num]
  linarith [𝒦]

lemma log_ub_k2_7 : 𝒜 ((36 : ℝ) * (7 : ℕ)) ≤ 5.55 := by
  have h1 := log_le_of_le_two_pow (n := 252) (r := 1) (s := 8) (by omega) (by omega) (by decide)
  rw [show ((36 : ℝ) * (7 : ℕ)) = ((252 : ℕ) : ℝ) by norm_num]
  linarith [𝒦]

lemma log_ub_k2_11 : 𝒜 ((14 : ℝ) * (11 : ℕ)) ≤ 5.20 := by
  have h1 := log_le_of_le_two_pow (n := 154) (r := 2) (s := 15) (by omega) (by omega) (by decide)
  rw [show ((14 : ℝ) * (11 : ℕ)) = ((154 : ℕ) : ℝ) by norm_num]
  linarith [𝒦]

lemma log_ub_k2_13 : 𝒜 ((12 : ℝ) * (13 : ℕ)) ≤ 5.20 := by
  have h1 := log_le_of_le_two_pow (n := 156) (r := 2) (s := 15) (by omega) (by omega) (by decide)
  rw [show ((12 : ℝ) * (13 : ℕ)) = ((156 : ℕ) : ℝ) by norm_num]
  linarith [𝒦]

lemma log_ub_k2_17 : 𝒜 ((7 : ℝ) * (17 : ℕ)) ≤ 4.86 := by
  have h1 := log_le_of_le_two_pow (n := 119) (r := 2) (s := 14) (by omega) (by omega) (by decide)
  rw [show ((7 : ℝ) * (17 : ℕ)) = ((119 : ℕ) : ℝ) by norm_num]
  linarith [𝒦]

lemma log_ub_k2_19 : 𝒜 ((6 : ℝ) * (19 : ℕ)) ≤ 4.86 := by
  have h1 := log_le_of_le_two_pow (n := 114) (r := 2) (s := 14) (by omega) (by omega) (by decide)
  rw [show ((6 : ℝ) * (19 : ℕ)) = ((114 : ℕ) : ℝ) by norm_num]
  linarith [𝒦]

lemma log_ub_k2_23 : 𝒜 ((5 : ℝ) * (23 : ℕ)) ≤ 4.86 := by
  have h1 := log_le_of_le_two_pow (n := 115) (r := 2) (s := 14) (by omega) (by omega) (by decide)
  rw [show ((5 : ℝ) * (23 : ℕ)) = ((115 : ℕ) : ℝ) by norm_num]
  linarith [𝒦]

lemma log_ub_k2_29 : 𝒜 ((3 : ℝ) * (29 : ℕ)) ≤ 4.51 := by
  have h1 := log_le_of_le_two_pow (n := 87) (r := 2) (s := 13) (by omega) (by omega) (by decide)
  rw [show ((3 : ℝ) * (29 : ℕ)) = ((87 : ℕ) : ℝ) by norm_num]
  linarith [𝒦]

lemma k2_pt_check_5 :
    4 * ((2 + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 (5 : ℕ) + 𝒜 (𝒜 ((66 : ℝ) * (5 : ℕ)) / 𝒜 (5 : ℕ))) * 𝒜 ((66 : ℝ) * (5 : ℕ))) * e1 2 5 ≤
      (66 : ℝ) * ((5 * 5 : ℕ) : ℝ) * e2 2 5 := by
  have hlb : (1.59 : ℝ) ≤ 𝒜 (5 : ℕ) := by
    have h1 := log_ge_of_two_pow_le (n := 5) (r := 10) (s := 23) (by omega) (by decide)
    linarith [𝒽]
  have hrat : 𝒜 (𝒜 ((66 : ℝ) * (5 : ℕ)) / 𝒜 (5 : ℕ)) ≤ 1.39 :=
    log_log_div_le (rcap := 4) (by norm_num) (by norm_num) hlb log_ub_k2_5 (by norm_num) (by linarith [log_four_lt])
  exact pt_check_of_bounds (R := (38 : ℝ) / 10) (by norm_num) (by omega) (by norm_num) hlb log_ub_k2_5 hrat
    (e1_le_dpE1 (by omega)).1 (dpE2_le_e2 (by omega)).1 (by norm_num)
    (cast_tenth_mul_le (by decide : 38 * (dpE1List (primesUpTo900.filter (· < 5))).2.2.1 ≤
      10 * (5 * 5) * (dpE2List (primesUpTo900.filter (· < 5))).2.2.1))

lemma k2_pt_check_7 :
    4 * ((2 + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 (7 : ℕ) + 𝒜 (𝒜 ((36 : ℝ) * (7 : ℕ)) / 𝒜 (7 : ℕ))) * 𝒜 ((36 : ℝ) * (7 : ℕ))) * e1 2 7 ≤
      (36 : ℝ) * ((7 * 7 : ℕ) : ℝ) * e2 2 7 := by
  have hlb : (1.94 : ℝ) ≤ 𝒜 (7 : ℕ) := by
    have h1 := log_ge_of_two_pow_le (n := 7) (r := 5) (s := 14) (by omega) (by decide)
    linarith [𝒽]
  have hrat : 𝒜 (𝒜 ((36 : ℝ) * (7 : ℕ)) / 𝒜 (7 : ℕ)) ≤ 1.11 :=
    log_log_div_le (rcap := 3) (by norm_num) (by norm_num) hlb log_ub_k2_7 (by norm_num) log_three_le_111
  exact pt_check_of_bounds (R := (56 : ℝ) / 10) (by norm_num) (by omega) (by norm_num) hlb log_ub_k2_7 hrat
    (e1_le_dpE1 (by omega)).1 (dpE2_le_e2 (by omega)).1 (by norm_num)
    (cast_tenth_mul_le (by decide : 56 * (dpE1List (primesUpTo900.filter (· < 7))).2.2.1 ≤
      10 * (7 * 7) * (dpE2List (primesUpTo900.filter (· < 7))).2.2.1))

lemma k2_pt_check_11 :
    4 * ((2 + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 (11 : ℕ) + 𝒜 (𝒜 ((14 : ℝ) * (11 : ℕ)) / 𝒜 (11 : ℕ))) * 𝒜 ((14 : ℝ) * (11 : ℕ))) * e1 2 11 ≤
      (14 : ℝ) * ((11 * 11 : ℕ) : ℝ) * e2 2 11 := by
  have hlb : (2.31 : ℝ) ≤ 𝒜 (11 : ℕ) := by
    have h1 := log_ge_of_two_pow_le (n := 11) (r := 3) (s := 10) (by omega) (by decide)
    linarith [𝒽]
  have hrat : 𝒜 (𝒜 ((14 : ℝ) * (11 : ℕ)) / 𝒜 (11 : ℕ)) ≤ 0.93 :=
    log_log_div_le (rcap := (5 : ℝ) / 2) (by norm_num) (by norm_num) hlb log_ub_k2_11 (by norm_num) log_five_halves_le_093
  exact pt_check_of_bounds (R := (119 : ℝ) / 10) (by norm_num) (by omega) (by norm_num) hlb log_ub_k2_11 hrat
    (e1_le_dpE1 (by omega)).1 (dpE2_le_e2 (by omega)).1 (by norm_num)
    (cast_tenth_mul_le (by decide : 119 * (dpE1List (primesUpTo900.filter (· < 11))).2.2.1 ≤
      10 * (11 * 11) * (dpE2List (primesUpTo900.filter (· < 11))).2.2.1))

lemma k2_pt_check_13 :
    4 * ((2 + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 (13 : ℕ) + 𝒜 (𝒜 ((12 : ℝ) * (13 : ℕ)) / 𝒜 (13 : ℕ))) * 𝒜 ((12 : ℝ) * (13 : ℕ))) * e1 2 13 ≤
      (12 : ℝ) * ((13 * 13 : ℕ) : ℝ) * e2 2 13 := by
  have hlb : (2.54 : ℝ) ≤ 𝒜 (13 : ℕ) := by
    have h1 := log_ge_of_two_pow_le (n := 13) (r := 3) (s := 11) (by omega) (by decide)
    linarith [𝒽]
  have hrat : 𝒜 (𝒜 ((12 : ℝ) * (13 : ℕ)) / 𝒜 (13 : ℕ)) ≤ 0.93 :=
    log_log_div_le (rcap := (5 : ℝ) / 2) (by norm_num) (by norm_num) hlb log_ub_k2_13 (by norm_num) log_five_halves_le_093
  exact pt_check_of_bounds (R := (136 : ℝ) / 10) (by norm_num) (by omega) (by norm_num) hlb log_ub_k2_13 hrat
    (e1_le_dpE1 (by omega)).1 (dpE2_le_e2 (by omega)).1 (by norm_num)
    (cast_tenth_mul_le (by decide : 136 * (dpE1List (primesUpTo900.filter (· < 13))).2.2.1 ≤
      10 * (13 * 13) * (dpE2List (primesUpTo900.filter (· < 13))).2.2.1))

lemma k2_pt_check_17 :
    4 * ((2 + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 (17 : ℕ) + 𝒜 (𝒜 ((7 : ℝ) * (17 : ℕ)) / 𝒜 (17 : ℕ))) * 𝒜 ((7 : ℝ) * (17 : ℕ))) * e1 2 17 ≤
      (7 : ℝ) * ((17 * 17 : ℕ) : ℝ) * e2 2 17 := by
  have hlb : (2.77 : ℝ) ≤ 𝒜 (17 : ℕ) := by
    have h1 := log_ge_of_two_pow_le (n := 17) (r := 1) (s := 4) (by omega) (by decide)
    linarith [𝒽]
  have hrat : 𝒜 (𝒜 ((7 : ℝ) * (17 : ℕ)) / 𝒜 (17 : ℕ)) ≤ 0.70 :=
    log_log_div_le (rcap := 2) (by norm_num) (by norm_num) hlb log_ub_k2_17 (by norm_num) (by linarith [𝒦])
  exact pt_check_of_bounds (R := (192 : ℝ) / 10) (by norm_num) (by omega) (by norm_num) hlb log_ub_k2_17 hrat
    (e1_le_dpE1 (by omega)).1 (dpE2_le_e2 (by omega)).1 (by norm_num)
    (cast_tenth_mul_le (by decide : 192 * (dpE1List (primesUpTo900.filter (· < 17))).2.2.1 ≤
      10 * (17 * 17) * (dpE2List (primesUpTo900.filter (· < 17))).2.2.1))

lemma k2_pt_check_19 :
    4 * ((2 + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 (19 : ℕ) + 𝒜 (𝒜 ((6 : ℝ) * (19 : ℕ)) / 𝒜 (19 : ℕ))) * 𝒜 ((6 : ℝ) * (19 : ℕ))) * e1 2 19 ≤
      (6 : ℝ) * ((19 * 19 : ℕ) : ℝ) * e2 2 19 := by
  have hlb : (2.77 : ℝ) ≤ 𝒜 (19 : ℕ) := by
    have h1 := log_ge_of_two_pow_le (n := 19) (r := 1) (s := 4) (by omega) (by decide)
    linarith [𝒽]
  have hrat : 𝒜 (𝒜 ((6 : ℝ) * (19 : ℕ)) / 𝒜 (19 : ℕ)) ≤ 0.70 :=
    log_log_div_le (rcap := 2) (by norm_num) (by norm_num) hlb log_ub_k2_19 (by norm_num) (by linarith [𝒦])
  exact pt_check_of_bounds (R := (224 : ℝ) / 10) (by norm_num) (by omega) (by norm_num) hlb log_ub_k2_19 hrat
    (e1_le_dpE1 (by omega)).1 (dpE2_le_e2 (by omega)).1 (by norm_num)
    (cast_tenth_mul_le (by decide : 224 * (dpE1List (primesUpTo900.filter (· < 19))).2.2.1 ≤
      10 * (19 * 19) * (dpE2List (primesUpTo900.filter (· < 19))).2.2.1))

lemma k2_pt_check_23 :
    4 * ((2 + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 (23 : ℕ) + 𝒜 (𝒜 ((5 : ℝ) * (23 : ℕ)) / 𝒜 (23 : ℕ))) * 𝒜 ((5 : ℝ) * (23 : ℕ))) * e1 2 23 ≤
      (5 : ℝ) * ((23 * 23 : ℕ) : ℝ) * e2 2 23 := by
  have hlb : (3.11 : ℝ) ≤ 𝒜 (23 : ℕ) := by
    have h1 := log_ge_of_two_pow_le (n := 23) (r := 2) (s := 9) (by omega) (by decide)
    linarith [𝒽]
  have hrat : 𝒜 (𝒜 ((5 : ℝ) * (23 : ℕ)) / 𝒜 (23 : ℕ)) ≤ 0.70 :=
    log_log_div_le (rcap := 2) (by norm_num) (by norm_num) hlb log_ub_k2_23 (by norm_num) (by linarith [𝒦])
  exact pt_check_of_bounds (R := (262 : ℝ) / 10) (by norm_num) (by omega) (by norm_num) hlb log_ub_k2_23 hrat
    (e1_le_dpE1 (by omega)).1 (dpE2_le_e2 (by omega)).1 (by norm_num)
    (cast_tenth_mul_le (by decide : 262 * (dpE1List (primesUpTo900.filter (· < 23))).2.2.1 ≤
      10 * (23 * 23) * (dpE2List (primesUpTo900.filter (· < 23))).2.2.1))

lemma k2_pt_check_29 :
    4 * ((2 + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 (29 : ℕ) + 𝒜 (𝒜 ((3 : ℝ) * (29 : ℕ)) / 𝒜 (29 : ℕ))) * 𝒜 ((3 : ℝ) * (29 : ℕ))) * e1 2 29 ≤
      (3 : ℝ) * ((29 * 29 : ℕ) : ℝ) * e2 2 29 := by
  have hlb : (3.23 : ℝ) ≤ 𝒜 (29 : ℕ) := by
    have h1 := log_ge_of_two_pow_le (n := 29) (r := 3) (s := 14) (by omega) (by decide)
    linarith [𝒽]
  have hrat : 𝒜 (𝒜 ((3 : ℝ) * (29 : ℕ)) / 𝒜 (29 : ℕ)) ≤ 0.70 :=
    log_log_div_le (rcap := 2) (by norm_num) (by norm_num) hlb log_ub_k2_29 (by norm_num) (by linarith [𝒦])
  exact pt_check_of_bounds (R := (413 : ℝ) / 10) (by norm_num) (by omega) (by norm_num) hlb log_ub_k2_29 hrat
    (e1_le_dpE1 (by omega)).1 (dpE2_le_e2 (by omega)).1 (by norm_num)
    (cast_tenth_mul_le (by decide : 413 * (dpE1List (primesUpTo900.filter (· < 29))).2.2.1 ≤
      10 * (29 * 29) * (dpE2List (primesUpTo900.filter (· < 29))).2.2.1))

-- Termwise helper when x <= b for any k >= 2
lemma fiber_le_zero_of_x_le_b {k n Qm : ℕ} (hn : 1 ≤ n) (hQm : Qm ∈ QMSet k n)
    (hbx' : 𝒝 n / Qm ≤ qmMax Qm) :
    ∑ Sq ∈ fiber k n Qm,
      (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n) ≤ 0 := by
  refine 𝔊 fun Sq hSq => ?_
  simp only [fiber, 𝒠, 𝒲] at hSq
  have hqgt : (qmMax Qm : ℝ) < Sq.2 := by exact_mod_cast hSq.1.2.2
  have hQm' := hQm
  simp only [QMSet, 𝒠, 𝒾] at hQm'
  have hQmpos : (0 : ℝ) < Qm := by exact_mod_cast (show 0 < Qm by omega)
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by exact_mod_cast (show 0 < n by omega))
  have hqx : 𝒝 n / Qm < Sq.2 := lt_of_le_of_lt hbx' hqgt
  have hterm : 1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n ≤ 0 := by
    have h1 : (Qm : ℝ) / 𝒝 n = 1 / (𝒝 n / Qm) := by field_simp
    rw [h1]
    exact sub_nonpos.mpr (one_div_le_one_div_of_le (div_pos hsqn hQmpos) hqx.le)
  exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (𝒭 _)) hterm

lemma k2_prime_5_fiber {n : ℕ} (hn : 1 ≤ n) (hQm : 5 ∈ QMSet 2 n)
    (hmin : qmMin 5 = 5) (hmax : qmMax 5 = 5) (hka : 2 ≤ (𝒞 5).card) :
    ∑ Sq ∈ fiber 2 n 5,
      (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (5 : ℝ) / 𝒝 n) ≤ 0 := by
  by_cases hbx : ((5 : ℕ) : ℝ) < 𝒝 n / 5
  · by_cases hC : (66 : ℝ) * (5 : ℕ) ≤ 𝒝 n / 5
    · exact fiber_le_zero_of_C_ge (C0 := 66) (by decide) hn hQm (hmin.symm ▸ hka) (by norm_num)
        (hmax.symm ▸ hC) (by rw [hmin, hmax]; exact k2_pt_check_5)
    · have hClt : 𝒝 n / 5 < (66 : ℝ) * (5 : ℕ) := not_le.mp hC
      by_cases hx0 : ((128 : ℕ) : ℝ) ≤ 𝒝 n / 5
      · exact k2_middle_P6 (a := 5) (C0 := 66) (x0 := 128) (ub_num := 590) hn hQm hmin hmax
          (by omega) hka (by omega) (by omega) (by omega) (by omega) hbx hx0 hClt
          (by linarith [log_ub_k2_5])
          (by simpa [checkK2MidPair] using checkK2Mid_5)
      · have hxlt : 𝒝 n / 5 < ((128 : ℕ) : ℝ) := not_le.mp hx0
        set m := ⌊𝒝 n / 5⌋₊
        have hmb : 5 ≤ m := 𝓮 hbx.le
        have hm_lt : m < 128 := by
          have h1 : (m : ℝ) < ((128 : ℕ) : ℝ) := lt_of_le_of_lt (𝓨 (by positivity)) hxlt
          exact_mod_cast h1
        let S0 : Finset ℕ := {2, 3}
        have hS0 : S0 ∈ (𝒞 (qmMin 5)).powersetCard 2 := by
          rw [hmin, 𝒡]
          refine ⟨?_, by decide⟩
          intro p hp; simp only [S0, 𝓁, 𝒬] at hp
          rw [𝒿]
          rcases hp with rfl | rfl <;> exact ⟨by omega, by decide⟩
        have hP0 : ∏ p ∈ S0, p = 6 := by decide
        have hE1 := (e1_le_dpE1 (show 5 ≤ 512 by omega)).1
        have hchk_m := checkRangeTree_sound checkK2Small_5_true m hmb (by omega)
        simp only [hm_lt, ite_true, decide_eq_true_eq] at hchk_m
        have hlim' : min ((5 * m * m) / 6) 900 ≤ (5 * m * m) / (∏ p ∈ S0, p) := by
          rw [hP0]; exact 𝓿 _ _
        have hchk_m' : (dpE1List (primesUpTo900.filter (· < 5))).2.2.1 * defUBNat (qmMax 5) m ≤
            S_DP * surpLBNat (∏ p ∈ S0, p) m (min ((5 * m * m) / 6) 900) := by
          rw [hmax, hP0]; exact hchk_m
        exact fiber_le_zero_of_one_P (m := m) (E1u := (dpE1List (primesUpTo900.filter (· < 5))).2.2.1)
          (lim := min ((5 * m * m) / 6) 900)
          (by decide) hn hQm (hmax.symm ▸ hbx) rfl hS0 (hmin.symm ▸ hE1) (by omega) hlim' hchk_m'
  · exact fiber_le_zero_of_x_le_b hn hQm (hmax.symm ▸ not_lt.mp hbx)

lemma k2_small_prime_fiber_three {n a C0 x0 ub_num : ℕ} (hn : 1 ≤ n) (hQm : a ∈ QMSet 2 n)
    (hmin : qmMin a = a) (hmax : qmMax a = a) (hka : 2 ≤ (𝒞 a).card)
    (ha7 : 7 ≤ a) (hC0 : 2 ≤ C0) (hCa512 : C0 * a ≤ 512) (hx0_bound : x0 ≤ a + 128)
    (hax : 288 ≤ a * x0) (hub : 0 < ub_num)
    (hlog_ub : 𝒜 ((C0 : ℝ) * a) ≤ (ub_num : ℝ) / 100)
    (hpt : 4 * ((2 + 1 : ℕ) : ℝ) *
      (4 + 𝒜 4 * (1 / 𝒜 a + 𝒜 (𝒜 ((C0 : ℝ) * a) / 𝒜 a)) * 𝒜 ((C0 : ℝ) * a)) * e1 2 a ≤
      (C0 : ℝ) * ((a * a : ℕ) : ℝ) * e2 2 a)
    (hmid : checkK2MidPair a C0 x0 ub_num = true)
    (hsmall : checkK2Small3 a x0 = true) :
    ∑ Sq ∈ fiber 2 n a,
      (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (a : ℝ) / 𝒝 n) ≤ 0 := by
  by_cases hbx : (a : ℝ) < 𝒝 n / a
  · by_cases hC : (C0 : ℝ) * a ≤ 𝒝 n / a
    · exact fiber_le_zero_of_C_ge (C0 := (C0 : ℝ)) (by decide) hn hQm (hmin.symm ▸ hka)
        (by exact_mod_cast hC0) (hmax.symm ▸ hC) (by rw [hmin, hmax]; exact hpt)
    · have hClt : 𝒝 n / a < (C0 : ℝ) * a := not_le.mp hC
      by_cases hx0 : (x0 : ℝ) ≤ 𝒝 n / a
      · exact k2_middle_P6 hn hQm hmin hmax (by omega) hka (by omega) hCa512 hax hub hbx hx0 hClt
          hlog_ub (by simpa [checkK2MidPair] using hmid)
      · have hxlt : 𝒝 n / a < (x0 : ℝ) := not_le.mp hx0
        set m := ⌊𝒝 n / a⌋₊
        have hmb : a ≤ m := 𝓮 hbx.le
        have hm_lt : m < x0 := by
          have h1 : (m : ℝ) < (x0 : ℝ) := lt_of_le_of_lt (𝓨 (by positivity)) hxlt
          exact_mod_cast h1
        have ha512 : a ≤ 512 := le_trans (𝓌 a (by omega)) hCa512
        have hm512 : m < 512 := by
          have : m < C0 * a := by
            have h1 : (m : ℝ) < ((C0 * a : ℕ) : ℝ) :=
              lt_of_le_of_lt (𝓨 (by positivity)) (by push_cast; exact hClt)
            exact_mod_cast h1
          omega
        let S1 : Finset ℕ := {2, 3}
        let S2 : Finset ℕ := {2, 5}
        let S3 : Finset ℕ := {3, 5}
        have hS1 : S1 ∈ (𝒞 (qmMin a)).powersetCard 2 := by
          rw [hmin, 𝒡]; refine ⟨?_, by decide⟩
          intro p hp; simp only [S1, 𝓁, 𝒬] at hp
          rw [𝒿]; rcases hp with rfl | rfl <;> exact ⟨by omega, by decide⟩
        have hS2 : S2 ∈ (𝒞 (qmMin a)).powersetCard 2 := by
          rw [hmin, 𝒡]; refine ⟨?_, by decide⟩
          intro p hp; simp only [S2, 𝓁, 𝒬] at hp
          rw [𝒿]; rcases hp with rfl | rfl <;> exact ⟨by omega, by decide⟩
        have hS3 : S3 ∈ (𝒞 (qmMin a)).powersetCard 2 := by
          rw [hmin, 𝒡]; refine ⟨?_, by decide⟩
          intro p hp; simp only [S3, 𝓁, 𝒬] at hp
          rw [𝒿]; rcases hp with rfl | rfl <;> exact ⟨by omega, by decide⟩
        have hP1 : ∏ p ∈ S1, p = 6 := by decide
        have hP2 : ∏ p ∈ S2, p = 10 := by decide
        have hP3 : ∏ p ∈ S3, p = 15 := by decide
        have hE1 := (e1_le_dpE1 ha512).1
        have hchk_m := checkRangeTree_sound hsmall m hmb (by omega)
        simp only [hm_lt, ite_true, decide_eq_true_eq] at hchk_m
        have hl1 : min ((a * m * m) / 6) 900 ≤ (a * m * m) / (∏ p ∈ S1, p) := by rw [hP1]; exact 𝓿 _ _
        have hl2 : min ((a * m * m) / 10) 900 ≤ (a * m * m) / (∏ p ∈ S2, p) := by rw [hP2]; exact 𝓿 _ _
        have hl3 : min ((a * m * m) / 15) 900 ≤ (a * m * m) / (∏ p ∈ S3, p) := by rw [hP3]; exact 𝓿 _ _
        have hchk_m' : (dpE1List (primesUpTo900.filter (· < a))).2.2.1 * defUBNat (qmMax a) m ≤
            S_DP * (surpLBNat (∏ p ∈ S1, p) m (min ((a * m * m) / 6) 900) +
                    surpLBNat (∏ p ∈ S2, p) m (min ((a * m * m) / 10) 900) +
                    surpLBNat (∏ p ∈ S3, p) m (min ((a * m * m) / 15) 900)) := by
          rw [hmax, hP1, hP2, hP3]; exact hchk_m
        exact fiber_le_zero_of_three_P (m := m) (E1u := (dpE1List (primesUpTo900.filter (· < a))).2.2.1)
          (l1 := min ((a * m * m) / 6) 900) (l2 := min ((a * m * m) / 10) 900) (l3 := min ((a * m * m) / 15) 900)
          (by decide) hn hQm (hmax.symm ▸ hbx) rfl hS1 hS2 hS3 (by decide) (by decide) (by decide)
          (hmin.symm ▸ hE1) hm512 hl1 hl2 hl3 hchk_m'
  · exact fiber_le_zero_of_x_le_b hn hQm (hmax.symm ▸ not_lt.mp hbx)

lemma k2_prime_29_fiber {n : ℕ} (hn : 1 ≤ n) (hQm : 29 ∈ QMSet 2 n)
    (hmin : qmMin 29 = 29) (hmax : qmMax 29 = 29) (hka : 2 ≤ (𝒞 29).card) :
    ∑ Sq ∈ fiber 2 n 29,
      (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (29 : ℝ) / 𝒝 n) ≤ 0 := by
  by_cases hbx : ((29 : ℕ) : ℝ) < 𝒝 n / 29
  · by_cases hC : (3 : ℝ) * (29 : ℕ) ≤ 𝒝 n / 29
    · exact fiber_le_zero_of_C_ge (C0 := 3) (by decide) hn hQm (hmin.symm ▸ hka) (by norm_num)
        (hmax.symm ▸ hC) (by rw [hmin, hmax]; exact k2_pt_check_29)
    · exact k2_middle_P6 (a := 29) (C0 := 3) (x0 := 29) (ub_num := 451) hn hQm hmin hmax
        (by omega) hka (by omega) (by omega) (by omega) (by omega) hbx hbx.le (not_le.mp hC)
        (by linarith [log_ub_k2_29]) (by simpa [checkK2MidPair] using checkK2Mid_29)
  · exact fiber_le_zero_of_x_le_b hn hQm (hmax.symm ▸ not_lt.mp hbx)

lemma fiber_le_zero_of_k_eq_two {n Qm : ℕ} (hn : 1 ≤ n) (hQm : Qm ∈ QMSet 2 n) :
    ∑ Sq ∈ fiber 2 n Qm,
      (1 / ((∏ p ∈ Sq.1, p : ℕ) : ℝ)) * (1 / (Sq.2 : ℝ) - (Qm : ℝ) / 𝒝 n) ≤ 0 := by
  by_cases hka : 2 ≤ (𝒞 (qmMin Qm)).card
  · have hQm' := hQm
    simp only [QMSet, 𝒠, 𝒾] at hQm'
    have hne : Qm.primeFactors.Nonempty := 𝓇.mp (by omega)
    have hLlen : (Qm.primeFactors.sort (· ≤ ·)).length = 1 := by
      rw [𝓏, hQm'.2.2]
    match hL : Qm.primeFactors.sort (· ≤ ·) with
    | [p1] =>
      have hpf_eq : Qm.primeFactors = {p1} := by
        ext x; rw [← 𝓍 (· ≤ ·), hL]; simp
      have hQm_eq : Qm = p1 := by
        have h1 := sort_prod_eq_finset_prod Qm.primeFactors
        rw [hL, 𝒱 hQm'.2.1] at h1
        simpa using h1.symm
      have hmin : qmMin Qm = Qm := by
        have h1 := qmMin_mem hne; rw [hpf_eq, 𝒬] at h1; omega
      have hmax : qmMax Qm = Qm := by
        have h1 := qmMax_mem hne; rw [hpf_eq, 𝒬] at h1; omega
      have hQpr : Qm.Prime := by
        have := 𝒵 (qmMin_mem hne); rwa [hmin] at this
      have hka' : 2 ≤ (𝒞 Qm).card := by rwa [hmin] at hka
      have hQ5 : 5 ≤ Qm := by
        have := qmMin_ge_five (by omega) hQm hka; omega
      by_cases h150 : 150 ≤ Qm
      · apply fiber_le_zero_of_Radj_ge (by decide) hn hQm
        intro _
        rw [hmin, hmax]
        exact k2_ge_150 h150 hka'
      · by_cases h31 : 31 ≤ Qm
        · apply fiber_le_zero_of_Radj_ge (by decide) hn hQm
          intro _
          rw [hmin, hmax]
          have hmem : Qm ∈ primesUpTo900.filter (fun a => 31 ≤ a && a < 150) := by
            rw [𝓄, 𝓈, decide_eq_true_eq, decide_eq_true_eq]
            exact ⟨(mem_primesUpTo900_iff (by omega)).mpr hQpr, h31, by omega⟩
          have hdp := (𝒼.mp checkK2DP_true) Qm hmem
          simp only [decide_eq_true_eq] at hdp
          exact k2_radj_of_dp (by omega) hdp
        · -- Qm is prime in [5, 30], i.e. Qm in {5, 7, 11, 13, 17, 19, 23, 29}
          have hQmem : Qm ∈ ([5, 7, 11, 13, 17, 19, 23, 29] : List ℕ) := by
            have h1 : Qm ∈ primesUpTo900.filter (fun p => 5 ≤ p && p < 31) := by
              rw [𝓄, 𝓈, decide_eq_true_eq, decide_eq_true_eq]
              exact ⟨(mem_primesUpTo900_iff (by omega)).mpr hQpr, hQ5, by omega⟩
            have h2 : primesUpTo900.filter (fun p => 5 ≤ p && p < 31) = [5, 7, 11, 13, 17, 19, 23, 29] := by
              decide
            rwa [h2] at h1
          simp only [𝔯, 𝖗, or_false] at hQmem
          rcases hQmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact k2_prime_5_fiber hn hQm hmin hmax hka'
          · exact k2_small_prime_fiber_three (a := 7) (C0 := 36) (x0 := 122) (ub_num := 555)
              hn hQm hmin hmax hka' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by linarith [log_ub_k2_7]) k2_pt_check_7 checkK2Mid_7 checkK2Small_7_true
          · exact k2_small_prime_fiber_three (a := 11) (C0 := 14) (x0 := 78) (ub_num := 520)
              hn hQm hmin hmax hka' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by linarith [log_ub_k2_11]) k2_pt_check_11 checkK2Mid_11 checkK2Small_11_true
          · exact k2_small_prime_fiber_three (a := 13) (C0 := 12) (x0 := 68) (ub_num := 520)
              hn hQm hmin hmax hka' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by linarith [log_ub_k2_13]) k2_pt_check_13 checkK2Mid_13 checkK2Small_13_true
          · exact k2_small_prime_fiber_three (a := 17) (C0 := 7) (x0 := 45) (ub_num := 486)
              hn hQm hmin hmax hka' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by linarith [log_ub_k2_17]) k2_pt_check_17 checkK2Mid_17 checkK2Small_17_true
          · exact k2_small_prime_fiber_three (a := 19) (C0 := 6) (x0 := 37) (ub_num := 486)
              hn hQm hmin hmax hka' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by linarith [log_ub_k2_19]) k2_pt_check_19 checkK2Mid_19 checkK2Small_19_true
          · exact k2_small_prime_fiber_three (a := 23) (C0 := 5) (x0 := 29) (ub_num := 486)
              hn hQm hmin hmax hka' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by linarith [log_ub_k2_23]) k2_pt_check_23 checkK2Mid_23 checkK2Small_23_true
          · exact k2_prime_29_fiber hn hQm hmin hmax hka'
    | [] | _ :: _ :: _ => rw [hL] at hLlen; simp at hLlen
  · have hemp : fiber 2 n Qm = ∅ := by
      rw [𝓚]
      intro Sq hSq
      simp only [fiber, 𝒠, 𝒲, 𝒡] at hSq
      have := 𝓫 hSq.1.1.1
      omega
    rw [hemp, 𝔌]

/-! ### Section 5C: Complete Proof for `k = 1` -/

lemma pi_ge_065 {x : ℝ} (hx : 150 ≤ x) :
    (0.65 : ℝ) * x / 𝒜 x ≤ 𝒢 ⌊x⌋₊ := by
  have h1 := Chebyshev.pi_ge' (show 1 < x by linarith)
  have hlog : 0 < 𝒜 x := 𝒳 (by linarith)
  refine le_trans ?_ h1
  rw [div_le_div_iff_of_pos_right hlog]
  have h152 : 𝒜 (152 : ℝ) ≤ 5.03 := by
    have h := log_le_of_le_two_pow (n := 152) (r := 4) (s := 29) (by omega) (by omega) (by decide)
    rw [𝓸] at h
    linarith [𝒦]
  have hx2 : 𝒜 (x + 2) ≤ 5.03 + (x - 150) / 152 := by
    have h := 𝒷 (show 0 < (x + 2) / 152 by linarith)
    rw [𝓎 (by linarith) (by norm_num)] at h
    linarith
  have := 𝒽
  nlinarith

lemma pi_ge_068 {x : ℝ} (hx : 1000 ≤ x) :
    (0.68 : ℝ) * x / 𝒜 x ≤ 𝒢 ⌊x⌋₊ := by
  have h1 := Chebyshev.pi_ge' (show 1 < x by linarith)
  have hlog : 0 < 𝒜 x := 𝒳 (by linarith)
  refine le_trans ?_ h1
  rw [div_le_div_iff_of_pos_right hlog]
  have h1002 : 𝒜 (1002 : ℝ) ≤ 6.94 := by
    have h := log_le_of_le_two_pow (n := 1002) (r := 1) (s := 10) (by omega) (by omega) (by decide)
    rw [𝓸] at h
    linarith [𝒦]
  have hx2 : 𝒜 (x + 2) ≤ 6.94 + (x - 1000) / 1002 := by
    have h := 𝒷 (show 0 < (x + 2) / 1002 by linarith)
    rw [𝓎 (by linarith) (by norm_num)] at h
    linarith
  have := 𝒽
  nlinarith

lemma pairs1_sum_le_def_sub_surp {n : ℕ} (hn : 1 ≤ n)
    {S_sub : Finset ℕ} (hSpr : ∀ p ∈ S_sub, p.Prime)
    {Q_sub : ℕ → Finset ℕ}
    (hQ : ∀ p ∈ S_sub, ∀ q ∈ Q_sub p, q.Prime ∧ p < q ∧ 𝒝 n < (q : ℝ) ∧ p * q ≤ n) :
    ∑ pq ∈ pairs1 n, (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ) - 1 / 𝒝 n) ≤
      (∑ p ∈ 𝒰 ⌊𝒝 n⌋₊, (1 / (p : ℝ)) *
        ∑ q ∈ (𝒣 p ⌊𝒝 n⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n),
          (1 / (q : ℝ) - 1 / 𝒝 n)) -
      ∑ p ∈ S_sub, (1 / (p : ℝ)) * ∑ q ∈ Q_sub p, (1 / 𝒝 n - 1 / (q : ℝ)) := by
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by exact_mod_cast (show 0 < n by omega))
  rw [← 𝔄 (pairs1 n) (fun pq : ℕ × ℕ => (pq.2 : ℝ) < 𝒝 n)]
  -- Part 1: deficit equality via sigma
  have hpart1 :
      ∑ pq ∈ (pairs1 n).filter (fun pq : ℕ × ℕ => (pq.2 : ℝ) < 𝒝 n),
        (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ) - 1 / 𝒝 n) =
      ∑ p ∈ 𝒰 ⌊𝒝 n⌋₊, (1 / (p : ℝ)) *
        ∑ q ∈ (𝒣 p ⌊𝒝 n⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n),
          (1 / (q : ℝ) - 1 / 𝒝 n) := by
    have hsig :
        ∑ p ∈ 𝒰 ⌊𝒝 n⌋₊, (1 / (p : ℝ)) *
          ∑ q ∈ (𝒣 p ⌊𝒝 n⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n),
            (1 / (q : ℝ) - 1 / 𝒝 n) =
        ∑ x ∈ (𝒰 ⌊𝒝 n⌋₊).sigma
            (fun p => (𝒣 p ⌊𝒝 n⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n)),
          (1 / (x.1 : ℝ)) * (1 / (x.2 : ℝ) - 1 / 𝒝 n) := by
      rw [𝓴]
      refine 𝒻 rfl fun p _ => ?_
      rw [𝓉]
    rw [hsig]
    symm
    refine 𝓦 (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro ⟨p, q⟩ hx
      simp only [𝓋, 𝒯, 𝒠, 𝒩,
        pairs1, 𝒲] at hx ⊢
      rcases hx with ⟨⟨hpfl, hppr⟩, ⟨hpq, _⟩, hqpr, hqlt⟩
      have hplt : (p : ℝ) < 𝒝 n := lt_trans (by exact_mod_cast hpq) hqlt
      have hmulR : ((p * q : ℕ) : ℝ) < n := by
        push_cast
        calc (p : ℝ) * q < 𝒝 n * 𝒝 n := mul_lt_mul'' hplt hqlt (by positivity) (by positivity)
          _ = n := 𝔈 (by exact_mod_cast (show 0 ≤ n by omega))
      have hmul : p * q ≤ n := by
        have : p * q < n := by exact_mod_cast hmulR
        omega
      refine ⟨⟨⟨⟨le_trans (𝓹 p hqpr.pos) hmul, hppr⟩,
        ⟨le_trans (𝓌 q hppr.pos) hmul, hqpr⟩⟩, hpq, hmul⟩, hqlt⟩
    · intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      cases h.1; cases h.2; rfl
    · intro ⟨p, q⟩ hpq
      simp only [𝒠, pairs1, 𝒲, 𝒯] at hpq
      rcases hpq with ⟨⟨⟨⟨_, hppr⟩, ⟨_, hqpr⟩⟩, hlt, _⟩, hqlt⟩
      have hqfl : q ≤ ⌊𝒝 n⌋₊ := 𝓮 hqlt.le
      refine ⟨⟨p, q⟩, ?_, rfl⟩
      simp only [𝓋, 𝒯, 𝒠, 𝒩]
      exact ⟨⟨le_trans hlt.le hqfl, hppr⟩, ⟨hlt, hqfl⟩, hqpr, hqlt⟩
    · intro _ _; rfl
  -- Part 2: surplus lower bound
  have hpart2 :
      ∑ p ∈ S_sub, (1 / (p : ℝ)) * ∑ q ∈ Q_sub p, (1 / 𝒝 n - 1 / (q : ℝ)) ≤
      - ∑ pq ∈ (pairs1 n).filter (fun pq : ℕ × ℕ => ¬ (pq.2 : ℝ) < 𝒝 n),
          (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ) - 1 / 𝒝 n) := by
    rw [← 𝕊]
    have hsig :
        ∑ p ∈ S_sub, (1 / (p : ℝ)) * ∑ q ∈ Q_sub p, (1 / 𝒝 n - 1 / (q : ℝ)) =
        ∑ pq ∈ (S_sub.sigma Q_sub).image (fun x : Σ _ : ℕ, ℕ => ((x.1, x.2) : ℕ × ℕ)),
          (1 / (pq.1 : ℝ)) * (1 / 𝒝 n - 1 / (pq.2 : ℝ)) := by
      rw [𝔹]
      · rw [𝓴]
        refine 𝒻 rfl fun p _ => ?_
        rw [𝓉]
      · intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        cases h.1; cases h.2; rfl
    rw [hsig]
    have hsub : (S_sub.sigma Q_sub).image (fun x : Σ _ : ℕ, ℕ => ((x.1, x.2) : ℕ × ℕ)) ⊆
        (pairs1 n).filter (fun pq : ℕ × ℕ => ¬ (pq.2 : ℝ) < 𝒝 n) := by
      intro pq hpq
      rw [𝔺] at hpq
      rcases hpq with ⟨⟨p, q⟩, hmem, rfl⟩
      rw [𝓋] at hmem
      have hpr := hSpr p hmem.1
      rcases hQ p hmem.1 q hmem.2 with ⟨hqpr, hlt, hqgt, hmul⟩
      simp only [𝒠, pairs1, 𝒲, 𝒯]
      exact ⟨⟨⟨⟨le_trans (𝓹 p hqpr.pos) hmul, hpr⟩,
        ⟨le_trans (𝓌 q hpr.pos) hmul, hqpr⟩⟩, hlt, hmul⟩, not_lt.mpr hqgt.le⟩
    have heq : ∑ pq ∈ (pairs1 n).filter (fun pq : ℕ × ℕ => ¬ (pq.2 : ℝ) < 𝒝 n),
          -((1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ) - 1 / 𝒝 n)) =
        ∑ pq ∈ (pairs1 n).filter (fun pq : ℕ × ℕ => ¬ (pq.2 : ℝ) < 𝒝 n),
          (1 / (pq.1 : ℝ)) * (1 / 𝒝 n - 1 / (pq.2 : ℝ)) := by
      refine 𝒻 rfl fun pq _ => by ring
    rw [heq]
    refine 𝒨 hsub fun pq hpq _ => ?_
    simp only [𝒠] at hpq
    have hqge : 𝒝 n ≤ pq.2 := not_lt.mp hpq.2
    exact mul_nonneg (one_div_nonneg.mpr (𝒭 _))
      (sub_nonneg.mpr (one_div_le_one_div_of_le hsqn hqge))
  linarith

-- Shared k = 1 deficit and surplus Nat helpers
def k1DefUBNat (m : ℕ) : ℕ :=
  sumChunks (fun p => p < m) (fun p => (defUBNat p m + p - 1) / p) primesChunks900

lemma k1DefUBNat_sound {n m : ℕ} (hn : 1 ≤ n) (hfl : ⌊𝒝 n⌋₊ ≤ m)
    (hxm1 : 𝒝 n < (m + 1 : ℕ)) (hm512 : m < 512) :
    ∑ p ∈ 𝒰 ⌊𝒝 n⌋₊, (1 / (p : ℝ)) *
        ∑ q ∈ (𝒣 p ⌊𝒝 n⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n),
          (1 / (q : ℝ) - 1 / 𝒝 n) ≤
      (k1DefUBNat m : ℝ) / S_FIN := by
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by exact_mod_cast (show 0 < n by omega))
  -- Drop p = m (inner sum is empty), keep p < m
  have hsub : (𝒰 ⌊𝒝 n⌋₊).filter (fun p => p < m) ⊆
      (primesUpTo900.filter (· < m)).toFinset := by
    intro p hp
    simp only [𝒠, 𝒯, 𝒹, 𝓄,
      decide_eq_true_eq] at hp ⊢
    exact ⟨(mem_primesUpTo900_iff (by omega)).mpr hp.1.2, hp.2⟩
  have hfilt :
      ∑ p ∈ 𝒰 ⌊𝒝 n⌋₊, (1 / (p : ℝ)) *
          ∑ q ∈ (𝒣 p ⌊𝒝 n⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n),
            (1 / (q : ℝ) - 1 / 𝒝 n) =
      ∑ p ∈ (𝒰 ⌊𝒝 n⌋₊).filter (fun p => p < m), (1 / (p : ℝ)) *
          ∑ q ∈ (𝒣 p ⌊𝒝 n⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n),
            (1 / (q : ℝ) - 1 / 𝒝 n) := by
    symm
    refine 𝔶 (𝔨 _ _) (fun p hp => ?_) (fun _ _ => rfl)
    simp only [𝓶, 𝒯, 𝒠, not_and] at hp
    have hpm : m ≤ p := 𝔅 fun h => hp.2 hp.1 h
    have hemp : (𝒣 p ⌊𝒝 n⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n) = ∅ := by
      rw [𝓚]
      intro q hq; simp only [𝒠, 𝒩] at hq; omega
    rw [hemp, 𝔌, mul_zero]
  rw [hfilt]
  have hnd : (primesUpTo900.filter (· < m)).Nodup := primesUpTo900_nodup.filter _
  have hlist : ∀ l : List ℕ, l.Nodup →
      ∀ f : ℕ → ℕ, ((l.map f).sum : ℝ) = ∑ p ∈ l.toFinset, (f p : ℝ) := by
    intro l hl f
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [𝓔] at hl
      rw [𝔏, 𝔎, 𝓙, 𝒴 (by simp [hl.1]), 𝓽, ih hl.2]
  dsimp only [k1DefUBNat]
  rw [sumChunks_eq, show primesChunks900.flatten = primesUpTo900 from rfl, hlist _ hnd, 𝓑]
  calc ∑ p ∈ (𝒰 ⌊𝒝 n⌋₊).filter (fun p => p < m), (1 / (p : ℝ)) *
          ∑ q ∈ (𝒣 p ⌊𝒝 n⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n),
            (1 / (q : ℝ) - 1 / 𝒝 n)
      ≤ ∑ p ∈ (𝒰 ⌊𝒝 n⌋₊).filter (fun p => p < m),
          (((defUBNat p m + p - 1) / p : ℕ) : ℝ) / S_FIN := by
        refine 𝒶 fun p hp => ?_
        simp only [𝒠, 𝒯] at hp
        have hppos : 0 < p := hp.1.2.pos
        have hdef := defUBNat_sound (b := p) (m := m) (x := 𝒝 n) hfl hxm1 hsqn hm512
        have hceil := cast_ceil_div_ge (a := defUBNat p m) hppos
        calc (1 / (p : ℝ)) *
                ∑ q ∈ (𝒣 p ⌊𝒝 n⌋₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n),
                  (1 / (q : ℝ) - 1 / 𝒝 n)
            ≤ (1 / (p : ℝ)) * ((defUBNat p m : ℝ) / S_FIN) :=
              mul_le_mul_of_nonneg_left hdef (one_div_nonneg.mpr (𝒭 _))
          _ = ((defUBNat p m : ℝ) / p) / S_FIN := by ring
          _ ≤ (((defUBNat p m + p - 1) / p : ℕ) : ℝ) / S_FIN :=
              div_le_div_of_nonneg_right hceil (𝒭 _)
    _ ≤ ∑ p ∈ (primesUpTo900.filter (· < m)).toFinset,
          (((defUBNat p m + p - 1) / p : ℕ) : ℝ) / S_FIN := 𝒨 hsub fun _ _ _ =>
          div_nonneg (𝒭 _) (𝒭 _)

lemma surpLBNat_sound_k1 {p m lim : ℕ} {x : ℝ} (hp : 0 < p) (hxpos : 0 < x)
    (hxm1 : x ≤ (m + 1 : ℕ)) :
    (surpLBNat p m lim : ℝ) / S_FIN ≤
      (1 / (p : ℝ)) * ∑ q ∈ (𝒣 (m + 1) lim).filter 𝒥, (1 / x - 1 / (q : ℝ)) := by
  have hsub : (primesUpTo900.filter (fun q => m + 1 < q && q ≤ lim)).toFinset ⊆
      (𝒣 (m + 1) lim).filter 𝒥 := by
    intro q hq
    simp only [𝒹, 𝓄, 𝓈, decide_eq_true_eq, 𝒠, 𝒩] at hq ⊢
    exact ⟨⟨hq.2.1, hq.2.2⟩, (checkPrime_iff q).mp ((𝒼.mp primesUpTo900_prime) q hq.1)⟩
  have hnd : (primesUpTo900.filter (fun q => m + 1 < q && q ≤ lim)).Nodup :=
    primesUpTo900_nodup.filter _
  have hlist : ∀ l : List ℕ, l.Nodup →
      ∀ f : ℕ → ℕ, ((l.map f).sum : ℝ) = ∑ q ∈ l.toFinset, (f q : ℝ) := by
    intro l hl f
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [𝓔] at hl
      rw [𝔏, 𝔎, 𝓙, 𝒴 (by simp [hl.1]), 𝓽, ih hl.2]
  dsimp only [surpLBNat]
  rw [sumChunks_eq, show primesChunks900.flatten = primesUpTo900 from rfl, hlist _ hnd, 𝓑, 𝓉]
  calc ∑ q ∈ (primesUpTo900.filter (fun q => m + 1 < q && q ≤ lim)).toFinset,
          (((S_FIN * (q - (m + 1))) / (p * (m + 1) * q) : ℕ) : ℝ) / S_FIN
      ≤ ∑ q ∈ (primesUpTo900.filter (fun q => m + 1 < q && q ≤ lim)).toFinset,
          (1 / (p : ℝ)) * (1 / x - 1 / (q : ℝ)) := by
        refine 𝒶 fun q hq => ?_
        simp only [𝒹, 𝓄, 𝓈, decide_eq_true_eq] at hq
        have hqpos : 0 < q := ((checkPrime_iff q).mp ((𝒼.mp primesUpTo900_prime) q hq.1)).pos
        have hfl : (((S_FIN * (q - (m + 1))) / (p * (m + 1) * q) : ℕ) : ℝ) ≤
            ((S_FIN * (q - (m + 1)) : ℕ) : ℝ) / ((p * (m + 1) * q : ℕ) : ℝ) := 𝔀
        have hsubR : ((q - (m + 1) : ℕ) : ℝ) = (q : ℝ) - ((m + 1 : ℕ) : ℝ) := by
          rw [𝓼 (by omega)]
        have hrew : ((S_FIN * (q - (m + 1)) : ℕ) : ℝ) / ((p * (m + 1) * q : ℕ) : ℝ) / S_FIN =
            (1 / (p : ℝ)) * (1 / (m + 1 : ℕ) - 1 / (q : ℝ)) := by
          push_cast [hsubR]
          have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
          have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
          have hmR : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hSR : (S_FIN : ℝ) ≠ 0 := by norm_num [S_FIN]
          field_simp
        have h1 : (((S_FIN * (q - (m + 1))) / (p * (m + 1) * q) : ℕ) : ℝ) / S_FIN ≤
            (1 / (p : ℝ)) * (1 / (m + 1 : ℕ) - 1 / (q : ℝ)) := by
          rw [← hrew]; exact div_le_div_of_nonneg_right hfl (𝒭 _)
        have h2 : (1 : ℝ) / (m + 1 : ℕ) ≤ 1 / x := one_div_le_one_div_of_le hxpos hxm1
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr (𝒭 _)))
    _ ≤ ∑ q ∈ (𝒣 (m + 1) lim).filter 𝒥, (1 / (p : ℝ)) * (1 / x - 1 / (q : ℝ)) := by
        refine 𝒨 hsub fun q hq _ => ?_
        simp only [𝒠, 𝒩] at hq
        have hqx : x ≤ (q : ℝ) := le_trans hxm1 (by exact_mod_cast (show m + 1 ≤ q by omega))
        exact mul_nonneg (one_div_nonneg.mpr (𝒭 _))
          (sub_nonneg.mpr (one_div_le_one_div_of_le hxpos hqx))

-- Case 1: 1 <= n <= 9
lemma k1_le_9 {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) :
    ∑ pq ∈ pairs1 n, (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ) - 1 / 𝒝 n) ≤ 0 := by
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by exact_mod_cast (show 0 < n by omega))
  have hsq3 : 𝒝 n ≤ 3 := by
    calc 𝒝 n ≤ 𝒝 9 := 𝓱 (by exact_mod_cast hn9)
      _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, 𝔕 (by norm_num)]
  refine 𝔊 fun pq hpq => ?_
  simp only [pairs1, 𝒠, 𝒲, 𝒯] at hpq
  have hp2 : 2 ≤ pq.1 := hpq.1.1.2.two_le
  have hq3 : (3 : ℝ) ≤ pq.2 := by exact_mod_cast (show 3 ≤ pq.2 by omega)
  exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (𝒭 _))
    (sub_nonpos.mpr (one_div_le_one_div_of_le hsqn (le_trans hsq3 hq3)))

-- Case 2: 10 <= n <= 63
def primesUpTo31 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

lemma primesUpTo31_nodup : primesUpTo31.Nodup := by decide
lemma primesUpTo31_prime : primesUpTo31.all checkPrime = true := by decide

lemma mem_primesUpTo31_iff {p : ℕ} (hp : p ≤ 31) : p ∈ primesUpTo31 ↔ p.Prime := by
  constructor
  · intro h; exact (checkPrime_iff p).mp ((𝒼.mp primesUpTo31_prime) p h)
  · intro hpr
    have h1 : p ∈ primesUpTo900.filter (· ≤ 31) := by
      rw [𝓄, decide_eq_true_eq]
      exact ⟨(mem_primesUpTo900_iff (by omega)).mpr hpr, hp⟩
    have h2 : primesUpTo900.filter (· ≤ 31) = primesUpTo31 := by decide
    rwa [h2] at h1

def k1SmallS (n : ℕ) : ℕ :=
  (primesUpTo31.map fun p =>
    sumFilterLoop (fun q => p < q && p * q ≤ n) (fun q => (S_FIN + p * q - 1) / (p * q)) primesUpTo31).sum

def k1SmallR (n : ℕ) : ℕ :=
  (primesUpTo31.map fun p =>
    sumFilterLoop (fun q => p < q && p * q ≤ n) (fun _ => S_FIN / p) primesUpTo31).sum

def checkK1Small : Bool :=
  checkRangeTree (fun n => if n < 64 then decide (n * k1SmallS n * k1SmallS n ≤ k1SmallR n * k1SmallR n) else true) 10 6

lemma checkK1Small_true : checkK1Small = true := by decide

lemma k1_small_arith {n S R : ℕ} (hn : 1 ≤ n) (h : n * S * S ≤ R * R) :
    (S : ℝ) / S_FIN ≤ (1 / 𝒝 n) * ((R : ℝ) / S_FIN) := by
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by exact_mod_cast (show 0 < n by omega))
  have hSpos : (0 : ℝ) < S_FIN := by norm_num [S_FIN]
  have hNR : (n : ℝ) * (S : ℝ) * (S : ℝ) ≤ (R : ℝ) * (R : ℝ) := by exact_mod_cast h
  have hsq : (𝒝 n * (S : ℝ)) ^ 2 ≤ (R : ℝ) ^ 2 := by
    rw [mul_pow, 𝕍 (by exact_mod_cast (show 0 ≤ n by omega))]
    nlinarith
  have hlin : 𝒝 n * (S : ℝ) ≤ (R : ℝ) := by
    nlinarith [mul_nonneg hsqn.le (𝒭 (α := ℝ) S), 𝒭 (α := ℝ) R]
  rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ hSpos (mul_pos hSpos hsqn)]
  nlinarith

lemma k1_10_to_63 {n : ℕ} (hn10 : 10 ≤ n) (hn63 : n ≤ 63) :
    ∑ pq ∈ pairs1 n, (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ) - 1 / 𝒝 n) ≤ 0 := by
  have hrew : ∑ pq ∈ pairs1 n, (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ) - 1 / 𝒝 n) =
      (∑ pq ∈ pairs1 n, (1 : ℝ) / ((pq.1 * pq.2 : ℕ) : ℝ)) -
      (1 / 𝒝 n) * ∑ pq ∈ pairs1 n, (1 : ℝ) / (pq.1 : ℝ) := by
    have h1 : ∀ pq : ℕ × ℕ, (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ) - 1 / 𝒝 n) =
        (1 : ℝ) / ((pq.1 * pq.2 : ℕ) : ℝ) - (1 / 𝒝 n) * ((1 : ℝ) / (pq.1 : ℝ)) := by
      intro pq; push_cast; ring
    simp_rw [h1]
    rw [𝓬, ← 𝓉]
  rw [hrew]
  -- Rewrite pairs1 n as sigma over primesUpTo31.toFinset
  have hsig_eq : ∀ f : ℕ × ℕ → ℝ,
      ∑ pq ∈ pairs1 n, f pq =
      ∑ p ∈ primesUpTo31.toFinset,
        ∑ q ∈ (primesUpTo31.filter (fun q => p < q && p * q ≤ n)).toFinset, f (p, q) := by
    intro f
    rw [← 𝓴 (f := fun x : Σ _ : ℕ, ℕ => f (x.1, x.2))]
    symm
    refine 𝓦 (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro ⟨p, q⟩ hx
      simp only [𝓋, 𝒹, 𝓄, 𝓈,
        decide_eq_true_eq, pairs1, 𝒠, 𝒲, 𝒯] at hx ⊢
      have hp : p.Prime := (checkPrime_iff p).mp ((𝒼.mp primesUpTo31_prime) p hx.1)
      have hq : q.Prime := (checkPrime_iff q).mp ((𝒼.mp primesUpTo31_prime) q hx.2.1)
      exact ⟨⟨⟨le_trans (𝓹 p hq.pos) hx.2.2.2, hp⟩,
        ⟨le_trans (𝓌 q hp.pos) hx.2.2.2, hq⟩⟩, hx.2.2.1, hx.2.2.2⟩
    · intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h
      simp only [Prod.mk.injEq] at h; cases h.1; cases h.2; rfl
    · intro ⟨p, q⟩ hpq
      simp only [pairs1, 𝒠, 𝒲, 𝒯] at hpq
      rcases hpq with ⟨⟨⟨_, hp⟩, ⟨_, hq⟩⟩, hlt, hmul⟩
      have hp2 : 2 ≤ p := hp.two_le
      have hq31 : q ≤ 31 := by nlinarith
      have hp31 : p ≤ 31 := by omega
      refine ⟨⟨p, q⟩, ?_, rfl⟩
      simp only [𝓋, 𝒹, 𝓄, 𝓈, decide_eq_true_eq]
      exact ⟨(mem_primesUpTo31_iff hp31).mpr hp, (mem_primesUpTo31_iff hq31).mpr hq, hlt, hmul⟩
    · intro _ _; rfl
  have hlist : ∀ l : List ℕ, l.Nodup →
      ∀ f : ℕ → ℕ, ((l.map f).sum : ℝ) = ∑ p ∈ l.toFinset, (f p : ℝ) := by
    intro l hl f
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [𝓔] at hl
      rw [𝔏, 𝔎, 𝓙, 𝒴 (by simp [hl.1]), 𝓽, ih hl.2]
  have hS_le : ∑ pq ∈ pairs1 n, (1 : ℝ) / ((pq.1 * pq.2 : ℕ) : ℝ) ≤ (k1SmallS n : ℝ) / S_FIN := by
    rw [hsig_eq]
    dsimp only [k1SmallS]
    rw [hlist _ primesUpTo31_nodup, 𝓑]
    refine 𝒶 fun p hp => ?_
    rw [𝒹] at hp
    have hpp : p.Prime := (checkPrime_iff p).mp ((𝒼.mp primesUpTo31_prime) p hp)
    rw [sumFilterLoop_eq, hlist _ (primesUpTo31_nodup.filter _), 𝓑]
    refine 𝒶 fun q hq => ?_
    simp only [𝒹, 𝓄] at hq
    have hqp : q.Prime := (checkPrime_iff q).mp ((𝒼.mp primesUpTo31_prime) q hq.1)
    have hden : 0 < p * q := 𝓲 hpp.pos hqp.pos
    have hceil := cast_ceil_div_ge (a := S_FIN) hden
    have hrew' : (1 : ℝ) / ((p * q : ℕ) : ℝ) = ((S_FIN : ℝ) / ((p * q : ℕ) : ℝ)) / S_FIN := by
      have hSR : (S_FIN : ℝ) ≠ 0 := by norm_num [S_FIN]
      field_simp
    rw [hrew']
    exact div_le_div_of_nonneg_right hceil (𝒭 _)
  have hR_ge : (k1SmallR n : ℝ) / S_FIN ≤ ∑ pq ∈ pairs1 n, (1 : ℝ) / (pq.1 : ℝ) := by
    rw [hsig_eq]
    dsimp only [k1SmallR]
    rw [hlist _ primesUpTo31_nodup, 𝓑]
    refine 𝒶 fun p hp => ?_
    rw [𝒹] at hp
    have hpp : p.Prime := (checkPrime_iff p).mp ((𝒼.mp primesUpTo31_prime) p hp)
    rw [sumFilterLoop_eq, hlist _ (primesUpTo31_nodup.filter _), 𝓑]
    refine 𝒶 fun q _ => ?_
    have hfl : ((S_FIN / p : ℕ) : ℝ) ≤ (S_FIN : ℝ) / (p : ℝ) := 𝔀
    have hrew' : (1 : ℝ) / (p : ℝ) = ((S_FIN : ℝ) / (p : ℝ)) / S_FIN := by
      have hSR : (S_FIN : ℝ) ≠ 0 := by norm_num [S_FIN]
      field_simp
    rw [hrew']
    exact div_le_div_of_nonneg_right hfl (𝒭 _)
  have hchk := checkRangeTree_sound checkK1Small_true n hn10 (by omega)
  simp only [show n < 64 by omega, ite_true, decide_eq_true_eq] at hchk
  have hmid := k1_small_arith (show 1 ≤ n by omega) hchk
  have hmul : (1 / 𝒝 n) * ((k1SmallR n : ℝ) / S_FIN) ≤
      (1 / 𝒝 n) * ∑ pq ∈ pairs1 n, (1 : ℝ) / (pq.1 : ℝ) :=
    mul_le_mul_of_nonneg_left hR_ge (one_div_nonneg.mpr (𝕁 _))
  exact sub_nonpos.mpr (le_trans (le_trans hS_le hmid) hmul)

-- Case 3: 64 <= n < 10000 (blocks m = floor(sqrt n) in [8, 99])
def k1BlkSurp (m : ℕ) : ℕ :=
  surpLBNat 2 m (min ((m * m) / 2) 900) +
  surpLBNat 3 m (min ((m * m) / 3) 900) +
  surpLBNat 5 m (min ((m * m) / 5) 900) +
  surpLBNat 7 m (min ((m * m) / 7) 900) +
  surpLBNat 11 m (min ((m * m) / 11) 900) +
  surpLBNat 13 m (min ((m * m) / 13) 900) +
  surpLBNat 17 m (min ((m * m) / 17) 900)

def checkK1BlkChunk (lo : ℕ) : Bool :=
  checkRangeTree (fun m => if m < 100 then decide (k1DefUBNat m ≤ k1BlkSurp m) else true) lo 4

lemma checkK1Blk_1 : checkK1BlkChunk 8 = true := by decide
lemma checkK1Blk_2 : checkK1BlkChunk 24 = true := by decide
lemma checkK1Blk_3 : checkK1BlkChunk 40 = true := by decide
lemma checkK1Blk_4 : checkK1BlkChunk 56 = true := by decide
lemma checkK1Blk_5 : checkK1BlkChunk 72 = true := by decide
lemma checkK1Blk_6 : checkK1BlkChunk 88 = true := by decide

lemma k1_blk_all {m : ℕ} (h8 : 8 ≤ m) (h100 : m < 100) :
    k1DefUBNat m ≤ k1BlkSurp m := by
  by_cases h1 : m < 24
  · have h := checkRangeTree_sound checkK1Blk_1 m h8 (by omega); simpa [h100] using h
  · by_cases h2 : m < 40
    · have h := checkRangeTree_sound checkK1Blk_2 m (by omega) (by omega); simpa [h100] using h
    · by_cases h3 : m < 56
      · have h := checkRangeTree_sound checkK1Blk_3 m (by omega) (by omega); simpa [h100] using h
      · by_cases h4 : m < 72
        · have h := checkRangeTree_sound checkK1Blk_4 m (by omega) (by omega); simpa [h100] using h
        · by_cases h5 : m < 88
          · have h := checkRangeTree_sound checkK1Blk_5 m (by omega) (by omega); simpa [h100] using h
          · have h := checkRangeTree_sound checkK1Blk_6 m (by omega) (by omega); simpa [h100] using h

lemma div_le_div_of_nat_add7 {a b1 b2 b3 b4 b5 b6 b7 : ℕ}
    (h : a ≤ b1 + b2 + b3 + b4 + b5 + b6 + b7) :
    (a : ℝ) / S_FIN ≤
      (b1 : ℝ) / S_FIN + (b2 : ℝ) / S_FIN + (b3 : ℝ) / S_FIN +
      (b4 : ℝ) / S_FIN + (b5 : ℝ) / S_FIN + (b6 : ℝ) / S_FIN + (b7 : ℝ) / S_FIN := by
  have hR : (a : ℝ) ≤ (b1 : ℝ) + b2 + b3 + b4 + b5 + b6 + b7 := by exact_mod_cast h
  have hS : (0 : ℝ) < S_FIN := by norm_num [S_FIN]
  simp_rw [← add_div]
  exact div_le_div_of_nonneg_right hR hS.le

lemma k1_64_to_10000 {n : ℕ} (hn64 : 64 ≤ n) (hn10k : n < 10000) :
    ∑ pq ∈ pairs1 n, (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ) - 1 / 𝒝 n) ≤ 0 := by
  set m := ⌊𝒝 n⌋₊
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by exact_mod_cast (show 0 < n by omega))
  have hm8 : 8 ≤ m := by
    refine 𝓮 ?_
    calc ((8 : ℕ) : ℝ) = 𝒝 (64 : ℕ) := by norm_num
      _ ≤ 𝒝 n := 𝓱 (by exact_mod_cast hn64)
  have hm100 : m < 100 := by
    have h1 : 𝒝 n < 100 := by
      calc 𝒝 n < 𝒝 (10000 : ℕ) := 𝕔 (by positivity) (by exact_mod_cast hn10k)
        _ = 100 := by norm_num
    have h2 : (m : ℝ) < ((100 : ℕ) : ℝ) := lt_of_le_of_lt (𝓨 hsqn.le) (by push_cast; exact h1)
    exact_mod_cast h2
  have hm2_le : m * m ≤ n := by
    have h1 : (m : ℝ) ^ 2 ≤ n := by
      calc (m : ℝ) ^ 2 ≤ (𝒝 n) ^ 2 := pow_le_pow_left₀ (𝒭 _) (𝓨 hsqn.le) 2
        _ = n := 𝕍 (by exact_mod_cast (show 0 ≤ n by omega))
    have h2 : m ^ 2 ≤ n := by exact_mod_cast h1
    simpa [sq] using h2
  have hxm1 : 𝒝 n < (m + 1 : ℕ) := by push_cast; exact 𝓅 _
  let S_blk : Finset ℕ := {2, 3, 5, 7, 11, 13, 17}
  let Q_blk : ℕ → Finset ℕ := fun p => (𝒣 (m + 1) (min ((m * m) / p) 900)).filter 𝒥
  have hSpr : ∀ p ∈ S_blk, p.Prime := by
    intro p hp; simp only [S_blk, 𝓁, 𝒬] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hQ : ∀ p ∈ S_blk, ∀ q ∈ Q_blk p, q.Prime ∧ p < q ∧ 𝒝 n < (q : ℝ) ∧ p * q ≤ n := by
    intro p hp q hq
    simp only [Q_blk, 𝒠, 𝒩] at hq
    have hpr := hSpr p hp
    have hq_le : q ≤ (m * m) / p := le_trans hq.1.2 (𝓿 _ _)
    have hmul_m2 : p * q ≤ m * m := by
      calc p * q ≤ p * ((m * m) / p) := 𝓐 p hq_le
        _ ≤ m * m := 𝔬 (m * m) p
    have hpq : p < q := by
      have h1 : p * q < (m + 1) * q := by
        have h2 : m * m < (m + 1) * (m + 1) := by nlinarith
        have h3 : (m + 1) * (m + 1) < (m + 1) * q := Nat.mul_lt_mul_of_pos_left hq.1.1 (𝕞 m)
        omega
      have hlt := lt_of_mul_lt_mul_right h1 (𝕢 q)
      omega
    have hqgt : 𝒝 n < (q : ℝ) := lt_trans hxm1 (by exact_mod_cast hq.1.1)
    exact ⟨hq.2, hpq, hqgt, le_trans hmul_m2 hm2_le⟩
  have hsplit := pairs1_sum_le_def_sub_surp (show 1 ≤ n by omega) hSpr hQ
  have hdef := k1DefUBNat_sound (show 1 ≤ n by omega) le_rfl hxm1 (by omega)
  let g : ℕ → ℝ := fun p => (1 / (p : ℝ)) * ∑ q ∈ Q_blk p, (1 / 𝒝 n - 1 / (q : ℝ))
  have hsurp_eq : ∑ p ∈ S_blk, g p =
      g 2 + g 3 + g 5 + g 7 + g 11 + g 13 + g 17 := by
    simp only [S_blk]
    rw [𝒴 (by decide), 𝒴 (by decide), 𝒴 (by decide), 𝒴 (by decide), 𝒴 (by decide), 𝒴 (by decide), 𝓯]
    ring
  have hs2 := surpLBNat_sound_k1 (p := 2) (m := m) (lim := min ((m * m) / 2) 900) (by decide) hsqn hxm1.le
  have hs3 := surpLBNat_sound_k1 (p := 3) (m := m) (lim := min ((m * m) / 3) 900) (by decide) hsqn hxm1.le
  have hs5 := surpLBNat_sound_k1 (p := 5) (m := m) (lim := min ((m * m) / 5) 900) (by decide) hsqn hxm1.le
  have hs7 := surpLBNat_sound_k1 (p := 7) (m := m) (lim := min ((m * m) / 7) 900) (by decide) hsqn hxm1.le
  have hs11 := surpLBNat_sound_k1 (p := 11) (m := m) (lim := min ((m * m) / 11) 900) (by decide) hsqn hxm1.le
  have hs13 := surpLBNat_sound_k1 (p := 13) (m := m) (lim := min ((m * m) / 13) 900) (by decide) hsqn hxm1.le
  have hs17 := surpLBNat_sound_k1 (p := 17) (m := m) (lim := min ((m * m) / 17) 900) (by decide) hsqn hxm1.le
  have hchk := k1_blk_all hm8 hm100
  have hcomb := div_le_div_of_nat_add7 hchk
  have hsurp_le : (k1DefUBNat m : ℝ) / S_FIN ≤ ∑ p ∈ S_blk, g p := by
    rw [hsurp_eq]
    exact le_trans hcomb (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hs2 hs3) hs5) hs7) hs11) hs13) hs17)
  exact le_trans hsplit (sub_nonpos.mpr (le_trans hdef hsurp_le))

-- Case 4: 10000 <= n < 100000 (5 intervals)
def k1TailLB (L M lnum pi2M p : ℕ) : ℕ :=
  if pi2M * p * lnum ≤ 65 * L then (S_FIN * (65 * L - pi2M * p * lnum)) / (2 * M * p * p * lnum) else 0

def k1MidTerm (L M lnum pi2M p : ℕ) : ℕ :=
  surpLBNat p (M - 1) (min (2 * M) (L / p)) + k1TailLB L M lnum pi2M p

def piChunks900 (K : ℕ) : ℕ :=
  sumChunks (· ≤ K) (fun _ => 1) primesChunks900

def k1MidSurp (L M lnum : ℕ) : ℕ :=
  let pi2M := piChunks900 (2 * M)
  k1MidTerm L M lnum pi2M 2 + k1MidTerm L M lnum pi2M 3 +
  k1MidTerm L M lnum pi2M 5 + k1MidTerm L M lnum pi2M 7 +
  k1MidTerm L M lnum pi2M 11 + k1MidTerm L M lnum pi2M 13 +
  k1MidTerm L M lnum pi2M 17 + k1MidTerm L M lnum pi2M 19

lemma checkK1Mid_1 : decide (k1DefUBNat (120 - 1) ≤ k1MidSurp 10000 120 855) = true := by decide
lemma checkK1Mid_2 : decide (k1DefUBNat (145 - 1) ≤ k1MidSurp 14400 145 902) = true := by decide
lemma checkK1Mid_3 : decide (k1DefUBNat (179 - 1) ≤ k1MidSurp 21000 179 936) = true := by decide
lemma checkK1Mid_4 : decide (k1DefUBNat (235 - 1) ≤ k1MidSurp 32000 235 971) = true := by decide
lemma checkK1Mid_5 : decide (k1DefUBNat (317 - 1) ≤ k1MidSurp 55000 317 1040) = true := by decide

lemma primeCounting_eq_piChunks {K : ℕ} (hK : K < 768) :
    𝒢 K = piChunks900 K := by
  have hmap : ∀ l : List ℕ, (l.map (fun _ => 1)).sum = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ t ih => simp [Nat.add_comm]
  have hlen : piChunks900 K = (primesUpTo900.filter (· ≤ K)).length := by
    dsimp only [piChunks900]
    rw [sumChunks_eq, show primesChunks900.flatten = primesUpTo900 from rfl, hmap]
  rw [hlen, ← 𝒸, ← 𝓭 (primesUpTo900_nodup.filter _)]
  refine congrArg 𝖂 ?_
  ext p
  simp only [𝒯, 𝒹, 𝓄, decide_eq_true_eq]
  constructor
  · rintro ⟨hpK, hpr⟩; exact ⟨(mem_primesUpTo900_iff_768 (by omega)).mpr hpr, hpK⟩
  · rintro ⟨hmem, hpK⟩
    exact ⟨hpK, (checkPrime_iff p).mp ((𝒼.mp primesUpTo900_prime) p hmem)⟩

lemma k1TailLB_sound {n L M lnum pi2M p : ℕ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hp : 2 ≤ p) (hlnum : 0 < lnum)
    (hsqM : 𝒝 n ≤ M) (hLp : 150 ≤ L / p)
    (hlog : 𝒜 ((L : ℝ) / p) ≤ (lnum : ℝ) / 100)
    (hpi : 𝒢 (2 * M) = pi2M) :
    (k1TailLB L M lnum pi2M p : ℝ) / S_FIN ≤
      (1 / (p : ℝ)) * ∑ q ∈ (𝒣 (2 * M) (L / p)).filter 𝒥, (1 / 𝒝 n - 1 / (q : ℝ)) := by
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by exact_mod_cast (show 0 < n by omega))
  have hrhs_nn : 0 ≤ (1 / (p : ℝ)) * ∑ q ∈ (𝒣 (2 * M) (L / p)).filter 𝒥, (1 / 𝒝 n - 1 / (q : ℝ)) := by
    refine mul_nonneg (one_div_nonneg.mpr (𝒭 _)) (𝓆 fun q hq => ?_)
    simp only [𝒠, 𝒩] at hq
    have hqx : 𝒝 n ≤ q := le_trans hsqM (by exact_mod_cast (show M ≤ q by omega))
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hsqn hqx)
  dsimp only [k1TailLB]
  split_ifs with hcond
  · have hLpR : (150 : ℝ) ≤ (L : ℝ) / p := by
      have h1 : ((L / p : ℕ) : ℝ) ≤ (L : ℝ) / p := 𝔀
      have h2 : (150 : ℝ) ≤ (L / p : ℕ) := by exact_mod_cast hLp
      linarith
    have hpi_lp := pi_ge_065 hLpR
    rw [𝔓] at hpi_lp
    have hlog_pos : 0 < 𝒜 ((L : ℝ) / p) := 𝒳 (by linarith)
    have hpi_lb : (65 * (L : ℝ)) / ((p : ℝ) * lnum) ≤ 𝒢 (L / p) := by
      have h1 : (0.65 : ℝ) * ((L : ℝ) / p) / ((lnum : ℝ) / 100) ≤
          (0.65 : ℝ) * ((L : ℝ) / p) / 𝒜 ((L : ℝ) / p) :=
        div_le_div_of_nonneg_left (by positivity) hlog_pos hlog
      have h2 : (0.65 : ℝ) * ((L : ℝ) / p) / ((lnum : ℝ) / 100) = (65 * (L : ℝ)) / ((p : ℝ) * lnum) := by
        have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
        have hlR : (lnum : ℝ) ≠ 0 := by exact_mod_cast hlnum.ne'
        field_simp; ring
      linarith
    by_cases h2M : 2 * M ≤ L / p
    · have hcard : (((𝒣 (2 * M) (L / p)).filter 𝒥).card : ℝ) =
          (𝒢 (L / p) : ℝ) - pi2M := by
        have hset : (𝒣 (2 * M) (L / p)).filter 𝒥 = 𝒰 (L / p) \ 𝒰 (2 * M) := by
          ext q; simp only [𝒠, 𝒩, 𝓶, 𝒯]
          constructor
          · rintro ⟨⟨h1, h2⟩, hpr⟩; exact ⟨⟨h2, hpr⟩, fun h => by omega⟩
          · rintro ⟨⟨h2, hpr⟩, hnot⟩
            exact ⟨⟨by by_contra hle; exact hnot ⟨𝔅 hle, hpr⟩, h2⟩, hpr⟩
        rw [hset, 𝔲, 𝔦.mpr (𝔿 h2M), 𝒸, 𝒸, hpi, 𝓼 (by rw [← hpi]; exact 𝓊 h2M)]
      have hsum_lb : (((𝒣 (2 * M) (L / p)).filter 𝒥).card : ℝ) * (1 / (2 * (M : ℝ))) ≤
          ∑ q ∈ (𝒣 (2 * M) (L / p)).filter 𝒥, (1 / 𝒝 n - 1 / (q : ℝ)) := by
        rw [← nsmul_eq_mul, ← 𝓵]
        refine 𝒶 fun q hq => ?_
        simp only [𝒠, 𝒩] at hq
        have h1 : (1 : ℝ) / M ≤ 1 / 𝒝 n := one_div_le_one_div_of_le hsqn hsqM
        have h2 : (1 : ℝ) / q ≤ 1 / (2 * (M : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 2 * M ≤ q by omega))
        have h3 : (1 : ℝ) / M - 1 / (2 * (M : ℝ)) = 1 / (2 * (M : ℝ)) := by
          have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
          field_simp; ring
        linarith
      have hfl : (((S_FIN * (65 * L - pi2M * p * lnum)) / (2 * M * p * p * lnum) : ℕ) : ℝ) ≤
          ((S_FIN * (65 * L - pi2M * p * lnum) : ℕ) : ℝ) / ((2 * M * p * p * lnum : ℕ) : ℝ) := 𝔀
      have hsubR : ((65 * L - pi2M * p * lnum : ℕ) : ℝ) = 65 * (L : ℝ) - (pi2M : ℝ) * p * lnum := by
        rw [𝓼 hcond]; push_cast; ring
      have hrew : ((S_FIN * (65 * L - pi2M * p * lnum) : ℕ) : ℝ) / ((2 * M * p * p * lnum : ℕ) : ℝ) / S_FIN =
          (1 / (p : ℝ)) * (((65 * (L : ℝ)) / ((p : ℝ) * lnum) - pi2M) * (1 / (2 * (M : ℝ)))) := by
        rw [𝔤, hsubR]
        push_cast
        have hSR : (S_FIN : ℝ) ≠ 0 := by norm_num [S_FIN]
        have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
        have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
        have hlR : (lnum : ℝ) ≠ 0 := by exact_mod_cast hlnum.ne'
        field_simp
      calc (((S_FIN * (65 * L - pi2M * p * lnum)) / (2 * M * p * p * lnum) : ℕ) : ℝ) / S_FIN
          ≤ ((S_FIN * (65 * L - pi2M * p * lnum) : ℕ) : ℝ) / ((2 * M * p * p * lnum : ℕ) : ℝ) / S_FIN :=
            div_le_div_of_nonneg_right hfl (𝒭 _)
        _ = (1 / (p : ℝ)) * (((65 * (L : ℝ)) / ((p : ℝ) * lnum) - pi2M) * (1 / (2 * (M : ℝ)))) := hrew
        _ ≤ (1 / (p : ℝ)) * (((𝒢 (L / p) : ℝ) - pi2M) * (1 / (2 * (M : ℝ)))) := by
            gcongr
        _ = (1 / (p : ℝ)) * ((((𝒣 (2 * M) (L / p)).filter 𝒥).card : ℝ) * (1 / (2 * (M : ℝ)))) := by
            rw [hcard]
        _ ≤ (1 / (p : ℝ)) * ∑ q ∈ (𝒣 (2 * M) (L / p)).filter 𝒥, (1 / 𝒝 n - 1 / (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_lb (one_div_nonneg.mpr (𝒭 _))
    · have hlt : L / p < 2 * M := not_le.mp h2M
      have hmono : (𝒢 (L / p) : ℝ) ≤ pi2M := by
        rw [← hpi]; exact_mod_cast 𝓊 hlt.le
      have h65le : (65 * (L : ℝ)) ≤ (pi2M : ℝ) * p * lnum := by
        have h1 : (65 * (L : ℝ)) / ((p : ℝ) * lnum) ≤ pi2M := le_trans hpi_lb hmono
        have hpos : (0 : ℝ) < (p : ℝ) * lnum := by positivity
        have h2 := (div_le_iff₀ hpos).mp h1
        linarith
      have h65nat : 65 * L ≤ pi2M * p * lnum := by exact_mod_cast h65le
      have hzero : 65 * L - pi2M * p * lnum = 0 := by omega
      rw [hzero, Nat.mul_zero, Nat.zero_div, 𝕛, zero_div]
      exact hrhs_nn
  · rw [𝕛, zero_div]
    exact hrhs_nn

lemma k1MidTerm_sound {n L M lnum pi2M p : ℕ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hp : 2 ≤ p) (hlnum : 0 < lnum)
    (hsqM : 𝒝 n ≤ M) (hLp : 150 ≤ L / p)
    (hlog : 𝒜 ((L : ℝ) / p) ≤ (lnum : ℝ) / 100)
    (hpi : 𝒢 (2 * M) = pi2M) :
    (k1MidTerm L M lnum pi2M p : ℝ) / S_FIN ≤
      (1 / (p : ℝ)) * ∑ q ∈ (𝒣 M (L / p)).filter 𝒥, (1 / 𝒝 n - 1 / (q : ℝ)) := by
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by exact_mod_cast (show 0 < n by omega))
  have hm1 : M - 1 + 1 = M := by omega
  have hs_fin := surpLBNat_sound_k1 (p := p) (m := M - 1) (lim := min (2 * M) (L / p))
    (x := 𝒝 n) (by omega) hsqn (by rw [hm1]; exact hsqM)
  rw [hm1] at hs_fin
  have hs_tail := k1TailLB_sound hn hM hp hlnum hsqM hLp hlog hpi
  have hdisj : Disjoint ((𝒣 M (min (2 * M) (L / p))).filter 𝒥)
      ((𝒣 (2 * M) (L / p)).filter 𝒥) := by
    rw [𝓓]
    intro q hq1 hq2
    simp only [𝒠, 𝒩] at hq1 hq2
    have : q ≤ 2 * M := le_trans hq1.1.2 (𝓿 _ _)
    omega
  have hunion : (𝒣 M (min (2 * M) (L / p))).filter 𝒥 ∪
      (𝒣 (2 * M) (L / p)).filter 𝒥 ⊆ (𝒣 M (L / p)).filter 𝒥 := by
    intro q hq
    simp only [𝓖, 𝒠, 𝒩] at hq ⊢
    rcases hq with ⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩
    · exact ⟨⟨h1, le_trans h2 (Nat.min_le_right _ _)⟩, hpr⟩
    · exact ⟨⟨by omega, h2⟩, hpr⟩
  have hsum_ge :
      (1 / (p : ℝ)) * ∑ q ∈ (𝒣 M (min (2 * M) (L / p))).filter 𝒥, (1 / 𝒝 n - 1 / (q : ℝ)) +
      (1 / (p : ℝ)) * ∑ q ∈ (𝒣 (2 * M) (L / p)).filter 𝒥, (1 / 𝒝 n - 1 / (q : ℝ)) ≤
      (1 / (p : ℝ)) * ∑ q ∈ (𝒣 M (L / p)).filter 𝒥, (1 / 𝒝 n - 1 / (q : ℝ)) := by
    rw [← mul_add, ← 𝔋 hdisj]
    refine mul_le_mul_of_nonneg_left (𝒨 hunion fun q hq _ => ?_)
      (one_div_nonneg.mpr (𝒭 _))
    simp only [𝒠, 𝒩] at hq
    have hqx : 𝒝 n ≤ q := le_trans hsqM (by exact_mod_cast hq.1.1.le)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hsqn hqx)
  dsimp only [k1MidTerm]
  rw [𝓽, add_div]
  exact le_trans (add_le_add hs_fin hs_tail) hsum_ge

lemma div_le_div_of_nat_add8 {a b1 b2 b3 b4 b5 b6 b7 b8 : ℕ}
    (h : a ≤ b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8) :
    (a : ℝ) / S_FIN ≤
      (b1 : ℝ) / S_FIN + (b2 : ℝ) / S_FIN + (b3 : ℝ) / S_FIN + (b4 : ℝ) / S_FIN +
      (b5 : ℝ) / S_FIN + (b6 : ℝ) / S_FIN + (b7 : ℝ) / S_FIN + (b8 : ℝ) / S_FIN := by
  have hR : (a : ℝ) ≤ (b1 : ℝ) + b2 + b3 + b4 + b5 + b6 + b7 + b8 := by exact_mod_cast h
  have hS : (0 : ℝ) < S_FIN := by norm_num [S_FIN]
  simp_rw [← add_div]
  exact div_le_div_of_nonneg_right hR hS.le

lemma k1_middle_interval {n L U M lnum : ℕ}
    (hLn : L ≤ n) (hnU : n < U) (hL : 10000 ≤ L) (hM20 : 20 ≤ M) (hM380 : 2 * M < 768)
    (hMU : U ≤ M * M) (hlnum : 0 < lnum)
    (hlog : 𝒜 ((L : ℝ) / 2) ≤ (lnum : ℝ) / 100)
    (hchk : decide (k1DefUBNat (M - 1) ≤ k1MidSurp L M lnum) = true) :
    ∑ pq ∈ pairs1 n, (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ) - 1 / 𝒝 n) ≤ 0 := by
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by exact_mod_cast (show 0 < n by omega))
  have hsqM_lt : 𝒝 n < M := by
    calc 𝒝 n < 𝒝 (U : ℕ) := 𝕔 (𝒭 _) (by exact_mod_cast hnU)
      _ ≤ 𝒝 ((M * M : ℕ) : ℝ) := 𝓱 (by exact_mod_cast hMU)
      _ = M := by rw [𝔤, ← sq, 𝔕 (𝒭 M)]
  have hfl : ⌊𝒝 n⌋₊ ≤ M - 1 := by
    have h1 : ⌊𝒝 n⌋₊ < M := by
      have : (⌊𝒝 n⌋₊ : ℝ) < (M : ℝ) := lt_of_le_of_lt (𝓨 hsqn.le) hsqM_lt
      exact_mod_cast this
    omega
  have hxm1 : 𝒝 n < ((M - 1 + 1 : ℕ) : ℝ) := by
    rw [show M - 1 + 1 = M by omega]; exact hsqM_lt
  let S_mid : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19}
  let Q_mid : ℕ → Finset ℕ := fun p => (𝒣 M (L / p)).filter 𝒥
  have hSpr : ∀ p ∈ S_mid, p.Prime := by
    intro p hp; simp only [S_mid, 𝓁, 𝒬] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hQ : ∀ p ∈ S_mid, ∀ q ∈ Q_mid p, q.Prime ∧ p < q ∧ 𝒝 n < (q : ℝ) ∧ p * q ≤ n := by
    intro p hp q hq
    simp only [Q_mid, 𝒠, 𝒩] at hq
    have hp19 : p ≤ 19 := by
      simp only [S_mid, 𝓁, 𝒬] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hmul : p * q ≤ n := le_trans (le_trans (𝓐 p hq.1.2) (𝔬 L p)) hLn
    have hqgt : 𝒝 n < q := lt_trans hsqM_lt (by exact_mod_cast hq.1.1)
    exact ⟨hq.2, by omega, hqgt, hmul⟩
  have hsplit := pairs1_sum_le_def_sub_surp (show 1 ≤ n by omega) hSpr hQ
  have hdef := k1DefUBNat_sound (show 1 ≤ n by omega) hfl hxm1 (by omega)
  have hpi := primeCounting_eq_piChunks hM380
  have hlogp : ∀ p : ℕ, 2 ≤ p → 𝒜 ((L : ℝ) / p) ≤ (lnum : ℝ) / 100 := fun p hp =>
    le_trans (𝒪 (div_pos (𝕟.mpr (by omega)) (𝕟.mpr (by omega)))
      (div_le_div_of_nonneg_left (𝒭 L) (by norm_num) (by exact_mod_cast hp))) hlog
  have hterm : ∀ p : ℕ, 2 ≤ p → p ≤ 19 →
      (k1MidTerm L M lnum (piChunks900 (2 * M)) p : ℝ) / S_FIN ≤
      (1 / (p : ℝ)) * ∑ q ∈ Q_mid p, (1 / 𝒝 n - 1 / (q : ℝ)) := fun p hp2 hp19 =>
    k1MidTerm_sound (show 1 ≤ n by omega) (by omega) hp2 hlnum hsqM_lt.le
      (by have : 150 * p ≤ L := by omega
          exact (𝔩 (by omega)).mpr this)
      (hlogp p hp2) hpi
  let g : ℕ → ℝ := fun p => (1 / (p : ℝ)) * ∑ q ∈ Q_mid p, (1 / 𝒝 n - 1 / (q : ℝ))
  have hsurp_eq : ∑ p ∈ S_mid, g p =
      g 2 + g 3 + g 5 + g 7 + g 11 + g 13 + g 17 + g 19 := by
    simp only [S_mid]
    rw [𝒴 (by decide), 𝒴 (by decide), 𝒴 (by decide), 𝒴 (by decide), 𝒴 (by decide), 𝒴 (by decide), 𝒴 (by decide), 𝓯]
    ring
  simp only [decide_eq_true_eq] at hchk
  have hcomb := div_le_div_of_nat_add8 hchk
  have hsurp_le : (k1DefUBNat (M - 1) : ℝ) / S_FIN ≤ ∑ p ∈ S_mid, g p := by
    rw [hsurp_eq]
    exact le_trans hcomb
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (hterm 2 (by omega) (by omega)) (hterm 3 (by omega) (by omega)))
        (hterm 5 (by omega) (by omega))) (hterm 7 (by omega) (by omega)))
        (hterm 11 (by omega) (by omega))) (hterm 13 (by omega) (by omega)))
        (hterm 17 (by omega) (by omega))) (hterm 19 (by omega) (by omega)))
  exact le_trans hsplit (sub_nonpos.mpr (le_trans hdef hsurp_le))

lemma k1_10000_to_100000 {n : ℕ} (hn1 : 10000 ≤ n) (hn2 : n < 100000) :
    ∑ pq ∈ pairs1 n, (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ) - 1 / 𝒝 n) ≤ 0 := by
  by_cases h1 : n < 14400
  · refine k1_middle_interval (L := 10000) (U := 14400) (M := 120) (lnum := 855)
      hn1 h1 (by omega) (by omega) (by omega) (by omega) (by omega) ?_ checkK1Mid_1
    have h := log_le_of_le_two_pow (n := 5000) (r := 3) (s := 37) (by omega) (by omega) (by decide)
    rw [show ((10000 : ℕ) : ℝ) / 2 = ((5000 : ℕ) : ℝ) by norm_num]; linarith [𝒦]
  · by_cases h2 : n < 21000
    · refine k1_middle_interval (L := 14400) (U := 21000) (M := 145) (lnum := 902)
        (by omega) h2 (by omega) (by omega) (by omega) (by omega) (by omega) ?_ checkK1Mid_2
      have h := log_le_of_le_two_pow (n := 7200) (r := 3) (s := 39) (by omega) (by omega) (by decide)
      rw [show ((14400 : ℕ) : ℝ) / 2 = ((7200 : ℕ) : ℝ) by norm_num]; linarith [𝒦]
    · by_cases h3 : n < 32000
      · refine k1_middle_interval (L := 21000) (U := 32000) (M := 179) (lnum := 936)
          (by omega) h3 (by omega) (by omega) (by omega) (by omega) (by omega) ?_ checkK1Mid_3
        have h := log_le_of_le_two_pow (n := 10500) (r := 2) (s := 27) (by omega) (by omega) (by decide)
        rw [show ((21000 : ℕ) : ℝ) / 2 = ((10500 : ℕ) : ℝ) by norm_num]; linarith [𝒦]
      · by_cases h4 : n < 55000
        · refine k1_middle_interval (L := 32000) (U := 55000) (M := 235) (lnum := 971)
            (by omega) h4 (by omega) (by omega) (by omega) (by omega) (by omega) ?_ checkK1Mid_4
          have h := log_le_of_le_two_pow (n := 16000) (r := 1) (s := 14) (by omega) (by omega) (by decide)
          rw [show ((32000 : ℕ) : ℝ) / 2 = ((16000 : ℕ) : ℝ) by norm_num]; linarith [𝒦]
        · refine k1_middle_interval (L := 55000) (U := 100000) (M := 317) (lnum := 1040)
            (by omega) hn2 (by omega) (by omega) (by omega) (by omega) (by omega) ?_ checkK1Mid_5
          have h := log_le_of_le_two_pow (n := 27500) (r := 2) (s := 30) (by omega) (by omega) (by decide)
          rw [show ((55000 : ℕ) : ℝ) / 2 = ((27500 : ℕ) : ℝ) by norm_num]; linarith [𝒦]

-- Case 5: n >= 100000 (pure analytic + 4-term Taylor domination)
def H100UBNat : ℕ :=
  sumChunks (fun p => p ≤ 100) (fun p => (S_FIN + p - 1) / p) primesChunks900

lemma H100UBNat_le : H100UBNat ≤ 1805000000 := by decide

lemma H_100_le : ∑ p ∈ 𝒰 100, (1 : ℝ) / p ≤ 1.805 := by
  have heq : 𝒰 100 = (primesUpTo900.filter (· ≤ 100)).toFinset := by
    ext p; simp only [𝒯, 𝒹, 𝓄, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(mem_primesUpTo900_iff (by omega)).mpr h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, (checkPrime_iff p).mp ((𝒼.mp primesUpTo900_prime) p h1)⟩
  have hlist : ∀ l : List ℕ, l.Nodup →
      ∀ f : ℕ → ℕ, ((l.map f).sum : ℝ) = ∑ p ∈ l.toFinset, (f p : ℝ) := by
    intro l hl f
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [𝓔] at hl
      rw [𝔏, 𝔎, 𝓙, 𝒴 (by simp [hl.1]), 𝓽, ih hl.2]
  have h1 : ∑ p ∈ 𝒰 100, (1 : ℝ) / p ≤ (H100UBNat : ℝ) / S_FIN := by
    rw [heq]
    dsimp only [H100UBNat]
    rw [sumChunks_eq, show primesChunks900.flatten = primesUpTo900 from rfl,
      hlist _ (primesUpTo900_nodup.filter _), 𝓑]
    refine 𝒶 fun p hp => ?_
    simp only [𝒹, 𝓄] at hp
    have hpp : 0 < p := ((checkPrime_iff p).mp ((𝒼.mp primesUpTo900_prime) p hp.1)).pos
    have hceil := cast_ceil_div_ge (a := S_FIN) hpp
    have hrew : (1 : ℝ) / p = ((S_FIN : ℝ) / p) / S_FIN := by
      have hSR : (S_FIN : ℝ) ≠ 0 := by norm_num [S_FIN]
      field_simp
    rw [hrew]; exact div_le_div_of_nonneg_right hceil (𝒭 _)
  have h2 : (H100UBNat : ℝ) / S_FIN ≤ 1.805 := by
    have hR : (H100UBNat : ℝ) ≤ 1805000000 := by exact_mod_cast H100UBNat_le
    have hS : (S_FIN : ℝ) = 1000000000 := by norm_num [S_FIN]
    rw [hS]; linarith
  exact le_trans h1 h2

lemma sum_lt_pairs_le_half_sq {U : Finset ℕ} (f : ℕ → ℝ) (hf : ∀ p ∈ U, 0 ≤ f p) :
    ∑ p ∈ U, f p * ∑ q ∈ U.filter (fun q => p < q), f q ≤ (1 / 2 : ℝ) * (∑ p ∈ U, f p) ^ 2 := by
  let S1 := (U ×ˢ U).filter (fun pq => pq.1 < pq.2)
  let S2 := (U ×ˢ U).filter (fun pq => pq.2 < pq.1)
  have h1 : ∑ p ∈ U, f p * ∑ q ∈ U.filter (fun q => p < q), f q = ∑ pq ∈ S1, f pq.1 * f pq.2 := by
    simp_rw [𝓉]
    rw [← 𝓴 (f := fun x : Σ _ : ℕ, ℕ => f x.1 * f x.2)]
    refine 𝓦 (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro ⟨p, q⟩ hx
      simp only [𝓋, 𝒠, S1, 𝒲] at hx ⊢
      exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
    · intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h; simp only [Prod.mk.injEq] at h; cases h.1; cases h.2; rfl
    · intro ⟨p, q⟩ hpq
      simp only [S1, 𝒠, 𝒲] at hpq
      exact ⟨⟨p, q⟩, by simp [hpq.1.1, hpq.1.2, hpq.2], rfl⟩
    · intro _ _; rfl
  have h2 : ∑ pq ∈ S1, f pq.1 * f pq.2 = ∑ pq ∈ S2, f pq.1 * f pq.2 := by
    refine 𝓦 (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_ ?_
    · intro ⟨p, q⟩ hpq; simp only [S1, S2, 𝒠, 𝒲] at hpq ⊢
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2⟩
    · intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h; simp only [Prod.mk.injEq] at h; ext <;> [exact h.2; exact h.1]
    · intro ⟨p, q⟩ hpq; simp only [S1, S2, 𝒠, 𝒲] at hpq ⊢
      exact ⟨(q, p), ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2⟩, rfl⟩
    · intro ⟨p, q⟩ _; ring
  have hdisj : Disjoint S1 S2 := by
    rw [𝓓]
    intro ⟨p, q⟩ h1' h2'
    simp only [S1, S2, 𝒠] at h1' h2'; omega
  have hsub : S1 ∪ S2 ⊆ U ×ˢ U := 𝕩 (𝔨 _ _) (𝔨 _ _)
  have hprod : ∑ pq ∈ U ×ˢ U, f pq.1 * f pq.2 = (∑ p ∈ U, f p) ^ 2 := by
    rw [sq, 𝕮, ← 𝕫]
  have hle : ∑ pq ∈ S1 ∪ S2, f pq.1 * f pq.2 ≤ ∑ pq ∈ U ×ˢ U, f pq.1 * f pq.2 := 𝒨 hsub fun ⟨p, q⟩ hpq _ => by
      simp only [𝒲] at hpq
      exact mul_nonneg (hf p hpq.1) (hf q hpq.2)
  rw [𝔋 hdisj, ← h2, hprod] at hle
  linarith

-- Helper 1 for k1_ge_100000: H(⌊√n⌋₊) <= 2.49 + 0.31 * t
lemma k1_H_sqrt_le {n : ℕ} (hn : 100000 ≤ n) :
    ∑ p ∈ 𝒰 ⌊𝒝 n⌋₊, (1 : ℝ) / p ≤
      2.49 + 0.31 * ((𝒜 n - 𝒜 100000) / 2) := by
  have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by linarith)
  have hsq316 : (316 : ℝ) ≤ 𝒝 n := by
    calc (316 : ℝ) = 𝒝 (316 ^ 2 : ℝ) := (𝔕 (by norm_num)).symm
      _ ≤ 𝒝 n := 𝓱 (by norm_num; linarith)
  set M := ⌊𝒝 n⌋₊
  have hM316 : 316 ≤ M := 𝓮 hsq316
  set t : ℝ := (𝒜 n - 𝒜 100000) / 2
  have ht_nn : 0 ≤ t := by
    dsimp only [t]
    have : 𝒜 100000 ≤ 𝒜 n := 𝒪 (by norm_num) hnR
    linarith
  have hlog100k : 𝒜 (100000 : ℝ) ≤ 11.56 := by
    have h := log_le_of_le_two_pow (n := 100000) (r := 3) (s := 50) (by omega) (by omega) (by decide)
    rw [𝓸] at h; linarith [𝒦]
  have hlogn_le : 𝒜 n ≤ 11.56 + 2 * t := by
    have : 𝒜 n = 𝒜 100000 + 2 * t := by dsimp only [t]; ring
    linarith
  have hdisj : Disjoint (𝒰 100) ((𝒣 100 M).filter 𝒥) := by
    rw [𝓓]; intro p h1 h2
    simp only [𝒯, 𝒠, 𝒩] at h1 h2; omega
  have hunion : 𝒰 M = 𝒰 100 ∪ (𝒣 100 M).filter 𝒥 := by
    ext p; simp only [𝒯, 𝓖, 𝒠, 𝒩]
    constructor
    · rintro ⟨hMle, hpr⟩
      by_cases h100 : p ≤ 100
      · exact Or.inl ⟨h100, hpr⟩
      · exact Or.inr ⟨⟨by omega, hMle⟩, hpr⟩
    · rintro (⟨h100, hpr⟩ | ⟨⟨_, hMle⟩, hpr⟩)
      · exact ⟨by omega, hpr⟩
      · exact ⟨hMle, hpr⟩
  rw [hunion, 𝔋 hdisj]
  have h100 := H_100_le
  have htail := sum_inv_primes_Ioc_le_nat (B := 100) (X := M) (by omega) (by omega)
  have hlog101 : (4.55 : ℝ) ≤ 𝒜 ((100 + 1 : ℕ) : ℝ) := by
    have h := log_ge_of_two_pow_le (n := 101) (r := 7) (s := 46) (by omega) (by decide)
    rw [show (100 + 1 : ℕ) = 101 by omega]; linarith [𝒽]
  have hlogM_le : 𝒜 M ≤ 𝒜 n / 2 := by
    calc 𝒜 (M        : ℝ) ≤ 𝒜 (𝒝 n) := 𝒪 (by exact_mod_cast (show 0 < M by omega)) (𝓨 hsqn.le)
      _ = 𝒜 n / 2 := 𝔍 (by linarith)
  have hlogM_pos : 0 < 𝒜 (M : ℝ) := 𝒳 (by exact_mod_cast (show 1 < M by omega))
  have hlog101_pos : 0 < 𝒜 ((100 + 1 : ℕ) : ℝ) := lt_of_lt_of_le (by norm_num) hlog101
  have hrat_le : 𝒜 M / 𝒜 ((100 + 1 : ℕ) : ℝ) ≤ (11.56 + 2 * t) / 9.10 := by
    calc 𝒜 M / 𝒜 ((100 + 1 : ℕ) : ℝ)
        ≤ (𝒜 n / 2) / 4.55 :=
          div_le_div₀ (by positivity) hlogM_le (by norm_num) hlog101
      _ = 𝒜 n / 9.10 := by ring
      _ ≤ (11.56 + 2 * t) / 9.10 := by gcongr
  have hlograt : 𝒜 (𝒜 M / 𝒜 ((100 + 1 : ℕ) : ℝ)) ≤ (11.56 + 2 * t) / 9.10 - 1 := by
    calc 𝒜 (𝒜 M / 𝒜 ((100 + 1                      : ℕ) : ℝ))
        ≤ 𝒜 ((11.56 + 2 * t) / 9.10) := 𝒪 (div_pos hlogM_pos hlog101_pos) hrat_le
      _ ≤ (11.56 + 2 * t) / 9.10 - 1 := 𝒷 (by positivity)
  have hinv101 : 1 / 𝒜 ((100 + 1 : ℕ) : ℝ) ≤ 1 / 4.55 :=
    one_div_le_one_div_of_le (by norm_num) hlog101
  have hmid_nn : 0 ≤ 1 / 𝒜 ((100 + 1 : ℕ) : ℝ) + 𝒜 (𝒜 M / 𝒜 ((100 + 1 : ℕ) : ℝ)) := by
    have h1 : (100 + 1 : ℕ) ≤ M := by omega
    have h2 : 𝒜 ((100 + 1 : ℕ) : ℝ) ≤ 𝒜 M := 𝒪 (by positivity) (by exact_mod_cast h1)
    have h3 : 0 ≤ 𝒜 (𝒜 M / 𝒜 ((100 + 1 : ℕ) : ℝ)) := 𝓀 ((one_le_div hlog101_pos).mpr h2)
    positivity
  have hmul : 𝒜 4 * (1 / 𝒜 ((100 + 1 : ℕ) : ℝ) + 𝒜 (𝒜 M / 𝒜 ((100 + 1 : ℕ) : ℝ))) ≤
      1.387 * (1 / 4.55 + ((11.56 + 2 * t) / 9.10 - 1)) :=
    mul_le_mul log_four_lt.le (by linarith) hmid_nn (by norm_num)
  have hlin : (1.805 : ℝ) + 1.387 * (1 / 4.55 + ((11.56 + 2 * t) / 9.10 - 1)) ≤ 2.49 + 0.31 * t := by
    have hrew : (2.49 + 0.31 * t) - (1.805 + 1.387 * (1 / 4.55 + ((11.56 + 2 * t) / 9.10 - 1))) =
        t * (0.31 - 1.387 * 2 / 9.10) + (2.49 - (1.805 + 1.387 * (1 / 4.55 + 11.56 / 9.10 - 1))) := by ring
    have hc0 : (0 : ℝ) ≤ 2.49 - (1.805 + 1.387 * (1 / 4.55 + 11.56 / 9.10 - 1)) := by norm_num
    have hc1 : (0 : ℝ) ≤ 0.31 - 1.387 * 2 / 9.10 := by norm_num
    nlinarith
  linarith

-- Helper 2 for k1_ge_100000: surplus from S4 = {2, 3, 5, 7} on (3*√n, n/p]
lemma k1_surp_S4_ge {n : ℕ} (hn : 100000 ≤ n) :
    (0.191 * 𝒝 n - 18.84) / 𝒜 n ≤
      ∑ p ∈ ({2, 3, 5, 7} : Finset ℕ), (1 / (p : ℝ)) *
        ∑ q ∈ (𝒣 ⌊3 * 𝒝 n⌋₊ (n / p)).filter 𝒥, (1 / 𝒝 n - 1 / (q : ℝ)) := by
  have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by linarith)
  have hsq316 : (316 : ℝ) ≤ 𝒝 n := by
    calc (316 : ℝ) = 𝒝 (316 ^ 2 : ℝ) := (𝔕 (by norm_num)).symm
      _ ≤ 𝒝 n := 𝓱 (by norm_num; linarith)
  have hlogn_pos : 0 < 𝒜 n := 𝒳 (by linarith)
  have hsq : 𝒝 n * 𝒝 n = (n : ℝ) := 𝔈 (by linarith)
  have hsurp_p : ∀ p : ℕ, 2 ≤ p → p ≤ 7 →
      ((2 / 3 : ℝ) * 0.68 / (p : ℝ) ^ 2 * 𝒝 n - 16 / (p : ℝ)) / 𝒜 n ≤
      (1 / (p : ℝ)) * ∑ q ∈ (𝒣 ⌊3 * 𝒝 n⌋₊ (n / p)).filter 𝒥,
        (1 / 𝒝 n - 1 / (q : ℝ)) := by
    intro p hp2 hp7
    have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hp7R : (p : ℝ) ≤ 7 := by exact_mod_cast hp7
    have h3sq_le : 3 * 𝒝 n ≤ (n : ℝ) / p := by
      rw [le_div_iff₀ hpR]; nlinarith
    have hfl_le : ⌊3 * 𝒝 n⌋₊ ≤ n / p := by
      rw [← 𝔓 (K := ℝ)]; exact 𝔭 h3sq_le
    have hcard : ((((𝒣 ⌊3 * 𝒝 n⌋₊ (n / p)).filter 𝒥).card) : ℝ) =
        (𝒢 (n / p) : ℝ) - (𝒢 ⌊3 * 𝒝 n⌋₊ : ℝ) := by
      have hset : (𝒣 ⌊3 * 𝒝 n⌋₊ (n / p)).filter 𝒥 = 𝒰 (n / p) \ 𝒰 ⌊3 * 𝒝 n⌋₊ := by
        ext q; simp only [𝒠, 𝒩, 𝓶, 𝒯]
        constructor
        · rintro ⟨⟨h1, h2⟩, hpr⟩; exact ⟨⟨h2, hpr⟩, fun h => by omega⟩
        · rintro ⟨⟨h2, hpr⟩, hnot⟩
          exact ⟨⟨by by_contra hle; exact hnot ⟨𝔅 hle, hpr⟩, h2⟩, hpr⟩
      rw [hset, 𝔲, 𝔦.mpr (𝔿 hfl_le), 𝒸, 𝒸, 𝓼 (𝓊 hfl_le)]
    have hsum_lb : ((((𝒣 ⌊3 * 𝒝 n⌋₊ (n / p)).filter 𝒥).card) : ℝ) * (2 / (3 * 𝒝 n)) ≤
        ∑ q ∈ (𝒣 ⌊3 * 𝒝 n⌋₊ (n / p)).filter 𝒥, (1 / 𝒝 n - 1 / (q : ℝ)) := by
      rw [← nsmul_eq_mul, ← 𝓵]
      refine 𝒶 fun q hq => ?_
      simp only [𝒠, 𝒩] at hq
      have hq3 : 3 * 𝒝 n < (q : ℝ) := by
        have h1 : (⌊3 * 𝒝 n⌋₊ : ℝ) + 1 ≤ q := by exact_mod_cast (show ⌊3 * 𝒝 n⌋₊ + 1 ≤ q by omega)
        linarith [𝓅 (3 * 𝒝 n)]
      have hinv : 1 / (q : ℝ) ≤ 1 / (3 * 𝒝 n) := one_div_le_one_div_of_le (by positivity) hq3.le
      have hrew : 1 / 𝒝 n - 1 / (3 * 𝒝 n) = 2 / (3 * 𝒝 n) := by field_simp; ring
      linarith
    have hnp1000 : (1000 : ℝ) ≤ (n : ℝ) / p := by
      rw [le_div_iff₀ hpR]; nlinarith
    have hpi_hi : (0.68 : ℝ) * ((n : ℝ) / p) / 𝒜 n ≤ 𝒢 (n / p) := by
      have h1 := pi_ge_068 hnp1000
      rw [𝔓] at h1
      have hlog_le : 𝒜 ((n : ℝ) / p) ≤ 𝒜 n := 𝒪 (by positivity) (div_le_self (by linarith) (by exact_mod_cast (show 1 ≤ p by omega)))
      have hlog_np_pos : 0 < 𝒜 ((n : ℝ) / p) := 𝒳 (by linarith)
      exact le_trans (div_le_div_of_nonneg_left (by positivity) hlog_np_pos hlog_le) h1
    have hpi_lo : (𝒢 ⌊3 * 𝒝 n⌋₊ : ℝ) ≤ 24 * 𝒝 n / 𝒜 n := by
      have h1 := pi_le_four (show 1 < 3 * 𝒝 n by linarith)
      have hlog3 : 𝒜 n / 2 ≤ 𝒜 (3 * 𝒝 n) := by
        rw [← 𝔍 (by linarith)]
        exact 𝒪 hsqn (by linarith)
      have h2 : 4 * (3 * 𝒝 n) / 𝒜 (3 * 𝒝 n) ≤ 4 * (3 * 𝒝 n) / (𝒜 n / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlog3
      have h3 : 4 * (3 * 𝒝 n) / (𝒜 n / 2) = 24 * 𝒝 n / 𝒜 n := by ring
      linarith
    have hrew : ((2 / 3 : ℝ) * 0.68 / (p : ℝ) ^ 2 * 𝒝 n - 16 / (p : ℝ)) / 𝒜 n =
        (1 / (p : ℝ)) * (((0.68 : ℝ) * ((n : ℝ) / p) / 𝒜 n - 24 * 𝒝 n / 𝒜 n) * (2 / (3 * 𝒝 n))) := by
      have hdiv : (n : ℝ) / 𝒝 n = 𝒝 n := (div_eq_iff hsqn.ne').mpr hsq.symm
      calc ((2 / 3 : ℝ) * 0.68 / (p : ℝ) ^ 2 * 𝒝 n - 16 / (p : ℝ)) / 𝒜 n
          = ((2 / 3 : ℝ) * 0.68 / (p : ℝ) ^ 2 * ((n : ℝ) / 𝒝 n) - 16 / (p : ℝ)) / 𝒜 n := by rw [hdiv]
        _ = (1 / (p : ℝ)) * (((0.68 : ℝ) * ((n : ℝ) / p) / 𝒜 n - 24 * 𝒝 n / 𝒜 n) * (2 / (3 * 𝒝 n))) := by
            field_simp; ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hsum_lb) (by positivity)
    rw [hcard]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [𝒴 (by decide), 𝒴 (by decide), 𝒴 (by decide), 𝓯]
  have hs2 := hsurp_p 2 (by omega) (by omega)
  have hs3 := hsurp_p 3 (by omega) (by omega)
  have hs5 := hsurp_p 5 (by omega) (by omega)
  have hs7 := hsurp_p 7 (by omega) (by omega)
  have hsum :
      (((2 / 3 : ℝ) * 0.68 / (2 : ℝ) ^ 2 * 𝒝 n - 16 / (2 : ℝ)) / 𝒜 n) +
      (((2 / 3 : ℝ) * 0.68 / (3 : ℝ) ^ 2 * 𝒝 n - 16 / (3 : ℝ)) / 𝒜 n) +
      (((2 / 3 : ℝ) * 0.68 / (5 : ℝ) ^ 2 * 𝒝 n - 16 / (5 : ℝ)) / 𝒜 n) +
      (((2 / 3 : ℝ) * 0.68 / (7 : ℝ) ^ 2 * 𝒝 n - 16 / (7 : ℝ)) / 𝒜 n) ≤
      (1 / ((2 : ℕ) : ℝ)) * ∑ q ∈ (𝒣 ⌊3 * 𝒝 n⌋₊ (n / 2)).filter 𝒥, (1 / 𝒝 n - 1 / (q : ℝ)) +
      ((1 / ((3 : ℕ) : ℝ)) * ∑ q ∈ (𝒣 ⌊3 * 𝒝 n⌋₊ (n / 3)).filter 𝒥, (1 / 𝒝 n - 1 / (q : ℝ)) +
      ((1 / ((5 : ℕ) : ℝ)) * ∑ q ∈ (𝒣 ⌊3 * 𝒝 n⌋₊ (n / 5)).filter 𝒥, (1 / 𝒝 n - 1 / (q : ℝ)) +
      (1 / ((7 : ℕ) : ℝ)) * ∑ q ∈ (𝒣 ⌊3 * 𝒝 n⌋₊ (n / 7)).filter 𝒥, (1 / 𝒝 n - 1 / (q : ℝ)))) := by
    push_cast at hs2 hs3 hs5 hs7 ⊢; linarith
  have hcoeff : (0.191 * 𝒝 n - 18.84) / 𝒜 n ≤
      (((2 / 3 : ℝ) * 0.68 / (2 : ℝ) ^ 2 * 𝒝 n - 16 / (2 : ℝ)) / 𝒜 n) +
      (((2 / 3 : ℝ) * 0.68 / (3 : ℝ) ^ 2 * 𝒝 n - 16 / (3 : ℝ)) / 𝒜 n) +
      (((2 / 3 : ℝ) * 0.68 / (5 : ℝ) ^ 2 * 𝒝 n - 16 / (5 : ℝ)) / 𝒜 n) +
      (((2 / 3 : ℝ) * 0.68 / (7 : ℝ) ^ 2 * 𝒝 n - 16 / (7 : ℝ)) / 𝒜 n) := by
    have hrew :
        (((2 / 3 : ℝ) * 0.68 / (2 : ℝ) ^ 2 * 𝒝 n - 16 / (2 : ℝ)) / 𝒜 n) +
        (((2 / 3 : ℝ) * 0.68 / (3 : ℝ) ^ 2 * 𝒝 n - 16 / (3 : ℝ)) / 𝒜 n) +
        (((2 / 3 : ℝ) * 0.68 / (5 : ℝ) ^ 2 * 𝒝 n - 16 / (5 : ℝ)) / 𝒜 n) +
        (((2 / 3 : ℝ) * 0.68 / (7 : ℝ) ^ 2 * 𝒝 n - 16 / (7 : ℝ)) / 𝒜 n) =
        ((2 / 3) * 0.68 * (1 / 4 + 1 / 9 + 1 / 25 + 1 / 49) * 𝒝 n -
          16 * (1 / 2 + 1 / 3 + 1 / 5 + 1 / 7)) / 𝒜 n := by ring
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ hlogn_pos.le
    have hc1 : (0.191 : ℝ) ≤ (2 / 3) * 0.68 * (1 / 4 + 1 / 9 + 1 / 25 + 1 / 49) := by norm_num
    have hc2 : (16 : ℝ) * (1 / 2 + 1 / 3 + 1 / 5 + 1 / 7) ≤ 18.84 := by norm_num
    nlinarith
  exact le_trans hcoeff hsum

-- Helper 3 for k1_ge_100000: 4-term Taylor domination
lemma k1_taylor_dom {n : ℕ} (hn : 100000 ≤ n) :
    (1 / 2 : ℝ) * (2.49 + 0.31 * ((𝒜 n - 𝒜 100000) / 2)) ^ 2 ≤
      (0.191 * 𝒝 n - 18.84) / 𝒜 n := by
  have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by linarith)
  have hlogn_pos : 0 < 𝒜 n := 𝒳 (by linarith)
  set t : ℝ := (𝒜 n - 𝒜 100000) / 2
  have ht_nn : 0 ≤ t := by
    dsimp only [t]
    have : 𝒜 100000 ≤ 𝒜 n := 𝒪 (by norm_num) hnR
    linarith
  have hlog100k : 𝒜 (100000 : ℝ) ≤ 11.56 := by
    have h := log_le_of_le_two_pow (n := 100000) (r := 3) (s := 50) (by omega) (by omega) (by decide)
    rw [𝓸] at h; linarith [𝒦]
  have hlogn_le : 𝒜 n ≤ 11.56 + 2 * t := by
    have : 𝒜 n = 𝒜 100000 + 2 * t := by dsimp only [t]; ring
    linarith
  have hsqn_exp : 316 * (1 + t + t ^ 2 / 2 + t ^ 3 / 6) ≤ 𝒝 n := by
    have hsq_eq : 𝒝 n = 𝒝 100000 * 𝒤 t := by
      have h1 : 𝒤 t = 𝒝 n / 𝒝 100000 := by
        have hteq : t = 𝒜 (𝒝 n) - 𝒜 (𝒝 100000) := by
          rw [𝔍 (by linarith), 𝔍 (by norm_num)]; dsimp only [t]; ring
        rw [hteq, 𝖋, 𝔞 hsqn, 𝔞 (𝓂.mpr (by norm_num))]
      rw [h1, mul_div_cancel₀ _ (𝓂.mpr (by norm_num)).ne']
    have h316_100k : (316 : ℝ) ≤ 𝒝 100000 := by
      calc (316 : ℝ) = 𝒝 (316 ^ 2 : ℝ) := (𝔕 (by norm_num)).symm
        _ ≤ 𝒝 100000 := 𝓱 (by norm_num)
    have htay : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ 𝒤 t := by
      have h := 𝔆 ht_nn 4
      rw [𝓢, 𝓢, 𝓢, 𝓢, 𝕪] at h
      have hf0 : (𝓃 0 : ℝ) = 1 := by norm_num [𝓃]
      have hf1 : (𝓃 1 : ℝ) = 1 := by norm_num [𝓃]
      have hf2 : (𝓃 2 : ℝ) = 2 := by norm_num [𝓃]
      have hf3 : (𝓃 3 : ℝ) = 6 := by norm_num [𝓃]
      rw [hf0, hf1, hf2, hf3] at h
      linarith [show t ^ 0 = 1 by ring, show t ^ 1 = t by ring]
    rw [hsq_eq]
    have hpos : (0 : ℝ) ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by positivity
    exact mul_le_mul h316_100k htay hpos (𝕁 _)
  rw [le_div_iff₀ hlogn_pos]
  have hlhs : (1 / 2 : ℝ) * (2.49 + 0.31 * t) ^ 2 * 𝒜 n ≤
      (1 / 2 : ℝ) * (2.49 + 0.31 * t) ^ 2 * (11.56 + 2 * t) :=
    mul_le_mul_of_nonneg_left hlogn_le (by positivity)
  have hpoly : (1 / 2 : ℝ) * (2.49 + 0.31 * t) ^ 2 * (11.56 + 2 * t) ≤
      0.191 * (316 * (1 + t + t ^ 2 / 2 + t ^ 3 / 6)) - 18.84 := by
    have hdiff : (0.191 * (316 * (1 + t + t ^ 2 / 2 + t ^ 3 / 6)) - 18.84) -
        (1 / 2 : ℝ) * (2.49 + 0.31 * t) ^ 2 * (11.56 + 2 * t) =
        (0.191 * 316 - 18.84 - (1 / 2) * 2.49 ^ 2 * 11.56) +
        (0.191 * 316 - (1 / 2) * (2 * 2.49 * 0.31 * 11.56 + 2.49 ^ 2 * 2)) * t +
        (0.191 * 316 / 2 - (1 / 2) * (0.31 ^ 2 * 11.56 + 2 * 2.49 * 0.31 * 2)) * t ^ 2 +
        (0.191 * 316 / 6 - (1 / 2) * (0.31 ^ 2 * 2)) * t ^ 3 := by ring
    have hc0 : (0 : ℝ) ≤ 0.191 * 316 - 18.84 - (1 / 2) * 2.49 ^ 2 * 11.56 := by norm_num
    have hc1 : (0 : ℝ) ≤ 0.191 * 316 - (1 / 2) * (2 * 2.49 * 0.31 * 11.56 + 2.49 ^ 2 * 2) := by norm_num
    have hc2 : (0 : ℝ) ≤ 0.191 * 316 / 2 - (1 / 2) * (0.31 ^ 2 * 11.56 + 2 * 2.49 * 0.31 * 2) := by norm_num
    have hc3 : (0 : ℝ) ≤ 0.191 * 316 / 6 - (1 / 2) * (0.31 ^ 2 * 2) := by norm_num
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht_nn 3
    nlinarith
  linarith

lemma k1_ge_100000 {n : ℕ} (hn : 100000 ≤ n) :
    ∑ pq ∈ pairs1 n, (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ) - 1 / 𝒝 n) ≤ 0 := by
  have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqn : 0 < 𝒝 n := 𝓂.mpr (by linarith)
  have hsq316 : (316 : ℝ) ≤ 𝒝 n := by
    calc (316 : ℝ) = 𝒝 (316 ^ 2 : ℝ) := (𝔕 (by norm_num)).symm
      _ ≤ 𝒝 n := 𝓱 (by norm_num; linarith)
  let S4 : Finset ℕ := {2, 3, 5, 7}
  let Q4 : ℕ → Finset ℕ := fun p => (𝒣 ⌊3 * 𝒝 n⌋₊ (n / p)).filter 𝒥
  have hSpr : ∀ p ∈ S4, p.Prime := by
    intro p hp; simp only [S4, 𝓁, 𝒬] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hQ : ∀ p ∈ S4, ∀ q ∈ Q4 p, q.Prime ∧ p < q ∧ 𝒝 n < (q : ℝ) ∧ p * q ≤ n := by
    intro p hp q hq
    simp only [Q4, 𝒠, 𝒩] at hq
    have hq3 : 3 * 𝒝 n < (q : ℝ) := by
      have h1 : (⌊3 * 𝒝 n⌋₊ : ℝ) + 1 ≤ q := by
        exact_mod_cast (show ⌊3 * 𝒝 n⌋₊ + 1 ≤ q by omega)
      linarith [𝓅 (3 * 𝒝 n)]
    have hp7 : (p : ℝ) ≤ 7 := by
      simp only [S4, 𝓁, 𝒬] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    have hpq : p < q := by
      have : (p : ℝ) < q := by linarith
      exact_mod_cast this
    have hmul : p * q ≤ n := le_trans (𝓐 p hq.1.2) (𝔬 n p)
    exact ⟨hq.2, hpq, by linarith, hmul⟩
  have hsplit := pairs1_sum_le_def_sub_surp (show 1 ≤ n by omega) hSpr hQ
  set M := ⌊𝒝 n⌋₊
  have hdef_le_sq :
      ∑ p ∈ 𝒰 M, (1 / (p : ℝ)) *
        ∑ q ∈ (𝒣 p M).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n),
          (1 / (q : ℝ) - 1 / 𝒝 n) ≤
      (1 / 2 : ℝ) * (∑ p ∈ 𝒰 M, (1 : ℝ) / p) ^ 2 := by
    have h1 : ∑ p ∈ 𝒰 M, (1 / (p : ℝ)) *
          ∑ q ∈ (𝒣 p M).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n),
            (1 / (q : ℝ) - 1 / 𝒝 n) ≤
        ∑ p ∈ 𝒰 M, (1 / (p : ℝ)) * ∑ q ∈ (𝒰 M).filter (fun q => p < q), (1 : ℝ) / q := by
      refine 𝒶 fun p _ => mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (𝒭 _))
      have hsub : (𝒣 p M).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n) ⊆
          (𝒰 M).filter (fun q => p < q) := by
        intro q hq; simp only [𝒠, 𝒩, 𝒯] at hq ⊢
        exact ⟨⟨hq.1.2, hq.2.1⟩, hq.1.1⟩
      calc ∑ q ∈ (𝒣 p M).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n),
              (1 / (q : ℝ) - 1 / 𝒝 n)
          ≤ ∑ q ∈ (𝒣 p M).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < 𝒝 n), (1 : ℝ) / q := 𝒶 fun q _ => sub_le_self _ (one_div_nonneg.mpr (𝕁 _))
        _ ≤ ∑ q ∈ (𝒰 M).filter (fun q => p < q), (1 : ℝ) / q := 𝒨 hsub fun _ _ _ => one_div_nonneg.mpr (𝒭 _)
    exact le_trans h1 (sum_lt_pairs_le_half_sq (fun p => (1 : ℝ) / p) fun _ _ => one_div_nonneg.mpr (𝒭 _))
  have hHnn : 0 ≤ ∑ p ∈ 𝒰 M, (1 : ℝ) / p := 𝓆 fun _ _ => one_div_nonneg.mpr (𝒭 _)
  have hsq_le : (1 / 2 : ℝ) * (∑ p ∈ 𝒰 M, (1 : ℝ) / p) ^ 2 ≤
      (1 / 2 : ℝ) * (2.49 + 0.31 * ((𝒜 n - 𝒜 100000) / 2)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHnn (k1_H_sqrt_le hn) 2) (by norm_num)
  have hdom := k1_taylor_dom hn
  have hsurp := k1_surp_S4_ge hn
  exact le_trans hsplit (sub_nonpos.mpr (le_trans (le_trans (le_trans hdef_le_sq hsq_le) hdom) hsurp))

lemma sum_A_one_le_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ pq ∈ pairs1 n, (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ) - 1 / 𝒝 n) ≤ 0 := by
  by_cases h9 : n ≤ 9
  · exact k1_le_9 hn h9
  · by_cases h63 : n ≤ 63
    · exact k1_10_to_63 (by omega) h63
    · by_cases h10k : n < 10000
      · exact k1_64_to_10000 (by omega) h10k
      · by_cases h100k : n < 100000
        · exact k1_10000_to_100000 (by omega) h100k
        · exact k1_ge_100000 (by omega)

/-! ### Section 6: Final Assembly -/

lemma solution_aux : ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → ∃ P : ℕ → ℕ,
    (∀ N ∈ OMA.S_mo_456377.A k n, P N ∣ N ∧ (P N).primeFactors.card = k ∧ P N < N / P N) ∧
    ∑ N ∈ OMA.S_mo_456377.A k n, (1 : ℝ) / N ≤
      1 / 𝒝 n * ∑ N ∈ OMA.S_mo_456377.A k n, (1 : ℝ) / P N := by
  intro k n hk hn
  refine ⟨smallHalf k, fun N hN => ?_, ?_⟩
  · have h := smallHalf_spec hk hN
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · have hdiff : ∑ N ∈ OMA.S_mo_456377.A k n, ((1 : ℝ) / N - 1 / (𝒝 n * smallHalf k N)) ≤ 0 := by
      by_cases hk1 : k = 1
      · subst hk1
        rw [sum_A_one_eq]
        exact sum_A_one_le_zero hn
      · have hk2 : 2 ≤ k := by omega
        rw [sum_A_ge_two_eq hk2]
        refine 𝔊 fun Qm hQm => mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (𝒭 _)) ?_
        by_cases hk2' : k = 2
        · subst hk2'; exact fiber_le_zero_of_k_eq_two hn hQm
        · by_cases hk3 : k = 3
          · subst hk3; exact fiber_le_zero_of_k_eq_three hn hQm
          · by_cases hk4 : k = 4
            · subst hk4; exact fiber_le_zero_of_k_eq_four hn hQm
            · exact fiber_le_zero_of_k_ge_five (by omega) hn hQm
    have hrew : ∑ N ∈ OMA.S_mo_456377.A k n, ((1 : ℝ) / N - 1 / (𝒝 n * smallHalf k N)) =
        (∑ N ∈ OMA.S_mo_456377.A k n, (1 : ℝ) / N) -
        1 / 𝒝 n * ∑ N ∈ OMA.S_mo_456377.A k n, (1 : ℝ) / smallHalf k N := by
      rw [𝓬, 𝓉]
      congr 1
      refine 𝒻 rfl fun N _ => ?_
      ring
    linarith

end MO456377

theorem OMA.solution : type_of% @OMA.S_mo_456377.main := MO456377.solution_aux
