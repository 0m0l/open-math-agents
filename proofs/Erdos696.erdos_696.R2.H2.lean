import OMAReductions.R_Erdos696_erdos_696_R2
import Mathlib
open Algebra renaming trace → 𝓙,smul_def → 𝓛,norm → 𝔣,trace_algebraMap → 𝕀,norm_eq_prod_embeddings → 𝕁,coe_norm_int → 𝕂
open Complex renaming norm_intCast → 𝓓,norm_natCast → 𝔾
open Finset renaming mem_filter → 𝒜,range → 𝒞,Icc → 𝒩,mem_range → 𝒪,dvd_prod_of_mem → 𝒬,mem_Icc → 𝒰,prod_le_prod → 𝒱,prod_nonneg → 𝒳,mem_Ioc → 𝒵,mem_erase → 𝒶,sum_range_succ → 𝒹,mem_insert_of_mem → 𝓀,sum_le_sum → 𝓁,prod_const → 𝓂,Ico → 𝓃,disjoint_left → 𝓅,sum_le_sum_of_subset_of_nonneg → 𝓇,mem_Ico → 𝓋,prod_congr → 𝓌,mem_insert → 𝓍,mul_prod_erase → 𝓐,Ioc → 𝓑,card_univ → 𝓒,prod_insert → 𝓘,card_range → 𝓚,sum_const → 𝓜,mem_union → 𝓠,mem_sdiff → 𝓢,mem_insert_self → 𝓥,univ → 𝓧,prod_le_prod' → 𝓩,mem_singleton → 𝓪,filter_subset → 𝓫,prod_union → 𝓲,sum_congr → 𝓷,card_erase_of_mem → 𝓼,prod_coe_sort → 𝔄,induction_on → 𝔈,card_le_card → 𝔉,sum_nonneg → 𝔎,mem_sigma → 𝔖,mem_image → 𝔗,prod_pos → 𝔙,mem_univ → 𝔚,mul_sum → 𝔜,mem_coe → 𝔞,union_sdiff_of_subset → 𝕃,sum_union → 𝕄,sum_neg_distrib → 𝕆,sum_mul → 𝕊,sum_le_univ_sum_of_nonneg → 𝕌,sum_insert → 𝕍,sum_image → 𝕎,sum_empty → 𝕏,sum_coe_sort → 𝕐,sum_biUnion → 𝕒,subset_empty → 𝕓,singleton_subset_iff → 𝕔,prod_singleton → 𝕕,prod_sdiff → 𝕖,prod_range_zero → 𝕗,prod_range_succ → 𝕘,prod_pow → 𝕙,prod_mul_distrib → 𝕚,prod_inv_distrib → 𝕛,prod_fiberwise_of_maps_to → 𝕜,prod_empty → 𝕝,prod_biUnion → 𝕞,one_le_prod' → 𝕟,one_le_prod → 𝕠,not_nonempty_iff_eq_empty → 𝕡,notMem_empty → 𝕢,mem_union_right → 𝕣,mem_union_left → 𝕤,mem_image_of_mem → 𝕥,mem_biUnion → 𝕦,erase_eq_of_notMem → 𝕧,empty_subset → 𝕨,disjoint_filter → 𝕩,card_union_of_disjoint → 𝕪,card_union_le → 𝕫,card_singleton → 𝕬,card_sigma → 𝕭,card_le_card_of_injOn → 𝕮,card_eq_sum_card_fiberwise → 𝕯,card_bij → 𝕰,biUnion_subset → 𝕱,add_sum_erase → 𝕲
open Fintype renaming piFinset → 𝓵,card_fin → 𝓶,card → 𝓽,card_piFinset → 𝓿,mem_piFinset → 𝔂,prod_sum → 𝔷,ofFinite → 𝔸,card_units → 𝔹
open Function renaming iterate_succ_apply → 𝓸,onFun → 𝔔,Injective → 𝔶
open Int renaming cast_natCast → 𝔢,card_Ico → 𝔩
open List renaming getElem_append_left → 𝓊,isChain_iff_getElem → 𝓣,getElem_of_mem → 𝓯,getElem_append_right → 𝓾,length_singleton → 𝔇,mem_singleton → 𝔒,length_append → 𝔓,getElem_mem → 𝔛,mem_append → 𝖀
open Multiset renaming prod_cons → 𝔰,mem_cons_self → 𝔱,mem_cons_of_mem → 𝔲,induction_on → 𝔳,count_cons_self → 𝔴,count_cons_of_ne → 𝔵
open Nat renaming minFac → 𝒦,pow_le_pow_right → 𝒯,factorial → 𝒸,dvd_mod_iff → 𝒿,totient_prime → 𝓏,cast_prod → 𝓔,le_self_pow → 𝓨,ceil → 𝓭,pow_le_pow_left → 𝓰,le_of_dvd → 𝓱,mod_lt → 𝓳,coprime_primes → 𝓴,not_dvd_of_pos_of_lt → 𝔁,Prime → 𝔃,succ_pos → 𝔅,mul_le_mul_left → 𝔐,lt_two_pow_self → 𝔑,pos_of_ne_zero → 𝔘,prime_two → 𝔧,cast_mul → 𝔨,le_ceil → 𝔫
open Nat.Coprime renaming prod_right → 𝓺,prod_left → 𝓻
open Polynomial renaming natDegree_cyclotomic → 𝓮,nextCoeff_of_natDegree_pos → 𝔬,finsetSum_coeff → 𝔭,cyclotomic_prime → 𝔮,coeff_X_pow → 𝔯
open Real renaming exp → 𝒢,log → 𝒥,add_one_le_exp → 𝒲,sum_le_exp_of_nonneg → 𝒻,log_le_log → 𝒽,exp_pos → 𝒾,log_le_sub_one_of_pos → 𝓆,log_exp → 𝓈,log_mul → 𝓎,exp_le_exp → 𝓖,log_pow → 𝓗,log_le_iff_le_exp → 𝓦,exp_nat_mul → 𝓹,sqrt → 𝔀,one_le_exp → 𝔟,log_nonneg → 𝔡,exp_sum → 𝔥,exp_add → 𝔦,sqrt_sq → 𝕷,sqrt_pos → 𝕸,sqrt_le_sqrt → 𝕹,mul_self_sqrt → 𝕺,log_sqrt → 𝕻,log_inv → 𝕼,log_div → 𝕽,exp_neg → 𝕾,exp_log → 𝕿
open Ring.DimensionLEOne renaming maximalOfPrime → 𝒴
open Set renaming univ → 𝓬,ncard_coe_finset → 𝔊,PairwiseDisjoint → 𝔍
open ZMod renaming val_natCast_of_lt → 𝒷,natCast_mod → 𝓉,val → 𝔤,val_lt → 𝕴,natCast_zmod_val → 𝕵,chineseRemainder → 𝕶


/-!
# Proof of Erdos696.erdos_696.R2.H2

Unconditional elementary lower bound on the prime-chain function `h(n)` along a subsequence:
for arbitrarily large `x`, at most `3/4` of `n < x` satisfy `4 * h n < Real.iteratedLog n`.

Method (zero analytic number theory, zero Dirichlet L-functions):
1. For any prime `q`, work in `K = CyclotomicField q ℚ` with ring of integers `𝓞 K`
   and integral power basis `1, ζ, ..., ζ^(q-2)` (`d = q - 1`).
2. For each `M = 6^j` (`j ≥ d`), elements `x = c_0 + ∑_{i ≥ 1} c_i ζ^i` with `c_0 ∈ [M, 2M)`
   and `0 ≤ c_i < M / (2d)` satisfy `M/2 ≤ ‖σ x‖ ≤ 5M/2` at every embedding `σ : K →ₐ[ℚ] ℂ`,
   hence `(M/2)^d ≤ absNorm (span {x}) ≤ (5M/2)^d`. Any unit `u` relating two elements in
   the box satisfies `‖σ u‖ ≤ 5` for all `σ`; applying `Algebra.trace ℚ K (u * (ζ^(q-k) - ζ)) = q * b_k`
   forces `|b_k| ≤ 9`, giving at most `19^d` elements per principal ideal.
3. Summing over `J` disjoint bands gives `∑_{absNorm I ≤ Y} 1 / absNorm I ≥ J / (190 d)^d`.
   Comparing with the finite Euler product over prime ideals of norm `≤ Y` -- where primes above
   `p ≠ q` with `p ≢ 1 [MOD q]` have norm `≥ p^2` (via `IsPrimitiveRoot.idealQuotient_mk`) --
   yields `∑_{p ≤ Y, p ≡ 1 [MOD q]} 1 / p ≥ (log J - 1) / (2 d) - log (380 d)`.
4. Iterating cutoffs `L_{j+1} ≤ exp(exp(exp(L_j)))` and taking `x_k = ∏_{j < k} ∏_{p ∈ (L_j, L_{j+1}]} p`,
   exact Chinese Remainder Theorem independence across disjoint prime intervals gives a valid
   prime chain of length `k` for at least `1 - ∑_{j < k} exp(-(j+4)) > 7/8` of `n < x_k`,
   while `Real.iteratedLog x_k ≤ 3 * k + 5 ≤ 4 * k` for `k ≥ 5`.

Credit: @Narden91
-/

namespace OMA.Erdos696R2H2

open Filter Set Real Erdos696 NumberField Polynomial
open scoped Classical NumberField IntermediateField

/-! ### Section 1: Elementary real, harmonic, and iteratedLog bounds -/

private noncomputable def tower : ℕ → ℝ
  | 0 => 1
  | k + 1 => 𝒢        (tower k)

private lemma tower_pos (k : ℕ) : 0 < tower k := by
  induction k with
  | zero => simp [tower]
  | succ k _ => exact 𝒾            _

private lemma tower_lt_succ (k : ℕ) : tower k < tower (k + 1) := by
  have h := 𝒲                   (tower k)
  linarith [show tower (k + 1) = 𝒢        (tower k) from rfl]

private lemma tower_strictMono : StrictMono tower :=
  strictMono_nat_of_lt_succ tower_lt_succ

private lemma nat_lt_tower (k : ℕ) : (k : ℝ) < tower k := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    have h := 𝒲                   (tower k)
    push_cast
    linarith [show tower (k + 1) = 𝒢        (tower k) from rfl]

private lemma le_tower_of_log_iter_le_one :
    ∀ (k : ℕ) (x : ℝ), 𝒥       ^[k] x ≤ 1 → x ≤ tower k := by
  intro k
  induction k with
  | zero => intro x hx; simpa [tower] using hx
  | succ k ih =>
    intro x hx
    rw [𝓸                          ] at hx
    have hlog : 𝒥        x ≤ tower k := ih (𝒥        x) hx
    by_cases hx0 : x ≤ 0
    · exact hx0.trans (tower_pos (k + 1)).le
    · push Not at hx0
      have := 𝓖.mpr               hlog
      rwa [𝕿            hx0] at this

private lemma exists_log_iter_le_one_of_le_tower :
    ∀ (k : ℕ) (x : ℝ), x ≤ tower k → ∃ m ≤ k, 𝒥       ^[m] x ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact ⟨0, le_rfl, by simpa [tower] using hx⟩
  | succ k ih =>
    intro x hx
    by_cases hx1 : x ≤ 1
    · exact ⟨0, Nat.zero_le _, by simpa using hx1⟩
    · push Not at hx1
      have hpos : 0 < x := zero_lt_one.trans hx1
      have hlog : 𝒥        x ≤ tower k := by
        have := 𝒽               hpos hx
        rwa [show tower (k + 1) = 𝒢        (tower k) from rfl, 𝓈           ] at this
      obtain ⟨m, hmk, hm⟩ := ih (𝒥        x) hlog
      refine ⟨m + 1, Nat.succ_le_succ hmk, ?_⟩
      rwa [𝓸                          ]

private lemma exists_log_iter_le_one (x : ℝ) : ∃ m : ℕ, 𝒥       ^[m] x ≤ 1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt x
  obtain ⟨m, -, hm⟩ := exists_log_iter_le_one_of_le_tower k x (hk.le.trans (nat_lt_tower k).le)
  exact ⟨m, hm⟩

private lemma iteratedLog_le_of_le_tower {k : ℕ} {x : ℝ} (hx : x ≤ tower k) :
    Real.iteratedLog x ≤ k := by
  obtain ⟨m, hmk, hm⟩ := exists_log_iter_le_one_of_le_tower k x hx
  exact (Nat.sInf_le hm).trans hmk

private lemma le_tower_iteratedLog (x : ℝ) : x ≤ tower (Real.iteratedLog x) := by
  have hmem : 𝒥       ^[Real.iteratedLog x] x ≤ 1 := Nat.sInf_mem (exists_log_iter_le_one x)
  exact le_tower_of_log_iter_le_one (Real.iteratedLog x) x hmem

private lemma iteratedLog_mono {x y : ℝ} (hxy : x ≤ y) :
    Real.iteratedLog x ≤ Real.iteratedLog y :=
  iteratedLog_le_of_le_tower (hxy.trans (le_tower_iteratedLog y))

private lemma iteratedLog_exp_le (x : ℝ) :
    Real.iteratedLog (𝒢        x) ≤ Real.iteratedLog x + 1 := by
  have hx : x ≤ tower (Real.iteratedLog x) := le_tower_iteratedLog x
  have hexp : 𝒢        x ≤ tower (Real.iteratedLog x + 1) := 𝓖.mpr               hx
  exact iteratedLog_le_of_le_tower hexp

private lemma hundred_le_tower_three : (100 : ℝ) ≤ tower 3 := by
  have h1 : (2 : ℝ) ≤ 𝒢        1 := by linarith [𝒲                   (1 : ℝ)]
  have h2 : (5 : ℝ) ≤ tower 2 := by
    have hs := 𝒻                         (show (0 : ℝ) ≤ 2 by norm_num) 4
    have hsum : ∑ i ∈ 𝒞            4, (2 : ℝ) ^ i / (𝒸             i : ℝ) = 19 / 3 := by
      simp [𝒹                    , 𝒸            ]
      norm_num
    have he2 : (5 : ℝ) ≤ 𝒢        2 := by linarith
    exact he2.trans (𝓖.mpr               h1)
  have h3 : (100 : ℝ) ≤ 𝒢        5 := by
    have hs7 := 𝒻                         (show (0 : ℝ) ≤ 5 by norm_num) 7
    have hsum7 : (100 : ℝ) ≤ ∑ i ∈ 𝒞            7, (5 : ℝ) ^ i / (𝒸             i : ℝ) := by
      simp [𝒹                    , 𝒸            ]
      norm_num
    linarith
  exact h3.trans (𝓖.mpr               h2)

private lemma harmonic_le_one_add_log :
    ∀ n : ℕ, 1 ≤ n → ∑ k ∈ 𝒩          1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + 𝒥        (n : ℝ) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hk1 : 1 ≤ k + 1 := 𝔅            k
      have hIcc : 𝒩          1 (k + 2) = insert (k + 2) (𝒩          1 (k + 1)) := by
        ext j
        simp only [𝒰             , 𝓍                ]
        omega
      have hnot : (k + 2) ∉ 𝒩          1 (k + 1) := by simp
      rw [hIcc, 𝕍                 hnot]
      have hih := ih hk1
      have hpos1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      have hlog_step : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤
          𝒥        ((k + 2 : ℕ) : ℝ) - 𝒥        ((k + 1 : ℕ) : ℝ) := by
        have hsub : 𝒥        ((k + 1 : ℕ) : ℝ) - 𝒥        ((k + 2 : ℕ) : ℝ) =
            𝒥        (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) :=
          (𝕽            hpos1.ne' hpos2.ne').symm
        have hle := 𝓆                          (div_pos hpos1 hpos2)
        have hdiff : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 =
            -((1 : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        linarith
      linarith

private lemma inv_one_sub_le_exp_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ 𝒢        (2 * t) := by
  have hpos : 0 < 1 - t := by linarith
  have hexp : 1 + 2 * t ≤ 𝒢        (2 * t) := by linarith [𝒲                   (2 * t)]
  have hprod : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have hprod2 : 1 ≤ (1 - t) * 𝒢        (2 * t) :=
    hprod.trans (mul_le_mul_of_nonneg_left hexp hpos.le)
  rw [inv_le_iff_one_le_mul₀ hpos]
  linarith [hprod2]

private lemma prod_inv_one_sub_sq_eq (N : ℕ) (hN : 1 ≤ N) :
    ∏ m ∈ 𝒩          2 N, (1 - (1 : ℝ) / (m : ℝ) ^ 2)⁻¹ =
      2 * (N : ℝ) / ((N : ℝ) + 1) := by
  induction N with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp
      norm_num
    | succ m =>
      have hm1 : 1 ≤ m + 1 := 𝔅            m
      have hIcc : 𝒩          2 (m + 2) = insert (m + 2) (𝒩          2 (m + 1)) := by
        ext j
        simp only [𝒰             , 𝓍                ]
        omega
      have hnot : (m + 2) ∉ 𝒩          2 (m + 1) := by simp
      rw [hIcc, 𝓘                  hnot, ih hm1]
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hm3_pos : (0 : ℝ) < (m : ℝ) + 3 := by positivity
      push_cast
      have hden : 1 - (1 : ℝ) / ((m : ℝ) + 2) ^ 2 =
          (((m : ℝ) + 1) * ((m : ℝ) + 3)) / ((m : ℝ) + 2) ^ 2 := by
        field_simp
        ring
      rw [hden, inv_div]
      field_simp
      ring

private lemma prod_inv_one_sub_sq_le_two (N : ℕ) :
    ∏ m ∈ 𝒩          2 N, (1 - (1 : ℝ) / (m : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · rw [prod_inv_one_sub_sq_eq N hpos]
    have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hden]
    linarith

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ 𝒞            n, r ^ k ≤ (1 - r)⁻¹ := by
  have hpos : 0 < 1 - r := by linarith
  have hmul : (∑ k ∈ 𝒞            n, r ^ k) * (1 - r) = 1 - r ^ n := by
    have := geom_sum_mul_neg r n
    linarith
  have hle : (∑ k ∈ 𝒞            n, r ^ k) * (1 - r) ≤ 1 := by
    rw [hmul]
    have : 0 ≤ r ^ n := pow_nonneg hr0 n
    linarith
  rw [← one_div, le_div_iff₀ hpos]
  exact hle

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] [DecidablePred (fun x => ¬ p x)] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← 𝕪                             (𝕩.mpr                      fun _ _ hp hnp => hnp hp)]
  congr 1
  ext x
  simp only [𝓠               , 𝒜                ]
  tauto

private lemma prod_one_sub_le_exp_neg_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ 1) :
    ∏ a ∈ s, (1 - f a) ≤ 𝒢        (- ∑ a ∈ s, f a) := by
  have h1 : ∏ a ∈ s, (1 - f a) ≤ ∏ a ∈ s, 𝒢        (- f a) := by
    refine 𝒱                   (fun a ha => by linarith [(hf a ha).2]) (fun a _ => ?_)
    linarith [𝒲                   (- f a)]
  have h2 : ∏ a ∈ s, 𝒢        (- f a) = 𝒢        (- ∑ a ∈ s, f a) := by
    rw [← 𝔥           , 𝕆                     ]
  exact h1.trans_eq h2

private lemma multiset_prod_eq_finset_prod {α : Type*} [CommMonoid α] [DecidableEq α]
    (s : Finset α) (m : Multiset α) (hm : ∀ a ∈ m, a ∈ s) :
    m.prod = ∏ a ∈ s, a ^ (m.count a) := by
  induction m using 𝔳                     with
  | empty => simp
  | cons x m ih =>
    have hxs : x ∈ s := hm x (𝔱                      x m)
    have hm' : ∀ a ∈ m, a ∈ s := fun a ha => hm a (𝔲                        ha)
    have h1 : ∏ a ∈ s, a ^ (m.count a) =
        x ^ (m.count x) * ∏ a ∈ s.erase x, a ^ (m.count a) :=
      (𝓐                     s (fun a => a ^ (m.count a)) hxs).symm
    have h2 : ∏ a ∈ s, a ^ ((x ::ₘ m).count a) =
        x ^ ((x ::ₘ m).count x) * ∏ a ∈ s.erase x, a ^ ((x ::ₘ m).count a) :=
      (𝓐                     s (fun a => a ^ ((x ::ₘ m).count a)) hxs).symm
    rw [𝔰                 , ih hm', h1, h2, 𝔴                       , pow_succ', ← mul_assoc]
    congr 1
    refine 𝓌                 rfl fun a ha => ?_
    have hne : a ≠ x := (𝒶.mp                ha).1
    rw [𝔵                         hne]

/-! ### Section 2: Cyclotomic box-counting lower bound on primes `p ≡ 1 [MOD q]` -/

private lemma ideal_associated_iff_eq {S : Type*} [CommRing S] {I J : Ideal S} :
    Associated I J ↔ I = J := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : (u : Ideal S) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
    rw [hu, Ideal.mul_top]
  · rintro rfl
    exact Associated.refl I

private lemma finset_prod_dvd_of_pairwise_coprime {S : Type*} [CommRing S] [DecidableEq S]
    (s : Finset (Ideal S)) (J : Ideal S)
    (hdvd : ∀ P ∈ s, P ∣ J)
    (hcop : ∀ P ∈ s, ∀ Q ∈ s, P ≠ Q → IsCoprime P Q) :
    ∏ P ∈ s, P ∣ J := by
  induction s using 𝔈                   with
  | empty =>
    simp [Ideal.one_eq_top]
  | insert P s hP ih =>
    rw [𝓘                  hP]
    have hP_dvd : P ∣ J := hdvd P (𝓥                      P s)
    have hs_dvd : ∏ Q ∈ s, Q ∣ J := ih
      (fun Q hQ => hdvd Q (𝓀                        hQ))
      (fun Q₁ hQ₁ Q₂ hQ₂ hne =>
        hcop Q₁ (𝓀                        hQ₁) Q₂ (𝓀                        hQ₂) hne)
    have hcop_prod : IsCoprime P (∏ Q ∈ s, Q) :=
      IsCoprime.prod_right fun Q hQ =>
        hcop P (𝓥                      P s) Q (𝓀                        hQ)
          (fun heq => hP (heq ▸ hQ))
    exact hcop_prod.mul_dvd hP_dvd hs_dvd

private lemma cyc_lower_sum_bound (q : ℕ) [hqFact : Fact q.Prime] [NeZero q]
    (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {q} ℚ K]
    (J : ℕ) :
    let d := q - 1
    let Y := (3 * 6 ^ (d + J)) ^ d
    (J : ℝ) * (1 / (190 * (d : ℝ))) ^ d ≤
      ∑ I ∈ (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) Y).toFinset.filter (fun I => I ≠ ⊥),
        (1 : ℝ) / (Ideal.absNorm I : ℝ) := by
  intro d Y
  have hq : q.Prime := hqFact.out
  have hq2 : 2 ≤ q := hq.two_le
  have hd1 : 1 ≤ d := by omega
  have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have : IsCyclotomicExtension {q ^ 1} ℚ K := by rw [pow_one]; infer_instance
  let ζ : K := IsCyclotomicExtension.zeta q ℚ K
  have hζ : IsPrimitiveRoot ζ q := IsCyclotomicExtension.zeta_spec q ℚ K
  have hζ1 : IsPrimitiveRoot ζ (q ^ 1) := by simp only [pow_one]; exact hζ
  let pb : PowerBasis ℤ (𝓞 K) := hζ1.integralPowerBasisOfPrimePow
  have hpb_dim : pb.dim = d := by
    simp [pb, d, 𝓏                 hq]
  have hpb_gen_coe : ((pb.gen : 𝓞 K) : K) = ζ := by
    have h1 := hζ1.integralPowerBasisOfPrimePow_gen
    change ((hζ1.integralPowerBasisOfPrimePow.gen : 𝓞 K) : K) = ζ
    rw [h1]
    rfl
  have hfinrank_K : Module.finrank ℚ K = d := by
    rw [IsCyclotomicExtension.Rat.finrank q K, 𝓏                 hq]
  have hcard_emb : 𝓽            (K →ₐ[ℚ] ℂ) = d := by
    rw [AlgHom.card ℚ K ℂ, hfinrank_K]
  -- Step 1: Norm of embeddings of roots of unity
  have hnorm_zeta (σ : K →ₐ[ℚ] ℂ) (m : ℕ) : ‖σ (ζ ^ m)‖ = 1 := by
    have hpow : ‖σ (ζ ^ m)‖ ^ q = 1 := by
      rw [← norm_pow, ← map_pow, ← pow_mul, mul_comm m q, pow_mul, hζ.pow_eq_one, one_pow,
          map_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq.ne_zero).mp hpow
  -- Step 2: Trace of ζ^m
  have htrace_zeta (m : ℕ) : 𝓙             ℚ K (ζ ^ m) = if q ∣ m then (d : ℚ) else -1 := by
    split_ifs with hdvd
    · have h1 : ζ ^ m = 1 := (hζ.pow_eq_one_iff_dvd m).mpr hdvd
      rw [h1, show (1 : K) = algebraMap ℚ K 1 from (map_one _).symm,
          𝕀                       , hfinrank_K]
      simp
    · have hcop : Nat.Coprime m q := Nat.coprime_comm.mp (hq.coprime_iff_not_dvd.mpr hdvd)
      have hζm : IsPrimitiveRoot (ζ ^ m) q := hζ.pow_of_coprime m hcop
      have hmin : minpoly ℚ (ζ ^ m) = Polynomial.cyclotomic q ℚ :=
        (hζm.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hq.pos)).symm
      have hint : IsIntegral ℚ (ζ ^ m) := IsIntegral.of_finite ℚ (ζ ^ m)
      have hdeg : (minpoly ℚ (ζ ^ m)).natDegree = d := by
        rw [hmin, 𝓮                              , 𝓏                 hq]
      have hfr1 : Module.finrank ℚ ℚ⟮ζ ^ m⟯ = d := by
        rw [IntermediateField.adjoin.finrank hint, hdeg]
      have hfr_mul : Module.finrank ℚ ℚ⟮ζ ^ m⟯ * Module.finrank ℚ⟮ζ ^ m⟯ K = Module.finrank ℚ K :=
        Module.finrank_mul_finrank ℚ ℚ⟮ζ ^ m⟯ K
      have hfr2 : Module.finrank ℚ⟮ζ ^ m⟯ K = 1 := by
        rw [hfr1, hfinrank_K] at hfr_mul
        have : d * (Module.finrank ℚ⟮ζ ^ m⟯ K) = d * 1 := by omega
        exact Nat.eq_of_mul_eq_mul_left hd1 this
      have hnext : (Polynomial.cyclotomic q ℚ).nextCoeff = 1 := by
        have hnd : (Polynomial.cyclotomic q ℚ).natDegree = d := by
          rw [𝓮                              , 𝓏                 hq]
        rw [𝔬                                     (by omega), hnd,
            𝔮                           ℚ q, 𝔭                         ]
        have hlt : d - 1 < q := by omega
        simp [𝔯                     , hlt]
      rw [trace_eq_finrank_mul_minpoly_nextCoeff, hfr2, hmin, hnext]
      norm_num
  -- Step 3: Coordinate bound for algebraic integers with all conjugates ≤ 5
  have hcoeff_bound (u : 𝓞 K) (hu : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (u : K)‖ ≤ 5) (k : Fin pb.dim) :
      |pb.basis.repr u k| ≤ 9 := by
    let b : Fin pb.dim → ℤ := fun j => pb.basis.repr u j
    have hu_eq : u = ∑ j : Fin pb.dim, b j • pb.gen ^ (j : ℕ) := by
      have := (pb.basis.sum_repr u).symm
      simpa [b, pb.coe_basis] using this
    have hu_K : (u : K) = ∑ j : Fin pb.dim, ((b j : ℤ) : ℚ) • ζ ^ (j : ℕ) := by
      have h := congr_arg (algebraMap (𝓞 K) K) hu_eq
      simp only [map_sum, zsmul_eq_mul] at h
      simpa [RingOfIntegers.coe_eq_algebraMap, hpb_gen_coe, 𝓛               ] using h
    let w : K := ζ ^ (q - (k : ℕ)) - ζ
    have htrace_eq : 𝓙             ℚ K ((u : K) * w) = (q : ℚ) * (b k : ℚ) := by
      rw [hu_K, 𝕊             , map_sum]
      have hterm (j : Fin pb.dim) :
          𝓙             ℚ K ((((b j : ℤ) : ℚ) • ζ ^ (j : ℕ)) * w) =
            if j = k then (q : ℚ) * (b j : ℚ) else 0 := by
        rw [smul_mul_assoc, LinearMap.map_smul, smul_eq_mul]
        have hmul : ζ ^ (j : ℕ) * w = ζ ^ (q - (k : ℕ) + (j : ℕ)) - ζ ^ ((j : ℕ) + 1) := by
          simp only [w, mul_sub, ← pow_add, pow_succ]
          congr 1
          rw [add_comm]
        rw [hmul, map_sub, htrace_zeta, htrace_zeta]
        have hndvd_j1 : ¬ q ∣ ((j : ℕ) + 1) := by
          have hj1 : 1 ≤ (j : ℕ) + 1 := 𝔅            _
          have hj2 : (j : ℕ) + 1 < q := by omega
          exact 𝔁                        hj1 hj2
        have hdvd_iff : q ∣ (q - (k : ℕ) + (j : ℕ)) ↔ j = k := by
          have hklt : (k : ℕ) < d := by omega
          have hjlt : (j : ℕ) < d := by omega
          constructor
          · intro hdiv
            obtain ⟨t, ht⟩ := hdiv
            cases t with
            | zero => omega
            | succ t' =>
              cases t' with
              | zero =>
                have hval : (j : ℕ) = (k : ℕ) := by omega
                exact Fin.ext hval
              | succ t'' =>
                have h2q : q * 2 ≤ q * (t'' + 1 + 1) := 𝔐                   q (by omega)
                omega
          · rintro rfl
            have : q - (j : ℕ) + (j : ℕ) = q := by omega
            rw [this]
        rw [if_neg hndvd_j1]
        by_cases hjk : j = k
        · rw [if_pos (hdvd_iff.mpr hjk), if_pos hjk]
          have hdq : (d : ℚ) - (-1 : ℚ) = (q : ℚ) := by
            have : (d : ℚ) + 1 = (q : ℚ) := by exact_mod_cast (show d + 1 = q by omega)
            linarith
          rw [hdq, mul_comm]
        · rw [if_neg (mt hdvd_iff.mp hjk), if_neg hjk]
          ring
      simp_rw [hterm]
      simp
    have hnorm_trace : ‖(algebraMap ℚ ℂ (𝓙             ℚ K ((u : K) * w)))‖ ≤ 10 * (d : ℝ) := by
      rw [trace_eq_sum_embeddings (K := ℚ) (L := K) (E := ℂ)]
      calc
        ‖∑ σ : K →ₐ[ℚ] ℂ, σ ((u : K) * w)‖
            ≤ ∑ σ : K →ₐ[ℚ] ℂ, ‖σ ((u : K) * w)‖ := norm_sum_le _ _
        _ ≤ ∑ _σ : K →ₐ[ℚ] ℂ, (10 : ℝ) := by
            refine 𝓁                 fun σ _ => ?_
            rw [map_mul, norm_mul]
            have hw : ‖σ w‖ ≤ 2 := by
              have h1 : σ w = σ (ζ ^ (q - (k : ℕ))) - σ (ζ ^ 1) := by
                simp [w]
              rw [h1]
              calc
                ‖σ (ζ ^ (q - (k : ℕ))) - σ (ζ ^ 1)‖
                    ≤ ‖σ (ζ ^ (q - (k : ℕ)))‖ + ‖σ (ζ ^ 1)‖ := norm_sub_le _ _
                _ = 1 + 1 := by rw [hnorm_zeta, hnorm_zeta]
                _ = 2 := by norm_num
            have hu5 : ‖σ (u : K)‖ ≤ 5 := hu σ
            nlinarith [norm_nonneg (σ (u : K)), norm_nonneg (σ w)]
        _ = 10 * (d : ℝ) := by
            rw [𝓜               , 𝓒               , hcard_emb, nsmul_eq_mul]
            ring
    have hnorm_lhs : ‖(algebraMap ℚ ℂ (𝓙             ℚ K ((u : K) * w)))‖ =
        (q : ℝ) * |(b k : ℝ)| := by
      rw [htrace_eq, map_mul, map_natCast, map_intCast, norm_mul, 𝔾                   ,
          𝓓                   ]
    rw [hnorm_lhs] at hnorm_trace
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
    have hlt10 : |(b k : ℝ)| < 10 := by
      have hdq : (d : ℝ) < (q : ℝ) := by exact_mod_cast (show d < q by omega)
      nlinarith
    have hlt10_int : |b k| < 10 := by exact_mod_cast hlt10
    change |b k| ≤ 9
    omega
  -- Step 4: Ideal absNorm equals product of embedding norms
  have habs_eq (x : 𝓞 K) :
      ((Ideal.absNorm (Ideal.span ({x} : Set (𝓞 K))) : ℕ) : ℝ) =
        ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (x : K)‖ := by
    rw [Ideal.absNorm_span_singleton]
    have h1 : (((𝔣            ℤ x).natAbs : ℕ) : ℝ) =
        ‖(algebraMap ℚ ℂ (𝔣            ℚ (x : K)))‖ := by
      rw [← 𝕂                    x, map_intCast, 𝓓                   ,
          ← 𝔢               , Int.natCast_natAbs, Int.cast_abs]
    rw [h1, 𝕁                               (K := ℚ) (L := K) (E := ℂ), norm_prod]
  -- Step 5: Box construction for M ≥ 4 * d
  have hband_bound (M : ℕ) (hM : 4 * d ≤ M) :
      let boxCoords : Finset (Fin pb.dim → ℤ) :=
        𝓵                fun i : Fin pb.dim =>
          if (i : ℕ) = 0 then 𝓃          (M : ℤ) (2 * (M : ℤ))
          else 𝓃          (0 : ℤ) ((M / (2 * d) : ℕ) : ℤ)
      let mkElem : (Fin pb.dim → ℤ) → 𝓞 K := fun c => pb.basis.equivFun.symm c
      let bandIdeals : Finset (Ideal (𝓞 K)) :=
        boxCoords.image fun c => Ideal.span ({mkElem c} : Set (𝓞 K))
      (∀ I ∈ bandIdeals,
        I ≠ ⊥ ∧
        ((M : ℝ) / 2) ^ d ≤ (Ideal.absNorm I : ℝ) ∧
        (Ideal.absNorm I : ℝ) ≤ (5 * (M : ℝ) / 2) ^ d) ∧
      (1 / (190 * (d : ℝ))) ^ d ≤ ∑ I ∈ bandIdeals, (1 : ℝ) / (Ideal.absNorm I : ℝ) := by
    intro boxCoords mkElem bandIdeals
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hzero_lt : 0 < pb.dim := by omega
    let i0 : Fin pb.dim := ⟨0, hzero_lt⟩
    have hmk_coe (c : Fin pb.dim → ℤ) :
        ((mkElem c : 𝓞 K) : K) = ∑ i : Fin pb.dim, ((c i : ℤ) : ℚ) • ζ ^ (i : ℕ) := by
      have h1 : mkElem c = ∑ i : Fin pb.dim, c i • pb.gen ^ (i : ℕ) := by
        simp [mkElem, Module.Basis.equivFun_symm_apply, pb.coe_basis]
      have h2 := congr_arg (algebraMap (𝓞 K) K) h1
      simp only [map_sum, zsmul_eq_mul] at h2
      simpa [RingOfIntegers.coe_eq_algebraMap, hpb_gen_coe, 𝓛               ] using h2
    have hbox_emb (c : Fin pb.dim → ℤ) (hc : c ∈ boxCoords) (σ : K →ₐ[ℚ] ℂ) :
        (M : ℝ) / 2 ≤ ‖σ ((mkElem c : 𝓞 K) : K)‖ ∧
        ‖σ ((mkElem c : 𝓞 K) : K)‖ ≤ 5 * (M : ℝ) / 2 := by
      have hmem := 𝔂.mp                    hc
      have hc0 : (M : ℤ) ≤ c i0 ∧ c i0 < 2 * (M : ℤ) := by
        simpa [i0] using 𝓋.mp              (hmem i0)
      have hci (i : Fin pb.dim) (hi : i ≠ i0) :
          0 ≤ c i ∧ c i < ((M / (2 * d) : ℕ) : ℤ) := by
        have hne : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        have := hmem i
        rw [if_neg hne] at this
        exact 𝓋.mp              this
      have hsig : σ ((mkElem c : 𝓞 K) : K) =
          (c i0 : ℂ) + ∑ i ∈ 𝓧.erase           i0, (c i : ℂ) * σ (ζ ^ (i : ℕ)) := by
        rw [hmk_coe, map_sum, ← 𝕲                    _ _ (𝔚               i0)]
        congr 1
        · simp [i0, 𝓛               ]
        · refine 𝓷                rfl fun i _ => ?_
          simp [𝓛               ]
      let R : ℂ := ∑ i ∈ 𝓧.erase           i0, (c i : ℂ) * σ (ζ ^ (i : ℕ))
      have hR_le : ‖R‖ ≤ (M : ℝ) / 2 := by
        calc
          ‖R‖ ≤ ∑ i ∈ 𝓧.erase           i0, ‖(c i : ℂ) * σ (ζ ^ (i : ℕ))‖ := norm_sum_le _ _
          _ ≤ ∑ _i ∈ 𝓧.erase           i0, (M : ℝ) / (2 * (d : ℝ)) := by
              refine 𝓁                 fun i hi => ?_
              have hne : i ≠ i0 := (𝒶.mp                hi).1
              obtain ⟨h0, hlt⟩ := hci i hne
              rw [norm_mul, hnorm_zeta, mul_one, 𝓓                   , abs_of_nonneg (by exact_mod_cast h0)]
              have hle_div : (c i : ℝ) ≤ ((M / (2 * d) : ℕ) : ℝ) := by
                rw [← 𝔢               ]
                exact Int.cast_le.mpr hlt.le
              have hdiv_le : ((M / (2 * d) : ℕ) : ℝ) ≤ (M : ℝ) / (2 * (d : ℝ)) := by
                have hnat : (M / (2 * d)) * (2 * d) ≤ M := Nat.div_mul_le_self M (2 * d)
                have hreal : ((M / (2 * d) : ℕ) : ℝ) * (2 * (d : ℝ)) ≤ (M : ℝ) := by
                  exact_mod_cast hnat
                rw [le_div_iff₀ (by positivity)]
                exact hreal
              exact hle_div.trans hdiv_le
          _ = ((d - 1 : ℕ) : ℝ) * ((M : ℝ) / (2 * (d : ℝ))) := by
              rw [𝓜               , 𝓼                        (𝔚               i0),
                  𝓒               , 𝓶               , hpb_dim, nsmul_eq_mul]
          _ ≤ (d : ℝ) * ((M : ℝ) / (2 * (d : ℝ))) := by
              have : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
              exact mul_le_mul_of_nonneg_right this (by positivity)
          _ = (M : ℝ) / 2 := by field_simp
      have hc0_nonneg : (0 : ℝ) ≤ (c i0 : ℝ) := by
        have h0 : (0 : ℤ) ≤ c i0 := by omega
        exact_mod_cast h0
      have hc0_norm : ‖(c i0 : ℂ)‖ = (c i0 : ℝ) := by
        rw [𝓓                   , abs_of_nonneg hc0_nonneg]
      have hc0_lo : (M : ℝ) ≤ (c i0 : ℝ) := by exact_mod_cast hc0.1
      have hc0_hi : (c i0 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hc0.2.le
      rw [hsig]
      constructor
      · have htri : ‖(c i0 : ℂ)‖ - ‖R‖ ≤ ‖(c i0 : ℂ) + R‖ := by
          have := norm_sub_le ((c i0 : ℂ) + R) R
          simpa using this
        linarith
      · have htri : ‖(c i0 : ℂ) + R‖ ≤ ‖(c i0 : ℂ)‖ + ‖R‖ := norm_add_le _ _
        linarith
    have hband_props : ∀ I ∈ bandIdeals,
        I ≠ ⊥ ∧
        ((M : ℝ) / 2) ^ d ≤ (Ideal.absNorm I : ℝ) ∧
        (Ideal.absNorm I : ℝ) ≤ (5 * (M : ℝ) / 2) ^ d := by
      intro I hI
      obtain ⟨c, hc, rfl⟩ := 𝔗.mp                hI
      have hlo : ((M : ℝ) / 2) ^ d ≤ (Ideal.absNorm (Ideal.span ({mkElem c} : Set (𝓞 K))) : ℝ) := by
        rw [habs_eq]
        calc
          ((M : ℝ) / 2) ^ d = ∏ _σ : K →ₐ[ℚ] ℂ, ((M : ℝ) / 2) := by
            rw [𝓂                , 𝓒               , hcard_emb]
          _ ≤ ∏ σ : K →ₐ[ℚ] ℂ, ‖σ ((mkElem c : 𝓞 K) : K)‖ :=
            𝒱                   (fun _ _ => by positivity) fun σ _ => (hbox_emb c hc σ).1
      have hhi : (Ideal.absNorm (Ideal.span ({mkElem c} : Set (𝓞 K))) : ℝ) ≤ (5 * (M : ℝ) / 2) ^ d := by
        rw [habs_eq]
        calc
          ∏ σ : K →ₐ[ℚ] ℂ, ‖σ ((mkElem c : 𝓞 K) : K)‖
              ≤ ∏ _σ : K →ₐ[ℚ] ℂ, (5 * (M : ℝ) / 2) :=
            𝒱                   (fun _ _ => norm_nonneg _) fun σ _ => (hbox_emb c hc σ).2
          _ = (5 * (M : ℝ) / 2) ^ d := by
            rw [𝓂                , 𝓒               , hcard_emb]
      have hne_bot : Ideal.span ({mkElem c} : Set (𝓞 K)) ≠ ⊥ := by
        intro hbot
        rw [hbot, Ideal.absNorm_bot, Nat.cast_zero] at hlo
        have hpos : (0 : ℝ) < ((M : ℝ) / 2) ^ d := by positivity
        linarith
      exact ⟨hne_bot, hlo, hhi⟩
    -- Fiber cardinality bound ≤ 19^d
    have hfiber_card (I : Ideal (𝓞 K)) (hI : I ∈ bandIdeals) :
        (boxCoords.filter (fun c => Ideal.span ({mkElem c} : Set (𝓞 K)) = I)).card ≤ 19 ^ d := by
      obtain ⟨c0, hc0, rfl⟩ := 𝔗.mp                hI
      let box19 : Finset (Fin pb.dim → ℤ) :=
        𝓵                fun _ : Fin pb.dim => 𝒩          (-9 : ℤ) 9
      let fib := boxCoords.filter (fun c =>
        Ideal.span ({mkElem c} : Set (𝓞 K)) = Ideal.span ({mkElem c0} : Set (𝓞 K)))
      have hex_u (c : Fin pb.dim → ℤ) (hc : c ∈ fib) :
          ∃ u : (𝓞 K)ˣ, mkElem c = mkElem c0 * (u : 𝓞 K) := by
        have hsp := (𝒜.mp                 hc).2
        have hassoc : Associated (mkElem c0) (mkElem c) :=
          Ideal.span_singleton_eq_span_singleton.mp hsp.symm
        obtain ⟨u, hu⟩ := hassoc
        exact ⟨u, hu.symm⟩
      let φ : (Fin pb.dim → ℤ) → (Fin pb.dim → ℤ) := fun c =>
        if hc : c ∈ fib then fun k => pb.basis.repr ((hex_u c hc).choose : 𝓞 K) k else 0
      have hmaps : ∀ c ∈ fib, φ c ∈ box19 := by
        intro c hc
        simp only [φ, dif_pos hc, box19, 𝔂                   , 𝒰             ]
        intro k
        let u := (hex_u c hc).choose
        have hu_eq : mkElem c = mkElem c0 * (u : 𝓞 K) := (hex_u c hc).choose_spec
        have hu5 : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ ((u : 𝓞 K) : K)‖ ≤ 5 := by
          intro σ
          have hmul : σ ((mkElem c : 𝓞 K) : K) =
              σ ((mkElem c0 : 𝓞 K) : K) * σ ((u : 𝓞 K) : K) := by
            have := congr_arg (fun z : 𝓞 K => σ (z : K)) hu_eq
            simpa [map_mul] using this
          have hlo0 : (M : ℝ) / 2 ≤ ‖σ ((mkElem c0 : 𝓞 K) : K)‖ := (hbox_emb c0 hc0 σ).1
          have hhi1 : ‖σ ((mkElem c : 𝓞 K) : K)‖ ≤ 5 * (M : ℝ) / 2 :=
            (hbox_emb c (𝒜.mp                 hc).1 σ).2
          have hnorm_mul : ‖σ ((mkElem c : 𝓞 K) : K)‖ =
              ‖σ ((mkElem c0 : 𝓞 K) : K)‖ * ‖σ ((u : 𝓞 K) : K)‖ := by
            rw [hmul, norm_mul]
          nlinarith [norm_nonneg (σ ((u : 𝓞 K) : K))]
        have hbk := hcoeff_bound (u : 𝓞 K) hu5 k
        exact abs_le.mp hbk
      have hinj : Set.InjOn φ (fib : Set (Fin pb.dim → ℤ)) := by
        intro c1 hc1 c2 hc2 hfeq
        simp only [𝔞             ] at hc1 hc2
        simp only [φ, dif_pos hc1, dif_pos hc2] at hfeq
        have hu_eq12 : ((hex_u c1 hc1).choose : 𝓞 K) = ((hex_u c2 hc2).choose : 𝓞 K) := by
          apply pb.basis.repr.injective
          ext k
          exact congr_fun hfeq k
        have hmk_eq : mkElem c1 = mkElem c2 := by
          rw [(hex_u c1 hc1).choose_spec, (hex_u c2 hc2).choose_spec, hu_eq12]
        exact pb.basis.equivFun.symm.injective hmk_eq
      have hcard_le : fib.card ≤ box19.card := 𝕮                            φ hmaps hinj
      have hbox19_card : box19.card = 19 ^ d := by
        simp [box19, 𝓿                    , hpb_dim]
      exact hcard_le.trans_eq hbox19_card
    -- Box cardinality lower bound
    have hbox_card : ((M : ℝ) / (4 * (d : ℝ))) ^ d ≤ (boxCoords.card : ℝ) := by
      have hcard_eq : boxCoords.card =
          ∏ i : Fin pb.dim,
            (if (i : ℕ) = 0 then M else M / (2 * d)) := by
        rw [𝓿                    ]
        refine 𝓌                 rfl fun i _ => ?_
        split_ifs
        · simp [𝔩           ]; omega
        · simp only [𝔩           , sub_zero, Int.toNat_natCast]
      rw [hcard_eq, 𝓔            ]
      calc
        ((M : ℝ) / (4 * (d : ℝ))) ^ d
            = ∏ _i : Fin pb.dim, ((M : ℝ) / (4 * (d : ℝ))) := by
              rw [𝓂                , 𝓒               , 𝓶               , hpb_dim]
        _ ≤ ∏ i : Fin pb.dim, ((if (i : ℕ) = 0 then M else M / (2 * d) : ℕ) : ℝ) := by
              refine 𝒱                   (fun _ _ => by positivity) fun i _ => ?_
              split_ifs
              · have h1 : (1 : ℝ) ≤ 4 * (d : ℝ) := by linarith
                rw [div_le_iff₀ (by positivity)]
                nlinarith
              · have hq_ge1 : 1 ≤ M / (2 * d) := Nat.div_pos (by omega) (by omega)
                have hdm := Nat.div_add_mod M (2 * d)
                have hmod : M % (2 * d) < 2 * d := 𝓳          M (by omega)
                have hnat : M ≤ 4 * d * (M / (2 * d)) := by nlinarith
                have hreal : (M : ℝ) ≤ (4 * (d : ℝ)) * ((M / (2 * d) : ℕ) : ℝ) := by
                  exact_mod_cast hnat
                rw [div_le_iff₀ (by positivity)]
                linarith
    -- Combine fiber bound + box cardinality + norm upper bound
    have hcard_image : boxCoords.card ≤ bandIdeals.card * 19 ^ d := by
      have hsum : boxCoords.card =
          ∑ I ∈ bandIdeals,
            (boxCoords.filter (fun c => Ideal.span ({mkElem c} : Set (𝓞 K)) = I)).card :=
        𝕯                                 fun c hc => 𝕥                       _ hc
      rw [hsum]
      calc
        ∑ I ∈ bandIdeals,
            (boxCoords.filter (fun c => Ideal.span ({mkElem c} : Set (𝓞 K)) = I)).card
            ≤ ∑ _I ∈ bandIdeals, 19 ^ d := 𝓁                 hfiber_card
        _ = bandIdeals.card * 19 ^ d := by simp
    have hsum_ge : (1 / (190 * (d : ℝ))) ^ d ≤
        ∑ I ∈ bandIdeals, (1 : ℝ) / (Ideal.absNorm I : ℝ) := by
      have hterm (I : Ideal (𝓞 K)) (hI : I ∈ bandIdeals) :
          (1 : ℝ) / (5 * (M : ℝ) / 2) ^ d ≤ (1 : ℝ) / (Ideal.absNorm I : ℝ) := by
        obtain ⟨_, hlo, hhi⟩ := hband_props I hI
        have hpos : (0 : ℝ) < (Ideal.absNorm I : ℝ) := lt_of_lt_of_le (by positivity) hlo
        exact one_div_le_one_div_of_le hpos hhi
      have h1 : (bandIdeals.card : ℝ) * ((1 : ℝ) / (5 * (M : ℝ) / 2) ^ d) ≤
          ∑ I ∈ bandIdeals, (1 : ℝ) / (Ideal.absNorm I : ℝ) := by
        calc
          (bandIdeals.card : ℝ) * ((1 : ℝ) / (5 * (M : ℝ) / 2) ^ d)
              = ∑ _I ∈ bandIdeals, ((1 : ℝ) / (5 * (M : ℝ) / 2) ^ d) := by simp
          _ ≤ ∑ I ∈ bandIdeals, (1 : ℝ) / (Ideal.absNorm I : ℝ) := 𝓁                 hterm
      have h2 : ((M : ℝ) / (4 * (d : ℝ))) ^ d ≤ (bandIdeals.card : ℝ) * (19 : ℝ) ^ d := by
        exact hbox_card.trans (by exact_mod_cast hcard_image)
      have h3 : (1 / (190 * (d : ℝ))) ^ d ≤
          (bandIdeals.card : ℝ) * ((1 : ℝ) / (5 * (M : ℝ) / 2) ^ d) := by
        have hscale : (1 / (190 * (d : ℝ))) ^ d * (19 : ℝ) ^ d * (5 * (M : ℝ) / 2) ^ d =
            ((M : ℝ) / (4 * (d : ℝ))) ^ d := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          field_simp
          ring
        have hpos_den : (0 : ℝ) < (19 : ℝ) ^ d * (5 * (M : ℝ) / 2) ^ d := by positivity
        have hmul : (1 / (190 * (d : ℝ))) ^ d * ((19 : ℝ) ^ d * (5 * (M : ℝ) / 2) ^ d) ≤
            (bandIdeals.card : ℝ) * ((1 : ℝ) / (5 * (M : ℝ) / 2) ^ d) *
              ((19 : ℝ) ^ d * (5 * (M : ℝ) / 2) ^ d) := by
          have hlhs : (1 / (190 * (d : ℝ))) ^ d * ((19 : ℝ) ^ d * (5 * (M : ℝ) / 2) ^ d) =
              ((M : ℝ) / (4 * (d : ℝ))) ^ d := by linarith
          have hrhs : (bandIdeals.card : ℝ) * ((1 : ℝ) / (5 * (M : ℝ) / 2) ^ d) *
              ((19 : ℝ) ^ d * (5 * (M : ℝ) / 2) ^ d) =
              (bandIdeals.card : ℝ) * (19 : ℝ) ^ d := by
            have hne : (5 * (M : ℝ) / 2) ^ d ≠ 0 := by positivity
            field_simp
          linarith
        exact le_of_mul_le_mul_right hmul hpos_den
      exact h3.trans h1
    exact ⟨hband_props, hsum_ge⟩
  -- Step 6: Sum over J pairwise-disjoint bands M = 6^j (j ∈ [d, d + J - 1])
  have hfinY := Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) Y
  let allIdeals : Finset (Ideal (𝓞 K)) := hfinY.toFinset.filter (fun I => I ≠ ⊥)
  let bandOf (j : ℕ) : Finset (Ideal (𝓞 K)) :=
    (𝓵                fun i : Fin pb.dim =>
      if (i : ℕ) = 0 then 𝓃          ((6 ^ j : ℕ) : ℤ) (2 * ((6 ^ j : ℕ) : ℤ))
      else 𝓃          (0 : ℤ) (((6 ^ j) / (2 * d) : ℕ) : ℤ)).image
        fun c => Ideal.span ({pb.basis.equivFun.symm c} : Set (𝓞 K))
  have h6_ge (j : ℕ) (hj : d ≤ j) : 4 * d ≤ 6 ^ j := by
    have hpow : ∀ n : ℕ, 4 * n ≤ 6 ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [pow_succ]
        cases n with
        | zero => norm_num
        | succ m => nlinarith
    exact (hpow d).trans (𝒯                    (by norm_num) hj)
  have hband_sub (j : ℕ) (hj : j ∈ 𝓃          d (d + J)) :
      bandOf j ⊆ allIdeals := by
    obtain ⟨hj1, hj2⟩ := 𝓋.mp              hj
    intro I hI
    obtain ⟨hne, _, hhi⟩ := (hband_bound (6 ^ j) (h6_ge j hj1)).1 I hI
    refine 𝒜.mpr                 ⟨hfinY.mem_toFinset.mpr ?_, hne⟩
    have hY_ge : (5 * ((6 ^ j : ℕ) : ℝ) / 2) ^ d ≤ (Y : ℝ) := by
      have hbase : 5 * ((6 ^ j : ℕ) : ℝ) / 2 ≤ ((3 * 6 ^ (d + J) : ℕ) : ℝ) := by
        have hpow_le : (6 ^ j : ℕ) ≤ 6 ^ (d + J) := 𝒯                    (by norm_num) (by omega)
        have hreal : ((6 ^ j : ℕ) : ℝ) ≤ ((6 ^ (d + J) : ℕ) : ℝ) := by exact_mod_cast hpow_le
        have hpos6 : (0 : ℝ) ≤ (6 : ℝ) ^ j := by positivity
        push_cast at hreal ⊢
        linarith
      have hpow : (5 * ((6 ^ j : ℕ) : ℝ) / 2) ^ d ≤ ((3 * 6 ^ (d + J) : ℕ) : ℝ) ^ d :=
        pow_le_pow_left₀ (by positivity) hbase d
      simpa [Y] using hpow
    exact_mod_cast hhi.trans hY_ge
  have hband_disj : 𝔍                    (𝓃          d (d + J) : Set ℕ) bandOf := by
    intro j1 hj1 j2 hj2 hne
    dsimp only [𝔔             ]
    rw [𝓅                   ]
    intro I hI1 hI2
    have hj1' := 𝓋.mp              hj1
    have hj2' := 𝓋.mp              hj2
    have h1 := (hband_bound (6 ^ j1) (h6_ge j1 hj1'.1)).1 I hI1
    have h2 := (hband_bound (6 ^ j2) (h6_ge j2 hj2'.1)).1 I hI2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (6 ^ (j1 + 1) : ℕ) ≤ 6 ^ j2 := 𝒯                    (by norm_num) hlt
      have hreal : 6 * ((6 ^ j1 : ℕ) : ℝ) ≤ ((6 ^ j2 : ℕ) : ℝ) := by
        have : 6 * 6 ^ j1 ≤ 6 ^ j2 := by rw [← pow_succ']; exact hpow
        exact_mod_cast this
      have hlt_base : 5 * ((6 ^ j1 : ℕ) : ℝ) / 2 < ((6 ^ j2 : ℕ) : ℝ) / 2 := by
        have hpos : (0 : ℝ) < ((6 ^ j1 : ℕ) : ℝ) := by positivity
        linarith
      have hlt_pow : (5 * ((6 ^ j1 : ℕ) : ℝ) / 2) ^ d < (((6 ^ j2 : ℕ) : ℝ) / 2) ^ d :=
        pow_lt_pow_left₀ hlt_base (by positivity) (by omega)
      linarith [h1.2.2, h2.2.1]
    · have hpow : (6 ^ (j2 + 1) : ℕ) ≤ 6 ^ j1 := 𝒯                    (by norm_num) hgt
      have hreal : 6 * ((6 ^ j2 : ℕ) : ℝ) ≤ ((6 ^ j1 : ℕ) : ℝ) := by
        have : 6 * 6 ^ j2 ≤ 6 ^ j1 := by rw [← pow_succ']; exact hpow
        exact_mod_cast this
      have hlt_base : 5 * ((6 ^ j2 : ℕ) : ℝ) / 2 < ((6 ^ j1 : ℕ) : ℝ) / 2 := by
        have hpos : (0 : ℝ) < ((6 ^ j2 : ℕ) : ℝ) := by positivity
        linarith
      have hlt_pow : (5 * ((6 ^ j2 : ℕ) : ℝ) / 2) ^ d < (((6 ^ j1 : ℕ) : ℝ) / 2) ^ d :=
        pow_lt_pow_left₀ hlt_base (by positivity) (by omega)
      linarith [h2.2.2, h1.2.1]
  have hbi_sub : (𝓃          d (d + J)).biUnion bandOf ⊆ allIdeals :=
    𝕱.mpr                     hband_sub
  calc
    (J : ℝ) * (1 / (190 * (d : ℝ))) ^ d
        = ∑ _j ∈ 𝓃          d (d + J), (1 / (190 * (d : ℝ))) ^ d := by
          simp [Nat.card_Ico]
    _ ≤ ∑ j ∈ 𝓃          d (d + J), ∑ I ∈ bandOf j, (1 : ℝ) / (Ideal.absNorm I : ℝ) :=
          𝓁                 fun j hj => (hband_bound (6 ^ j) (h6_ge j (𝓋.mp              hj).1)).2
    _ = ∑ I ∈ (𝓃          d (d + J)).biUnion bandOf, (1 : ℝ) / (Ideal.absNorm I : ℝ) :=
          (𝕒                  hband_disj).symm
    _ ≤ ∑ I ∈ allIdeals, (1 : ℝ) / (Ideal.absNorm I : ℝ) :=
          𝓇                                     hbi_sub fun _ _ _ => by positivity

private lemma cyc_euler_upper_bound (q : ℕ) [hqFact : Fact q.Prime] [NeZero q]
    (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {q} ℚ K]
    (Y : ℕ) :
    let d := q - 1
    let allIdeals : Finset (Ideal (𝓞 K)) :=
      (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) Y).toFinset.filter (fun I => I ≠ ⊥)
    let P_mod1 : Finset ℕ := (𝒩          1 Y).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])
    ∑ I ∈ allIdeals, (1 : ℝ) / (Ideal.absNorm I : ℝ) ≤
      𝒢        (2 * (d : ℝ) * ∑ p ∈ P_mod1, (1 : ℝ) / (p : ℝ)) * (𝒢        1 * (2 : ℝ) ^ d) := by
  intro d allIdeals P_mod1_target
  have hq : q.Prime := hqFact.out
  have hq2 : 2 ≤ q := hq.two_le
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have : IsCyclotomicExtension {q ^ 1} ℚ K := by rw [pow_one]; infer_instance
  let ζ : K := IsCyclotomicExtension.zeta q ℚ K
  have hζ : IsPrimitiveRoot ζ q := IsCyclotomicExtension.zeta_spec q ℚ K
  have hζ1 : IsPrimitiveRoot ζ (q ^ 1) := by simp only [pow_one]; exact hζ
  let pb : PowerBasis ℤ (𝓞 K) := hζ1.integralPowerBasisOfPrimePow
  have hpb_dim : pb.dim = d := by
    simp [pb, d, 𝓏                 hq]
  have hpb_gen_coe : ((pb.gen : 𝓞 K) : K) = ζ := by
    have h1 := hζ1.integralPowerBasisOfPrimePow_gen
    change ((hζ1.integralPowerBasisOfPrimePow.gen : 𝓞 K) : K) = ζ
    rw [h1]
    rfl
  have hζ₀ : IsPrimitiveRoot pb.gen q :=
    IsPrimitiveRoot.of_map_of_injective (by simpa [hpb_gen_coe] using hζ) RingOfIntegers.coe_injective
  have hfinrank_O : Module.finrank ℤ (𝓞 K) = d := by
    rw [Module.finrank_eq_card_basis pb.basis, 𝓶               , hpb_dim]
  have hfinY := Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) Y
  -- Step 7: Finite Euler product upper bound
  let allPrimes : Finset (Ideal (𝓞 K)) := allIdeals.filter Prime
  have hP_norm_ge2 (P : Ideal (𝓞 K)) (hP : P ∈ allPrimes) : 2 ≤ Ideal.absNorm P := by
    obtain ⟨hmem, hpr⟩ := 𝒜.mp                 hP
    have hne_bot : P ≠ ⊥ := (𝒜.mp                 hmem).2
    have hne_top : P ≠ ⊤ := fun ht => hpr.not_isUnit (Ideal.isUnit_iff.mpr ht)
    have hne0 : Ideal.absNorm P ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hne_bot
    have hne1 : Ideal.absNorm P ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp hne_top
    omega
  have heuler_upper : ∑ I ∈ allIdeals, (1 : ℝ) / (Ideal.absNorm I : ℝ) ≤
      ∏ P ∈ allPrimes, (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹ := by
    have hfac_mem (I : Ideal (𝓞 K)) (hI : I ∈ allIdeals)
        (P : Ideal (𝓞 K)) (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) :
        P ∈ allPrimes := by
      have hI_ne : I ≠ ⊥ := (𝒜.mp                 hI).2
      have hI_le : Ideal.absNorm I ≤ Y := hfinY.mem_toFinset.mp (𝒜.mp                 hI).1
      have hP_pr : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
      have hP_dvd : P ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
      have hP_norm_dvd : Ideal.absNorm P ∣ Ideal.absNorm I := map_dvd Ideal.absNorm hP_dvd
      have hI_pos : 0 < Ideal.absNorm I :=
        𝔘                  (mt Ideal.absNorm_eq_zero_iff.mp hI_ne)
      have hP_le : Ideal.absNorm P ≤ Y := (𝓱             hI_pos hP_norm_dvd).trans hI_le
      refine 𝒜.mpr                 ⟨𝒜.mpr                 ⟨hfinY.mem_toFinset.mpr hP_le,
        hP_pr.ne_zero⟩, hP_pr⟩
    have hI_prod (I : Ideal (𝓞 K)) (hI : I ∈ allIdeals) :
        I = ∏ P ∈ allPrimes, P ^ ((UniqueFactorizationMonoid.normalizedFactors I).count P) := by
      have hI_ne : I ≠ ⊥ := (𝒜.mp                 hI).2
      have hprod : (UniqueFactorizationMonoid.normalizedFactors I).prod = I :=
        ideal_associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI_ne)
      exact hprod.symm.trans (multiset_prod_eq_finset_prod allPrimes _ (hfac_mem I hI))
    have hcnt_lt (I : Ideal (𝓞 K)) (hI : I ∈ allIdeals) (P : allPrimes) :
        (UniqueFactorizationMonoid.normalizedFactors I).count P.1 < Y + 1 := by
      have hI_ne : I ≠ ⊥ := (𝒜.mp                 hI).2
      have hI_le : Ideal.absNorm I ≤ Y := hfinY.mem_toFinset.mp (𝒜.mp                 hI).1
      have hI_pos : 0 < Ideal.absNorm I :=
        𝔘                  (mt Ideal.absNorm_eq_zero_iff.mp hI_ne)
      have hdvd : P.1 ^ ((UniqueFactorizationMonoid.normalizedFactors I).count P.1) ∣ I := by
        have h1 : P.1 ^ ((UniqueFactorizationMonoid.normalizedFactors I).count P.1) ∣
            ∏ Q ∈ allPrimes, Q ^ ((UniqueFactorizationMonoid.normalizedFactors I).count Q) :=
          𝒬                     
            (fun Q => Q ^ ((UniqueFactorizationMonoid.normalizedFactors I).count Q)) P.2
        exact dvd_trans h1 (dvd_of_eq (hI_prod I hI).symm)
      have hndvd : Ideal.absNorm P.1 ^ ((UniqueFactorizationMonoid.normalizedFactors I).count P.1) ∣
          Ideal.absNorm I := by
        simpa [map_pow] using map_dvd Ideal.absNorm hdvd
      have h2le : 2 ≤ Ideal.absNorm P.1 := hP_norm_ge2 P.1 P.2
      have hpow_le : 2 ^ ((UniqueFactorizationMonoid.normalizedFactors I).count P.1) ≤ Y :=
        (𝓰                   h2le _).trans ((𝓱             hI_pos hndvd).trans hI_le)
      have hlt2 : (UniqueFactorizationMonoid.normalizedFactors I).count P.1 <
          2 ^ ((UniqueFactorizationMonoid.normalizedFactors I).count P.1) := 𝔑                  
      omega
    let expMap : allIdeals → (allPrimes → Fin (Y + 1)) := fun I P =>
      ⟨(UniqueFactorizationMonoid.normalizedFactors I.1).count P.1, hcnt_lt I.1 I.2 P⟩
    have hexp_inj : 𝔶                  expMap := by
      intro I1 I2 h
      apply Subtype.ext
      rw [hI_prod I1.1 I1.2, hI_prod I2.1 I2.2]
      refine 𝓌                 rfl fun P hP => ?_
      have hv := congr_arg Fin.val (congr_fun h ⟨P, hP⟩)
      dsimp only [expMap] at hv
      rw [hv]
    have hnorm_val (I : allIdeals) :
        (1 : ℝ) / (Ideal.absNorm I.1 : ℝ) =
          ∏ P : allPrimes, ((1 : ℝ) / (Ideal.absNorm P.1 : ℝ)) ^ ((expMap I P : ℕ)) := by
      have hnat : Ideal.absNorm I.1 =
          ∏ P : allPrimes, Ideal.absNorm P.1 ^ ((expMap I P : ℕ)) := by
        have h1 := congr_arg Ideal.absNorm (hI_prod I.1 I.2)
        rw [map_prod] at h1
        simp_rw [map_pow] at h1
        rw [h1, ← 𝔄                    allPrimes]
      rw [hnat, 𝓔            , one_div, ← 𝕛                      ]
      refine 𝓌                 rfl fun P _ => ?_
      rw [Nat.cast_pow, one_div, inv_pow]
    calc
      ∑ I ∈ allIdeals, (1 : ℝ) / (Ideal.absNorm I : ℝ)
          = ∑ I : allIdeals, ∏ P : allPrimes,
              ((1 : ℝ) / (Ideal.absNorm P.1 : ℝ)) ^ ((expMap I P : ℕ)) := by
            rw [← 𝕐                   allIdeals]
            exact 𝓷                rfl fun I _ => hnorm_val I
      _ = ∑ g ∈ 𝓧.image           expMap,
            ∏ P : allPrimes, ((1 : ℝ) / (Ideal.absNorm P.1 : ℝ)) ^ ((g P : ℕ)) := by
            rw [𝕎                fun _ _ _ _ h => hexp_inj h]
      _ ≤ ∑ g : allPrimes → Fin (Y + 1),
            ∏ P : allPrimes, ((1 : ℝ) / (Ideal.absNorm P.1 : ℝ)) ^ ((g P : ℕ)) :=
            𝕌                                fun _ => 𝒳                  fun _ _ => by positivity
      _ = ∏ P : allPrimes, ∑ k : Fin (Y + 1),
            ((1 : ℝ) / (Ideal.absNorm P.1 : ℝ)) ^ (k : ℕ) :=
            (𝔷                fun (P : allPrimes) (k : Fin (Y + 1)) =>
              ((1 : ℝ) / (Ideal.absNorm P.1 : ℝ)) ^ (k : ℕ)).symm
      _ ≤ ∏ P : allPrimes, (1 - (1 : ℝ) / (Ideal.absNorm P.1 : ℝ))⁻¹ := by
            refine 𝒱                   (fun _ _ => 𝔎                 fun _ _ => by positivity)
              fun P _ => ?_
            have h2 : (2 : ℝ) ≤ (Ideal.absNorm P.1 : ℝ) := by exact_mod_cast hP_norm_ge2 P.1 P.2
            have hr0 : (0 : ℝ) ≤ 1 / (Ideal.absNorm P.1 : ℝ) := by positivity
            have hr1 : (1 : ℝ) / (Ideal.absNorm P.1 : ℝ) < 1 := by
              rw [div_lt_one (by linarith)]
              linarith
            have hsum_eq : ∑ k : Fin (Y + 1), ((1 : ℝ) / (Ideal.absNorm P.1 : ℝ)) ^ (k : ℕ) =
                ∑ k ∈ 𝒞            (Y + 1), ((1 : ℝ) / (Ideal.absNorm P.1 : ℝ)) ^ k :=
              Fin.sum_univ_eq_sum_range _ (Y + 1)
            rw [hsum_eq]
            exact geom_sum_le_inv_one_sub hr0 hr1 (Y + 1)
      _ = ∏ P ∈ allPrimes, (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹ :=
            𝔄                    allPrimes (fun P => (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹)
  -- Step 8: Group prime ideals by rational prime p = Nat.minFac (Ideal.absNorm P)
  let ratPrimes : Finset ℕ := (𝒩          1 Y).filter 𝔃        
  have hP_ratPrime (P : Ideal (𝓞 K)) (hP : P ∈ allPrimes) :
      let p := 𝒦          (Ideal.absNorm P)
      p ∈ ratPrimes ∧ (p : 𝓞 K) ∈ P ∧ ∃ n : ℕ, 1 ≤ n ∧ Ideal.absNorm P = p ^ n := by
    obtain ⟨hmem, hpr⟩ := 𝒜.mp                 hP
    have hne_bot : P ≠ ⊥ := (𝒜.mp                 hmem).2
    have hle_Y : Ideal.absNorm P ≤ Y := hfinY.mem_toFinset.mp (𝒜.mp                 hmem).1
    have : P.IsPrime := Ideal.isPrime_of_prime hpr
    have : P.IsMaximal := 𝒴                                  hne_bot inferInstance
    obtain ⟨p, n, hn, hp_mem, hp_pr, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    have hmin_eq : 𝒦          (Ideal.absNorm P) = p := by
      have hne1 : Ideal.absNorm P ≠ 1 := by
        have := hP_norm_ge2 P hP
        omega
      have hmf_pr : (𝒦          (Ideal.absNorm P)).Prime := Nat.minFac_prime hne1
      have hmf_dvd : 𝒦          (Ideal.absNorm P) ∣ p ^ n := hnorm ▸ Nat.minFac_dvd _
      exact (Nat.prime_dvd_prime_iff_eq hmf_pr hp_pr).mp (hmf_pr.dvd_of_dvd_pow hmf_dvd)
    have hp_le_Y : p ≤ Y := by
      have hp_le_pow : p ≤ p ^ n := 𝓨               (by omega) p
      omega
    rw [hmin_eq]
    exact ⟨𝒜.mpr                 ⟨𝒰.mpr              ⟨hp_pr.one_le, hp_le_Y⟩, hp_pr⟩,
      hp_mem, ⟨n, hn, hnorm⟩⟩
  have hfiber_card_le (p : ℕ) (hp : p ∈ ratPrimes) :
      (allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p)).card ≤ d := by
    let Sp := allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p)
    have hp_pr : p.Prime := (𝒜.mp                 hp).2
    have hdvd_p : ∀ P ∈ Sp, P ∣ Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) := by
      intro P hP
      obtain ⟨hP1, hP2⟩ := 𝒜.mp                 hP
      have hmem := (hP_ratPrime P hP1).2.1
      rw [hP2] at hmem
      exact Ideal.dvd_span_singleton.mpr hmem
    have hcop_Sp : ∀ P1 ∈ Sp, ∀ P2 ∈ Sp, P1 ≠ P2 → IsCoprime P1 P2 := by
      intro P1 hP1 P2 hP2 hne
      have hpr1 : Prime P1 := (𝒜.mp                 (𝒜.mp                 hP1).1).2
      have hpr2 : Prime P2 := (𝒜.mp                 (𝒜.mp                 hP2).1).2
      have hm1 : P1.IsMaximal :=
        𝒴                                  hpr1.ne_zero (Ideal.isPrime_of_prime hpr1)
      have hm2 : P2.IsMaximal :=
        𝒴                                  hpr2.ne_zero (Ideal.isPrime_of_prime hpr2)
      exact Ideal.isCoprime_iff_sup_eq.mpr (hm1.coprime_of_ne hm2 hne)
    have hprod_dvd : ∏ P ∈ Sp, P ∣ Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) :=
      finset_prod_dvd_of_pairwise_coprime Sp _ hdvd_p hcop_Sp
    have hnorm_dvd : Ideal.absNorm (∏ P ∈ Sp, P) ∣ p ^ d := by
      have h1 := map_dvd Ideal.absNorm hprod_dvd
      rwa [Ideal.absNorm_span_natCast, hfinrank_O] at h1
    have hnorm_le : ∏ P ∈ Sp, Ideal.absNorm P ≤ p ^ d := by
      rw [← map_prod Ideal.absNorm]
      exact 𝓱             (pow_pos hp_pr.pos d) hnorm_dvd
    have hpow_le : p ^ Sp.card ≤ ∏ P ∈ Sp, Ideal.absNorm P := by
      calc
        p ^ Sp.card = ∏ _P ∈ Sp, p := by simp
        _ ≤ ∏ P ∈ Sp, Ideal.absNorm P := by
          refine 𝓩                    fun P hP => ?_
          obtain ⟨hP1, hP2⟩ := 𝒜.mp                 hP
          obtain ⟨n, hn, hnorm⟩ := (hP_ratPrime P hP1).2.2
          rw [hP2] at hnorm
          rw [hnorm]
          exact 𝓨               (by omega) p
    exact (Nat.pow_le_pow_iff_right hp_pr.one_lt).mp (hpow_le.trans hnorm_le)
  have hnorm_ge_sq (p : ℕ) (hp : p ∈ ratPrimes) (hne_q : p ≠ q) (hnot_mod : ¬ p ≡ 1 [MOD q])
      (P : Ideal (𝓞 K)) (hP : P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p)) :
      p ^ 2 ≤ Ideal.absNorm P := by
    obtain ⟨hP1, hP2⟩ := 𝒜.mp                 hP
    obtain ⟨n, hn, hnorm⟩ := (hP_ratPrime P hP1).2.2
    rw [hP2] at hnorm
    have hp_pr : p.Prime := (𝒜.mp                 hp).2
    by_cases hn1 : n = 1
    · exfalso
      have hP_eq_p : Ideal.absNorm P = p := by simpa [hn1] using hnorm
      have hP_ne1 : Ideal.absNorm P ≠ 1 := by rw [hP_eq_p]; exact hp_pr.ne_one
      have hP_cop : (Ideal.absNorm P).Coprime q := by
        rw [hP_eq_p]
        exact (𝓴                  hp_pr hq).mpr hne_q
      have hprim : IsPrimitiveRoot (Ideal.Quotient.mk P pb.gen) q :=
        hζ₀.idealQuotient_mk hP_ne1 hP_cop
      have hpr : Prime P := (𝒜.mp                 hP1).2
      have : P.IsPrime := Ideal.isPrime_of_prime hpr
      have : P.IsMaximal := 𝒴                                  hpr.ne_zero inferInstance
      let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
      have : Finite (𝓞 K ⧸ P) := inferInstance
      let : Fintype (𝓞 K ⧸ P) := 𝔸                (𝓞 K ⧸ P)
      have hcard_Q : 𝓽            (𝓞 K ⧸ P) = p := by
        rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
            hP_eq_p]
      have hu_unit : IsUnit (Ideal.Quotient.mk P pb.gen) := hprim.isUnit hq.ne_zero
      let u : (𝓞 K ⧸ P)ˣ := hu_unit.unit
      have hcard_u : 𝓽            (𝓞 K ⧸ P)ˣ = p - 1 := by
        rw [𝔹                 , hcard_Q]
      have hupow : u ^ (p - 1) = 1 := by
        rw [← hcard_u]
        exact pow_card_eq_one
      have hpow1 : (Ideal.Quotient.mk P pb.gen) ^ (p - 1) = 1 := by
        have := congr_arg (fun z : (𝓞 K ⧸ P)ˣ => (z : 𝓞 K ⧸ P)) hupow
        simpa [u] using this
      have hq_dvd : q ∣ (p - 1) := hprim.dvd_of_pow_eq_one (p - 1) hpow1
      obtain ⟨k, hk⟩ := hq_dvd
      have hmod : p ≡ 1 [MOD q] := by
        have hp1le : 1 ≤ p := hp_pr.one_le
        have hp1 : p = q * k + 1 := by omega
        change p % q = 1 % q
        rw [hp1, Nat.mul_add_mod]
      exact hnot_mod hmod
    · have hn2 : 2 ≤ n := by omega
      rw [hnorm]
      exact 𝒯                    hp_pr.pos hn2
  -- Step 9: Bound Euler product by splitting rational primes into 3 classes
  let P_mod1 : Finset ℕ := ratPrimes.filter (fun p => p ≡ 1 [MOD q])
  let P_other : Finset ℕ := ratPrimes.filter (fun p => p ≠ q ∧ ¬ p ≡ 1 [MOD q])
  let P_q : Finset ℕ := ratPrimes.filter (fun p => p = q)
  have hpart_prod :
      ∏ P ∈ allPrimes, (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹ =
        ∏ p ∈ ratPrimes, ∏ P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p),
          (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹ :=
    (𝕜                                (fun P hP => (hP_ratPrime P hP).1) _).symm
  have hfiber_pos (p : ℕ) :
      0 ≤ ∏ P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p),
            (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹ := by
    refine 𝒳                  fun P hP => ?_
    have h2 : (2 : ℝ) ≤ (Ideal.absNorm P : ℝ) := by
      exact_mod_cast hP_norm_ge2 P (𝒜.mp                 hP).1
    have : 0 < 1 - (1 : ℝ) / (Ideal.absNorm P : ℝ) := by
      have : (1 : ℝ) / (Ideal.absNorm P : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) h2
      linarith
    exact inv_nonneg.mpr this.le
  have hsplit_rat :
      ∏ p ∈ ratPrimes,
          (∏ P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p),
            (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹) =
        (∏ p ∈ P_mod1, ∏ P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p),
            (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹) *
        ((∏ p ∈ P_q, ∏ P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p),
            (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹) *
         (∏ p ∈ P_other, ∏ P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p),
            (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹)) := by
    have h1 : ratPrimes = P_mod1 ∪ (P_q ∪ P_other) := by
      ext p
      simp only [P_mod1, P_q, P_other, 𝓠               , 𝒜                ]
      constructor
      · intro hp
        by_cases h1 : p ≡ 1 [MOD q]
        · exact Or.inl ⟨hp, h1⟩
        · by_cases h2 : p = q
          · exact Or.inr (Or.inl ⟨hp, h2⟩)
          · exact Or.inr (Or.inr ⟨hp, h2, h1⟩)
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hd1 : Disjoint P_mod1 (P_q ∪ P_other) := by
      rw [𝓅                   ]
      intro p hp1 hp2
      have hmod := (𝒜.mp                 hp1).2
      rcases 𝓠.mp                hp2 with hq' | ho'
      · have heq : p = q := (𝒜.mp                 hq').2
        rw [heq] at hmod
        change q % q = 1 % q at hmod
        rw [Nat.mod_self, Nat.mod_eq_of_lt hq.one_lt] at hmod
        omega
      · exact (𝒜.mp                 ho').2.2 hmod
    have hd2 : Disjoint P_q P_other := by
      rw [𝓅                   ]
      intro p hp1 hp2
      exact (𝒜.mp                 hp2).2.1 (𝒜.mp                 hp1).2
    conv_lhs => rw [h1]
    rw [𝓲                 hd1, 𝓲                 hd2]
  -- Bound factor 1: P_mod1
  have hbound_mod1 :
      ∏ p ∈ P_mod1, ∏ P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p),
        (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹ ≤
        𝒢        (2 * (d : ℝ) * ∑ p ∈ P_mod1, (1 : ℝ) / (p : ℝ)) := by
    calc
      ∏ p ∈ P_mod1, ∏ P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p),
          (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹
          ≤ ∏ p ∈ P_mod1, 𝒢        (2 * (d : ℝ) * ((1 : ℝ) / (p : ℝ))) := by
            refine 𝒱                   (fun p _ => hfiber_pos p) fun p hp => ?_
            have hp_rat : p ∈ ratPrimes := (𝒜.mp                 hp).1
            have hp_pr : p.Prime := (𝒜.mp                 hp_rat).2
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
            have h1p_le : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) hp2
            have h1p_pos : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by linarith
            have hcard : (allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p)).card ≤ d :=
              hfiber_card_le p hp_rat
            calc
              ∏ P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p),
                  (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹
                  ≤ ∏ _P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p),
                      (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
                    refine 𝒱                   (fun P hP => ?_) fun P hP => ?_
                    · have h2 : (2 : ℝ) ≤ (Ideal.absNorm P : ℝ) := by
                        exact_mod_cast hP_norm_ge2 P (𝒜.mp                 hP).1
                      have : (1 : ℝ) / (Ideal.absNorm P : ℝ) ≤ 1 / 2 :=
                        one_div_le_one_div_of_le (by norm_num) h2
                      exact inv_nonneg.mpr (by linarith)
                    · obtain ⟨hP1, hP2⟩ := 𝒜.mp                 hP
                      obtain ⟨n, hn, hnorm⟩ := (hP_ratPrime P hP1).2.2
                      rw [hP2] at hnorm
                      have hp_le_P : (p : ℝ) ≤ (Ideal.absNorm P : ℝ) := by
                        rw [hnorm]
                        exact_mod_cast 𝓨               (by omega) p
                      have hdiv : (1 : ℝ) / (Ideal.absNorm P : ℝ) ≤ (1 : ℝ) / (p : ℝ) :=
                        one_div_le_one_div_of_le (by linarith) hp_le_P
                      exact inv_anti₀ h1p_pos (by linarith)
              _ = ((1 - (1 : ℝ) / (p : ℝ))⁻¹) ^
                    (allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p)).card := by
                    rw [𝓂                ]
              _ ≤ ((1 - (1 : ℝ) / (p : ℝ))⁻¹) ^ d := by
                    have hge1 : (1 : ℝ) ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
                      rw [one_le_inv₀ h1p_pos]
                      have : (0 : ℝ) < (1 : ℝ) / (p : ℝ) := by positivity
                      linarith
                    exact pow_le_pow_right₀ hge1 hcard
              _ ≤ (𝒢        (2 * ((1 : ℝ) / (p : ℝ)))) ^ d :=
                    pow_le_pow_left₀ (by positivity) (inv_one_sub_le_exp_two_mul (by positivity) h1p_le) d
              _ = 𝒢        (2 * (d : ℝ) * ((1 : ℝ) / (p : ℝ))) := by
                    rw [← 𝓹               ]
                    congr 1
                    ring
      _ = 𝒢        (2 * (d : ℝ) * ∑ p ∈ P_mod1, (1 : ℝ) / (p : ℝ)) := by
            rw [← 𝔥           , ← 𝔜             ]
  -- Bound factor 2: P_q (at most {q}, product ≤ exp 1)
  have hbound_q :
      ∏ p ∈ P_q, ∏ P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p),
        (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹ ≤ 𝒢        1 := by
    have hsub : P_q ⊆ {q} := fun p hp => 𝓪.mpr                    (𝒜.mp                 hp).2
    by_cases hq_mem : q ∈ P_q
    · have hPq_eq : P_q = {q} := Finset.Subset.antisymm hsub (𝕔.mpr                           hq_mem)
      rw [hPq_eq, 𝕕                    ]
      have hq_rat : q ∈ ratPrimes := (𝒜.mp                 hq_mem).1
      have hcard : (allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = q)).card ≤ d :=
        hfiber_card_le q hq_rat
      have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      have hpos : (0 : ℝ) < 1 - (1 : ℝ) / (q : ℝ) := by
        have : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hqR
        linarith
      calc
        ∏ P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = q),
            (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹
            ≤ ∏ _P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = q),
                (1 - (1 : ℝ) / (q : ℝ))⁻¹ := by
              refine 𝒱                   (fun P hP => ?_) fun P hP => ?_
              · have h2 : (2 : ℝ) ≤ (Ideal.absNorm P : ℝ) := by
                  exact_mod_cast hP_norm_ge2 P (𝒜.mp                 hP).1
                have : (1 : ℝ) / (Ideal.absNorm P : ℝ) ≤ 1 / 2 :=
                  one_div_le_one_div_of_le (by norm_num) h2
                exact inv_nonneg.mpr (by linarith)
              · obtain ⟨hP1, hP2⟩ := 𝒜.mp                 hP
                obtain ⟨n, hn, hnorm⟩ := (hP_ratPrime P hP1).2.2
                rw [hP2] at hnorm
                have hq_le_P : (q : ℝ) ≤ (Ideal.absNorm P : ℝ) := by
                  rw [hnorm]
                  exact_mod_cast 𝓨               (by omega) q
                have hdiv : (1 : ℝ) / (Ideal.absNorm P : ℝ) ≤ (1 : ℝ) / (q : ℝ) :=
                  one_div_le_one_div_of_le (by linarith) hq_le_P
                exact inv_anti₀ hpos (by linarith)
        _ = ((1 - (1 : ℝ) / (q : ℝ))⁻¹) ^
              (allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = q)).card := by
              rw [𝓂                ]
        _ ≤ ((1 - (1 : ℝ) / (q : ℝ))⁻¹) ^ d := by
              have hge1 : (1 : ℝ) ≤ (1 - (1 : ℝ) / (q : ℝ))⁻¹ := by
                rw [one_le_inv₀ hpos]
                have : (0 : ℝ) < (1 : ℝ) / (q : ℝ) := by positivity
                linarith
              exact pow_le_pow_right₀ hge1 hcard
        _ = (1 + (1 : ℝ) / (d : ℝ)) ^ d := by
              congr 1
              have hdq : (q : ℝ) = (d : ℝ) + 1 := by exact_mod_cast (show q = d + 1 by omega)
              rw [hdq]
              have h1 : 1 - (1 : ℝ) / ((d : ℝ) + 1) = (d : ℝ) / ((d : ℝ) + 1) := by
                field_simp
                ring
              rw [h1, inv_div]
              field_simp
        _ ≤ (𝒢        ((1 : ℝ) / (d : ℝ))) ^ d :=
              pow_le_pow_left₀ (by positivity) (by linarith [𝒲                   ((1 : ℝ) / (d : ℝ))]) d
        _ = 𝒢        1 := by
              rw [← 𝓹               ]
              congr 1
              field_simp
    · have hPq_empty : P_q = ∅ := by
        ext p
        simp only [𝕢                  , iff_false]
        intro hp
        have heq : p = q := (𝒜.mp                 hp).2
        exact hq_mem (heq ▸ hp)
      rw [hPq_empty, 𝕝                ]
      exact 𝔟               zero_le_one
  -- Bound factor 3: P_other (each P has absNorm ≥ p^2, so product ≤ 2^d)
  have hbound_other :
      ∏ p ∈ P_other, ∏ P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p),
        (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹ ≤ (2 : ℝ) ^ d := by
    calc
      ∏ p ∈ P_other, ∏ P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p),
          (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹
          ≤ ∏ p ∈ P_other, ((1 - (1 : ℝ) / (p : ℝ) ^ 2)⁻¹) ^ d := by
            refine 𝒱                   (fun p _ => hfiber_pos p) fun p hp => ?_
            obtain ⟨hp_rat, hne_q, hnot_mod⟩ := 𝒜.mp                 hp
            have hp_pr : p.Prime := (𝒜.mp                 hp_rat).2
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
            have hsq4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
            have hpos : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) ^ 2 := by
              have : (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq4
              linarith
            have hcard : (allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p)).card ≤ d :=
              hfiber_card_le p hp_rat
            calc
              ∏ P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p),
                  (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹
                  ≤ ∏ _P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p),
                      (1 - (1 : ℝ) / (p : ℝ) ^ 2)⁻¹ := by
                    refine 𝒱                   (fun P hP => ?_) fun P hP => ?_
                    · have h2 : (2 : ℝ) ≤ (Ideal.absNorm P : ℝ) := by
                        exact_mod_cast hP_norm_ge2 P (𝒜.mp                 hP).1
                      have : (1 : ℝ) / (Ideal.absNorm P : ℝ) ≤ 1 / 2 :=
                        one_div_le_one_div_of_le (by norm_num) h2
                      exact inv_nonneg.mpr (by linarith)
                    · have hge_sq : (p : ℝ) ^ 2 ≤ (Ideal.absNorm P : ℝ) := by
                        exact_mod_cast hnorm_ge_sq p hp_rat hne_q hnot_mod P hP
                      have hdiv : (1 : ℝ) / (Ideal.absNorm P : ℝ) ≤ (1 : ℝ) / (p : ℝ) ^ 2 :=
                        one_div_le_one_div_of_le (by positivity) hge_sq
                      exact inv_anti₀ hpos (by linarith)
              _ = ((1 - (1 : ℝ) / (p : ℝ) ^ 2)⁻¹) ^
                    (allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p)).card := by
                    rw [𝓂                ]
              _ ≤ ((1 - (1 : ℝ) / (p : ℝ) ^ 2)⁻¹) ^ d := by
                    have hge1 : (1 : ℝ) ≤ (1 - (1 : ℝ) / (p : ℝ) ^ 2)⁻¹ := by
                      rw [one_le_inv₀ hpos]
                      have : (0 : ℝ) < (1 : ℝ) / (p : ℝ) ^ 2 := by positivity
                      linarith
                    exact pow_le_pow_right₀ hge1 hcard
      _ = (∏ p ∈ P_other, (1 - (1 : ℝ) / (p : ℝ) ^ 2)⁻¹) ^ d := by
            rw [𝕙              ]
      _ ≤ (∏ m ∈ 𝒩          2 Y, (1 - (1 : ℝ) / (m : ℝ) ^ 2)⁻¹) ^ d := by
            have hsub : P_other ⊆ 𝒩          2 Y := by
              intro p hp
              have hp_rat := (𝒜.mp                 hp).1
              have hp_Icc := (𝒜.mp                 hp_rat).1
              have hp_pr := (𝒜.mp                 hp_rat).2
              exact 𝒰.mpr              ⟨hp_pr.two_le, (𝒰.mp              hp_Icc).2⟩
            have hge1 : ∀ m ∈ 𝒩          2 Y, (1 : ℝ) ≤ (1 - (1 : ℝ) / (m : ℝ) ^ 2)⁻¹ := by
              intro m hm
              have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (𝒰.mp              hm).1
              have hsq4 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
              have hpos : (0 : ℝ) < 1 - (1 : ℝ) / (m : ℝ) ^ 2 := by
                have : (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq4
                linarith
              rw [one_le_inv₀ hpos]
              have : (0 : ℝ) < (1 : ℝ) / (m : ℝ) ^ 2 := by positivity
              linarith
            have hprod_le : ∏ p ∈ P_other, (1 - (1 : ℝ) / (p : ℝ) ^ 2)⁻¹ ≤
                ∏ m ∈ 𝒩          2 Y, (1 - (1 : ℝ) / (m : ℝ) ^ 2)⁻¹ := by
              rw [← 𝕖                 hsub]
              have hsdiff_ge1 : (1 : ℝ) ≤
                  ∏ m ∈ 𝒩          2 Y \ P_other, (1 - (1 : ℝ) / (m : ℝ) ^ 2)⁻¹ :=
                𝕠                  fun m hm => hge1 m (𝓢.mp                hm).1
              have hP_nonneg : (0 : ℝ) ≤ ∏ p ∈ P_other, (1 - (1 : ℝ) / (p : ℝ) ^ 2)⁻¹ :=
                𝒳                  fun p hp => zero_le_one.trans (hge1 p (hsub hp))
              nlinarith
            exact pow_le_pow_left₀
              (𝒳                  fun p hp => (zero_le_one.trans (hge1 p (hsub hp))))
              hprod_le d
      _ ≤ (2 : ℝ) ^ d :=
            pow_le_pow_left₀ (𝒳                  fun m hm => by
              have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (𝒰.mp              hm).1
              have hsq4 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
              have : (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq4
              exact inv_nonneg.mpr (by linarith)) (prod_inv_one_sub_sq_le_two Y) d
  have hPmod1_eq : P_mod1 = P_mod1_target := by
    ext p
    simp [P_mod1, P_mod1_target, ratPrimes, and_assoc]
  rw [← hPmod1_eq]
  have hmul_qo :
      (∏ p ∈ P_q, ∏ P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p),
        (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹) *
      (∏ p ∈ P_other, ∏ P ∈ allPrimes.filter (fun P => 𝒦          (Ideal.absNorm P) = p),
        (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹) ≤
      𝒢        1 * (2 : ℝ) ^ d :=
    mul_le_mul hbound_q hbound_other
      (𝒳                  fun p _ => hfiber_pos p) (𝒾            1).le
  have hmul_all := mul_le_mul hbound_mod1 hmul_qo
    (mul_nonneg (𝒳                  fun p _ => hfiber_pos p)
      (𝒳                  fun p _ => hfiber_pos p))
    (𝒾            _).le
  calc
    ∑ I ∈ allIdeals, (1 : ℝ) / (Ideal.absNorm I : ℝ)
        ≤ ∏ P ∈ allPrimes, (1 - (1 : ℝ) / (Ideal.absNorm P : ℝ))⁻¹ := heuler_upper
    _ = _ := by rw [hpart_prod, hsplit_rat]
    _ ≤ 𝒢        (2 * (d : ℝ) * ∑ p ∈ P_mod1, (1 : ℝ) / (p : ℝ)) * (𝒢        1 * (2 : ℝ) ^ d) :=
          hmul_all

private lemma sum_inv_primes_mod_one_ge (q : ℕ) (hq : q.Prime) (J : ℕ) (hJ : 1 ≤ J) :
    let d := q - 1
    let Y := (3 * 6 ^ (d + J)) ^ d
    (𝒥        (J : ℝ) - 1) / (2 * (d : ℝ)) - 𝒥        (380 * (d : ℝ)) ≤
      ∑ p ∈ (𝒩          1 Y).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]),
        (1 : ℝ) / (p : ℝ) := by
  intro d Y
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (q : ℚ) := ⟨Nat.cast_ne_zero.mpr hq.ne_zero⟩
  have : IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) :=
    CyclotomicField.isCyclotomicExtension q ℚ
  have : NumberField (CyclotomicField q ℚ) :=
    IsCyclotomicExtension.numberField {q} ℚ (CyclotomicField q ℚ)
  have hq2 : 2 ≤ q := hq.two_le
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hlow := cyc_lower_sum_bound q (CyclotomicField q ℚ) J
  have hup := cyc_euler_upper_bound q (CyclotomicField q ℚ) Y
  have hcombined : (J : ℝ) * (1 / (190 * (d : ℝ))) ^ d ≤
      𝒢        (2 * (d : ℝ) * ∑ p ∈ (𝒩          1 Y).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]),
        (1 : ℝ) / (p : ℝ)) * (𝒢        1 * (2 : ℝ) ^ d) :=
    hlow.trans hup
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hlhs_pos : 0 < (J : ℝ) * (1 / (190 * (d : ℝ))) ^ d := by positivity
  have hlog := 𝒽               hlhs_pos hcombined
  have hlog_lhs : 𝒥        ((J : ℝ) * (1 / (190 * (d : ℝ))) ^ d) =
      𝒥        (J : ℝ) - (d : ℝ) * 𝒥        (190 * (d : ℝ)) := by
    rw [𝓎            hJ_pos.ne' (by positivity), 𝓗           , one_div, 𝕼           ]
    ring
  have hlog_rhs : 𝒥        (𝒢        (2 * (d : ℝ) *
      ∑ p ∈ (𝒩          1 Y).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]), (1 : ℝ) / (p : ℝ)) *
      (𝒢        1 * (2 : ℝ) ^ d)) =
      2 * (d : ℝ) * ∑ p ∈ (𝒩          1 Y).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]),
        (1 : ℝ) / (p : ℝ) + 1 + (d : ℝ) * 𝒥        2 := by
    rw [𝓎            (𝒾            _).ne' (by positivity),
        𝓎            (𝒾            _).ne' (by positivity),
        𝓈           , 𝓈           , 𝓗           ]
    ring
  rw [hlog_lhs, hlog_rhs] at hlog
  have hlog380 : 𝒥        (380 * (d : ℝ)) = 𝒥        2 + 𝒥        (190 * (d : ℝ)) := by
    rw [show (380 * (d : ℝ)) = 2 * (190 * (d : ℝ)) by ring, 𝓎            (by norm_num) (by positivity)]
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  have hbound_mul : 𝒥        (J : ℝ) - 1 ≤
      (2 * (d : ℝ)) * ((∑ p ∈ (𝒩          1 Y).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]),
        (1 : ℝ) / (p : ℝ)) + 𝒥        (380 * (d : ℝ))) := by
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have : (d : ℝ) * 𝒥        (380 * (d : ℝ)) ≤ 2 * (d : ℝ) * 𝒥        (380 * (d : ℝ)) := by
      have hlog_pos : 0 ≤ 𝒥        (380 * (d : ℝ)) := 𝔡               (by linarith)
      nlinarith
    nlinarith [hlog, hlog380, this]
  linarith

/-! ### Section 3: Chinese Remainder Theorem counting across disjoint prime intervals -/

private lemma card_range_mul_crt {M Q : ℕ} (hM : 0 < M) (hQ : 0 < Q) (hcop : Nat.Coprime M Q)
    (PM : ℕ → Prop) (PQ : ℕ → ℕ → Prop)
    [DecidablePred PM] [∀ r, DecidablePred (PQ r)]
    [DecidablePred (fun n => PM (n % M) ∧ PQ (n % M) (n % Q))] :
    ((𝒞            (M * Q)).filter (fun n => PM (n % M) ∧ PQ (n % M) (n % Q))).card =
      ∑ r ∈ (𝒞            M).filter PM, ((𝒞            Q).filter (PQ r)).card := by
  have : NeZero M := ⟨by omega⟩
  have : NeZero Q := ⟨by omega⟩
  have : NeZero (M * Q) := ⟨by positivity⟩
  let e := 𝕶                     hcop
  let T := ((𝒞            M).filter PM).sigma fun r => (𝒞            Q).filter (PQ r)
  have hcard_T : T.card = ∑ r ∈ (𝒞            M).filter PM, ((𝒞            Q).filter (PQ r)).card :=
    𝕭                 _ _
  rw [← hcard_T]
  refine 𝕰               (fun n _ => (⟨n % M, n % Q⟩ : Sigma fun _ : ℕ => ℕ)) ?_ ?_ ?_
  · intro n hn
    obtain ⟨_, hPM, hPQ⟩ := 𝒜.mp                 hn
    exact 𝔖.mpr                ⟨𝒜.mpr                 ⟨𝒪.mpr                (𝓳          n hM), hPM⟩,
      𝒜.mpr                 ⟨𝒪.mpr                (𝓳          n hQ), hPQ⟩⟩
  · intro n1 hn1 n2 hn2 heq
    have hn1_lt : n1 < M * Q := 𝒪.mp                (𝒜.mp                 hn1).1
    have hn2_lt : n2 < M * Q := 𝒪.mp                (𝒜.mp                 hn2).1
    have hmodM : n1 % M = n2 % M := congr_arg Sigma.fst heq
    have hmodQ : n1 % Q = n2 % Q := by
      have := congr_arg Sigma.snd heq
      simpa using this
    have hzM : (n1 : ZMod M) = (n2 : ZMod M) := by
      rw [← 𝓉                n1 M, ← 𝓉                n2 M, hmodM]
    have hzQ : (n1 : ZMod Q) = (n2 : ZMod Q) := by
      rw [← 𝓉                n1 Q, ← 𝓉                n2 Q, hmodQ]
    have hzMQ : (n1 : ZMod (M * Q)) = (n2 : ZMod (M * Q)) := by
      apply e.injective
      ext
      · simpa [e] using hzM
      · simpa [e] using hzQ
    have hv := congr_arg 𝔤        hzMQ
    rwa [𝒷                      hn1_lt, 𝒷                      hn2_lt] at hv
  · intro ⟨r, s⟩ hrs
    obtain ⟨hr, hs⟩ := 𝔖.mp                hrs
    obtain ⟨hr_lt, hPM⟩ := 𝒜.mp                 hr
    obtain ⟨hs_lt, hPQ⟩ := 𝒜.mp                 hs
    rw [𝒪               ] at hr_lt hs_lt
    let x : ZMod (M * Q) := e.symm ((r : ZMod M), (s : ZMod Q))
    have hx_lt : x.val < M * Q := 𝕴           x
    have hx_cast : (x.val : ZMod (M * Q)) = x := 𝕵                     x
    have hx_e : e (x.val : ZMod (M * Q)) = ((x.val : ZMod M), (x.val : ZMod Q)) := by
      rw [map_natCast]; rfl
    have hxM : x.val % M = r := by
      have h1 : ((x.val % M : ℕ) : ZMod M) = (r : ZMod M) := by
        rw [𝓉               ]
        have h2 := congr_arg Prod.fst (e.apply_symm_apply ((r : ZMod M), (s : ZMod Q)))
        have h3 := congr_arg Prod.fst hx_e
        rw [hx_cast] at h3
        exact h3.symm.trans h2
      have hv := congr_arg 𝔤        h1
      rwa [𝒷                      (𝓳          _ hM), 𝒷                      hr_lt] at hv
    have hxQ : x.val % Q = s := by
      have h1 : ((x.val % Q : ℕ) : ZMod Q) = (s : ZMod Q) := by
        rw [𝓉               ]
        have h2 := congr_arg Prod.snd (e.apply_symm_apply ((r : ZMod M), (s : ZMod Q)))
        have h3 := congr_arg Prod.snd hx_e
        rw [hx_cast] at h3
        exact h3.symm.trans h2
      have hv := congr_arg 𝔤        h1
      rwa [𝒷                      (𝓳          _ hQ), 𝒷                      hs_lt] at hv
    refine ⟨x.val, ?_, ?_⟩
    · exact 𝒜.mpr                 ⟨𝒪.mpr                hx_lt, hxM ▸ hPM, hxM ▸ hxQ ▸ hPQ⟩
    · simp [hxM, hxQ]

private lemma card_not_dvd_any (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (A : Finset ℕ) (hAT : A ⊆ T) :
    let Q := ∏ p ∈ T, p
    ((𝒞            Q).filter (fun s => ∀ p ∈ A, ¬ p ∣ s)).card =
      (∏ p ∈ A, (p - 1)) * (∏ p ∈ T \ A, p) := by
  induction T using 𝔈                   generalizing A with
  | empty =>
    have hA : A = ∅ := 𝕓.mp                   hAT
    subst hA
    simp
  | insert p0 T' hp0 ih =>
    intro Q
    have hp0_pr : p0.Prime := hT p0 (𝓥                      p0 T')
    have hT' : ∀ p ∈ T', p.Prime := fun p hp => hT p (𝓀                        hp)
    let Q' := ∏ p ∈ T', p
    have hQ_eq : Q = p0 * Q' := 𝓘                  hp0
    have hQ'_pos : 0 < Q' := 𝔙               fun p hp => (hT' p hp).pos
    have hcop : Nat.Coprime p0 Q' := by
      refine 𝓺                      fun p hp => ?_
      exact (𝓴                  hp0_pr (hT' p hp)).mpr fun heq => hp0 (heq ▸ hp)
    let A' := A.erase p0
    have hA'T' : A' ⊆ T' := by
      intro p hp
      obtain ⟨hne, hpA⟩ := 𝒶.mp                hp
      exact (𝓍.mp                 (hAT hpA)).resolve_left hne
    have hih := ih hT' A' hA'T'
    by_cases hp0A : p0 ∈ A
    · have hfilt : (𝒞            (p0 * Q')).filter (fun s => ∀ p ∈ A, ¬ p ∣ s) =
          (𝒞            (p0 * Q')).filter
            (fun s => (¬ p0 ∣ (s % p0)) ∧ (∀ p ∈ A', ¬ p ∣ (s % Q'))) := by
        ext s
        simp only [𝒜                ]
        refine and_congr_right fun _ => ?_
        constructor
        · intro hall
          refine ⟨?_, fun p hp => ?_⟩
          · intro hd
            exact hall p0 hp0A ((𝒿               dvd_rfl).mp hd)
          · intro hd
            have hpT' : p ∈ T' := hA'T' hp
            have hp_dvd_Q' : p ∣ Q' := 𝒬                      _ hpT'
            have hp_dvd_s : p ∣ s := (𝒿               hp_dvd_Q').mp hd
            exact hall p (𝒶.mp                hp).2 hp_dvd_s
        · rintro ⟨h1, h2⟩ p hp
          by_cases heq : p = p0
          · subst heq
            intro hd
            exact h1 ((𝒿               dvd_rfl).mpr hd)
          · have hpA' : p ∈ A' := 𝒶.mpr                ⟨heq, hp⟩
            have hp_dvd_Q' : p ∣ Q' := 𝒬                      _ (hA'T' hpA')
            intro hd
            exact h2 p hpA' ((𝒿               hp_dvd_Q').mpr hd)
      rw [hQ_eq, hfilt, card_range_mul_crt hp0_pr.pos hQ'_pos hcop
        (fun r => ¬ p0 ∣ r) (fun _ s => ∀ p ∈ A', ¬ p ∣ s)]
      rw [𝓜               , smul_eq_mul, hih]
      have hcard_p0 : ((𝒞            p0).filter (fun r => ¬ p0 ∣ r)).card = p0 - 1 := by
        have hfeq : (𝒞            p0).filter (fun r => ¬ p0 ∣ r) = (𝒞            p0).erase 0 := by
          ext r
          simp only [𝒜                , 𝒪               , 𝒶               ]
          constructor
          · rintro ⟨hlt, hnd⟩
            exact ⟨fun h0 => hnd (h0 ▸ dvd_zero p0), hlt⟩
          · rintro ⟨hne, hlt⟩
            exact ⟨hlt, 𝔁                        (by omega) hlt⟩
        rw [hfeq, 𝓼                        (𝒪.mpr                hp0_pr.pos), 𝓚                ]
      have hA_prod : ∏ p ∈ A, (p - 1) = (p0 - 1) * ∏ p ∈ A', (p - 1) := by
        rw [← 𝓐                     A (fun p => p - 1) hp0A]
      have hsdiff : insert p0 T' \ A = T' \ A' := by
        ext p
        simp only [𝓢               , 𝓍                , A', 𝒶               ]
        constructor
        · rintro ⟨rfl | hpT', hpA⟩
          · exact absurd hp0A hpA
          · exact ⟨hpT', fun h => hpA h.2⟩
        · rintro ⟨hpT', hnot⟩
          refine ⟨Or.inr hpT', fun hpA => ?_⟩
          have hne : p ≠ p0 := fun heq => hp0 (heq ▸ hpT')
          exact hnot ⟨hne, hpA⟩
      rw [hcard_p0, hA_prod, hsdiff, mul_assoc]
    · have hA'_eq : A' = A := 𝕧                         hp0A
      have hfilt : (𝒞            (p0 * Q')).filter (fun s => ∀ p ∈ A, ¬ p ∣ s) =
          (𝒞            (p0 * Q')).filter
            (fun s => True ∧ (∀ p ∈ A', ¬ p ∣ (s % Q'))) := by
        ext s
        simp only [𝒜                , true_and, hA'_eq]
        refine and_congr_right fun _ => ?_
        refine forall₂_congr fun p hp => ?_
        have hpT' : p ∈ T' := hA'T' (hA'_eq.symm ▸ hp)
        have hp_dvd_Q' : p ∣ Q' := 𝒬                      _ hpT'
        exact not_congr (𝒿               hp_dvd_Q').symm
      rw [hQ_eq, hfilt, card_range_mul_crt hp0_pr.pos hQ'_pos hcop
        (fun _ => True) (fun _ s => ∀ p ∈ A', ¬ p ∣ s)]
      rw [𝓜               , smul_eq_mul, hih, hA'_eq]
      have hcard_p0 : ((𝒞            p0).filter (fun _ => True)).card = p0 := by simp
      have hsdiff : insert p0 T' \ A = insert p0 (T' \ A) := by
        ext p
        simp only [𝓢               , 𝓍                ]
        constructor
        · rintro ⟨rfl | hpT', hpA⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hpT', hpA⟩
        · rintro (rfl | ⟨hpT', hpA⟩)
          · exact ⟨Or.inl rfl, hp0A⟩
          · exact ⟨Or.inr hpT', hpA⟩
      have hp0_not_sdiff : p0 ∉ T' \ A := fun h => hp0 (𝓢.mp                h).1
      rw [hcard_p0, hsdiff, 𝓘                  hp0_not_sdiff]
      ring

private lemma card_exists_dvd_ge (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (A : Finset ℕ) (hAT : A ⊆ T) :
    let Q := ∏ p ∈ T, p
    (1 - 𝒢        (- ∑ p ∈ A, (1 : ℝ) / (p : ℝ))) * (Q : ℝ) ≤
      (((𝒞            Q).filter (fun s => ∃ p ∈ A, p ∣ s)).card : ℝ) := by
  intro Q
  have hQ_pos : 0 < Q := 𝔙               fun p hp => (hT p hp).pos
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  let good := (𝒞            Q).filter (fun s => ∃ p ∈ A, p ∣ s)
  let bad := (𝒞            Q).filter (fun s => ∀ p ∈ A, ¬ p ∣ s)
  have hpart : good.card + bad.card = Q := by
    have h1 := card_filter_add_card_filter_not (𝒞            Q) (fun s => ∃ p ∈ A, p ∣ s)
    simp only [not_exists, not_and, 𝓚                ] at h1
    exact h1
  have hbad_eq : (bad.card : ℝ) = (Q : ℝ) * ∏ p ∈ A, (1 - (1 : ℝ) / (p : ℝ)) := by
    have hnat : bad.card = (∏ p ∈ A, (p - 1)) * (∏ p ∈ T \ A, p) := card_not_dvd_any T hT A hAT
    have hQ_split : Q = (∏ p ∈ A, p) * (∏ p ∈ T \ A, p) := by
      have h1 : T = A ∪ (T \ A) := (𝕃                            hAT).symm
      change ∏ p ∈ T, p = _
      conv_lhs => rw [h1]
      rw [𝓲                 disjoint_sdiff_self_right]
    have hcast : (bad.card : ℝ) = (∏ p ∈ A, ((p - 1 : ℕ) : ℝ)) * (∏ p ∈ T \ A, (p : ℝ)) := by
      rw [hnat, 𝔨           , 𝓔            , 𝓔            ]
    have hQcast : (Q : ℝ) = (∏ p ∈ A, (p : ℝ)) * (∏ p ∈ T \ A, (p : ℝ)) := by
      rw [hQ_split, 𝔨           , 𝓔            , 𝓔            ]
    rw [hcast, hQcast]
    have hprod_A : (∏ p ∈ A, (p : ℝ)) * (∏ p ∈ A, (1 - (1 : ℝ) / (p : ℝ))) =
        ∏ p ∈ A, ((p - 1 : ℕ) : ℝ) := by
      rw [← 𝕚                      ]
      refine 𝓌                 rfl fun p hp => ?_
      have hp_pr : p.Prime := hT p (hAT hp)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp_pr.one_le]; norm_num
      rw [hsub]
      field_simp
    rw [← hprod_A]
    ring
  have hbad_le : (bad.card : ℝ) ≤ (Q : ℝ) * 𝒢        (- ∑ p ∈ A, (1 : ℝ) / (p : ℝ)) := by
    rw [hbad_eq]
    refine mul_le_mul_of_nonneg_left ?_ hQ_posR.le
    refine prod_one_sub_le_exp_neg_sum A (fun p => (1 : ℝ) / (p : ℝ)) fun p hp => ?_
    have hp_pr : p.Prime := hT p (hAT hp)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.one_le
    exact ⟨by positivity, div_le_one_of_le₀ hp1 (by positivity)⟩
  have hpartR : (good.card : ℝ) + (bad.card : ℝ) = (Q : ℝ) := by exact_mod_cast hpart
  linarith

/-! ### Section 4: Tower of prime intervals and main density proof -/

private noncomputable def nextCutoff (L : ℕ) : ℕ :=
  (3 * 6 ^ (L + 𝓭        (𝒢        (4 * (L : ℝ) ^ 2)))) ^ L

private noncomputable def Lseq : ℕ → ℕ
  | 0 => 100
  | j + 1 => nextCutoff (Lseq j)

private lemma nextCutoff_ge_add_two {L : ℕ} (hL : 100 ≤ L) : L + 2 ≤ nextCutoff L := by
  have h1 : 6 ≤ 3 * 6 ^ (L + 𝓭        (𝒢        (4 * (L : ℝ) ^ 2))) := by
    have : 1 ≤ 6 ^ (L + 𝓭        (𝒢        (4 * (L : ℝ) ^ 2))) := Nat.one_le_pow _ _ (by norm_num)
    have : 2 ≤ 6 ^ (L + 𝓭        (𝒢        (4 * (L : ℝ) ^ 2))) := by
      have hpos : 1 ≤ L + 𝓭        (𝒢        (4 * (L : ℝ) ^ 2)) := by omega
      have := 𝒯                    (show 1 ≤ 6 by norm_num) hpos
      omega
    omega
  have h2 : 2 ^ L ≤ nextCutoff L := 𝓰                   (by omega) L
  have h3 : L + 2 ≤ 2 ^ L := by
    have hlt : ∀ n : ℕ, 4 ≤ n → n + 2 ≤ 2 ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        cases Nat.lt_or_ge m 4 with
        | inl hm =>
          have : m = 3 := by omega
          subst this; norm_num
        | inr hm =>
          have := ih hm
          rw [pow_succ]
          omega
    exact hlt L (by omega)
  exact h3.trans h2

private lemma Lseq_ge (j : ℕ) : 2 * j + 100 ≤ Lseq j := by
  induction j with
  | zero => simp [Lseq]
  | succ j ih =>
    have hstep := nextCutoff_ge_add_two (show 100 ≤ Lseq j by omega)
    change 2 * (j + 1) + 100 ≤ nextCutoff (Lseq j)
    omega

private lemma Lseq_strictMono : StrictMono Lseq := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h100 : 100 ≤ Lseq j := by have := Lseq_ge j; omega
  have hstep := nextCutoff_ge_add_two h100
  change Lseq j < nextCutoff (Lseq j)
  omega

private lemma nextCutoff_sum_primes_ge {L q : ℕ} (hL : 100 ≤ L) (hq : q.Prime) (hqL : q ≤ L) :
    (L : ℝ) / 2 ≤
      ∑ p ∈ (𝓑          L (nextCutoff L)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]),
        (1 : ℝ) / (p : ℝ) := by
  let d := q - 1
  let J := 𝓭        (𝒢        (4 * (L : ℝ) ^ 2))
  let Y := (3 * 6 ^ (d + J)) ^ d
  have hq2 : 2 ≤ q := hq.two_le
  have hd1 : 1 ≤ d := by omega
  have hdL : d ≤ L := by omega
  have hJ1 : 1 ≤ J := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h0
    have hle : 𝒢        (4 * (L : ℝ) ^ 2) ≤ 0 := by
      have := 𝔫           (𝒢        (4 * (L : ℝ) ^ 2))
      simpa [J, h0] using this
    linarith [𝒾            (4 * (L : ℝ) ^ 2)]
  have hY_le : Y ≤ nextCutoff L := by
    have hbase : 3 * 6 ^ (d + J) ≤ 3 * 6 ^ (L + J) :=
      𝔐                   3 (𝒯                    (by norm_num) (by omega))
    have h1 : (3 * 6 ^ (d + J)) ^ d ≤ (3 * 6 ^ (L + J)) ^ d := 𝓰                   hbase d
    have h2 : (3 * 6 ^ (L + J)) ^ d ≤ (3 * 6 ^ (L + J)) ^ L :=
      𝒯                    (by positivity) hdL
    exact h1.trans h2
  have hmain := sum_inv_primes_mod_one_ge q hq J hJ1
  have hsub_all : (𝒩          1 Y).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]) ⊆
      (𝒩          1 (nextCutoff L)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]) := by
    intro p hp
    obtain ⟨hIcc, hcond⟩ := 𝒜.mp                 hp
    obtain ⟨h1, h2⟩ := 𝒰.mp              hIcc
    exact 𝒜.mpr                 ⟨𝒰.mpr              ⟨h1, h2.trans hY_le⟩, hcond⟩
  have hsum_all :
      (𝒥        (J : ℝ) - 1) / (2 * (d : ℝ)) - 𝒥        (380 * (d : ℝ)) ≤
        ∑ p ∈ (𝒩          1 (nextCutoff L)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]),
          (1 : ℝ) / (p : ℝ) :=
    hmain.trans (𝓇                                     hsub_all fun _ _ _ => by positivity)
  have hsplit : (𝒩          1 (nextCutoff L)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]) =
      (𝒩          1 L).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]) ∪
      (𝓑          L (nextCutoff L)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]) := by
    have hL_le := nextCutoff_ge_add_two hL
    ext p
    simp only [𝓠               , 𝒜                , 𝒰             , 𝒵             ]
    constructor
    · rintro ⟨⟨h1, h2⟩, hc⟩
      by_cases hpL : p ≤ L
      · exact Or.inl ⟨⟨h1, hpL⟩, hc⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hc⟩
    · rintro (⟨⟨h1, h2⟩, hc⟩ | ⟨⟨h1, h2⟩, hc⟩)
      · exact ⟨⟨h1, by omega⟩, hc⟩
      · exact ⟨⟨by omega, h2⟩, hc⟩
  have hdisj : Disjoint
      ((𝒩          1 L).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]))
      ((𝓑          L (nextCutoff L)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])) := by
    rw [𝓅                   ]
    intro p h1 h2
    have a := (𝒰.mp              (𝒜.mp                 h1).1).2
    have b := (𝒵.mp              (𝒜.mp                 h2).1).1
    omega
  rw [hsplit, 𝕄                hdisj] at hsum_all
  have hsmall_le :
      ∑ p ∈ (𝒩          1 L).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]), (1 : ℝ) / (p : ℝ) ≤
        1 + 𝒥        (L : ℝ) :=
    (𝓇                                     (𝓫                    _ _) fun _ _ _ => by positivity).trans
      (harmonic_le_one_add_log L (by omega))
  -- Elementary lower bound on RHS
  have hL_R : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hd_le_L : (d : ℝ) ≤ (L : ℝ) := by exact_mod_cast hdL
  have hlogJ : 4 * (L : ℝ) ^ 2 ≤ 𝒥        (J : ℝ) := by
    have h1 : 𝒢        (4 * (L : ℝ) ^ 2) ≤ (J : ℝ) := 𝔫           _
    have := 𝒽               (𝒾            _) h1
    rwa [𝓈           ] at this
  have hdiv_ge : 2 * (L : ℝ) - 1 ≤ (𝒥        (J : ℝ) - 1) / (2 * (d : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hlogL : 𝒥        (L : ℝ) ≤ (L : ℝ) / 5 := by
    have hsq : 𝔀         (L : ℝ) * 𝔀         (L : ℝ) = (L : ℝ) := 𝕺                  (by linarith)
    have h10 : (10 : ℝ) ≤ 𝔀         (L : ℝ) := by
      have : (10 : ℝ) ^ 2 ≤ (L : ℝ) := by linarith
      have := 𝕹                 this
      rwa [𝕷            (by norm_num : (0 : ℝ) ≤ 10)] at this
    have hlog : 𝒥        (L : ℝ) = 2 * 𝒥        (𝔀         (L : ℝ)) := by
      have := 𝕻             (show (0 : ℝ) ≤ (L : ℝ) by linarith)
      linarith
    have hle := 𝓆                          (𝕸.mpr             (by linarith : (0 : ℝ) < (L : ℝ)))
    nlinarith
  have hlog380 : 𝒥        (380 * (d : ℝ)) ≤ 9 + 𝒥        (L : ℝ) := by
    have h1 : 𝒥        (380 * (d : ℝ)) ≤ 𝒥        (380 * (L : ℝ)) :=
      𝒽               (by positivity) (by nlinarith)
    have h2 : 𝒥        (380 * (L : ℝ)) = 𝒥        380 + 𝒥        (L : ℝ) :=
      𝓎            (by norm_num) (by linarith)
    have h3 : 𝒥        380 ≤ 9 := by
      have h380 : (380 : ℝ) ≤ (2 : ℝ) ^ 9 := by norm_num
      have hlog2 : 𝒥        2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ 𝒢        1 := by linarith [𝒲                   (1 : ℝ)]
        have := 𝒽               (by norm_num) h2e
        rwa [𝓈           ] at this
      have := 𝒽               (by norm_num) h380
      rw [𝓗           ] at this
      push_cast at this
      linarith
    linarith
  linarith

private lemma nextCutoff_le_exp3 {L : ℕ} (hL : 100 ≤ L) :
    (nextCutoff L : ℝ) ≤ 𝒢        (𝒢        (𝒢        (L : ℝ))) := by
  let J := 𝓭        (𝒢        (4 * (L : ℝ) ^ 2))
  have hL_R : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hY_pos : (0 : ℝ) < (nextCutoff L : ℝ) := by
    have := nextCutoff_ge_add_two hL
    have : 0 < nextCutoff L := by omega
    exact_mod_cast this
  rw [← 𝓦                      hY_pos]
  have hlogY : 𝒥        (nextCutoff L : ℝ) =
      (L : ℝ) * (𝒥        3 + ((L : ℝ) + (J : ℝ)) * 𝒥        6) := by
    have hcast : (nextCutoff L : ℝ) = (3 * (6 : ℝ) ^ (L + J)) ^ L := by
      simp [nextCutoff, J]
    rw [hcast, 𝓗           , 𝓎            (by norm_num) (by positivity), 𝓗           ]
    push_cast
    ring
  have hlog3 : 𝒥        3 ≤ 2 := by
    have h1 : (2 : ℝ) ≤ 𝒢        1 := by linarith [𝒲                   (1 : ℝ)]
    have h2 : (3 : ℝ) ≤ 𝒢        2 := by
      have : 𝒢        2 = 𝒢        1 * 𝒢        1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, 𝔦           ]
      nlinarith
    have := 𝒽               (by norm_num) h2
    rwa [𝓈           ] at this
  have hlog6 : 𝒥        6 ≤ 2 := by
    have hs := 𝒻                         (show (0 : ℝ) ≤ 1 by norm_num) 3
    have hsum : ∑ i ∈ 𝒞            3, (1 : ℝ) ^ i / (𝒸             i : ℝ) = 5 / 2 := by
      simp [𝒹                    , 𝒸            ]
      norm_num
    have he1 : (5 / 2 : ℝ) ≤ 𝒢        1 := by linarith
    have h2 : (6 : ℝ) ≤ 𝒢        2 := by
      have : 𝒢        2 = 𝒢        1 * 𝒢        1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, 𝔦           ]
      nlinarith
    have := 𝒽               (by norm_num) h2
    rwa [𝓈           ] at this
  have hJ_le : (J : ℝ) ≤ 𝒢        (4 * (L : ℝ) ^ 2) + 1 :=
    (Nat.ceil_lt_add_one (𝒾            _).le).le
  have hL_le_exp : (L : ℝ) ≤ 𝒢        (4 * (L : ℝ) ^ 2) := by
    have := 𝒲                   (4 * (L : ℝ) ^ 2)
    nlinarith
  have h1_le_exp : (1 : ℝ) ≤ 𝒢        (4 * (L : ℝ) ^ 2) :=
    𝔟               (by positivity)
  have hlogY_le : 𝒥        (nextCutoff L : ℝ) ≤ 8 * (L : ℝ) * 𝒢        (4 * (L : ℝ) ^ 2) := by
    rw [hlogY]
    have hLJ : (L : ℝ) + (J : ℝ) ≤ 3 * 𝒢        (4 * (L : ℝ) ^ 2) := by linarith
    have h3 : 𝒥        3 + ((L : ℝ) + (J : ℝ)) * 𝒥        6 ≤ 8 * 𝒢        (4 * (L : ℝ) ^ 2) := by
      nlinarith [𝔡               (show (1 : ℝ) ≤ 6 by norm_num)]
    nlinarith
  have hstep2 : 8 * (L : ℝ) * 𝒢        (4 * (L : ℝ) ^ 2) ≤ 𝒢        (𝒢        (L : ℝ)) := by
    rw [← 𝓦                      (by positivity)]
    rw [𝓎            (by positivity) (𝒾            _).ne', 𝓈           ]
    have hlog8L : 𝒥        (8 * (L : ℝ)) ≤ 8 * (L : ℝ) := by
      linarith [𝓆                          (show (0 : ℝ) < 8 * (L : ℝ) by positivity)]
    have hexpL : 1 + (L : ℝ) + (L : ℝ) ^ 2 / 2 + (L : ℝ) ^ 3 / 6 ≤ 𝒢        (L : ℝ) := by
      have hs := 𝒻                         (show (0 : ℝ) ≤ (L : ℝ) by linarith) 4
      have hsum : ∑ i ∈ 𝒞            4, (L : ℝ) ^ i / (𝒸             i : ℝ) =
          1 + (L : ℝ) + (L : ℝ) ^ 2 / 2 + (L : ℝ) ^ 3 / 6 := by
        simp [𝒹                    , 𝒸            ]
      linarith
    nlinarith
  exact hlogY_le.trans hstep2

private lemma iteratedLog_Lseq_le (k : ℕ) : Real.iteratedLog (Lseq k : ℝ) ≤ 3 * k + 3 := by
  induction k with
  | zero =>
    simpa [Lseq] using iteratedLog_le_of_le_tower hundred_le_tower_three
  | succ k ih =>
    have h100 : 100 ≤ Lseq k := by have := Lseq_ge k; omega
    have hle := nextCutoff_le_exp3 h100
    have h1 : Real.iteratedLog (Lseq (k + 1) : ℝ) ≤
        Real.iteratedLog (𝒢        (𝒢        (𝒢        (Lseq k : ℝ)))) :=
      iteratedLog_mono hle
    have h2 : Real.iteratedLog (𝒢        (𝒢        (𝒢        (Lseq k : ℝ)))) ≤
        Real.iteratedLog (Lseq k : ℝ) + 3 := by
      have a := iteratedLog_exp_le (𝒢        (𝒢        (Lseq k : ℝ)))
      have b := iteratedLog_exp_le (𝒢        (Lseq k : ℝ))
      have c := iteratedLog_exp_le (Lseq k : ℝ)
      omega
    omega

private noncomputable def layerPrimes (j : ℕ) : Finset ℕ :=
  (𝓑          (Lseq j) (Lseq (j + 1))).filter 𝔃        

private noncomputable def layerQ (j : ℕ) : ℕ :=
  ∏ p ∈ layerPrimes j, p

private noncomputable def prefixM (k : ℕ) : ℕ :=
  ∏ j ∈ 𝒞            k, layerQ j

private lemma layerQ_ge_two (j : ℕ) : 2 ≤ layerQ j := by
  have h100 : 100 ≤ Lseq j := by have := Lseq_ge j; omega
  have hsum := nextCutoff_sum_primes_ge h100 𝔧             (by omega)
  have hnonempty : ((𝓑          (Lseq j) (Lseq (j + 1))).filter
      (fun p => p.Prime ∧ p ≡ 1 [MOD 2])).Nonempty := by
    by_contra hempty
    rw [𝕡                               ] at hempty
    change (Lseq j : ℝ) / 2 ≤ ∑ p ∈ (𝓑          (Lseq j) (Lseq (j + 1))).filter
      (fun p => p.Prime ∧ p ≡ 1 [MOD 2]), (1 : ℝ) / (p : ℝ) at hsum
    rw [hempty, 𝕏               ] at hsum
    have : (100 : ℝ) ≤ (Lseq j : ℝ) := by exact_mod_cast h100
    linarith
  obtain ⟨p, hp⟩ := hnonempty
  have hp_mem : p ∈ layerPrimes j := by
    obtain ⟨hI, hpr, _⟩ := 𝒜.mp                 hp
    exact 𝒜.mpr                 ⟨hI, hpr⟩
  have hp_pr : p.Prime := (𝒜.mp                 hp_mem).2
  have hpos : ∀ q ∈ layerPrimes j, 1 ≤ q := fun q hq => (𝒜.mp                 hq).2.one_le
  have hprod_ge : p ≤ layerQ j := by
    rw [layerQ, ← 𝓐                     (layerPrimes j) (fun q => q) hp_mem]
    have hrest : 1 ≤ ∏ q ∈ (layerPrimes j).erase p, q :=
      𝕟                   fun q hq => hpos q (𝒶.mp                hq).2
    exact Nat.le_mul_of_pos_right p hrest
  exact hp_pr.two_le.trans hprod_ge

private lemma prefixM_ge_two_pow (k : ℕ) : 2 ^ k ≤ prefixM k := by
  calc
    2 ^ k = ∏ _j ∈ 𝒞            k, 2 := by simp
    _ ≤ ∏ j ∈ 𝒞            k, layerQ j := 𝓩                    fun j _ => layerQ_ge_two j

private lemma prefixM_pos (k : ℕ) : 0 < prefixM k :=
  lt_of_lt_of_le (pow_pos (by norm_num) k) (prefixM_ge_two_pow k)

private lemma prefixM_coprime_layerQ (k : ℕ) : Nat.Coprime (prefixM k) (layerQ k) := by
  refine 𝓻                     fun j hj => ?_
  have hjk : j < k := 𝒪.mp                hj
  refine 𝓻                     fun p hp => ?_
  refine 𝓺                      fun q hq => ?_
  have hp_pr : p.Prime := (𝒜.mp                 hp).2
  have hq_pr : q.Prime := (𝒜.mp                 hq).2
  have hp_le : p ≤ Lseq (j + 1) := (𝒵.mp              (𝒜.mp                 hp).1).2
  have hq_gt : Lseq k < q := (𝒵.mp              (𝒜.mp                 hq).1).1
  have hL_le : Lseq (j + 1) ≤ Lseq k := Lseq_strictMono.monotone (by omega)
  exact (𝓴                  hp_pr hq_pr).mpr (by omega)

private lemma iteratedLog_prefixM_le (k : ℕ) :
    Real.iteratedLog (prefixM k : ℝ) ≤ 3 * k + 5 := by
  have hM_le_pow : prefixM k ≤ (Lseq k) ^ (Lseq k) := by
    have hdisj : 𝔍                    (𝒞            k : Set ℕ) layerPrimes := by
      intro i _ j _ hne
      dsimp only [𝔔             ]
      rw [𝓅                   ]
      intro p hpi hpj
      have hi := 𝒵.mp              (𝒜.mp                 hpi).1
      have hj := 𝒵.mp              (𝒜.mp                 hpj).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Lseq_strictMono.monotone (show i + 1 ≤ j by omega)
        omega
      · have := Lseq_strictMono.monotone (show j + 1 ≤ i by omega)
        omega
    have hM_eq : prefixM k = ∏ p ∈ (𝒞            k).biUnion layerPrimes, p :=
      (𝕞                   hdisj).symm
    have hsub : (𝒞            k).biUnion layerPrimes ⊆ 𝒩          1 (Lseq k) := by
      intro p hp
      obtain ⟨j, hj, hpj⟩ := 𝕦.mp                  hp
      have hjk : j < k := 𝒪.mp                hj
      have hI := 𝒵.mp              (𝒜.mp                 hpj).1
      have hpr := (𝒜.mp                 hpj).2
      have hL_le := Lseq_strictMono.monotone (show j + 1 ≤ k by omega)
      exact 𝒰.mpr              ⟨hpr.one_le, hI.2.trans hL_le⟩
    rw [hM_eq]
    calc
      ∏ p ∈ (𝒞            k).biUnion layerPrimes, p
          ≤ ∏ _p ∈ (𝒞            k).biUnion layerPrimes, Lseq k :=
            𝓩                    fun p hp => (𝒰.mp              (hsub hp)).2
      _ = (Lseq k) ^ ((𝒞            k).biUnion layerPrimes).card := by simp
      _ ≤ (Lseq k) ^ (Lseq k) := by
            have hcard : ((𝒞            k).biUnion layerPrimes).card ≤ Lseq k := by
              calc
                ((𝒞            k).biUnion layerPrimes).card ≤ (𝒩          1 (Lseq k)).card :=
                  𝔉                   hsub
                _ = Lseq k := by simp
            exact 𝒯                    (by have := Lseq_ge k; omega) hcard
  have h100 : (100 : ℝ) ≤ (Lseq k : ℝ) := by exact_mod_cast (show 100 ≤ Lseq k by have := Lseq_ge k; omega)
  have hM_le_exp2 : (prefixM k : ℝ) ≤ 𝒢        (𝒢        (Lseq k : ℝ)) := by
    have h1 : (prefixM k : ℝ) ≤ ((Lseq k : ℝ)) ^ (Lseq k) := by exact_mod_cast hM_le_pow
    have h2 : ((Lseq k : ℝ)) ^ (Lseq k) ≤ 𝒢        (𝒢        (Lseq k : ℝ)) := by
      rw [← 𝓦                      (by positivity), 𝓗           ]
      have hlog : 𝒥        (Lseq k : ℝ) ≤ (Lseq k : ℝ) := by
        linarith [𝓆                          (show (0 : ℝ) < (Lseq k : ℝ) by linarith)]
      have hexp : 1 + (Lseq k : ℝ) + (Lseq k : ℝ) ^ 2 / 2 + (Lseq k : ℝ) ^ 3 / 6 ≤
          𝒢        (Lseq k : ℝ) := by
        have hs := 𝒻                         (show (0 : ℝ) ≤ (Lseq k : ℝ) by linarith) 4
        have hsum : ∑ i ∈ 𝒞            4, (Lseq k : ℝ) ^ i / (𝒸             i : ℝ) =
            1 + (Lseq k : ℝ) + (Lseq k : ℝ) ^ 2 / 2 + (Lseq k : ℝ) ^ 3 / 6 := by
          simp [𝒹                    , 𝒸            ]
        linarith
      nlinarith
    exact h1.trans h2
  have h1 := iteratedLog_mono hM_le_exp2
  have h2 := iteratedLog_exp_le (𝒢        (Lseq k : ℝ))
  have h3 := iteratedLog_exp_le (Lseq k : ℝ)
  have h4 := iteratedLog_Lseq_le k
  omega

/-- `HasLayeredChain k n` means `n` has a valid prime chain of length `k` with `i`-th prime in
    `layerPrimes i` for each `i < k`. -/
private def HasLayeredChain (k n : ℕ) : Prop :=
  ∃ s : List ℕ, s.length = k ∧ ValidChain n 𝔃         s ∧
    ∀ i (hi : i < s.length), s[i] ∈ layerPrimes i

private lemma hasLayeredChain_mod {k n : ℕ} :
    HasLayeredChain k n ↔ HasLayeredChain k (n % prefixM k) := by
  have hdvd_iff : ∀ j < k, ∀ p ∈ layerPrimes j, (p ∣ n ↔ p ∣ (n % prefixM k)) := by
    intro j hj p hp
    have hp_dvd_Q : p ∣ layerQ j := 𝒬                      (f := fun q => q) hp
    have hQ_dvd_M : layerQ j ∣ prefixM k := 𝒬                      (f := layerQ) (𝒪.mpr                hj)
    exact (𝒿               (hp_dvd_Q.trans hQ_dvd_M)).symm
  constructor
  · rintro ⟨s, hslen, ⟨hch, hdvd⟩, hlay⟩
    refine ⟨s, hslen, ⟨hch, fun d hd => ?_⟩, hlay⟩
    obtain ⟨i, hi, rfl⟩ := 𝓯                   hd
    have hik : i < k := hslen ▸ hi
    have hmem : s[i] ∈ layerPrimes i := hlay i hi
    have ⟨hdn, hpr⟩ := hdvd _ hd
    exact ⟨(hdvd_iff i hik _ hmem).mp hdn, hpr⟩
  · rintro ⟨s, hslen, ⟨hch, hdvd⟩, hlay⟩
    refine ⟨s, hslen, ⟨hch, fun d hd => ?_⟩, hlay⟩
    obtain ⟨i, hi, rfl⟩ := 𝓯                   hd
    have hik : i < k := hslen ▸ hi
    have hmem : s[i] ∈ layerPrimes i := hlay i hi
    have ⟨hdn, hpr⟩ := hdvd _ hd
    exact ⟨(hdvd_iff i hik _ hmem).mpr hdn, hpr⟩

private lemma layered_density_ge (k : ℕ) :
    (1 - ∑ j ∈ 𝒞            k, (1 / 2 : ℝ) ^ (j + 4)) * (prefixM k : ℝ) ≤
      (((𝒞            (prefixM k)).filter (HasLayeredChain k)).card : ℝ) := by
  induction k with
  | zero =>
    have h0 : HasLayeredChain 0 0 := ⟨[], rfl, ⟨by simp, by simp⟩, fun i hi => by simp at hi⟩
    have hcard : ((𝒞            (prefixM 0)).filter (HasLayeredChain 0)).card = 1 := by
      have hfeq : (𝒞            (prefixM 0)).filter (HasLayeredChain 0) = {0} := by
        ext n
        simp only [prefixM, 𝕗                     , 𝒜                , 𝒪               ,
          𝓪                   ]
        constructor
        · rintro ⟨h1, _⟩; omega
        · rintro rfl; exact ⟨by omega, h0⟩
      rw [hfeq, 𝕬                    ]
    rw [hcard]
    simp [prefixM]
  | succ k ih =>
    have hM_eq : prefixM (k + 1) = prefixM k * layerQ k := by
      rw [prefixM, 𝕘                     ]
      rfl
    have hMk_pos : 0 < prefixM k := prefixM_pos k
    have hQk_pos : 0 < layerQ k := lt_of_lt_of_le (by norm_num) (layerQ_ge_two k)
    have hcop : Nat.Coprime (prefixM k) (layerQ k) := prefixM_coprime_layerQ k
    let goodM := (𝒞            (prefixM k)).filter (HasLayeredChain k)
    -- For each r ∈ goodM, choose the target prime subset A(r) ⊆ layerPrimes k
    let targetA (r : ℕ) : Finset ℕ :=
      if hr : HasLayeredChain k r then
        match k with
        | 0 => (layerPrimes 0).filter (fun p => p ≡ 1 [MOD 2])
        | m + 1 =>
          let s := hr.choose
          have hslen : s.length = m + 1 := hr.choose_spec.1
          let q := s[m]'(by omega)
          (layerPrimes (m + 1)).filter (fun p => p ≡ 1 [MOD q])
      else ∅
    have hA_sub (r : ℕ) : targetA r ⊆ layerPrimes k := by
      simp only [targetA]
      split_ifs
      · cases k with
        | zero => exact 𝓫                    _ _
        | succ m => exact 𝓫                    _ _
      · exact 𝕨                   _
    have hA_sum (r : ℕ) (hr : HasLayeredChain k r) :
        (k : ℝ) + 4 ≤ ∑ p ∈ targetA r, (1 : ℝ) / (p : ℝ) := by
      have h100 : 100 ≤ Lseq k := by have := Lseq_ge k; omega
      have hge_half : (k : ℝ) + 4 ≤ (Lseq k : ℝ) / 2 := by
        have h := Lseq_ge k
        have hR : (2 * k + 100 : ℝ) ≤ (Lseq k : ℝ) := by exact_mod_cast h
        linarith
      cases k with
      | zero =>
        simp only [targetA, dif_pos hr]
        have hsum := nextCutoff_sum_primes_ge h100 𝔧             (by omega)
        have hfeq : (layerPrimes 0).filter (fun p => p ≡ 1 [MOD 2]) =
            (𝓑          (Lseq 0) (nextCutoff (Lseq 0))).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 2]) := by
          ext p; simp [layerPrimes, Lseq, and_assoc]
        rw [hfeq]
        exact hge_half.trans hsum
      | succ m =>
        simp only [targetA, dif_pos hr]
        let s := hr.choose
        have hspec := hr.choose_spec
        have hslen : s.length = m + 1 := hspec.1
        let q := s[m]'(by omega)
        have hq_mem : q ∈ layerPrimes m := hspec.2.2 m (by omega)
        have hq_pr : q.Prime := (𝒜.mp                 hq_mem).2
        have hq_le : q ≤ Lseq (m + 1) := (𝒵.mp              (𝒜.mp                 hq_mem).1).2
        have hsum := nextCutoff_sum_primes_ge h100 hq_pr hq_le
        have hfeq : (layerPrimes (m + 1)).filter (fun p => p ≡ 1 [MOD q]) =
            (𝓑          (Lseq (m + 1)) (nextCutoff (Lseq (m + 1)))).filter
              (fun p => p.Prime ∧ p ≡ 1 [MOD q]) := by
          ext p; simp [layerPrimes, Lseq, and_assoc]
        rw [hfeq]
        exact hge_half.trans hsum
    have hsub_ext :
        (𝒞            (prefixM k * layerQ k)).filter
          (fun n => HasLayeredChain k (n % prefixM k) ∧
            ∃ p ∈ targetA (n % prefixM k), p ∣ (n % layerQ k)) ⊆
        (𝒞            (prefixM (k + 1))).filter (HasLayeredChain (k + 1)) := by
      intro n hn
      obtain ⟨hnR, hprev, p, hpA, hpdvd⟩ := 𝒜.mp                 hn
      refine 𝒜.mpr                 ⟨hM_eq ▸ hnR, ?_⟩
      have hp_layer : p ∈ layerPrimes k := hA_sub _ hpA
      have hp_pr : p.Prime := (𝒜.mp                 hp_layer).2
      have hp_dvd_Q : p ∣ layerQ k := 𝒬                      _ hp_layer
      have hp_dvd_n : p ∣ n := (𝒿               hp_dvd_Q).mp hpdvd
      cases k with
      | zero =>
        refine ⟨[p], rfl, ⟨by simp, ?_⟩, ?_⟩
        · intro d hd
          simp only [𝔒                 ] at hd
          subst hd
          exact ⟨hp_dvd_n, hp_pr⟩
        · intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simpa using hp_layer
      | succ m =>
        let s := hprev.choose
        have hspec := hprev.choose_spec
        have hslen : s.length = m + 1 := hspec.1
        have hvalid_mod : ValidChain (n % prefixM (m + 1)) 𝔃         s := hspec.2.1
        have hlay : ∀ i (hi : i < s.length), s[i] ∈ layerPrimes i := hspec.2.2
        have hmod_p : p ≡ 1 [MOD s[m]'(by omega)] := by
          simp only [targetA, dif_pos hprev] at hpA
          exact (𝒜.mp                 hpA).2
        have hlt_p : s[m]'(by omega) < p := by
          have h1 := (𝒵.mp              (𝒜.mp                 (hlay m (by omega))).1).2
          have h2 := (𝒵.mp              (𝒜.mp                 hp_layer).1).1
          omega
        refine ⟨s ++ [p], by simp [hslen], ⟨?_, ?_⟩, ?_⟩
        · rw [𝓣                       ]
          intro j hj
          simp only [𝔓                 , 𝔇                    ] at hj
          by_cases hjm : j < m
          · have h1 := 𝓣.mp                        hvalid_mod.1 j (by omega)
            simpa [𝓊                        (show j < s.length by omega),
                   𝓊                        (show j + 1 < s.length by omega)] using h1
          · have hjm_eq : j = m := by omega
            subst hjm_eq
            have hgl : (s ++ [p])[j]'(by simp [hslen]) = s[j]'(by omega) :=
              𝓊                        (by omega)
            have hgr : (s ++ [p])[j + 1]'(by simp [hslen]) = p := by
              rw [𝓾                         (by omega)]
              simp [hslen]
            rw [hgl, hgr]
            exact ⟨hlt_p, hmod_p⟩
        · intro d hd
          rcases 𝖀.mp               hd with hds | hdp
          · obtain ⟨j, hj, rfl⟩ := 𝓯                   hds
            have hjm : j < m + 1 := hslen ▸ hj
            have hd_mod := (hvalid_mod.2 _ hds).1
            have hd_pr := (hvalid_mod.2 _ hds).2
            have hd_dvd_M : s[j] ∣ prefixM (m + 1) :=
              (𝒬                      (f := fun q => q) (hlay j hj)).trans
                (𝒬                      (f := layerQ) (𝒪.mpr                hjm))
            exact ⟨(𝒿               hd_dvd_M).mp hd_mod, hd_pr⟩
          · simp only [𝔒                 ] at hdp
            subst hdp
            exact ⟨hp_dvd_n, hp_pr⟩
        · intro j hj
          simp only [𝔓                 , 𝔇                    ] at hj
          by_cases hjm : j < s.length
          · simpa [𝓊                        hjm] using hlay j hjm
          · have heq : j = m + 1 := by omega
            have hgr : (s ++ [p])[j]'(by simp [hslen]; omega) = p := by
              rw [𝓾                         (by omega)]
              simp [hslen, heq]
            rw [hgr, heq]
            exact hp_layer
    have hcard_ext :
        (((𝒞            (prefixM (k + 1))).filter (HasLayeredChain (k + 1))).card : ℝ) ≥
          ∑ r ∈ goodM, (((𝒞            (layerQ k)).filter (fun s => ∃ p ∈ targetA r, p ∣ s)).card : ℝ) := by
      have h1 := 𝔉                   hsub_ext
      have h2 := card_range_mul_crt hMk_pos hQk_pos hcop
        (HasLayeredChain k) (fun r s => ∃ p ∈ targetA r, p ∣ s)
      rw [h2] at h1
      exact_mod_cast h1
    have hexp_le : 𝒢        (- ((k : ℝ) + 4)) ≤ (1 / 2 : ℝ) ^ (k + 4) := by
      have he : 𝒢        (-1 : ℝ) ≤ 1 / 2 := by
        have h2e : (2 : ℝ) ≤ 𝒢        1 := by linarith [𝒲                   (1 : ℝ)]
        rw [𝕾           ]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      have hpow : 𝒢        (- ((k : ℝ) + 4)) = (𝒢        (-1 : ℝ)) ^ (k + 4) := by
        rw [← 𝓹               ]
        congr 1
        push_cast
        ring
      rw [hpow]
      exact pow_le_pow_left₀ (𝒾            _).le he (k + 4)
    have hterm_ge (r : ℕ) (hr : r ∈ goodM) :
        (1 - (1 / 2 : ℝ) ^ (k + 4)) * (layerQ k : ℝ) ≤
          (((𝒞            (layerQ k)).filter (fun s => ∃ p ∈ targetA r, p ∣ s)).card : ℝ) := by
      have hr' : HasLayeredChain k r := (𝒜.mp                 hr).2
      have hge := card_exists_dvd_ge (layerPrimes k)
        (fun p hp => (𝒜.mp                 hp).2) (targetA r) (hA_sub r)
      have hsum := hA_sum r hr'
      have hexp1 : 𝒢        (- ∑ p ∈ targetA r, (1 : ℝ) / (p : ℝ)) ≤ 𝒢        (- ((k : ℝ) + 4)) :=
        𝓖.mpr               (by linarith)
      have h1 : (1 - (1 / 2 : ℝ) ^ (k + 4)) * (layerQ k : ℝ) ≤
          (1 - 𝒢        (- ∑ p ∈ targetA r, (1 : ℝ) / (p : ℝ))) * (layerQ k : ℝ) := by
        have hQ_posR : (0 : ℝ) ≤ (layerQ k : ℝ) := by positivity
        nlinarith [hexp1, hexp_le]
      exact h1.trans hge
    have hsum_ge :
        (goodM.card : ℝ) * ((1 - (1 / 2 : ℝ) ^ (k + 4)) * (layerQ k : ℝ)) ≤
          (((𝒞            (prefixM (k + 1))).filter (HasLayeredChain (k + 1))).card : ℝ) := by
      calc
        (goodM.card : ℝ) * ((1 - (1 / 2 : ℝ) ^ (k + 4)) * (layerQ k : ℝ))
            = ∑ _r ∈ goodM, ((1 - (1 / 2 : ℝ) ^ (k + 4)) * (layerQ k : ℝ)) := by simp
        _ ≤ ∑ r ∈ goodM,
              (((𝒞            (layerQ k)).filter (fun s => ∃ p ∈ targetA r, p ∣ s)).card : ℝ) :=
            𝓁                 hterm_ge
        _ ≤ _ := hcard_ext
    have hsum_range : ∑ j ∈ 𝒞            (k + 1), (1 / 2 : ℝ) ^ (j + 4) =
        (∑ j ∈ 𝒞            k, (1 / 2 : ℝ) ^ (j + 4)) + (1 / 2 : ℝ) ^ (k + 4) :=
      𝒹                     _ k
    have hM_cast : (prefixM (k + 1) : ℝ) = (prefixM k : ℝ) * (layerQ k : ℝ) := by
      exact_mod_cast hM_eq
    have hsum_nonneg : 0 ≤ ∑ j ∈ 𝒞            k, (1 / 2 : ℝ) ^ (j + 4) :=
      𝔎                 fun _ _ => by positivity
    have h1_sub_nonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ (k + 4) := by
      have : (1 / 2 : ℝ) ^ (k + 4) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hQ_posR : (0 : ℝ) ≤ (layerQ k : ℝ) := by positivity
    have hM_posR : (0 : ℝ) ≤ (prefixM k : ℝ) := by positivity
    have halg : (1 - ((∑ j ∈ 𝒞            k, (1 / 2 : ℝ) ^ (j + 4)) + (1 / 2 : ℝ) ^ (k + 4))) ≤
        (1 - ∑ j ∈ 𝒞            k, (1 / 2 : ℝ) ^ (j + 4)) * (1 - (1 / 2 : ℝ) ^ (k + 4)) := by
      nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 4) by positivity]
    rw [hsum_range, hM_cast]
    calc
      (1 - ((∑ j ∈ 𝒞            k, (1 / 2 : ℝ) ^ (j + 4)) + (1 / 2 : ℝ) ^ (k + 4))) *
          ((prefixM k : ℝ) * (layerQ k : ℝ))
          ≤ ((1 - ∑ j ∈ 𝒞            k, (1 / 2 : ℝ) ^ (j + 4)) * (prefixM k : ℝ)) *
              ((1 - (1 / 2 : ℝ) ^ (k + 4)) * (layerQ k : ℝ)) := by
            have := mul_le_mul_of_nonneg_right halg (mul_nonneg hM_posR hQ_posR)
            linarith
      _ ≤ (goodM.card : ℝ) * ((1 - (1 / 2 : ℝ) ^ (k + 4)) * (layerQ k : ℝ)) :=
            mul_le_mul_of_nonneg_right ih (mul_nonneg h1_sub_nonneg hQ_posR)
      _ ≤ _ := hsum_ge

private lemma h_ge_of_hasLayeredChain {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hl : HasLayeredChain k n) : k ≤ h n := by
  obtain ⟨s, hslen, hvalid, hlay⟩ := hl
  have hle_n : k ≤ n := by
    have hget_ge : ∀ i (hi : i < s.length), i + 1 ≤ s[i] := by
      intro i
      induction i with
      | zero =>
        intro hi
        have hpr := (hvalid.2 _ (𝔛                hi)).2
        exact hpr.one_le
      | succ i ih =>
        intro hi
        have hlt := (𝓣.mp                        hvalid.1 i hi).1
        have hprev := ih (by omega)
        omega
    have hk_le : k ≤ s[k - 1]'(by omega) := by
      have := hget_ge (k - 1) (by omega)
      omega
    have hdvd : s[k - 1]'(by omega) ∣ n := (hvalid.2 _ (𝔛                (by omega))).1
    exact hk_le.trans (𝓱             (by omega) hdvd)
  exact Nat.le_findGreatest hle_n ⟨s, hslen, hvalid⟩

private theorem main_proof : OMA.R_Erdos696_erdos_696_R2.H2 := by
  unfold OMA.R_Erdos696_erdos_696_R2.H2
  rw [Filter.frequently_atTop]
  intro N
  let k := max N 5
  have hk5 : 5 ≤ k := le_max_right N 5
  have hkN : N ≤ k := le_max_left N 5
  let x := prefixM k
  have hx_ge_N : N ≤ x := by
    have h1 : k ≤ 2 ^ k := 𝔑.le                  
    exact hkN.trans (h1.trans (prefixM_ge_two_pow k))
  refine ⟨x, hx_ge_N, ?_⟩
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast prefixM_pos k
  have hx_ge32 : 32 ≤ x := by
    have h1 : 32 ≤ 2 ^ k := by
      have : 2 ^ 5 ≤ 2 ^ k := 𝒯                    (by norm_num) hk5
      omega
    exact h1.trans (prefixM_ge_two_pow k)
  let badSet : Set ℕ := {n : ℕ | 4 * h n < Real.iteratedLog (n : ℝ)}
  let goodFin : Finset ℕ := (𝒞            x).filter (HasLayeredChain k)
  let badFin : Finset ℕ := ((𝒞            x).filter (fun n => ¬ HasLayeredChain k n)) ∪ {0}
  have hsub : (badSet ∩ 𝓬       ) ∩ Set.Iio x ⊆ (badFin : Set ℕ) := by
    intro n hn
    obtain ⟨⟨hnS, -⟩, hnx⟩ := hn
    change 4 * h n < Real.iteratedLog (n : ℝ) at hnS
    change n < x at hnx
    rw [𝔞             ]
    by_cases hn0 : n = 0
    · exact 𝕣                      _ (𝓪.mpr                    hn0)
    · apply 𝕤                    
      refine 𝒜.mpr                 ⟨𝒪.mpr                hnx, ?_⟩
      intro hlay
      have hge : k ≤ h n := h_ge_of_hasLayeredChain (by omega) (by omega) hlay
      have hiter_n : Real.iteratedLog (n : ℝ) ≤ Real.iteratedLog (x : ℝ) :=
        iteratedLog_mono (by exact_mod_cast hnx.le)
      have hiter_x : Real.iteratedLog (x : ℝ) ≤ 3 * k + 5 := iteratedLog_prefixM_le k
      omega
  have hbad_card : (badFin.card : ℝ) ≤ (x : ℝ) - (goodFin.card : ℝ) + 1 := by
    have h1 : badFin.card ≤ ((𝒞            x).filter (fun n => ¬ HasLayeredChain k n)).card + 1 :=
      (𝕫                    _ _).trans (by simp)
    have h2 : goodFin.card + ((𝒞            x).filter (fun n => ¬ HasLayeredChain k n)).card = x := by
      have := card_filter_add_card_filter_not (𝒞            x) (HasLayeredChain k)
      simpa [𝓚                ] using this
    have h1R : (badFin.card : ℝ) ≤
        (((𝒞            x).filter (fun n => ¬ HasLayeredChain k n)).card : ℝ) + 1 := by
      exact_mod_cast h1
    have h2R : (goodFin.card : ℝ) +
        (((𝒞            x).filter (fun n => ¬ HasLayeredChain k n)).card : ℝ) = (x : ℝ) := by
      exact_mod_cast h2
    linarith
  have hgeom_sum : ∑ j ∈ 𝒞            k, (1 / 2 : ℝ) ^ (j + 4) ≤ 1 / 8 := by
    have hrew : ∑ j ∈ 𝒞            k, (1 / 2 : ℝ) ^ (j + 4) =
        (1 / 16 : ℝ) * ∑ j ∈ 𝒞            k, (1 / 2 : ℝ) ^ j := by
      rw [𝔜             ]
      refine 𝓷                rfl fun j _ => ?_
      rw [pow_add]
      norm_num
      ring
    rw [hrew]
    have hle := geom_sum_le_inv_one_sub (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) k
    have hinv : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    linarith
  have hgood_ge : (7 / 8 : ℝ) * (x : ℝ) ≤ (goodFin.card : ℝ) := by
    have hd := layered_density_ge k
    nlinarith
  have hncard_le : (((badSet ∩ 𝓬       ) ∩ Set.Iio x).ncard : ℝ) ≤ (badFin.card : ℝ) := by
    have h1 : ((badSet ∩ 𝓬       ) ∩ Set.Iio x).ncard ≤ badFin.card := by
      rw [← 𝔊                   ]
      exact Set.ncard_le_ncard hsub badFin.finite_toSet
    exact_mod_cast h1
  have hden : ((𝓬        ∩ Set.Iio x).ncard : ℝ) = (x : ℝ) := by
    have : (𝓬        ∩ Set.Iio x : Set ℕ) = ((𝒞            x : Finset ℕ) : Set ℕ) := by
      ext n
      simp
    rw [this, 𝔊                   , 𝓚                ]
  change (((badSet ∩ 𝓬       ) ∩ Set.Iio x).ncard : ℝ) /
      ((𝓬        ∩ Set.Iio x).ncard : ℝ) ≤ 3 / 4
  rw [hden, div_le_iff₀ hx_pos]
  have hx32R : (32 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_ge32
  linarith

end OMA.Erdos696R2H2

theorem OMA.solution : OMA.R_Erdos696_erdos_696_R2.H2 := OMA.Erdos696R2H2.main_proof
