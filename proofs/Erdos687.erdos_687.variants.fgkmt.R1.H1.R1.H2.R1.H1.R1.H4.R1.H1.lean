import OMAReductions.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib
open ENNReal renaming ofReal_lt_top → 𝓇
open Filter.Eventually renaming of_forall → 𝓊
open Finset renaming mem_filter → 𝒢,sum_le_sum_of_subset_of_nonneg → 𝒥,sum_congr → 𝒩,range → 𝒪,mem_Icc → 𝒬,Icc → 𝒲,univ_eq_attach → 𝒾,mul_sum → 𝒿,sum_nonneg → 𝓀,prod_congr → 𝓁,Ioc → 𝓌,prod_attach → 𝓍,sum_le_sum → 𝓏,prod_pos → 𝓒,prod_mul_distrib → 𝓔,prod_inv_distrib → 𝓖,sum_sdiff → 𝓗,mem_image → 𝓘,sum_insert → 𝓥,mem_sdiff → 𝓧,sum_range_succ → 𝓪,prod_univ_sum → 𝓭,sum_eq_zero → 𝓯,prod_le_one → 𝓰,mem_biUnion → 𝓱,sum_filter → 𝓵,mem_sigma → 𝓹,sum_mul → 𝔀,mem_coe → 𝔁,mem_Ioc → 𝔂,prod_ne_zero_iff → 𝔈,sum_sub_distrib → 𝔍,dvd_prod_of_mem → 𝔎,prod_eq_single → 𝔐,mem_singleton → 𝔓,sum_empty → 𝔚,mem_range → 𝔛,mem_univ → 𝔞,sum_sigma → 𝔳,sum_product → 𝔴,sum_nbij → 𝔵,sum_image_le_of_nonneg → 𝔶,sum_image → 𝔷,sum_eq_single → 𝔸,sum_comm → 𝔹,sum_biUnion → 𝔾,sum_attach → 𝕀,sum_add_distrib → 𝕁,single_le_sum → 𝕂,prod_le_prod → 𝕃,prod_dvd_prod_of_subset → 𝕄,prod_div_distrib → 𝕆,prod_const_one → 𝕊,mem_product → 𝕌,mem_insert → 𝕍,mem_erase → 𝕎,erase_eq_of_notMem → 𝕏,disjoint_left → 𝕐,add_sum_erase → 𝕒,Ioc_eq_empty → 𝕓
open Fintype renaming piFinset → 𝒵,mem_piFinset → 𝓬
open MeasureTheory renaming integral_const_mul → 𝒦,setIntegral_congr_fun → 𝒷,setIntegral_const → 𝒽,setIntegral_mono_on → 𝓅,integral_finsetSum → 𝓆,integral_Ioc_eq_integral_Ioo → 𝓈,integral_Icc_eq_integral_Ioc → 𝓉,integral_add → 𝓙,setIntegral_indicator → 𝓩,integral_sub → 𝓲,setIntegral_congr_ae → 𝔩,integral_integral_swap → 𝔪,integral_indicator → 𝔫,integral_congr_ae → 𝔬,integral_Ico_eq_integral_Ioc → 𝔭
open Nat renaming prime_of_mem_primeFactors → 𝒞,factorization_eq_zero_of_not_dvd → 𝒯,dvd_of_mem_primeFactors → 𝒰,Coprime → 𝒱,primesLE → 𝒳,mem_primeFactors → 𝒴,prod_primeFactors_of_squarefree → 𝒻,factorization_eq_zero_of_not_prime → 𝓂,cast_nonneg → 𝓃,mem_primesLE → 𝓋,factorization_le_iff_dvd → 𝓐,factorization_pow → 𝓑,totient_pos → 𝓜,prime_dvd_prime_iff_eq → 𝓦,le_of_dvd → 𝓨,le_floor → 𝓫,factorization_mul → 𝓮,cast_zero → 𝓴,eq_zero_or_pos → 𝓶,floor_le → 𝓺,le_induction → 𝓼,zero_le → 𝓽,dvd_gcd → 𝓾,div_le_self → 𝔃,totient_le → 𝔄,eq_of_factorization_eq → 𝔅,coprime_iff_gcd_eq_one → 𝔇,support_factorization → 𝔉,prod_primeFactors_dvd → 𝔊,exists_prime_and_dvd → 𝔏,pos_of_mul_pos_left → 𝔒,factorization_prod → 𝔔,lt_floor_add_one → 𝔖,pow_le_pow_left → 𝔗,mul_div_cancel' → 𝔘,lt_two_pow_self → 𝔙,lt_div_mul_add → 𝔜,gcd_dvd_right → 𝔡,totient_zero → 𝔣,gcd_dvd_left → 𝔤,div_eq_of_lt → 𝔥,ordProj_dvd → 𝔦,floor_mono → 𝔨
open Nat.Prime renaming factorization_pos_of_dvd → 𝒹,dvd_iff_one_le_factorization → 𝔰,dvd_factorial → 𝔱
open Real renaming log → 𝒜,log_nonneg → 𝒶,norm_eq_abs → 𝒸,log_le_iff_le_exp → 𝓎,log_le_log → 𝓓,volume_Ioo → 𝓚,exp_nonneg → 𝓛,log_pos → 𝓠,exp → 𝓢,volume_real_Ioo_of_le → 𝓣,log_pow → 𝓷,log_div → 𝓸,one_sub_inv_le_log_of_pos → 𝓻,one_le_exp → 𝓿,le_log_iff_exp_le → 𝔑,exp_le_exp → 𝔢,log_prod → 𝔧,volume_Icc → 𝕔,lt_log_iff_exp_lt → 𝕕,log_zero → 𝕖,log_one → 𝕗,log_nat_eq_sum_factorization → 𝕘,log_lt_iff_lt_exp → 𝕙,log_le_sub_one_of_pos → 𝕚,log_le_log_iff → 𝕛
open Set renaming indicator → 𝓳,mem_inter_iff → 𝔟,mem_Iio → 𝔮,mem_Icc → 𝔯


-- Step Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1: hypothesis H1 of reduction Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H4.R1
-- Credit: @carterleffen

/-!
# Primorial, Mertens Upper Bound, and 1D Antitone Abel Summation over Squarefree Coprime Integers

Proves `OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1`:

1. Chebyshev primorial bound `∏_{p ≤ N} p ≤ 4 ^ N`,
2. Weak Mertens upper bound `∑_{A < p ≤ B} 1 / p ≤ log (log B) - log (log A) + 5`,
3. Two-sided evaluation and higher-moment upper bounds for 1D antitone sums
   `∑_{n ≤ exp(M α_s), μ²(n)=1, (n,K)=1} (log n / α_s)^k * h(log n / α_s) / φ(n)`
   via layer-cake representation, Möbius-sieved harmonic sums, and squarefree Dirichlet-series
   comparison.
-/

namespace SelbergPart1

open Finset Filter Real MeasureTheory
open scoped Classical

/- ## Section 1: Primorial and Weak Mertens Upper Bound -/

lemma primorial_le_four_pow (N : ℕ) :
    (∏ p ∈ 𝒳            N, (p : ℝ)) ≤ (4 : ℝ) ^ N := by
  have hpos : 0 < ∏ p ∈ 𝒳            N, (p : ℝ) :=
    𝓒               fun p hp => by
      exact_mod_cast (𝓋.mp                hp).2.pos
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ N := by positivity
  rw [← 𝕛                   hpos h4pos, 𝔧             (fun p hp => by
    exact_mod_cast (𝓋.mp                hp).2.ne_zero)]
  have hth : ∑ p ∈ 𝒳            N, 𝒜        (p : ℝ) = Chebyshev.theta N :=
    (Chebyshev.theta_eq_sum_primesLE_log N).symm
  rw [hth, 𝓷           ]
  have hle := Chebyshev.theta_le_log4_mul_x (𝓃               N : (0 : ℝ) ≤ N)
  linarith

private lemma log_factorial_eq_sum (N : ℕ) :
    𝒜        (N.factorial : ℝ) =
      ∑ p ∈ 𝒳            N, ((N.factorial.factorization p : ℕ) : ℝ) * 𝒜        p := by
  rw [𝕘                                ]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [𝔉                        , 𝒴                   ] at hp
    rw [𝓋               ]
    exact ⟨(𝔱                       hp.1).1 hp.2.1, hp.1⟩
  · intro p _; simp

private lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [𝔥                h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := 𝕂                    (f := fun i => N / p ^ i) (fun _ _ => 𝓽           _) h1
  simpa using this

private lemma real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := 𝔜                  (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

private lemma log_factorial_le (N : ℕ) : 𝒜        (N.factorial : ℝ) ≤ N * 𝒜        N := by
  rcases 𝓶                  N with rfl | hN
  · simp
  rw [← 𝓷           ]
  apply 𝓓               (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

lemma sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ 𝒳            N, 𝒜        p / p ≤ 𝒜        N + 𝒜        4 := by
  rcases 𝓶                  N with rfl | hN
  · simp only [Nat.primesLE_zero, 𝔚               , 𝓴            , 𝕖            , zero_add]
    exact 𝒶               (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ 𝒳            N, 𝒜        p * ((N : ℝ) / p - 1) ≤ 𝒜        (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply 𝓏                
    intro p hp
    have hpp := (𝓋.mp                hp).2
    have hl : 0 ≤ 𝒜        p := 𝒶               (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ 𝒳            N, 𝒜        p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ 𝒳            N, 𝒜        p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, 𝒿             , ← 𝔍                     ]
    apply 𝒩                rfl; intro p _; ring
  have hth := Chebyshev.theta_le_log4_mul_x (𝓃               N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ 𝒳            N, 𝒜        p / p ≤ N * (𝒜        N + 𝒜        4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

private lemma sum_primesLE_succ (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ 𝒳            (N + 1), f p =
      (∑ p ∈ 𝒳            N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [𝓥                , add_comm]
    intro hm
    have := (𝓋.mp                hm).1
    omega
  · simp

lemma sum_inv_primes_sdiff_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ 𝒳            B \ 𝒳            A, (1 : ℝ) / p ≤
      𝒜        (𝒜        B) - 𝒜        (𝒜        A) + 5 := by
  set S : ℕ → ℝ := fun n => ∑ p ∈ 𝒳            n, 𝒜        p / p
  set F : ℕ → ℝ := fun n => ∑ p ∈ 𝒳            n, (1 : ℝ) / p
  have hsub : 𝒳            A ⊆ 𝒳            B := fun p hp => by
    rw [𝓋               ] at hp ⊢; exact ⟨hp.1.trans hAB, hp.2⟩
  have hFdiff : ∑ p ∈ 𝒳            B \ 𝒳            A, (1 : ℝ) / p = F B - F A := by
    have := 𝓗                hsub (f := fun p : ℕ => (1 : ℝ) / p)
    linarith
  rw [hFdiff]
  -- Telescoping bound by induction on B >= A:
  -- F B - F A - S B / log B + S A / log A <= (log (log B) - log (log A)) + log 4 * (1 / log A - 1 / log B)
  have htele : ∀ n, A ≤ n →
      F n - F A - S n / 𝒜        n + S A / 𝒜        A ≤
        (𝒜        (𝒜        n) - 𝒜        (𝒜        A)) +
          𝒜        4 * (1 / 𝒜        A - 1 / 𝒜        n) := by
    intro n hn
    induction n, hn using 𝓼                with
    | base => simp
    | succ k hk ih =>
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (hA.trans hk)
      have hlogk : 0 < 𝒜        (k : ℝ) := 𝓠            (by linarith)
      have hlogk1 : 𝒜        (k : ℝ) ≤ 𝒜        ((k + 1 : ℕ) : ℝ) :=
        𝓓               (by linarith) (by push_cast; linarith)
      have hlogk1_pos : 0 < 𝒜        ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlogk hlogk1
      have hstepF : F (k + 1) - F k = (S (k + 1) - S k) / 𝒜        ((k + 1 : ℕ) : ℝ) := by
        dsimp only [F, S]
        rw [sum_primesLE_succ, sum_primesLE_succ]
        split_ifs with hp
        · have hl : 0 < 𝒜        ((k + 1 : ℕ) : ℝ) := hlogk1_pos
          field_simp; ring
        · simp
      have hident : (F (k + 1) - F A - S (k + 1) / 𝒜        ((k + 1 : ℕ) : ℝ) + S A / 𝒜        A) -
          (F k - F A - S k / 𝒜        k + S A / 𝒜        A) =
          S k * (1 / 𝒜        k - 1 / 𝒜        ((k + 1 : ℕ) : ℝ)) := by
        have h1 : F (k + 1) - F k = (S (k + 1) - S k) / 𝒜        ((k + 1 : ℕ) : ℝ) := hstepF
        have : (F (k + 1) - F A - S (k + 1) / 𝒜        ((k + 1 : ℕ) : ℝ) + S A / 𝒜        A) -
            (F k - F A - S k / 𝒜        k + S A / 𝒜        A) =
            (F (k + 1) - F k) - (S (k + 1) - S k) / 𝒜        ((k + 1 : ℕ) : ℝ) +
              S k * (1 / 𝒜        k - 1 / 𝒜        ((k + 1 : ℕ) : ℝ)) := by ring
        rw [this, h1]; ring
      have hdiff_nn : 0 ≤ 1 / 𝒜        k - 1 / 𝒜        ((k + 1 : ℕ) : ℝ) := by
        rw [sub_nonneg]; exact one_div_le_one_div_of_le hlogk hlogk1
      have hSk : S k ≤ 𝒜        k + 𝒜        4 := sum_log_div_le_nat k
      have hlog_step : 𝒜        k * (1 / 𝒜        k - 1 / 𝒜        ((k + 1 : ℕ) : ℝ)) ≤
          𝒜        (𝒜        ((k + 1 : ℕ) : ℝ)) - 𝒜        (𝒜        k) := by
        have hq : 0 < 𝒜        ((k + 1 : ℕ) : ℝ) / 𝒜        k := div_pos hlogk1_pos hlogk
        have hlo := 𝓻                              hq
        rw [inv_div, 𝓸            hlogk1_pos.ne' hlogk.ne'] at hlo
        have heq : 𝒜        k * (1 / 𝒜        k - 1 / 𝒜        ((k + 1 : ℕ) : ℝ)) =
            1 - 𝒜        k / 𝒜        ((k + 1 : ℕ) : ℝ) := by
          field_simp [hlogk.ne', hlogk1_pos.ne']
        linarith
      have hstep : S k * (1 / 𝒜        k - 1 / 𝒜        ((k + 1 : ℕ) : ℝ)) ≤
          (𝒜        (𝒜        ((k + 1 : ℕ) : ℝ)) - 𝒜        (𝒜        k)) +
            𝒜        4 * (1 / 𝒜        k - 1 / 𝒜        ((k + 1 : ℕ) : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right hSk hdiff_nn
        linarith
      linarith
  have hB := htele B hAB
  have hA2 : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast (hA.trans hAB)
  have hlogA : 0 < 𝒜        (A : ℝ) := 𝓠            (by linarith)
  have hlogB : 0 < 𝒜        (B : ℝ) := 𝓠            (by linarith)
  have hSA_nn : 0 ≤ S A := 𝓀                 fun p hp =>
    div_nonneg (𝒶               (by exact_mod_cast (𝓋.mp                hp).2.one_lt.le))
      (𝓃               p)
  have hSB : S B / 𝒜        B ≤ 1 + 𝒜        4 / 𝒜        2 := by
    have h1 := sum_log_div_le_nat B
    have h2 : S B / 𝒜        B ≤ (𝒜        B + 𝒜        4) / 𝒜        B :=
      div_le_div_of_nonneg_right h1 hlogB.le
    have h3 : (𝒜        B + 𝒜        4) / 𝒜        B = 1 + 𝒜        4 / 𝒜        B := by
      field_simp [hlogB.ne']
    have h4 : 𝒜        4 / 𝒜        B ≤ 𝒜        4 / 𝒜        2 :=
      div_le_div_of_nonneg_left (𝒶               (by norm_num)) (𝓠            (by norm_num))
        (𝓓               (by norm_num) hB2)
    linarith
  have hlog4_div : 𝒜        4 / 𝒜        2 = 2 := by
    have : 𝒜        (4 : ℝ) = 𝒜        ((2 : ℝ) ^ (2 : ℕ)) := by norm_num
    rw [this, 𝓷           ]
    have h2pos : (0 : ℝ) < 𝒜        2 := 𝓠            (by norm_num)
    field_simp [h2pos.ne']
    norm_num
  have hlog4A : 𝒜        4 * (1 / 𝒜        A - 1 / 𝒜        B) ≤ 2 := by
    have h1 : 1 / 𝒜        A - 1 / 𝒜        B ≤ 1 / 𝒜        2 := by
      have h0 : 0 ≤ 1 / 𝒜        B := by positivity
      have hle : 1 / 𝒜        A ≤ 1 / 𝒜        2 :=
        one_div_le_one_div_of_le (𝓠            (by norm_num)) (𝓓               (by norm_num) hA2)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (𝒶               (by norm_num : (1 : ℝ) ≤ 4))
    have h3 : 𝒜        4 * (1 / 𝒜        2) = 𝒜        4 / 𝒜        2 := by ring
    linarith
  have hSA_div : 0 ≤ S A / 𝒜        A := div_nonneg hSA_nn hlogA.le
  linarith

/- ## Section 2: Elementary Harmonic, Coprime Harmonic, and Squarefree Totient Sums -/

noncomputable def H_harm (N : ℕ) : ℝ := ∑ m ∈ 𝒲          1 N, (1 : ℝ) / m

noncomputable def H_cop (K N : ℕ) : ℝ :=
  ∑ m ∈ (𝒲          1 N).filter (fun m => 𝒱           m K), (1 : ℝ) / m

noncomputable def M_sqf (K N : ℕ) : ℝ :=
  ∑ n ∈ (𝒲          1 N).filter (fun n => Squarefree n ∧ 𝒱           n K),
    (1 : ℝ) / (n.totient : ℝ)

lemma H_harm_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) : H_harm N₁ ≤ H_harm N₂ := by
  apply 𝒥                                    
  · intro m hm; simp only [mem_Icc] at hm ⊢; omega
  · intro m _ _; positivity

lemma H_cop_mono (K : ℕ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) : H_cop K N₁ ≤ H_cop K N₂ := by
  apply 𝒥                                    
  · intro m hm; simp only [mem_filter, mem_Icc] at hm ⊢; exact ⟨⟨hm.1.1, hm.1.2.trans h⟩, hm.2⟩
  · intro m _ _; positivity

lemma M_sqf_mono (K : ℕ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) : M_sqf K N₁ ≤ M_sqf K N₂ := by
  apply 𝒥                                    
  · intro m hm; simp only [mem_filter, mem_Icc] at hm ⊢; exact ⟨⟨hm.1.1, hm.1.2.trans h⟩, hm.2⟩
  · intro m _ _; positivity

lemma log_succ_le_H_harm (N : ℕ) : 𝒜        ((N + 1 : ℕ) : ℝ) ≤ H_harm N := by
  induction N with
  | zero => simp [H_harm]
  | succ k ih =>
    have hsplit : H_harm (k + 1) = H_harm k + 1 / ((k + 1 : ℕ) : ℝ) := by
      dsimp only [H_harm]
      have : 𝒲          1 (k + 1) = insert (k + 1) (𝒲          1 k) := by
        ext m; simp only [mem_Icc, mem_insert]; omega
      rw [this, 𝓥                 (by simp), add_comm]
    rw [hsplit]
    have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    have hstep : 𝒜        ((k + 2 : ℕ) : ℝ) - 𝒜        ((k + 1 : ℕ) : ℝ) ≤
        1 / ((k + 1 : ℕ) : ℝ) := by
      rw [← 𝓸            hk2.ne' hk1.ne']
      have hle := 𝕚                          (div_pos hk2 hk1)
      have heq : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk1.ne']; ring
      linarith
    linarith

lemma H_harm_le_log_add_one (N : ℕ) (hN : 1 ≤ N) : H_harm N ≤ 𝒜        (N : ℝ) + 1 := by
  induction N, hN using 𝓼                with
  | base => simp [H_harm]
  | succ k hk ih =>
    have hsplit : H_harm (k + 1) = H_harm k + 1 / ((k + 1 : ℕ) : ℝ) := by
      dsimp only [H_harm]
      have : 𝒲          1 (k + 1) = insert (k + 1) (𝒲          1 k) := by
        ext m; simp only [mem_Icc, mem_insert]; omega
      rw [this, 𝓥                 (by simp), add_comm]
    rw [hsplit]
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ 𝒜        ((k + 1 : ℕ) : ℝ) - 𝒜        (k : ℝ) := by
      rw [← 𝓸            hk1pos.ne' hkpos.ne']
      have hlo := 𝓻                              (div_pos hk1pos hkpos)
      rw [inv_div] at hlo
      have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk1pos.ne']; ring
      linarith
    linarith

lemma H_harm_sub_le_log_add_one (N a : ℕ) (hN : 1 ≤ N) (ha : 1 ≤ a) :
    H_harm N - H_harm (N / a) ≤ 𝒜        (a : ℝ) + 1 := by
  by_cases hle : a ≤ N
  · have hdiv_pos : 1 ≤ N / a := Nat.div_pos hle ha
    have h1 := H_harm_le_log_add_one N hN
    have h2 := log_succ_le_H_harm (N / a)
    have h3 : (N : ℝ) / (a : ℝ) ≤ ((N / a + 1 : ℕ) : ℝ) := by
      have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
      have hlt := 𝔜                  (a := N) ha
      have hlt' : (N : ℝ) < ((N / a : ℕ) : ℝ) * a + a := by exact_mod_cast hlt
      rw [div_le_iff₀ ha_pos]; push_cast; linarith
    have hlog : 𝒜        (N : ℝ) - 𝒜        (a : ℝ) ≤ 𝒜        ((N / a + 1 : ℕ) : ℝ) := by
      rw [← 𝓸            (by positivity) (by positivity)]
      exact 𝓓               (by positivity) h3
    linarith
  · have hdiv0 : N / a = 0 := 𝔥                (by omega)
    rw [hdiv0]
    have h0 : H_harm 0 = 0 := by simp [H_harm]
    rw [h0, sub_zero]
    have h1 := H_harm_le_log_add_one N hN
    have h2 : 𝒜        (N : ℝ) ≤ 𝒜        (a : ℝ) :=
      𝓓               (by positivity) (by exact_mod_cast (by omega : N ≤ a))
    linarith

lemma H_cop_sub_le_log_add_one (K N a : ℕ) (hN : 1 ≤ N) (ha : 1 ≤ a) :
    H_cop K N - H_cop K (N / a) ≤ 𝒜        (a : ℝ) + 1 := by
  have hsub : (𝒲          1 (N / a)).filter (fun m => 𝒱           m K) ⊆
      (𝒲          1 N).filter (fun m => 𝒱           m K) := by
    intro m hm
    simp only [mem_filter, mem_Icc] at hm ⊢
    exact ⟨⟨hm.1.1, hm.1.2.trans (𝔃               N a)⟩, hm.2⟩
  have hsub2 : 𝒲          1 (N / a) ⊆ 𝒲          1 N := by
    intro m hm; simp only [mem_Icc] at hm ⊢; exact ⟨hm.1, hm.2.trans (𝔃               N a)⟩
  have hd1 : H_cop K N - H_cop K (N / a) =
      ∑ m ∈ ((𝒲          1 N).filter (fun m => 𝒱           m K)) \
        ((𝒲          1 (N / a)).filter (fun m => 𝒱           m K)), (1 : ℝ) / m := by
    dsimp only [H_cop]
    have := 𝓗                hsub (f := fun m : ℕ => (1 : ℝ) / m)
    linarith
  have hd2 : H_harm N - H_harm (N / a) =
      ∑ m ∈ (𝒲          1 N) \ (𝒲          1 (N / a)), (1 : ℝ) / m := by
    dsimp only [H_harm]
    have := 𝓗                hsub2 (f := fun m : ℕ => (1 : ℝ) / m)
    linarith
  have hle : H_cop K N - H_cop K (N / a) ≤ H_harm N - H_harm (N / a) := by
    rw [hd1, hd2]
    apply 𝒥                                    
    · intro m hm
      rw [𝓧               , 𝒢                , 𝒢                ] at hm
      rw [𝓧               ]
      exact ⟨hm.1.1, fun h => hm.2 ⟨h, hm.1.2⟩⟩
    · intro m _ _; positivity
  exact hle.trans (H_harm_sub_le_log_add_one N a hN ha)

private lemma geom_sum_inv_prime (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ∑ j ∈ 𝒪            (k + 1), (1 : ℝ) / ((p : ℝ) ^ j) =
      ((p : ℝ) / ((p : ℝ) - 1)) * (1 - (1 : ℝ) / ((p : ℝ) ^ (k + 1))) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (1 : ℝ) / (p : ℝ) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq (by linarith)]; linarith
  have hgeom := geom_sum_eq h1 (k + 1)
  have hrew : (∑ j ∈ 𝒪            (k + 1), (1 : ℝ) / ((p : ℝ) ^ j)) =
      ∑ j ∈ 𝒪            (k + 1), ((1 : ℝ) / (p : ℝ)) ^ j := by
    apply 𝒩                rfl; intro j _; rw [one_div_pow]
  rw [hrew, hgeom, one_div_pow]
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h1mp : (1 : ℝ) - (p : ℝ) ≠ 0 := by linarith
  have h1p1 : (1 : ℝ) / (p : ℝ) - 1 = (1 - (p : ℝ)) / (p : ℝ) := by field_simp [hp0]
  rw [h1p1]
  field_simp [hp0, hpm1, h1mp]
  ring

private lemma geom_sum_mul_inv_prime_le (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ∑ j ∈ 𝒪            (k + 1), (j : ℝ) / ((p : ℝ) ^ j) ≤
      ((p : ℝ) / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hident : ((p : ℝ) - 1) / (p : ℝ) *
      (∑ j ∈ 𝒪            (k + 1), (j : ℝ) / ((p : ℝ) ^ j)) =
      (1 / (p : ℝ)) * (∑ j ∈ 𝒪            k, (1 : ℝ) / ((p : ℝ) ^ j)) -
        (k : ℝ) / ((p : ℝ) ^ (k + 1)) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [𝓪                     (f := fun j => (j : ℝ) / ((p : ℝ) ^ j)), mul_add, ih,
        𝓪                     (f := fun j => (1 : ℝ) / ((p : ℝ) ^ j)), mul_add]
      have hpow1 : (p : ℝ) ^ (m + 1) = (p : ℝ) ^ m * (p : ℝ) := pow_succ (p : ℝ) m
      have hpow2 : (p : ℝ) ^ (m + 2) = (p : ℝ) ^ m * (p : ℝ) ^ 2 := by rw [pow_succ, pow_succ]; ring
      have hpm : (p : ℝ) ^ m ≠ 0 := pow_ne_zero m hp0.ne'
      push_cast
      rw [hpow1, hpow2]
      field_simp [hp0.ne', hpm]
      ring
  have hstep : ((p : ℝ) - 1) / (p : ℝ) *
      (∑ j ∈ 𝒪            (k + 1), (j : ℝ) / ((p : ℝ) ^ j)) ≤
      (1 / (p : ℝ)) * (∑ j ∈ 𝒪            (k + 1), (1 : ℝ) / ((p : ℝ) ^ j)) := by
    rw [hident]
    have hsub : ∑ j ∈ 𝒪            k, (1 : ℝ) / ((p : ℝ) ^ j) ≤
        ∑ j ∈ 𝒪            (k + 1), (1 : ℝ) / ((p : ℝ) ^ j) := by
      rw [𝓪                    ]; linarith [show (0 : ℝ) ≤ 1 / ((p : ℝ) ^ k) by positivity]
    have h1 := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
    have h2 : (0 : ℝ) ≤ (k : ℝ) / ((p : ℝ) ^ (k + 1)) := by positivity
    linarith
  have hgeom := geom_sum_inv_prime p hp k
  have hle : ∑ j ∈ 𝒪            (k + 1), (1 : ℝ) / ((p : ℝ) ^ j) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    rw [hgeom]
    have hsub : 1 - (1 : ℝ) / ((p : ℝ) ^ (k + 1)) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / ((p : ℝ) ^ (k + 1)) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left hsub (div_nonneg hp0.le hpm1.le)
    linarith
  have hcomb : ((p : ℝ) - 1) / (p : ℝ) *
      (∑ j ∈ 𝒪            (k + 1), (j : ℝ) / ((p : ℝ) ^ j)) ≤
      (1 / (p : ℝ)) * ((p : ℝ) / ((p : ℝ) - 1)) :=
    hstep.trans (mul_le_mul_of_nonneg_left hle (by positivity))
  have hpos : (0 : ℝ) < ((p : ℝ) - 1) / (p : ℝ) := div_pos hpm1 hp0
  have hfinal := (le_div_iff₀' hpos).mpr hcomb
  refine hfinal.trans_eq ?_
  field_simp [hp0.ne', hpm1.ne']

private lemma totient_div_eq_prod (K : ℕ) (hK : 1 ≤ K) :
    (K.totient : ℝ) / (K : ℝ) = ∏ p ∈ K.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
  have hK0 : K ≠ 0 := by omega
  have htot := Nat.totient_eq_mul_prod_factors K
  have hcast : (K.totient : ℚ) = (K : ℚ) * ∏ p ∈ K.primeFactors, (1 - (p : ℚ)⁻¹) := htot
  have hreal : (K.totient : ℝ) = (K : ℝ) * ∏ p ∈ K.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    have := congrArg (Rat.cast (K := ℝ)) hcast
    simpa [one_div] using this
  rw [hreal, mul_div_cancel_left₀ _ (by exact_mod_cast hK0)]

private lemma div_totient_eq_prod (K : ℕ) (hK : 1 ≤ K) :
    (K : ℝ) / (K.totient : ℝ) = ∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have htotpos : (0 : ℝ) < K.totient := by exact_mod_cast 𝓜.mpr               hK
  have h1 := totient_div_eq_prod K hK
  have hinv : (K : ℝ) / (K.totient : ℝ) = ((K.totient : ℝ) / (K : ℝ))⁻¹ := by
    field_simp [hKpos.ne', htotpos.ne']
  rw [hinv, h1, ← 𝓖                      ]
  apply 𝓁                 rfl
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒞                             hp).two_le
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]

private lemma factorization_prod_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ)
    {p : ℕ} (hp : p ∈ S) :
    (∏ q ∈ S, q ^ (e q)).factorization p = e p := by
  have hne : ∀ q ∈ S, q ^ (e q) ≠ 0 := fun q hq => pow_ne_zero _ (hS q hq).ne_zero
  rw [𝔔                      hne]
  simp only [Finsupp.finsetSum_apply]
  rw [𝔸                    p]
  · rw [𝓑                    , Finsupp.smul_apply, smul_eq_mul,
      (hS p hp).factorization_self, mul_one]
  · intro q hq hqp
    rw [𝓑                    , Finsupp.smul_apply, smul_eq_mul]
    have hndvd : ¬ p ∣ q := fun hd => hqp ((𝓦                          (hS p hp) (hS q hq)).mp hd).symm
    rw [𝒯                                    hndvd, mul_zero]
  · intro h; exact absurd hp h

private lemma factorization_prod_pow_of_not_mem {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) {p : ℕ} (hp : p ∉ S) :
    (∏ q ∈ S, q ^ (e q)).factorization p = 0 := by
  have hne : ∀ q ∈ S, q ^ (e q) ≠ 0 := fun q hq => pow_ne_zero _ (hS q hq).ne_zero
  rw [𝔔                      hne]
  simp only [Finsupp.finsetSum_apply]
  apply 𝓯                 
  intro q hq
  rw [𝓑                    , Finsupp.smul_apply, smul_eq_mul]
  have hqp : q ≠ p := fun h => hp (h ▸ hq)
  by_cases hpp : p.Prime
  · have hndvd : ¬ p ∣ q := fun hd => hqp ((𝓦                          hpp (hS q hq)).mp hd).symm
    rw [𝒯                                    hndvd, mul_zero]
  · rw [𝓂                                      q hpp, mul_zero]

private lemma factorization_prod_pow_subtype {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (e : ↥S → ℕ) {p : ℕ} (hp : p ∈ S) :
    (∏ q : ↥S, (q : ℕ) ^ (e q)).factorization p = e ⟨p, hp⟩ := by
  have hrew : (∏ q : ↥S, (q : ℕ) ^ (e q)) =
      ∏ q ∈ S, q ^ (if hq : q ∈ S then e ⟨q, hq⟩ else 0) := by
    rw [𝒾                    , ← 𝓍                  S (fun q => q ^ (if hq : q ∈ S then e ⟨q, hq⟩ else 0))]
    apply 𝓁                 rfl
    intro q _; simp [q.2]
  rw [hrew, factorization_prod_pow hS _ hp]
  simp [hp]

private lemma factorization_prod_pow_subtype_not_mem {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (e : ↥S → ℕ) {p : ℕ} (hp : p ∉ S) :
    (∏ q : ↥S, (q : ℕ) ^ (e q)).factorization p = 0 := by
  have hrew : (∏ q : ↥S, (q : ℕ) ^ (e q)) =
      ∏ q ∈ S, q ^ (if hq : q ∈ S then e ⟨q, hq⟩ else 0) := by
    rw [𝒾                    , ← 𝓍                  S (fun q => q ^ (if hq : q ∈ S then e ⟨q, hq⟩ else 0))]
    apply 𝓁                 rfl
    intro q _; simp [q.2]
  rw [hrew, factorization_prod_pow_of_not_mem hS _ hp]

private lemma H_harm_eq_sum_smooth (K N k : ℕ) (hK : 1 ≤ K) (hk : N ≤ k) :
    H_harm N =
      ∑ e ∈ 𝒵                (fun _ : ↥(K.primeFactors) => 𝒪            (k + 1)),
        (1 / ((∏ p : ↥(K.primeFactors), (p : ℕ) ^ (e p) : ℕ) : ℝ)) *
          H_cop K (N / (∏ p : ↥(K.primeFactors), (p : ℕ) ^ (e p))) := by
  set E := 𝒵                (fun _ : ↥(K.primeFactors) => 𝒪            (k + 1))
  let a : (↥(K.primeFactors) → ℕ) → ℕ := fun e => ∏ p : ↥(K.primeFactors), (p : ℕ) ^ (e p)
  have ha_pos : ∀ e, 0 < a e := fun e =>
    𝓒               fun p _ => pow_pos (𝒞                             p.2).pos _
  -- Rewrite RHS as sum over sigma type {(e, b) | e ∈ E, b ∈ (Icc 1 (N / a e)).filter (Coprime · K)}
  have hrhs : ∑ e ∈ E, (1 / ((a e : ℕ) : ℝ)) * H_cop K (N / a e) =
      ∑ x ∈ E.sigma (fun e => (𝒲          1 (N / a e)).filter (fun b => 𝒱           b K)),
        (1 : ℝ) / ((a x.1 * x.2 : ℕ) : ℝ) := by
    rw [𝔳               ]
    apply 𝒩                rfl
    intro e _
    dsimp only [H_cop]
    rw [𝒿             ]
    apply 𝒩                rfl
    intro b _
    push_cast; ring
  rw [hrhs]
  dsimp only [H_harm]
  symm
  refine 𝔵               (fun x => a x.1 * x.2) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [𝓹               , mem_filter, mem_Icc] at hx
    have h1 : 1 ≤ a x.1 * x.2 := Nat.mul_pos (ha_pos x.1) hx.2.1.1
    have h2 : a x.1 * x.2 ≤ N := (Nat.mul_le_mul_left (a x.1) hx.2.1.2).trans (Nat.mul_div_le N (a x.1))
    exact 𝒬.mpr              ⟨h1, h2⟩
  · intro x hx y hy hxy
    simp only [𝔁             , 𝓹               , 𝒢                , 𝒬             ] at hx hy
    have h_eq_e : x.1 = y.1 := by
      funext p
      have hfx := congrArg (fun n => n.factorization (p : ℕ)) hxy
      rw [𝓮                     (ha_pos x.1).ne' (by omega),
          𝓮                     (ha_pos y.1).ne' (by omega),
          Finsupp.add_apply, Finsupp.add_apply] at hfx
      have hbx : x.2.factorization (p : ℕ) = 0 := by
        apply 𝒯                                   
        intro hdvd
        have hp_dvd_K : (p : ℕ) ∣ K := 𝒰                           p.2
        have hp_dvd_gcd : (p : ℕ) ∣ Nat.gcd x.2 K := 𝓾           hdvd hp_dvd_K
        rw [hx.2.2.gcd_eq_one] at hp_dvd_gcd
        exact (𝒞                             p.2).not_dvd_one hp_dvd_gcd
      have hby : y.2.factorization (p : ℕ) = 0 := by
        apply 𝒯                                   
        intro hdvd
        have hp_dvd_K : (p : ℕ) ∣ K := 𝒰                           p.2
        have hp_dvd_gcd : (p : ℕ) ∣ Nat.gcd y.2 K := 𝓾           hdvd hp_dvd_K
        rw [hy.2.2.gcd_eq_one] at hp_dvd_gcd
        exact (𝒞                             p.2).not_dvd_one hp_dvd_gcd
      have hax : (a x.1).factorization (p : ℕ) = x.1 p :=
        factorization_prod_pow_subtype (fun q hq => 𝒞                             hq) x.1 p.2
      have hay : (a y.1).factorization (p : ℕ) = y.1 p :=
        factorization_prod_pow_subtype (fun q hq => 𝒞                             hq) y.1 p.2
      omega
    have h_eq_b : x.2 = y.2 := by
      dsimp only at hxy
      have ha_eq : a x.1 = a y.1 := congrArg a h_eq_e
      rw [ha_eq] at hxy
      exact Nat.eq_of_mul_eq_mul_left (ha_pos y.1) hxy
    exact Sigma.ext h_eq_e (heq_of_eq h_eq_b)
  · intro m hm
    simp only [𝔁             , 𝒬             ] at hm
    let e : ↥(K.primeFactors) → ℕ := fun p => m.factorization (p : ℕ)
    have ha_dvd : a e ∣ m := by
      rw [← 𝓐                            (ha_pos e).ne' (by omega)]
      intro q
      by_cases hq : q ∈ K.primeFactors
      · rw [factorization_prod_pow_subtype (fun r hr => 𝒞                             hr) e hq]
      · rw [factorization_prod_pow_subtype_not_mem (fun r hr => 𝒞                             hr) e hq]
        exact 𝓽           _
    let b : ℕ := m / a e
    have hab : a e * b = m := 𝔘                   ha_dvd
    have he_mem : e ∈ E := by
      simp only [E, 𝓬                   , mem_range]
      intro p
      have hp2 : 2 ≤ (p : ℕ) := (𝒞                             p.2).two_le
      have hpow_le : (p : ℕ) ^ (e p) ≤ m :=
        𝓨             (by omega) (𝔦               m (p : ℕ))
      have h2pow : e p < 2 ^ (e p) := 𝔙                  
      have hpow_ge : 2 ^ (e p) ≤ (p : ℕ) ^ (e p) := 𝔗                   hp2 _
      omega
    have hb_pos : 1 ≤ b := by
      have : 0 < a e * b := by omega
      exact 𝔒                       this
    have hb_le : b ≤ N / a e := by
      rw [Nat.le_div_iff_mul_le (ha_pos e), mul_comm, hab]
      exact hm.2
    have hb_cop : 𝒱           b K := by
      rw [𝔇                         ]
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := 𝔏                        hne
      have hpb : p ∣ b := hpdvd.trans (𝔤                b K)
      have hpK : p ∣ K := hpdvd.trans (𝔡                 b K)
      have hp_mem : p ∈ K.primeFactors := 𝒴.mpr                    ⟨hp, hpK, by omega⟩
      have hfm := congrArg (fun n => n.factorization p) hab
      rw [𝓮                     (ha_pos e).ne' (by omega), Finsupp.add_apply] at hfm
      have hfa : (a e).factorization p = m.factorization p :=
        factorization_prod_pow_subtype (fun r hr => 𝒞                             hr) e hp_mem
      have hfb_pos : 0 < b.factorization p :=
        𝒹                                  hp (by omega) hpb
      omega
    refine ⟨⟨e, b⟩, ?_, hab⟩
    simp only [𝔁             , 𝓹               , 𝒢                , 𝒬             ]
    exact ⟨he_mem, ⟨hb_pos, hb_le⟩, hb_cop⟩
  · intro x _; rfl

lemma H_cop_bounds (K N : ℕ) (hK : 1 ≤ K) (hN : 1 ≤ N) :
    ((K.totient : ℝ) / (K : ℝ)) * H_harm N ≤ H_cop K N ∧
      H_cop K N ≤ ((K.totient : ℝ) / (K : ℝ)) * H_harm N + 1 +
        ∑ p ∈ K.primeFactors, 𝒜        (p : ℝ) / ((p : ℝ) - 1) := by
  set αK := (K.totient : ℝ) / (K : ℝ)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have htotpos : (0 : ℝ) < K.totient := by exact_mod_cast 𝓜.mpr               hK
  have hαpos : 0 < αK := div_pos htotpos hKpos
  have hinv_eq : (K : ℝ) / (K.totient : ℝ) = ∏ p ∈ K.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) :=
    div_totient_eq_prod K hK
  -- Sum of 1 / a(e) over E_k
  have hsum_inv : ∀ k : ℕ,
      ∑ e ∈ 𝒵                (fun _ : ↥(K.primeFactors) => 𝒪            (k + 1)),
        (1 / ((∏ p : ↥(K.primeFactors), (p : ℕ) ^ (e p) : ℕ) : ℝ)) =
      ((K : ℝ) / (K.totient : ℝ)) *
        ∏ p ∈ K.primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ (k + 1))) := by
    intro k
    have h1 : ∑ e ∈ 𝒵                (fun _ : ↥(K.primeFactors) => 𝒪            (k + 1)),
        (1 / ((∏ p : ↥(K.primeFactors), (p : ℕ) ^ (e p) : ℕ) : ℝ)) =
        ∑ e ∈ 𝒵                (fun _ : ↥(K.primeFactors) => 𝒪            (k + 1)),
          ∏ p : ↥(K.primeFactors), (1 : ℝ) / (((p : ℕ) : ℝ) ^ (e p)) := by
      apply 𝒩                rfl; intro e _
      push_cast; rw [one_div, ← 𝓖                      ]
      apply 𝓁                 rfl; intro p _; rw [one_div]
    rw [h1, ← 𝓭                    (t := fun _ : ↥(K.primeFactors) => 𝒪            (k + 1))
      (f := fun p j => (1 : ℝ) / (((p : ℕ) : ℝ) ^ j))]
    have h2 : ∏ p : ↥(K.primeFactors), ∑ j ∈ 𝒪            (k + 1), (1 : ℝ) / (((p : ℕ) : ℝ) ^ j) =
        ∏ p ∈ K.primeFactors, (((p : ℝ) / ((p : ℝ) - 1)) * (1 - (1 : ℝ) / ((p : ℝ) ^ (k + 1)))) := by
      rw [𝒾                    , ← 𝓍                  K.primeFactors]
      apply 𝓁                 rfl
      intro p _
      exact geom_sum_inv_prime (p : ℕ) (𝒞                             p.2) k
    rw [h2, 𝓔                      , hinv_eq]
  have hcancel : αK * ((K : ℝ) / (K.totient : ℝ)) = 1 := by
    dsimp only [αK]; field_simp [hKpos.ne', htotpos.ne']
  constructor
  · -- Lower bound: use k = N
    have hEq := H_harm_eq_sum_smooth K N N hK le_rfl
    have hle1 : H_harm N ≤
        (∑ e ∈ 𝒵                (fun _ : ↥(K.primeFactors) => 𝒪            (N + 1)),
          (1 / ((∏ p : ↥(K.primeFactors), (p : ℕ) ^ (e p) : ℕ) : ℝ))) * H_cop K N := by
      rw [hEq, 𝔀             ]
      apply 𝓏                
      intro e _
      exact mul_le_mul_of_nonneg_left (H_cop_mono K (𝔃               N _)) (by positivity)
    have hprod_le : ∏ p ∈ K.primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ (N + 1))) ≤ 1 := by
      apply 𝓰                 
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒞                             hp).two_le
        have : (1 : ℝ) / ((p : ℝ) ^ (N + 1)) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
        linarith
      · intro p _
        have : (0 : ℝ) ≤ 1 / ((p : ℝ) ^ (N + 1)) := by positivity
        linarith
    have hsum_le : ∑ e ∈ 𝒵                (fun _ : ↥(K.primeFactors) => 𝒪            (N + 1)),
        (1 / ((∏ p : ↥(K.primeFactors), (p : ℕ) ^ (e p) : ℕ) : ℝ)) ≤ (K : ℝ) / (K.totient : ℝ) := by
      rw [hsum_inv N]
      have := mul_le_mul_of_nonneg_left hprod_le (div_nonneg hKpos.le htotpos.le)
      linarith
    have hHcop_nn : 0 ≤ H_cop K N := 𝓀                 fun _ _ => by positivity
    have hcomb : H_harm N ≤ ((K : ℝ) / (K.totient : ℝ)) * H_cop K N :=
      hle1.trans (mul_le_mul_of_nonneg_right hsum_le hHcop_nn)
    have hmul := mul_le_mul_of_nonneg_left hcomb hαpos.le
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  · -- Upper bound: for all k >= N, take k -> infinity
    have hbound_k : ∀ k : ℕ, N ≤ k →
        ((K : ℝ) / (K.totient : ℝ)) *
            (∏ p ∈ K.primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ (k + 1)))) * H_cop K N -
          H_harm N ≤
        ((K : ℝ) / (K.totient : ℝ)) *
          (1 + ∑ p ∈ K.primeFactors, 𝒜        (p : ℝ) / ((p : ℝ) - 1)) := by
      intro k hk
      set E := 𝒵                (fun _ : ↥(K.primeFactors) => 𝒪            (k + 1))
      let a : (↥(K.primeFactors) → ℕ) → ℕ := fun e => ∏ p : ↥(K.primeFactors), (p : ℕ) ^ (e p)
      have ha_pos : ∀ e, 1 ≤ a e := fun e =>
        𝓒               fun p _ => pow_pos (𝒞                             p.2).pos _
      rw [← hsum_inv k, H_harm_eq_sum_smooth K N k hK hk, 𝔀             , ← 𝔍                     ]
      have hstep : ∑ e ∈ E, ((1 / ((a e : ℕ) : ℝ)) * H_cop K N - (1 / ((a e : ℕ) : ℝ)) * H_cop K (N / a e)) ≤
          ∑ e ∈ E, (1 / ((a e : ℕ) : ℝ)) * (𝒜        (a e : ℝ) + 1) := by
        apply 𝓏                
        intro e _
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (H_cop_sub_le_log_add_one K N (a e) hN (ha_pos e)) (by positivity)
      have hsplit : ∑ e ∈ E, (1 / ((a e : ℕ) : ℝ)) * (𝒜        (a e : ℝ) + 1) =
          (∑ e ∈ E, (1 / ((a e : ℕ) : ℝ)) * 𝒜        (a e : ℝ)) +
            (∑ e ∈ E, 1 / ((a e : ℕ) : ℝ)) := by
        rw [← 𝕁                     ]
        apply 𝒩                rfl; intro e _; ring
      have hprod_le : ∏ p ∈ K.primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ (k + 1))) ≤ 1 := by
        apply 𝓰                 
        · intro p hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒞                             hp).two_le
          have : (1 : ℝ) / ((p : ℝ) ^ (k + 1)) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
          linarith
        · intro p _
          have : (0 : ℝ) ≤ 1 / ((p : ℝ) ^ (k + 1)) := by positivity
          linarith
      have h1_le : ∑ e ∈ E, 1 / ((a e : ℕ) : ℝ) ≤ (K : ℝ) / (K.totient : ℝ) := by
        rw [hsum_inv k]
        have := mul_le_mul_of_nonneg_left hprod_le (div_nonneg hKpos.le htotpos.le)
        linarith
      have hlog_le : ∑ e ∈ E, (1 / ((a e : ℕ) : ℝ)) * 𝒜        (a e : ℝ) ≤
          ((K : ℝ) / (K.totient : ℝ)) *
            ∑ p ∈ K.primeFactors, 𝒜        (p : ℝ) / ((p : ℝ) - 1) := by
        have hlog_expand : ∀ e : ↥(K.primeFactors) → ℕ,
            𝒜        (a e : ℝ) = ∑ p : ↥(K.primeFactors), ((e p : ℝ) * 𝒜        (p : ℝ)) := by
          intro e
          dsimp only [a]
          push_cast
          rw [𝔧             (fun p _ => pow_ne_zero _ (by exact_mod_cast (𝒞                             p.2).ne_zero))]
          apply 𝒩                rfl; intro p _; rw [𝓷           ]
        have hswap : ∑ e ∈ E, (1 / ((a e : ℕ) : ℝ)) * 𝒜        (a e : ℝ) =
            ∑ p : ↥(K.primeFactors), 𝒜        (p : ℝ) *
              (∑ e ∈ E, ((e p : ℝ) / ((a e : ℕ) : ℝ))) := by
          trans ∑ e ∈ E, ∑ p : ↥(K.primeFactors), 𝒜        (p : ℝ) * ((e p : ℝ) / ((a e : ℕ) : ℝ))
          · apply 𝒩                rfl; intro e _
            rw [hlog_expand e, 𝒿             ]
            apply 𝒩                rfl; intro p _; ring
          · rw [𝔹              ]
            apply 𝒩                rfl; intro p _; rw [𝒿             ]
        rw [hswap, ← 𝕀                 K.primeFactors, 𝒿             , 𝒾                    ]
        apply 𝓏                
        intro p _
        have hfact : ∑ e ∈ E, ((e p : ℝ) / ((a e : ℕ) : ℝ)) =
            ∏ q : ↥(K.primeFactors),
              ∑ j ∈ 𝒪            (k + 1),
                (if q = p then (j : ℝ) else 1) / (((q : ℕ) : ℝ) ^ j) := by
          rw [𝓭                   ]
          apply 𝒩                rfl
          intro e _
          have hnum : (∏ q : ↥(K.primeFactors), (if q = p then (e q : ℝ) else 1)) = (e p : ℝ) := by
            rw [𝔐                     p]
            · simp
            · intro q _ hqp; simp [hqp]
            · intro h; exact absurd (𝔞               p) h
          have hden : ((a e : ℕ) : ℝ) = ∏ q : ↥(K.primeFactors), (((q : ℕ) : ℝ) ^ (e q)) := by
            dsimp only [a]; push_cast; rfl
          rw [𝕆                      , hnum, hden]
        rw [hfact]
        have hterm_le : ∏ q : ↥(K.primeFactors),
              (∑ j ∈ 𝒪            (k + 1), (if q = p then (j : ℝ) else 1) / (((q : ℕ) : ℝ) ^ j)) ≤
            ∏ q : ↥(K.primeFactors),
              ((if q = p then (1 : ℝ) / (((q : ℕ) : ℝ) - 1) else 1) *
                (((q : ℕ) : ℝ) / (((q : ℕ) : ℝ) - 1))) := by
          apply 𝕃                  
          · intro q _; apply 𝓀                ; intro j _; split_ifs <;> positivity
          · intro q _
            have hqp := 𝒞                             q.2
            by_cases h : q = p
            · subst h
              simpa [mul_comm] using geom_sum_mul_inv_prime_le (q : ℕ) hqp k
            · simp only [h, ↓reduceIte, one_mul]
              rw [geom_sum_inv_prime (q : ℕ) hqp k]
              have hq2 : (2 : ℝ) ≤ (q : ℕ) := by exact_mod_cast hqp.two_le
              have hsub : 1 - (1 : ℝ) / (((q : ℕ) : ℝ) ^ (k + 1)) ≤ 1 := by
                have : (0 : ℝ) ≤ 1 / (((q : ℕ) : ℝ) ^ (k + 1)) := by positivity
                linarith
              have hqfrac : 0 ≤ ((q : ℕ) : ℝ) / (((q : ℕ) : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
              have := mul_le_mul_of_nonneg_left hsub hqfrac
              linarith
        have hprod_eval : ∏ q : ↥(K.primeFactors),
              ((if q = p then (1 : ℝ) / (((q : ℕ) : ℝ) - 1) else 1) *
                (((q : ℕ) : ℝ) / (((q : ℕ) : ℝ) - 1))) =
            (1 / (((p : ℕ) : ℝ) - 1)) * ((K : ℝ) / (K.totient : ℝ)) := by
          rw [𝓔                      ]
          have h1 : (∏ q : ↥(K.primeFactors), if q = p then (1 : ℝ) / (((q : ℕ) : ℝ) - 1) else 1) =
              1 / (((p : ℕ) : ℝ) - 1) := by
            rw [𝔐                     p]
            · simp
            · intro q _ hqp; simp [hqp]
            · intro h; exact absurd (𝔞               p) h
          have h2 : (∏ q : ↥(K.primeFactors), (((q : ℕ) : ℝ) / (((q : ℕ) : ℝ) - 1))) =
              (K : ℝ) / (K.totient : ℝ) := by
            rw [hinv_eq, 𝒾                    , 𝓍                  K.primeFactors (fun q => (q : ℝ) / ((q : ℝ) - 1))]
          rw [h1, h2]
        have hlogp_nn : 0 ≤ 𝒜        ((p : ℕ) : ℝ) :=
          𝒶               (by exact_mod_cast (𝒞                             p.2).one_lt.le)
        calc 𝒜        ((p : ℕ) : ℝ) * _
            ≤ 𝒜        ((p : ℕ) : ℝ) * ((1 / (((p : ℕ) : ℝ) - 1)) * ((K : ℝ) / (K.totient : ℝ))) :=
              mul_le_mul_of_nonneg_left (hterm_le.trans_eq hprod_eval) hlogp_nn
          _ = ((K : ℝ) / (K.totient : ℝ)) * (𝒜        ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1)) := by ring
      linarith
    -- Take limit as k -> infinity!
    have htend : Tendsto (fun k : ℕ =>
        ((K : ℝ) / (K.totient : ℝ)) *
          (∏ p ∈ K.primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ (k + 1)))) * H_cop K N - H_harm N)
        atTop (nhds (((K : ℝ) / (K.totient : ℝ)) * 1 * H_cop K N - H_harm N)) := by
      have hprod_t : Tendsto (fun k : ℕ =>
          ∏ p ∈ K.primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ (k + 1))))
          atTop (nhds (∏ _p ∈ K.primeFactors, (1 : ℝ))) := by
        apply tendsto_finsetProd
        intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒞                             hp).two_le
        have hinv_lt : |(1 : ℝ) / (p : ℝ)| < 1 := by
          rw [abs_of_pos (by positivity), div_lt_one (by linarith)]; linarith
        have hpow : Tendsto (fun k : ℕ => ((1 : ℝ) / (p : ℝ)) ^ (k + 1)) atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hinv_lt).comp (tendsto_add_atTop_nat 1)
        have hpow' : Tendsto (fun k : ℕ => (1 : ℝ) / ((p : ℝ) ^ (k + 1))) atTop (nhds 0) :=
          hpow.congr fun k => by rw [one_div_pow]
        simpa using tendsto_const_nhds.sub hpow'
      simp only [𝕊                    ] at hprod_t
      exact ((tendsto_const_nhds.mul hprod_t).mul tendsto_const_nhds).sub tendsto_const_nhds
    have hlim : ((K : ℝ) / (K.totient : ℝ)) * 1 * H_cop K N - H_harm N ≤
        ((K : ℝ) / (K.totient : ℝ)) *
          (1 + ∑ p ∈ K.primeFactors, 𝒜        (p : ℝ) / ((p : ℝ) - 1)) :=
      le_of_tendsto htend (eventually_atTop.mpr ⟨N, hbound_k⟩)
    have hmul := mul_le_mul_of_nonneg_left hlim hαpos.le
    rw [mul_one, mul_sub, ← mul_assoc, ← mul_assoc, hcancel, one_mul, one_mul] at hmul
    linarith

private lemma sum_Ioc_inv_sq_le (D₀ N : ℕ) (hD : 2 ≤ D₀) :
    ∑ p ∈ (𝓌          D₀ N), (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / (D₀ : ℝ) := by
  by_cases hDN : D₀ ≤ N
  · have htele : ∑ p ∈ 𝓌          D₀ N, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) =
        1 / (D₀ : ℝ) - 1 / (N : ℝ) := by
      induction N, hDN using 𝓼                with
      | base => simp
      | succ m hm ih =>
        have hsub : 𝓌          D₀ (m + 1) = insert (m + 1) (𝓌          D₀ m) := by
          ext k; simp only [𝔂             , 𝕍                ]; omega
        rw [hsub, 𝓥                 (by simp), ih]
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (hD.trans hm)
        push_cast
        field_simp [show (m : ℝ) ≠ 0 by linarith, show (m : ℝ) + 1 ≠ 0 by linarith]
        ring
    have hstep : ∑ p ∈ 𝓌          D₀ N, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
        ∑ p ∈ 𝓌          D₀ N, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      apply 𝓏                
      intro p hp
      have hp_gt : D₀ < p := (𝔂.mp              hp).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
      rw [one_div_le_one_div (by positivity) (by nlinarith)]
      nlinarith
    have hN0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  · have hemp : 𝓌          D₀ N = ∅ := 𝕓                   (by omega)
    rw [hemp, 𝔚               ]
    positivity

lemma M_sqf_bounds (K D₀ N : ℕ) (_hK : 1 ≤ K) (hD : 2 ≤ D₀)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K) :
    H_cop K N ≤ M_sqf K N ∧ M_sqf K N ≤ (1 + 2 / (D₀ : ℝ)) * H_cop K N := by
  set S := (𝒲          1 N).filter (fun n => Squarefree n ∧ 𝒱           n K)
  have hS_pos : ∀ n ∈ S, 1 ≤ n := fun n hn => (𝒬.mp              (𝒢.mp                 hn).1).1
  let B_set : ℕ → ℕ → Finset ℕ := fun n k =>
    (𝒵                (fun _ : ↥(n.primeFactors) => 𝒪            (k + 1))).image
      (fun e => ∏ p : ↥(n.primeFactors), (p : ℕ) ^ (1 + e p))
  have hB_inj : ∀ (n k : ℕ),
      Set.InjOn (fun e : ↥(n.primeFactors) → ℕ => ∏ p : ↥(n.primeFactors), (p : ℕ) ^ (1 + e p))
        (𝒵                (fun _ : ↥(n.primeFactors) => 𝒪            (k + 1)) : Set _) := by
    intro n k e₁ _ e₂ _ heq
    funext p
    have h1 := congrArg (fun m => m.factorization (p : ℕ)) heq
    rw [factorization_prod_pow_subtype (fun q hq => 𝒞                             hq) (fun q => 1 + e₁ q) p.2,
        factorization_prod_pow_subtype (fun q hq => 𝒞                             hq) (fun q => 1 + e₂ q) p.2] at h1
    simp only [Subtype.coe_eta] at h1
    omega
  have hB_sum : ∀ n ∈ S, ∀ k : ℕ,
      ∑ m ∈ B_set n k, (1 : ℝ) / (m : ℝ) =
        (1 / (n.totient : ℝ)) *
          ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ (k + 1))) := by
    intro n hn k
    have hn1 : 1 ≤ n := hS_pos n hn
    have hsqf : Squarefree n := (𝒢.mp                 hn).2.1
    dsimp only [B_set]
    rw [𝔷                (hB_inj n k)]
    have h1 : ∑ e ∈ 𝒵                (fun _ : ↥(n.primeFactors) => 𝒪            (k + 1)),
        (1 : ℝ) / ((∏ p : ↥(n.primeFactors), (p : ℕ) ^ (1 + e p) : ℕ) : ℝ) =
        (1 / (n : ℝ)) *
          ∑ e ∈ 𝒵                (fun _ : ↥(n.primeFactors) => 𝒪            (k + 1)),
            ∏ p : ↥(n.primeFactors), (1 : ℝ) / (((p : ℕ) : ℝ) ^ (e p)) := by
      have hn_prod : (n : ℝ) = ∏ p : ↥(n.primeFactors), ((p : ℕ) : ℝ) := by
        have hnat : n = ∏ p ∈ n.primeFactors, p :=
          (𝒻                                   hsqf).symm
        conv_lhs => rw [hnat]
        push_cast
        rw [𝒾                    , 𝓍                  n.primeFactors (fun p => (p : ℝ))]
      rw [𝒿             ]
      apply 𝒩                rfl
      intro e _
      push_cast
      rw [hn_prod, one_div, one_div, ← 𝓖                      , ← 𝓖                      ,
        ← 𝓔                      ]
      apply 𝓁                 rfl
      intro p _
      rw [pow_add, pow_one, mul_inv, one_div]
    rw [h1, ← 𝓭                    (t := fun _ : ↥(n.primeFactors) => 𝒪            (k + 1))
      (f := fun p j => (1 : ℝ) / (((p : ℕ) : ℝ) ^ j))]
    have h2 : ∏ p : ↥(n.primeFactors), ∑ j ∈ 𝒪            (k + 1), (1 : ℝ) / (((p : ℕ) : ℝ) ^ j) =
        ∏ p ∈ n.primeFactors, (((p : ℝ) / ((p : ℝ) - 1)) * (1 - (1 : ℝ) / ((p : ℝ) ^ (k + 1)))) := by
      rw [𝒾                    , ← 𝓍                  n.primeFactors]
      apply 𝓁                 rfl
      intro p _
      exact geom_sum_inv_prime (p : ℕ) (𝒞                             p.2) k
    rw [h2, 𝓔                      , ← div_totient_eq_prod n hn1]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have htot0 : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (𝓜.mpr               hn1).ne'
    field_simp [hn0, htot0]
  -- Disjointness of B_set n k for distinct n ∈ S
  have hB_rad : ∀ n ∈ S, ∀ k : ℕ, ∀ m ∈ B_set n k,
      m.primeFactors = n.primeFactors ∧ 1 ≤ m := by
    intro n hn k m hm
    dsimp only [B_set] at hm
    obtain ⟨e, _, rfl⟩ := 𝓘.mp                hm
    have hm_pos : 1 ≤ ∏ p : ↥(n.primeFactors), (p : ℕ) ^ (1 + e p) :=
      𝓒               fun p _ => pow_pos (𝒞                             p.2).pos _
    refine ⟨?_, hm_pos⟩
    ext q
    rw [𝒴                   ]
    constructor
    · rintro ⟨hq, hqdvd, _⟩
      by_contra hnot
      have hf0 := factorization_prod_pow_subtype_not_mem (S := n.primeFactors)
        (fun r hr => 𝒞                             hr) (fun r => 1 + e r) hnot
      have hfpos := 𝒹                                  hq (by omega) hqdvd
      omega
    · intro hq
      have hqp := 𝒞                             hq
      have hf := factorization_prod_pow_subtype (S := n.primeFactors)
        (fun r hr => 𝒞                             hr) (fun r => 1 + e r) hq
      have hqdvd : q ∣ ∏ p : ↥(n.primeFactors), (p : ℕ) ^ (1 + e p) :=
        (𝔰                                      hqp (by omega)).mpr (by omega)
      exact ⟨hqp, hqdvd, by omega⟩
  have hB_disj : ∀ k : ℕ, Set.PairwiseDisjoint (S : Set ℕ) (fun n => B_set n k) := by
    intro k n₁ hn₁ n₂ hn₂ hne
    dsimp only [Function.onFun]
    rw [𝕐                   ]
    intro m hm₁ hm₂
    have hr1 := (hB_rad n₁ hn₁ k m hm₁).1
    have hr2 := (hB_rad n₂ hn₂ k m hm₂).1
    have hsq1 : Squarefree n₁ := (𝒢.mp                 hn₁).2.1
    have hsq2 : Squarefree n₂ := (𝒢.mp                 hn₂).2.1
    have heq : n₁ = n₂ := by
      rw [← 𝒻                                   hsq1, ← 𝒻                                   hsq2,
        ← hr1, hr2]
    exact hne heq
  -- Every m ∈ (Icc 1 N).filter (Coprime · K) lies in S.biUnion (fun n => B_set n k) for k >= N
  have hCop_sub : ∀ k : ℕ, N ≤ k →
      (𝒲          1 N).filter (fun m => 𝒱           m K) ⊆ S.biUnion (fun n => B_set n k) := by
    intro k hk m hm
    simp only [𝒢                , 𝒬             ] at hm
    let n : ℕ := ∏ p ∈ m.primeFactors, p
    have hn_dvd : n ∣ m := 𝔊                         m
    have hn_pos : 1 ≤ n := 𝓒               fun p hp => (𝒞                             hp).pos
    have hn_le : n ≤ N := (𝓨             (by omega) hn_dvd).trans hm.1.2
    have hn_sqf : Squarefree n := by
      have hnodup : m.primeFactors.val.Nodup := m.primeFactors.nodup
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have hp_dvd_m : p ∣ m := (dvd_trans (dvd_mul_left p p) hpp).trans hn_dvd
      -- Better: factor n = ∏ q ∈ m.primeFactors, q; factorization of n at p is <= 1!
      have hf : n.factorization p ≤ 1 := by
        by_cases hpm : p ∈ m.primeFactors
        · have := factorization_prod_pow (S := m.primeFactors)
            (fun q hq => 𝒞                             hq) (fun _ => 1) hpm
          simpa [n] using this.le
        · have := factorization_prod_pow_of_not_mem (S := m.primeFactors)
            (fun q hq => 𝒞                             hq) (fun _ => 1) hpm
          have h0 : n.factorization p = 0 := by simpa [n] using this
          omega
      have hf2 : 2 ≤ n.factorization p := by
        have h1 : p ^ 2 ∣ n := by simpa [sq] using hpp
        have h2 := (𝓐                            (pow_ne_zero 2 hp.ne_zero) (by omega)).mpr h1 p
        rw [𝓑                    , Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at h2
        exact h2
      omega
    have hn_cop : 𝒱           n K := hm.2.coprime_dvd_left hn_dvd
    have hn_mem : n ∈ S := 𝒢.mpr                 ⟨𝒬.mpr              ⟨hn_pos, hn_le⟩, hn_sqf, hn_cop⟩
    have hn_pf : n.primeFactors = m.primeFactors := by
      ext p
      rw [𝒴                   ]
      constructor
      · rintro ⟨hp, hpdvd, _⟩
        exact 𝒴.mpr                    ⟨hp, hpdvd.trans hn_dvd, by omega⟩
      · intro hpm
        exact ⟨𝒞                             hpm, 𝔎                      _ hpm, by omega⟩
    rw [𝓱                 ]
    refine ⟨n, hn_mem, ?_⟩
    dsimp only [B_set]
    rw [𝓘               ]
    let e : ↥(n.primeFactors) → ℕ := fun p => m.factorization (p : ℕ) - 1
    refine ⟨e, ?_, ?_⟩
    · simp only [𝓬                   , 𝔛               ]
      intro p
      have hpm : (p : ℕ) ∈ m.primeFactors := hn_pf ▸ p.2
      have hpp := 𝒞                             hpm
      have hpow_le : (p : ℕ) ^ (m.factorization (p : ℕ)) ≤ m :=
        𝓨             (by omega) (𝔦               m (p : ℕ))
      have h2pow : m.factorization (p : ℕ) < 2 ^ (m.factorization (p : ℕ)) := 𝔙                  
      have hge : 2 ^ (m.factorization (p : ℕ)) ≤ (p : ℕ) ^ (m.factorization (p : ℕ)) :=
        𝔗                   hpp.two_le _
      dsimp only [e]
      omega
    · apply 𝔅                         
        (𝔈.mpr                       fun p _ => pow_ne_zero _ (𝒞                             p.2).ne_zero)
        (by omega)
      intro q
      by_cases hqn : q ∈ n.primeFactors
      · rw [factorization_prod_pow_subtype (fun r hr => 𝒞                             hr) (fun r => 1 + e r) hqn]
        have hqm : q ∈ m.primeFactors := hn_pf ▸ hqn
        have hpos := 𝒹                                  (𝒞                             hqm)
          (by omega) (𝒰                           hqm)
        dsimp only [e]; omega
      · rw [factorization_prod_pow_subtype_not_mem (fun r hr => 𝒞                             hr) (fun r => 1 + e r) hqn]
        have hqm : q ∉ m.primeFactors := fun h => hqn (hn_pf.symm ▸ h)
        by_cases hqp : q.Prime
        · apply (𝒯                                    ?_).symm
          intro hqdvd
          exact hqm (𝒴.mpr                    ⟨hqp, hqdvd, by omega⟩)
        · exact (𝓂                                      m hqp).symm
  -- Helper: sum over S.biUnion (B_set · k)
  have hU_sum : ∀ k : ℕ,
      ∑ m ∈ S.biUnion (fun n => B_set n k), (1 : ℝ) / (m : ℝ) =
        ∑ n ∈ S, (1 / (n.totient : ℝ)) *
          ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ (k + 1))) := by
    intro k
    rw [𝔾                  (hB_disj k)]
    exact 𝒩                rfl fun n hn => hB_sum n hn k
  have hU_le_M : ∀ k : ℕ,
      ∑ m ∈ S.biUnion (fun n => B_set n k), (1 : ℝ) / (m : ℝ) ≤ M_sqf K N := by
    intro k
    rw [hU_sum k]
    dsimp only [M_sqf]
    apply 𝓏                
    intro n hn
    have hprod_le : ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ (k + 1))) ≤ 1 := by
      apply 𝓰                 
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒞                             hp).two_le
        have : (1 : ℝ) / ((p : ℝ) ^ (k + 1)) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
        linarith
      · intro p _
        have : (0 : ℝ) ≤ 1 / ((p : ℝ) ^ (k + 1)) := by positivity
        linarith
    have := mul_le_mul_of_nonneg_left hprod_le (by positivity : (0 : ℝ) ≤ 1 / (n.totient : ℝ))
    linarith
  constructor
  · -- Lower bound: H_cop K N <= M_sqf K N
    have h1 : H_cop K N ≤ ∑ m ∈ S.biUnion (fun n => B_set n N), (1 : ℝ) / (m : ℝ) := by
      dsimp only [H_cop]
      exact 𝒥                                     (hCop_sub N le_rfl) (fun _ _ _ => by positivity)
    exact h1.trans (hU_le_M N)
  · -- Upper bound: (sum over U_k) - H_cop K N <= (1 / D₀) * M_sqf K N, then k -> infinity!
    have hbound_k : ∀ k : ℕ, N ≤ k →
        (∑ m ∈ S.biUnion (fun n => B_set n k), (1 : ℝ) / (m : ℝ)) - H_cop K N ≤
          (1 / (D₀ : ℝ)) * M_sqf K N := by
      intro k hk
      set U_k := S.biUnion (fun n => B_set n k)
      set C_N := (𝒲          1 N).filter (fun m => 𝒱           m K)
      have hdiff : (∑ m ∈ U_k, (1 : ℝ) / (m : ℝ)) - H_cop K N =
          ∑ m ∈ U_k \ C_N, (1 : ℝ) / (m : ℝ) := by
        dsimp only [H_cop]
        have := 𝓗                (hCop_sub k hk) (f := fun m : ℕ => (1 : ℝ) / (m : ℝ))
        linarith
      rw [hdiff]
      -- Every m ∈ U_k \ C_N has some prime p ∈ Ioc D₀ N with p^2 ∣ m and m / p^2 ∈ U_k
      have hcover : U_k \ C_N ⊆
          (𝓌          D₀ N ×ˢ U_k).image (fun pm : ℕ × ℕ => pm.1 ^ 2 * pm.2) := by
        intro m hm
        rw [𝓧               ] at hm
        obtain ⟨hmU, hmnotC⟩ := hm
        obtain ⟨n, hnS, hmB⟩ := 𝓱.mp                  hmU
        have hrad := hB_rad n hnS k m hmB
        have hm_cop : 𝒱           m K := by
          rw [𝔇                         ]
          by_contra hne
          obtain ⟨p, hp, hpdvd⟩ := 𝔏                        hne
          have hpm : p ∈ m.primeFactors :=
            𝒴.mpr                    ⟨hp, hpdvd.trans (𝔤                m K), by omega⟩
          have hpn : p ∈ n.primeFactors := hrad.1 ▸ hpm
          have hp_dvd_n : p ∣ n := 𝒰                           hpn
          have hp_dvd_K : p ∣ K := hpdvd.trans (𝔡                 m K)
          have hncop : 𝒱           n K := (𝒢.mp                 hnS).2.2
          have := 𝓾           hp_dvd_n hp_dvd_K
          rw [hncop.gcd_eq_one] at this
          exact hp.not_dvd_one this
        have hm_gt : N < m := by
          by_contra hle
          exact hmnotC (𝒢.mpr                 ⟨𝒬.mpr              ⟨hrad.2, by omega⟩, hm_cop⟩)
        -- Since m > N >= n and rad(m) = n, m is not squarefree, so some p ∈ n.primeFactors has m.factorization p >= 2!
        have hex_p : ∃ p ∈ n.primeFactors, 2 ≤ m.factorization p := by
          by_contra hall
          push Not at hall
          have hm_eq_n : m = n := by
            have h1 : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
              rw [← 𝔉                         m]
              exact (Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)).symm
            have hsqf : Squarefree n := (𝒢.mp                 hnS).2.1
            have h2 := (𝒻                                   hsqf).symm
            rw [h1, h2, hrad.1]
            apply 𝓁                 rfl
            intro p hp
            have hpm : p ∈ m.primeFactors := hrad.1.symm ▸ hp
            have hpos := 𝒹                                  (𝒞                             hpm)
              (by omega) (𝒰                           hpm)
            have hlt := hall p hp
            have : m.factorization p = 1 := by omega
            rw [this, pow_one]
          have hn_le : n ≤ N := (𝒬.mp              (𝒢.mp                 hnS).1).2
          omega
        obtain ⟨p, hpn, hp2⟩ := hex_p
        have hpp : p.Prime := 𝒞                             hpn
        have hp_gt_D : D₀ < p := by
          by_contra hle
          have hpK : p ∣ K := hK_primes p hpp (by omega)
          have hpn_dvd : p ∣ n := 𝒰                           hpn
          have hncop : 𝒱           n K := (𝒢.mp                 hnS).2.2
          have := 𝓾           hpn_dvd hpK
          rw [hncop.gcd_eq_one] at this
          exact hpp.not_dvd_one this
        have hp_le_N : p ≤ N :=
          (𝓨             (hS_pos n hnS) (𝒰                           hpn)).trans
            (𝒬.mp              (𝒢.mp                 hnS).1).2
        have hp2_dvd : p ^ 2 ∣ m := by
          rw [← 𝓐                            (pow_ne_zero 2 hpp.ne_zero) (by omega)]
          intro q
          rw [𝓑                    , Finsupp.smul_apply, smul_eq_mul]
          by_cases hqp : q = p
          · subst hqp; rw [hpp.factorization_self, mul_one]; exact hp2
          · by_cases hqp' : q.Prime
            · have hndvd : ¬ q ∣ p := fun hd => hqp ((𝓦                          hqp' hpp).mp hd)
              rw [𝒯                                    hndvd, mul_zero]; exact 𝓽           _
            · rw [𝓂                                      p hqp', mul_zero]; exact 𝓽           _
        let m' : ℕ := m / p ^ 2
        have hm'_eq : p ^ 2 * m' = m := 𝔘                   hp2_dvd
        have hm'_pos : 1 ≤ m' := by
          have : 0 < p ^ 2 * m' := by omega
          exact 𝔒                       this
        -- Show m' ∈ U_k!
        have hm'_mem : m' ∈ U_k := by
          let n' : ℕ := ∏ q ∈ m'.primeFactors, q
          have hm'_pf_sub : m'.primeFactors ⊆ n.primeFactors := by
            intro q hq
            rw [← hrad.1]
            exact 𝒴.mpr                    ⟨𝒞                             hq,
              (𝒰                           hq).trans ⟨p ^ 2, by linarith [hm'_eq]⟩, by omega⟩
          have hn'_dvd_n : n' ∣ n := by
            have hsqf : Squarefree n := (𝒢.mp                 hnS).2.1
            rw [← 𝒻                                   hsqf]
            exact 𝕄                              _ _ _ hm'_pf_sub
          have hn'_pos : 1 ≤ n' := 𝓒               fun q hq => (𝒞                             hq).pos
          have hn'_le : n' ≤ N :=
            (𝓨             (hS_pos n hnS) hn'_dvd_n).trans
              (𝒬.mp              (𝒢.mp                 hnS).1).2
          have hn'_sqf : Squarefree n' :=
            (𝒢.mp                 hnS).2.1.squarefree_of_dvd hn'_dvd_n
          have hn'_cop : 𝒱           n' K :=
            (𝒢.mp                 hnS).2.2.coprime_dvd_left hn'_dvd_n
          have hn'_mem : n' ∈ S :=
            𝒢.mpr                 ⟨𝒬.mpr              ⟨hn'_pos, hn'_le⟩, hn'_sqf, hn'_cop⟩
          have hn'_pf : n'.primeFactors = m'.primeFactors := by
            ext q
            rw [𝒴                   ]
            constructor
            · rintro ⟨hq, hqdvd, _⟩
              exact 𝒴.mpr                    ⟨hq, hqdvd.trans (𝔊                         m'), by omega⟩
            · intro hqm'
              exact ⟨𝒞                             hqm', 𝔎                      _ hqm', by omega⟩
          rw [𝓱                 ]
          refine ⟨n', hn'_mem, ?_⟩
          dsimp only [B_set] at hmB ⊢
          obtain ⟨e, he, hm_prod⟩ := 𝓘.mp                hmB
          rw [𝓘               ]
          let e' : ↥(n'.primeFactors) → ℕ := fun q => m'.factorization (q : ℕ) - 1
          refine ⟨e', ?_, ?_⟩
          · simp only [𝓬                   , 𝔛               ] at he ⊢
            intro q
            have hqn : (q : ℕ) ∈ n.primeFactors := hm'_pf_sub (hn'_pf ▸ q.2)
            have hfm_ge : m'.factorization (q : ℕ) ≤ m.factorization (q : ℕ) :=
              (𝓐                            (by omega) (by omega)).mpr ⟨p ^ 2, by linarith [hm'_eq]⟩ (q : ℕ)
            have hfm_eq : m.factorization (q : ℕ) = 1 + e ⟨q, hqn⟩ := by
              rw [← hm_prod]
              exact factorization_prod_pow_subtype (fun r hr => 𝒞                             hr)
                (fun r => 1 + e r) hqn
            have := he ⟨q, hqn⟩
            dsimp only [e']; omega
          · apply 𝔅                         
              (𝔈.mpr                       fun q _ => pow_ne_zero _ (𝒞                             q.2).ne_zero)
              (by omega)
            intro q
            by_cases hqn' : q ∈ n'.primeFactors
            · rw [factorization_prod_pow_subtype (fun r hr => 𝒞                             hr)
                (fun r => 1 + e' r) hqn']
              have hqm' : q ∈ m'.primeFactors := hn'_pf ▸ hqn'
              have hpos := 𝒹                                  (𝒞                             hqm')
                (by omega) (𝒰                           hqm')
              dsimp only [e']; omega
            · rw [factorization_prod_pow_subtype_not_mem (fun r hr => 𝒞                             hr)
                (fun r => 1 + e' r) hqn']
              have hqm' : q ∉ m'.primeFactors := fun h => hqn' (hn'_pf.symm ▸ h)
              by_cases hqp : q.Prime
              · apply (𝒯                                    ?_).symm
                intro hqdvd
                exact hqm' (𝒴.mpr                    ⟨hqp, hqdvd, by omega⟩)
              · exact (𝓂                                      m' hqp).symm
        rw [𝓘               ]
        exact ⟨(p, m'), 𝕌.mpr                  ⟨𝔂.mpr              ⟨hp_gt_D, hp_le_N⟩, hm'_mem⟩, hm'_eq⟩
      calc ∑ m ∈ U_k \ C_N, (1 : ℝ) / (m : ℝ)
          ≤ ∑ m ∈ (𝓌          D₀ N ×ˢ U_k).image (fun pm : ℕ × ℕ => pm.1 ^ 2 * pm.2),
              (1 : ℝ) / (m : ℝ) :=
            𝒥                                     hcover (fun _ _ _ => by positivity)
        _ ≤ ∑ pm ∈ 𝓌          D₀ N ×ˢ U_k, (1 : ℝ) / ((pm.1 ^ 2 * pm.2 : ℕ) : ℝ) :=
            𝔶                             (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) (fun _ _ => by positivity)
        _ = (∑ p ∈ 𝓌          D₀ N, (1 : ℝ) / ((p : ℝ) ^ 2)) *
              (∑ m' ∈ U_k, (1 : ℝ) / (m' : ℝ)) := by
            rw [𝔴                 , 𝔀             ]
            apply 𝒩                rfl; intro p _
            rw [𝒿             ]
            apply 𝒩                rfl; intro m' _
            push_cast; ring
        _ ≤ (1 / (D₀ : ℝ)) * M_sqf K N :=
            mul_le_mul (sum_Ioc_inv_sq_le D₀ N hD) (hU_le_M k)
              (𝓀                 fun _ _ => by positivity) (by positivity)
    -- Take k -> infinity!
    have htend : Tendsto (fun k : ℕ =>
        (∑ m ∈ S.biUnion (fun n => B_set n k), (1 : ℝ) / (m : ℝ)) - H_cop K N)
        atTop (nhds (M_sqf K N - H_cop K N)) := by
      have h1 : Tendsto (fun k : ℕ =>
          ∑ n ∈ S, (1 / (n.totient : ℝ)) *
            ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ (k + 1))))
          atTop (nhds (∑ n ∈ S, (1 / (n.totient : ℝ)) * 1)) := by
        apply tendsto_finsetSum
        intro n _
        apply tendsto_const_nhds.mul
        have hprod_t : Tendsto (fun k : ℕ =>
            ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ (k + 1))))
            atTop (nhds (∏ _p ∈ n.primeFactors, (1 : ℝ))) := by
          apply tendsto_finsetProd
          intro p hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒞                             hp).two_le
          have hinv_lt : |(1 : ℝ) / (p : ℝ)| < 1 := by
            rw [abs_of_pos (by positivity), div_lt_one (by linarith)]; linarith
          have hpow : Tendsto (fun k : ℕ => ((1 : ℝ) / (p : ℝ)) ^ (k + 1)) atTop (nhds 0) :=
            (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hinv_lt).comp (tendsto_add_atTop_nat 1)
          have hpow' : Tendsto (fun k : ℕ => (1 : ℝ) / ((p : ℝ) ^ (k + 1))) atTop (nhds 0) :=
            hpow.congr fun k => by rw [one_div_pow]
          simpa using tendsto_const_nhds.sub hpow'
        simpa using hprod_t
      simp only [mul_one] at h1
      have h2 := h1.congr (fun k => (hU_sum k).symm)
      exact h2.sub tendsto_const_nhds
    have hlim : M_sqf K N - H_cop K N ≤ (1 / (D₀ : ℝ)) * M_sqf K N :=
      le_of_tendsto htend (eventually_atTop.mpr ⟨N, hbound_k⟩)
    have hD2 : (2 : ℝ) ≤ D₀ := by exact_mod_cast hD
    have hDpos : (0 : ℝ) < D₀ := by linarith
    have h1m : (1 - 1 / (D₀ : ℝ)) * M_sqf K N ≤ H_cop K N := by linarith
    have hmult : 1 ≤ (1 + 2 / (D₀ : ℝ)) * (1 - 1 / (D₀ : ℝ)) := by
      have hEq : (1 + 2 / (D₀ : ℝ)) * (1 - 1 / (D₀ : ℝ)) = 1 + ((D₀ : ℝ) - 2) / ((D₀ : ℝ) ^ 2) := by
        field_simp [hDpos.ne']; ring
      rw [hEq]
      have : 0 ≤ ((D₀ : ℝ) - 2) / ((D₀ : ℝ) ^ 2) := div_nonneg (by linarith) (by positivity)
      linarith
    have hM_nn : 0 ≤ M_sqf K N := 𝓀                 fun _ _ => by positivity
    calc M_sqf K N = 1 * M_sqf K N := (one_mul _).symm
      _ ≤ ((1 + 2 / (D₀ : ℝ)) * (1 - 1 / (D₀ : ℝ))) * M_sqf K N :=
          mul_le_mul_of_nonneg_right hmult hM_nn
      _ = (1 + 2 / (D₀ : ℝ)) * ((1 - 1 / (D₀ : ℝ)) * M_sqf K N) := by ring
      _ ≤ (1 + 2 / (D₀ : ℝ)) * H_cop K N :=
          mul_le_mul_of_nonneg_left h1m (by positivity)

/- ## Section 3: Double Layer-Cake 1D Abel Summation -/

private lemma integral_Ioo_lt_indicator {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∫ l in Set.Ioo (0 : ℝ) 1, (if l < y then (1 : ℝ) else 0) = y := by
  have hrew : (fun l : ℝ => if l < y then (1 : ℝ) else 0) = 𝓳             (Set.Iio y) (fun _ => (1 : ℝ)) := by
    ext l; simp [𝓳            ]
  rw [hrew, 𝓩                                   measurableSet_Iio]
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio y = Set.Ioo 0 y := by
    ext l; simp only [𝔟                , Set.mem_Ioo, 𝔮          ]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, lt_of_lt_of_le h2 hy1⟩, h2⟩
  rw [hinter, 𝒽                              , smul_eq_mul, mul_one, 𝓣                          hy0, sub_zero]

private lemma integral_Icc_pow_lt {M c : ℝ} (_hM : 0 ≤ M) (hc0 : 0 ≤ c) (hcM : c ≤ M) (k : ℕ) :
    ∫ u in Set.Icc (0 : ℝ) M, (if u < c then u ^ k else 0) = c ^ (k + 1) / (k + 1 : ℝ) := by
  have hrew : (fun u : ℝ => if u < c then u ^ k else 0) = 𝓳             (Set.Iio c) (fun u => u ^ k) := by
    ext u; simp [𝓳            ]
  rw [hrew, 𝓩                                   measurableSet_Iio]
  have hinter : Set.Icc (0 : ℝ) M ∩ Set.Iio c = Set.Ico 0 c := by
    ext u; simp only [𝔟                , 𝔯          , 𝔮          , Set.mem_Ico]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le.trans hcM⟩, h2⟩
  rw [hinter, 𝔭                                         , ← intervalIntegral.integral_of_le hc0,
    integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]

private lemma layer_cake_level_integral {h : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hh_meas : Measurable h) (hh01 : ∀ u, 0 ≤ h u ∧ h u ≤ 1)
    (hh_anti : AntitoneOn h (Set.Ici 0)) (hh_supp : ∀ u, u < 0 ∨ M ≤ u → h u = 0) (k : ℕ) :
    let c : ℝ → ℝ := fun l => sSup ({0} ∪ {u ∈ Set.Icc 0 M | l < h u})
    ∫ l in Set.Ioo (0 : ℝ) 1, (c l) ^ (k + 1) / (k + 1 : ℝ) = ∫ u : ℝ, u ^ k * h u := by
  intro c
  have hc_bdd : ∀ l : ℝ, BddAbove ({0} ∪ {u ∈ Set.Icc 0 M | l < h u}) := fun l =>
    ⟨M, fun u hu => by
      rcases hu with rfl | ⟨⟨_, huM⟩, _⟩
      · exact hM.le
      · exact huM⟩
  have hc_ne : ∀ l : ℝ, ({0} ∪ {u ∈ Set.Icc 0 M | l < h u}).Nonempty := fun _ => ⟨0, Or.inl rfl⟩
  have hc_bounds : ∀ l : ℝ, 0 ≤ c l ∧ c l ≤ M := fun l =>
    ⟨le_csSup (hc_bdd l) (Or.inl rfl), csSup_le (hc_ne l) fun u hu => by
      rcases hu with rfl | ⟨⟨_, huM⟩, _⟩
      · exact hM.le
      · exact huM⟩
  have hiff : ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) M, u ≠ c l →
      (l < h u ↔ u < c l) := by
    intro l hl u hu hne
    constructor
    · intro hlt
      have hle : u ≤ c l := le_csSup (hc_bdd l) (Or.inr ⟨hu, hlt⟩)
      exact lt_of_le_of_ne hle hne
    · intro hlt
      have h0lt : 0 < c l := lt_of_le_of_lt hu.1 hlt
      obtain ⟨v, hv, huv⟩ := (lt_csSup_iff (hc_bdd l) (hc_ne l)).mp hlt
      rcases hv with rfl | ⟨hvI, hvl⟩
      · linarith [hu.1]
      · exact lt_of_lt_of_le hvl (hh_anti hu.1 hvI.1 huv.le)
  have hinner : ∀ l ∈ Set.Ioo (0 : ℝ) 1,
      (c l) ^ (k + 1) / (k + 1 : ℝ) =
        ∫ u in Set.Icc (0 : ℝ) M, (if l < h u then u ^ k else 0) := by
    intro l hl
    rw [← integral_Icc_pow_lt hM.le (hc_bounds l).1 (hc_bounds l).2 k]
    apply 𝔩                                  measurableSet_Icc
    have hae : ∀ᵐ u ∂volume, u ≠ c l := by
      rw [ae_iff]; simp
    filter_upwards [hae] with u hne hu
    by_cases hlt : u < c l
    · rw [if_pos hlt, if_pos ((hiff l hl u hu hne).mpr hlt)]
    · rw [if_neg hlt, if_neg (fun h => hlt ((hiff l hl u hu hne).mp h))]
  have hstep1 : ∫ l in Set.Ioo (0 : ℝ) 1, (c l) ^ (k + 1) / (k + 1 : ℝ) =
      ∫ l in Set.Ioo (0 : ℝ) 1, ∫ u in Set.Icc (0 : ℝ) M, (if l < h u then u ^ k else 0) :=
    𝒷                                   measurableSet_Ioo hinner
  rw [hstep1]
  -- Fubini on (Ioo 0 1).restrict × (Icc 0 M).restrict
  have hf_meas : Measurable (fun p : ℝ × ℝ => if p.1 < h p.2 then p.2 ^ k else 0) := by
    refine Measurable.ite ?_ (measurable_snd.pow_const k) measurable_const
    exact measurableSet_lt measurable_fst (hh_meas.comp measurable_snd)
  have hf_int : Integrable (fun p : ℝ × ℝ => if p.1 < h p.2 then p.2 ^ k else 0)
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) M))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, 𝓚              ]; exact 𝓇                    ⟩
    have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) M)) :=
      ⟨by rw [Measure.restrict_apply_univ, 𝕔              ]; exact 𝓇                    ⟩
    refine Integrable.of_bound hf_meas.aestronglyMeasurable (M ^ k) ?_
    have hprod_ae : ∀ᵐ p ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) M))),
        p.2 ∈ Set.Icc (0 : ℝ) M := by
      have h2 : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) M)), u ∈ Set.Icc (0 : ℝ) M :=
        ae_restrict_mem measurableSet_Icc
      exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h2
    filter_upwards [hprod_ae] with p hp
    rw [𝒸               ]
    split_ifs
    · rw [abs_of_nonneg (pow_nonneg hp.1 k)]
      exact pow_le_pow_left₀ hp.1 hp.2 k
    · rw [abs_zero]; exact pow_nonneg hM.le k
  rw [𝔪                                    hf_int]
  have hswap_eval : ∫ u in Set.Icc (0 : ℝ) M, ∫ l in Set.Ioo (0 : ℝ) 1, (if l < h u then u ^ k else 0) =
      ∫ u in Set.Icc (0 : ℝ) M, u ^ k * h u := by
    apply 𝒷                                   measurableSet_Icc
    intro u _
    dsimp only
    have hpull : (fun l : ℝ => if l < h u then u ^ k else 0) =
        fun l : ℝ => u ^ k * (if l < h u then (1 : ℝ) else 0) := by
      ext l; split_ifs <;> ring
    rw [hpull, 𝒦                               ,
      integral_Ioo_lt_indicator (hh01 u).1 (hh01 u).2]
  rw [hswap_eval]
  rw [← 𝔫                                measurableSet_Icc]
  apply 𝔬                              
  filter_upwards with u
  by_cases hu : u ∈ Set.Icc (0 : ℝ) M
  · simp [hu]
  · simp only [Set.indicator_of_notMem hu]
    have hzero : h u = 0 := by
      simp only [𝔯          , not_and_or, not_le] at hu
      rcases hu with hlt | hgt
      · exact hh_supp u (Or.inl hlt)
      · exact hh_supp u (Or.inr hgt.le)
    rw [hzero, mul_zero]

lemma sum_1d_antitone_bounds {K D₀ : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D₀)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    {h : ℝ → ℝ} {M α_s : ℝ} (hM : 0 < M) (hα : 0 < α_s)
    (hh_meas : Measurable h) (hh01 : ∀ u, 0 ≤ h u ∧ h u ≤ 1)
    (hh_anti : AntitoneOn h (Set.Ici 0)) (hh_supp : ∀ u, u < 0 ∨ M ≤ u → h u = 0) :
    let N_max := ⌊𝓢        (M * α_s)⌋₊
    let U := (𝒲          1 N_max).filter (fun n => Squarefree n ∧ 𝒱           n K)
    let E₀ := 1 + ∑ p ∈ K.primeFactors, 𝒜        (p : ℝ) / ((p : ℝ) - 1)
    let S := ∑ n ∈ U, h (𝒜        (n : ℝ) / α_s) / (n.totient : ℝ)
    ((K.totient : ℝ) / (K : ℝ)) * α_s * (∫ u : ℝ, h u) - 2 ≤ S ∧
      S ≤ (1 + 2 / (D₀ : ℝ)) * (((K.totient : ℝ) / (K : ℝ)) * (α_s * (∫ u : ℝ, h u) + 1) + E₀) := by
  intro N_max U E₀ S
  set c : ℝ → ℝ := fun l => sSup ({0} ∪ {u ∈ Set.Icc 0 M | l < h u})
  have hc_bdd : ∀ l : ℝ, BddAbove ({0} ∪ {u ∈ Set.Icc 0 M | l < h u}) := fun l =>
    ⟨M, fun u hu => by rcases hu with rfl | ⟨⟨_, huM⟩, _⟩; exact hM.le; exact huM⟩
  have hc_ne : ∀ l : ℝ, ({0} ∪ {u ∈ Set.Icc 0 M | l < h u}).Nonempty := fun _ => ⟨0, Or.inl rfl⟩
  have hc_bounds : ∀ l : ℝ, 0 ≤ c l ∧ c l ≤ M := fun l =>
    ⟨le_csSup (hc_bdd l) (Or.inl rfl), csSup_le (hc_ne l) fun u hu => by
      rcases hu with rfl | ⟨⟨_, huM⟩, _⟩; exact hM.le; exact huM⟩
  have hc_anti : Antitone c := fun l₁ l₂ hl =>
    csSup_le_csSup (hc_bdd l₁) (hc_ne l₂) fun u hu => by
      rcases hu with rfl | ⟨huI, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨huI, lt_of_le_of_lt hl hlt⟩
  have hS_int : S = ∫ l in Set.Ioo (0 : ℝ) 1,
      ∑ n ∈ U, (if l < h (𝒜        (n : ℝ) / α_s) then (1 : ℝ) / (n.totient : ℝ) else 0) := by
    rw [𝓆                               ]
    · dsimp only [S]
      apply 𝒩                rfl; intro n _
      have hrew : (fun l : ℝ => if l < h (𝒜        (n : ℝ) / α_s) then (1 : ℝ) / (n.totient : ℝ) else 0) =
          fun l => (1 / (n.totient : ℝ)) * (if l < h (𝒜        (n : ℝ) / α_s) then (1 : ℝ) else 0) := by
        ext l; split_ifs <;> ring
      rw [hrew, 𝒦                               ,
        integral_Ioo_lt_indicator (hh01 _).1 (hh01 _).2]
      ring
    · intro n _
      have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, 𝓚              ]; exact 𝓇                    ⟩
      refine Integrable.of_bound ?_ (1 / (n.totient : ℝ)) ?_
      · exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
      · filter_upwards with l
        rw [𝒸               ]; split_ifs
        · rw [abs_of_nonneg (by positivity)]
        · rw [abs_zero]; positivity
  -- Pointwise bounds on the integrand for l ∈ Ioo 0 1
  have hpt : ∀ l ∈ Set.Ioo (0 : ℝ) 1,
      ((K.totient : ℝ) / (K : ℝ)) * α_s * c l - 2 ≤
        (∑ n ∈ U, (if l < h (𝒜        (n : ℝ) / α_s) then (1 : ℝ) / (n.totient : ℝ) else 0)) ∧
      (∑ n ∈ U, (if l < h (𝒜        (n : ℝ) / α_s) then (1 : ℝ) / (n.totient : ℝ) else 0)) ≤
        (1 + 2 / (D₀ : ℝ)) * (((K.totient : ℝ) / (K : ℝ)) * (α_s * c l + 1) + E₀) := by
    intro l hl
    set Nl : ℕ := ⌊𝓢        (c l * α_s)⌋₊
    have hNl_ge1 : 1 ≤ Nl := 𝓫            (by simpa using 𝓿               (mul_nonneg (hc_bounds l).1 hα.le))
    have hNl_le : Nl ≤ N_max := 𝔨              (𝔢.mpr               (mul_le_mul_of_nonneg_right (hc_bounds l).2 hα.le))
    have hM_bds := M_sqf_bounds K D₀ Nl hK hD hK_primes
    have hH_bds := H_cop_bounds K Nl hK hNl_ge1
    have hH_lo := log_succ_le_H_harm Nl
    have hH_hi := H_harm_le_log_add_one Nl hNl_ge1
    have hKfrac_nn : 0 ≤ (K.totient : ℝ) / (K : ℝ) := by positivity
    have hKfrac_le1 : (K.totient : ℝ) / (K : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (by omega : 0 < K))]
      exact_mod_cast 𝔄              K
    constructor
    · -- Lower bound: every n ∈ (Icc 1 Nl).filter (sqf ∧ cop) with n ≠ Nl satisfies l < h(log n / α_s)
      have hsub_ge : M_sqf K Nl - 1 ≤
          ∑ n ∈ U, (if l < h (𝒜        (n : ℝ) / α_s) then (1 : ℝ) / (n.totient : ℝ) else 0) := by
        set Sl := (𝒲          1 Nl).filter (fun n => Squarefree n ∧ 𝒱           n K)
        have hSl_sub : Sl.erase Nl ⊆ U.filter (fun n => l < h (𝒜        (n : ℝ) / α_s)) := by
          intro n hn
          rw [𝕎               ] at hn
          obtain ⟨hne, hnSl⟩ := hn
          simp only [Sl, 𝒢                , 𝒬             ] at hnSl
          have hn_lt_Nl : n < Nl := lt_of_le_of_ne hnSl.1.2 hne
          have hn_lt_exp : (n : ℝ) < 𝓢        (c l * α_s) :=
            lt_of_lt_of_le (by exact_mod_cast hn_lt_Nl) (𝓺            (𝓛               _))
          have hu_lt : 𝒜        (n : ℝ) / α_s < c l := by
            rw [div_lt_iff₀ hα, 𝕙                      (by exact_mod_cast (by omega : 0 < n))]
            exact hn_lt_exp
          have hu_nn : 0 ≤ 𝒜        (n : ℝ) / α_s :=
            div_nonneg (𝒶               (by exact_mod_cast hnSl.1.1)) hα.le
          obtain ⟨v, hv, huv⟩ := (lt_csSup_iff (hc_bdd l) (hc_ne l)).mp hu_lt
          have hlt_h : l < h (𝒜        (n : ℝ) / α_s) := by
            rcases hv with rfl | ⟨hvI, hvl⟩
            · linarith
            · exact lt_of_lt_of_le hvl (hh_anti hu_nn hvI.1 huv.le)
          exact 𝒢.mpr                 ⟨𝒢.mpr                
            ⟨𝒬.mpr              ⟨hnSl.1.1, hnSl.1.2.trans hNl_le⟩, hnSl.2⟩, hlt_h⟩
        have hsum_erase : M_sqf K Nl - 1 ≤ ∑ n ∈ Sl.erase Nl, (1 : ℝ) / (n.totient : ℝ) := by
          dsimp only [M_sqf]
          by_cases hmem : Nl ∈ Sl
          · have heq := 𝕒                    Sl (fun n => (1 : ℝ) / (n.totient : ℝ)) hmem
            have h1le : (1 : ℝ) / (Nl.totient : ℝ) ≤ 1 := by
              rw [div_le_one (by exact_mod_cast 𝓜.mpr               hNl_ge1)]
              exact_mod_cast 𝓜.mpr               hNl_ge1
            linarith
          · rw [𝕏                         hmem]; linarith
        have hsum_flt : ∑ n ∈ U, (if l < h (𝒜        (n : ℝ) / α_s) then (1 : ℝ) / (n.totient : ℝ) else 0) =
            ∑ n ∈ U.filter (fun n : ℕ => l < h (𝒜        (n : ℝ) / α_s)), (1 : ℝ) / (n.totient : ℝ) :=
          (𝓵                 _ _).symm
        rw [hsum_flt]
        exact hsum_erase.trans (𝒥                                     hSl_sub (fun _ _ _ => by positivity))
      -- Also log(Nl + 1) > c l * α_s!
      have hlog_ge : c l * α_s ≤ 𝒜        ((Nl + 1 : ℕ) : ℝ) := by
        rw [𝔑                      (by positivity)]
        have := 𝔖                    (𝓢        (c l * α_s))
        push_cast; linarith
      have h1 : ((K.totient : ℝ) / (K : ℝ)) * (c l * α_s) ≤ M_sqf K Nl :=
        (mul_le_mul_of_nonneg_left (hlog_ge.trans hH_lo) hKfrac_nn).trans (hH_bds.1.trans hM_bds.1)
      linarith
    · -- Upper bound: every n ∈ U with l < h(log n / α_s) has n ≤ Nl
      have hsub_le : ∑ n ∈ U, (if l < h (𝒜        (n : ℝ) / α_s) then (1 : ℝ) / (n.totient : ℝ) else 0) ≤
          M_sqf K Nl := by
        rw [← 𝓵                ]
        apply 𝒥                                    
        · intro n hn
          simp only [U, 𝒢                , 𝒬             ] at hn ⊢
          have hu_nn : 0 ≤ 𝒜        (n : ℝ) / α_s :=
            div_nonneg (𝒶               (by exact_mod_cast hn.1.1.1)) hα.le
          have hu_lt_M : 𝒜        (n : ℝ) / α_s ≤ M := by
            by_contra hgt; push Not at hgt
            have h0 := hh_supp (𝒜        (n : ℝ) / α_s) (Or.inr hgt.le)
            linarith [hl.1, hn.2]
          have hu_le_c : 𝒜        (n : ℝ) / α_s ≤ c l :=
            le_csSup (hc_bdd l) (Or.inr ⟨⟨hu_nn, hu_lt_M⟩, hn.2⟩)
          have hn_le_exp : (n : ℝ) ≤ 𝓢        (c l * α_s) := by
            rw [← 𝓎                      (by exact_mod_cast (by omega : 0 < n))]
            exact (div_le_iff₀ hα).mp hu_le_c
          exact ⟨⟨hn.1.1.1, 𝓫            hn_le_exp⟩, hn.1.2⟩
        · intro _ _ _; positivity
      have hlog_le : 𝒜        (Nl : ℝ) ≤ c l * α_s := by
        rw [𝓎                      (by exact_mod_cast hNl_ge1)]
        exact 𝓺            (𝓛               _)
      have hH_le : H_cop K Nl ≤ ((K.totient : ℝ) / (K : ℝ)) * (α_s * c l + 1) + E₀ := by
        have h1 : H_harm Nl ≤ α_s * c l + 1 := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hKfrac_nn
        dsimp only [E₀]; linarith [hH_bds.2]
      exact hsub_le.trans (hM_bds.2.trans (mul_le_mul_of_nonneg_left hH_le (by positivity)))
  -- Integrate hpt over l ∈ Ioo 0 1!
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, 𝓚              ]; exact 𝓇                    ⟩
  have hc_int : IntegrableOn c (Set.Ioo (0 : ℝ) 1) :=
    Integrable.of_bound hc_anti.measurable.aestronglyMeasurable M
      (𝓊                           fun l => by
        rw [𝒸               , abs_of_nonneg (hc_bounds l).1]; exact (hc_bounds l).2)
  have hS_integrand_int : IntegrableOn
      (fun l => ∑ n ∈ U, (if l < h (𝒜        (n : ℝ) / α_s) then (1 : ℝ) / (n.totient : ℝ) else 0))
      (Set.Ioo (0 : ℝ) 1) := by
    apply integrable_finsetSum
    intro n _
    refine Integrable.of_bound ?_ (1 / (n.totient : ℝ)) (𝓊                           fun l => by
      rw [𝒸               ]; split_ifs; rw [abs_of_nonneg (by positivity)]; rw [abs_zero]; positivity)
    exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
  have hc_eval : ∫ l in Set.Ioo (0 : ℝ) 1, c l = ∫ u : ℝ, h u := by
    have h0 := layer_cake_level_integral hM hh_meas hh01 hh_anti hh_supp 0
    simp only [pow_one, 𝓴            , zero_add, div_one, pow_zero, one_mul] at h0
    exact h0
  have hvol1 : (volume.real (Set.Ioo (0 : ℝ) 1)) = 1 := by
    rw [𝓣                          (by norm_num)]; norm_num
  rw [hS_int]
  constructor
  · have hlo_int : IntegrableOn (fun l => ((K.totient : ℝ) / (K : ℝ)) * α_s * c l - 2) (Set.Ioo (0 : ℝ) 1) :=
      (hc_int.const_mul (((K.totient : ℝ) / (K : ℝ)) * α_s)).sub (integrableOn_const (by simp))
    have hle := 𝓅                                 hlo_int hS_integrand_int measurableSet_Ioo
      (fun l hl => (hpt l hl).1)
    have hlo_eval : ∫ l in Set.Ioo (0 : ℝ) 1, (((K.totient : ℝ) / (K : ℝ)) * α_s * c l - 2) =
        ((K.totient : ℝ) / (K : ℝ)) * α_s * (∫ u : ℝ, h u) - 2 := by
      rw [𝓲                          (hc_int.const_mul _) (integrableOn_const (by simp)),
        𝒦                               , 𝒽                              , smul_eq_mul,
        hvol1, one_mul, hc_eval]
    linarith
  · have hlin_int : IntegrableOn (fun l => α_s * c l + 1) (Set.Ioo (0 : ℝ) 1) :=
      (hc_int.const_mul α_s).add (integrableOn_const (by simp))
    have hmid_int : IntegrableOn (fun l => ((K.totient : ℝ) / (K : ℝ)) * (α_s * c l + 1)) (Set.Ioo (0 : ℝ) 1) :=
      hlin_int.const_mul ((K.totient : ℝ) / (K : ℝ))
    have hhi_int : IntegrableOn
        (fun l => (1 + 2 / (D₀ : ℝ)) * (((K.totient : ℝ) / (K : ℝ)) * (α_s * c l + 1) + E₀))
        (Set.Ioo (0 : ℝ) 1) :=
      (hmid_int.add (integrableOn_const (by simp))).const_mul (1 + 2 / (D₀ : ℝ))
    have hle := 𝓅                                 hS_integrand_int hhi_int measurableSet_Ioo
      (fun l hl => (hpt l hl).2)
    have hhi_eval : ∫ l in Set.Ioo (0 : ℝ) 1,
          (1 + 2 / (D₀ : ℝ)) * (((K.totient : ℝ) / (K : ℝ)) * (α_s * c l + 1) + E₀) =
        (1 + 2 / (D₀ : ℝ)) * (((K.totient : ℝ) / (K : ℝ)) * (α_s * (∫ u : ℝ, h u) + 1) + E₀) := by
      rw [𝒦                               ,
        𝓙                          hmid_int (integrableOn_const (by simp)),
        𝒦                               ,
        𝓙                          (hc_int.const_mul α_s) (integrableOn_const (by simp)),
        𝒦                               ,
        𝒽                              , 𝒽                              ,
        smul_eq_mul, smul_eq_mul, hvol1, one_mul, one_mul, hc_eval]
    linarith

lemma sum_1d_moment_le {K D₀ : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D₀)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    {h : ℝ → ℝ} {M α_s : ℝ} (hM : 0 < M) (hα : 0 < α_s)
    (hh_meas : Measurable h) (hh01 : ∀ u, 0 ≤ h u ∧ h u ≤ 1)
    (hh_anti : AntitoneOn h (Set.Ici 0)) (hh_supp : ∀ u, u < 0 ∨ M ≤ u → h u = 0)
    (k : ℕ) (hk : 1 ≤ k) :
    let N_max := ⌊𝓢        (M * α_s)⌋₊
    let U := (𝒲          1 N_max).filter (fun n => Squarefree n ∧ 𝒱           n K)
    let E₀ := 1 + ∑ p ∈ K.primeFactors, 𝒜        (p : ℝ) / ((p : ℝ) - 1)
    (∑ n ∈ U, (𝒜        (n : ℝ) / α_s) ^ k * h (𝒜        (n : ℝ) / α_s) / (n.totient : ℝ)) ≤
      (1 + 2 * ((k + 1 : ℕ) : ℝ) / (D₀ : ℝ)) * ((K.totient : ℝ) / (K : ℝ)) * α_s *
        (∫ u : ℝ, u ^ k * h u) + 2 * M ^ k * (E₀ + 2) := by
  intro N_max U E₀
  set c : ℝ → ℝ := fun l => sSup ({0} ∪ {u ∈ Set.Icc 0 M | l < h u})
  have hc_bdd : ∀ l : ℝ, BddAbove ({0} ∪ {u ∈ Set.Icc 0 M | l < h u}) := fun l =>
    ⟨M, fun u hu => by rcases hu with rfl | ⟨⟨_, huM⟩, _⟩; exact hM.le; exact huM⟩
  have hc_ne : ∀ l : ℝ, ({0} ∪ {u ∈ Set.Icc 0 M | l < h u}).Nonempty := fun _ => ⟨0, Or.inl rfl⟩
  have hc_bounds : ∀ l : ℝ, 0 ≤ c l ∧ c l ≤ M := fun l =>
    ⟨le_csSup (hc_bdd l) (Or.inl rfl), csSup_le (hc_ne l) fun u hu => by
      rcases hu with rfl | ⟨⟨_, huM⟩, _⟩; exact hM.le; exact huM⟩
  have hc_anti : Antitone c := fun l₁ l₂ hl =>
    csSup_le_csSup (hc_bdd l₁) (hc_ne l₂) fun u hu => by
      rcases hu with rfl | ⟨huI, hlt⟩; exact Or.inl rfl; exact Or.inr ⟨huI, lt_of_le_of_lt hl hlt⟩
  -- Rewrite each term u(n)^k * h(u(n)) as double integral over l ∈ Ioo 0 1 and t ∈ Ioo 0 M
  have hterm_int : ∀ n ∈ U,
      (𝒜        (n : ℝ) / α_s) ^ k * h (𝒜        (n : ℝ) / α_s) / (n.totient : ℝ) =
        ∫ l in Set.Ioo (0 : ℝ) 1,
          (if l < h (𝒜        (n : ℝ) / α_s) then
            ∫ t in Set.Ioo (0 : ℝ) M,
              (if t < 𝒜        (n : ℝ) / α_s then (k : ℝ) * t ^ (k - 1) / (n.totient : ℝ) else 0)
          else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (𝒬.mp              (𝒢.mp                 hn).1).1
    have hnM : n ≤ N_max := (𝒬.mp              (𝒢.mp                 hn).1).2
    have hu_nn : 0 ≤ 𝒜        (n : ℝ) / α_s :=
      div_nonneg (𝒶               (by exact_mod_cast hn1)) hα.le
    have hu_leM : 𝒜        (n : ℝ) / α_s ≤ M := by
      rw [div_le_iff₀ hα, 𝓎                      (by exact_mod_cast (by omega : 0 < n))]
      exact (show (n : ℝ) ≤ (N_max : ℝ) by exact_mod_cast hnM).trans (𝓺            (𝓛               _))
    have ht_eval : ∫ t in Set.Ioo (0 : ℝ) M,
        (if t < 𝒜        (n : ℝ) / α_s then (k : ℝ) * t ^ (k - 1) / (n.totient : ℝ) else 0) =
        (𝒜        (n : ℝ) / α_s) ^ k / (n.totient : ℝ) := by
      have hrew : (fun t : ℝ => if t < 𝒜        (n : ℝ) / α_s then (k : ℝ) * t ^ (k - 1) / (n.totient : ℝ) else 0) =
          fun t => ((k : ℝ) / (n.totient : ℝ)) * (if t < 𝒜        (n : ℝ) / α_s then t ^ (k - 1) else 0) := by
        ext t; split_ifs <;> ring
      rw [hrew, 𝒦                               ]
      have hIoo_Icc : ∫ t in Set.Ioo (0 : ℝ) M, (if t < 𝒜        (n : ℝ) / α_s then t ^ (k - 1) else 0) =
          ∫ t in Set.Icc (0 : ℝ) M, (if t < 𝒜        (n : ℝ) / α_s then t ^ (k - 1) else 0) :=
        𝓈.symm.trans                                          𝓉.symm                                         
      rw [hIoo_Icc, integral_Icc_pow_lt hM.le hu_nn hu_leM (k - 1)]
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1]
      have hkpos : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk1
      rw [hcast]
      field_simp [hkpos]
    have hrew2 : (fun l : ℝ => if l < h (𝒜        (n : ℝ) / α_s) then
          ∫ t in Set.Ioo (0 : ℝ) M,
            (if t < 𝒜        (n : ℝ) / α_s then (k : ℝ) * t ^ (k - 1) / (n.totient : ℝ) else 0)
        else 0) =
        fun l => ((𝒜        (n : ℝ) / α_s) ^ k / (n.totient : ℝ)) *
          (if l < h (𝒜        (n : ℝ) / α_s) then (1 : ℝ) else 0) := by
      ext l; rw [ht_eval]; split_ifs <;> ring
    rw [hrew2, 𝒦                               ,
      integral_Ioo_lt_indicator (hh01 _).1 (hh01 _).2]
    ring
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, 𝓚              ]; exact 𝓇                    ⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) M)) :=
    ⟨by rw [Measure.restrict_apply_univ, 𝓚              ]; exact 𝓇                    ⟩
  have hInt_n_t : ∀ (l : ℝ), ∀ n ∈ U,
      IntegrableOn (fun t : ℝ => if l < h (𝒜        (n : ℝ) / α_s) ∧ t < 𝒜        (n : ℝ) / α_s
        then (k : ℝ) * t ^ (k - 1) / (n.totient : ℝ) else 0) (Set.Ioo (0 : ℝ) M) := by
    intro l n _
    refine Integrable.of_bound ?_ ((k : ℝ) * M ^ (k - 1) / (n.totient : ℝ)) ?_
    · have hms : MeasurableSet {t : ℝ | l < h (𝒜        (n : ℝ) / α_s) ∧ t < 𝒜        (n : ℝ) / α_s} := by
        by_cases hP : l < h (𝒜        (n : ℝ) / α_s)
        · have heq : {t : ℝ | l < h (𝒜        (n : ℝ) / α_s) ∧ t < 𝒜        (n : ℝ) / α_s} =
              Set.Iio (𝒜        (n : ℝ) / α_s) := by ext t; simp [hP]
          rw [heq]; exact measurableSet_Iio
        · have heq : {t : ℝ | l < h (𝒜        (n : ℝ) / α_s) ∧ t < 𝒜        (n : ℝ) / α_s} = ∅ := by
            ext t; simp [hP]
          rw [heq]; exact MeasurableSet.empty
      exact (Measurable.ite hms
        ((measurable_const.mul (measurable_id.pow_const (k - 1))).div_const _)
        measurable_const).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [𝒸               ]; split_ifs
      · rw [abs_of_nonneg (div_nonneg (mul_nonneg (𝓃               k) (pow_nonneg ht.1.le _)) (𝓃               _))]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le _) (𝓃               k)) (𝓃               _)
      · rw [abs_zero]; positivity
  have hsum_int : (∑ n ∈ U, (𝒜        (n : ℝ) / α_s) ^ k * h (𝒜        (n : ℝ) / α_s) / (n.totient : ℝ)) =
      ∫ l in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo (0 : ℝ) M,
        (k : ℝ) * t ^ (k - 1) *
          (∑ n ∈ U, if l < h (𝒜        (n : ℝ) / α_s) ∧ t < 𝒜        (n : ℝ) / α_s
            then (1 : ℝ) / (n.totient : ℝ) else 0) := by
    rw [𝒩                rfl hterm_int]
    rw [← 𝓆                               ]
    · apply 𝒷                                   measurableSet_Ioo
      intro l _
      dsimp only
      have hrew_n : ∀ n ∈ U,
          (if l < h (𝒜        (n : ℝ) / α_s) then
            ∫ t in Set.Ioo (0 : ℝ) M,
              (if t < 𝒜        (n : ℝ) / α_s then (k : ℝ) * t ^ (k - 1) / (n.totient : ℝ) else 0)
          else 0) =
          ∫ t in Set.Ioo (0 : ℝ) M,
            (if l < h (𝒜        (n : ℝ) / α_s) ∧ t < 𝒜        (n : ℝ) / α_s
              then (k : ℝ) * t ^ (k - 1) / (n.totient : ℝ) else 0) := by
        intro n _; by_cases hlh : l < h (𝒜        (n : ℝ) / α_s) <;> simp [hlh]
      rw [𝒩                rfl hrew_n, ← 𝓆                                U (hInt_n_t l)]
      apply 𝒷                                   measurableSet_Ioo
      intro t _
      dsimp only
      rw [𝒿             ]
      apply 𝒩                rfl; intro n _; split_ifs <;> ring
    · intro n _
      refine Integrable.of_bound ?_ (|∫ t in Set.Ioo (0 : ℝ) M,
          (if t < 𝒜        (n : ℝ) / α_s then (k : ℝ) * t ^ (k - 1) / (n.totient : ℝ) else 0)|) ?_
      · exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
      · filter_upwards with l
        rw [𝒸               ]; split_ifs
        · exact le_rfl
        · rw [abs_zero]; exact abs_nonneg _
  rw [hsum_int]
  have hE0_nn : 0 ≤ E₀ := by
    dsimp only [E₀]
    have hsp : 0 ≤ ∑ p ∈ K.primeFactors, 𝒜        (p : ℝ) / ((p : ℝ) - 1) :=
      𝓀                 fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒞                             hp).two_le
        exact div_nonneg (𝒶               (by linarith)) (by linarith)
    linarith
  -- Pointwise bound for l ∈ Ioo 0 1: integrate over t ∈ Ioo 0 M
  have hpt_l : ∀ l ∈ Set.Ioo (0 : ℝ) 1,
      (∫ t in Set.Ioo (0 : ℝ) M,
        (k : ℝ) * t ^ (k - 1) *
          (∑ n ∈ U, if l < h (𝒜        (n : ℝ) / α_s) ∧ t < 𝒜        (n : ℝ) / α_s
            then (1 : ℝ) / (n.totient : ℝ) else 0)) ≤
      (1 + 2 * ((k + 1 : ℕ) : ℝ) / (D₀ : ℝ)) * ((K.totient : ℝ) / (K : ℝ)) * α_s *
        ((c l) ^ (k + 1) / (k + 1 : ℝ)) + 2 * M ^ k * (E₀ + 2) := by
    intro l hl
    set Nl := ⌊𝓢        (c l * α_s)⌋₊
    have hNl_ge1 : 1 ≤ Nl := 𝓫            (by simpa using 𝓿               (mul_nonneg (hc_bounds l).1 hα.le))
    have hM_Nl := M_sqf_bounds K D₀ Nl hK hD hK_primes
    have hH_Nl := H_cop_bounds K Nl hK hNl_ge1
    have hKfrac_nn : 0 ≤ (K.totient : ℝ) / (K : ℝ) := by positivity
    have hKfrac_le1 : (K.totient : ℝ) / (K : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (by omega : 0 < K))]; exact_mod_cast 𝔄              K
    have hD2 : (2 : ℝ) ≤ D₀ := by exact_mod_cast hD
    have hpt_t : ∀ t ∈ Set.Ioo (0 : ℝ) M,
        (k : ℝ) * t ^ (k - 1) *
          (∑ n ∈ U, if l < h (𝒜        (n : ℝ) / α_s) ∧ t < 𝒜        (n : ℝ) / α_s
            then (1 : ℝ) / (n.totient : ℝ) else 0) ≤
        if t < c l then
          (k : ℝ) * t ^ (k - 1) *
            (((1 + 2 / (D₀ : ℝ)) * ((K.totient : ℝ) / (K : ℝ)) * α_s * c l -
              ((K.totient : ℝ) / (K : ℝ)) * α_s * t) + 2 * (E₀ + 2))
        else 0 := by
      intro t ht
      have hkt_nn : 0 ≤ (k : ℝ) * t ^ (k - 1) := mul_nonneg (by positivity) (pow_nonneg ht.1.le _)
      by_cases htc : t < c l
      · rw [if_pos htc]
        apply mul_le_mul_of_nonneg_left _ hkt_nn
        set Nt := ⌊𝓢        (t * α_s)⌋₊
        have hNt_ge1 : 1 ≤ Nt := 𝓫            (by simpa using 𝓿               (mul_nonneg ht.1.le hα.le))
        have hNt_le_Nl : Nt ≤ Nl :=
          𝔨              (𝔢.mpr               (mul_le_mul_of_nonneg_right htc.le hα.le))
        have hdiff_le : (∑ n ∈ U, if l < h (𝒜        (n : ℝ) / α_s) ∧ t < 𝒜        (n : ℝ) / α_s
            then (1 : ℝ) / (n.totient : ℝ) else 0) ≤ M_sqf K Nl - M_sqf K Nt := by
          set Sl := (𝒲          1 Nl).filter (fun n => Squarefree n ∧ 𝒱           n K)
          set St := (𝒲          1 Nt).filter (fun n => Squarefree n ∧ 𝒱           n K)
          have hSt_sub : St ⊆ Sl := fun n hn => by
            simp only [St, Sl, 𝒢                , 𝒬             ] at hn ⊢
            exact ⟨⟨hn.1.1, hn.1.2.trans hNt_le_Nl⟩, hn.2⟩
          have hM_diff : M_sqf K Nl - M_sqf K Nt = ∑ n ∈ Sl \ St, (1 : ℝ) / (n.totient : ℝ) := by
            dsimp only [M_sqf]
            have := 𝓗                hSt_sub (f := fun n : ℕ => (1 : ℝ) / (n.totient : ℝ))
            linarith
          rw [hM_diff, ← 𝓵                ]
          apply 𝒥                                    
          · intro n hn
            simp only [U, 𝒢                , 𝒬             ] at hn
            have hu_nn : 0 ≤ 𝒜        (n : ℝ) / α_s :=
              div_nonneg (𝒶               (by exact_mod_cast hn.1.1.1)) hα.le
            have hu_le_M : 𝒜        (n : ℝ) / α_s ≤ M := by
              by_contra hgt; push Not at hgt
              have h0 := hh_supp _ (Or.inr hgt.le); linarith [hl.1, hn.2.1]
            have hu_le_c : 𝒜        (n : ℝ) / α_s ≤ c l :=
              le_csSup (hc_bdd l) (Or.inr ⟨⟨hu_nn, hu_le_M⟩, hn.2.1⟩)
            have hn_le_Nl : n ≤ Nl := 𝓫            <| by
              rw [← 𝓎                      (by exact_mod_cast (by omega : 0 < n))]
              exact (div_le_iff₀ hα).mp hu_le_c
            have hn_gt_Nt : Nt < n := by
              rw [Nat.floor_lt (𝓛               _),
                ← 𝕕                      (by exact_mod_cast (by omega : 0 < n))]
              exact (lt_div_iff₀ hα).mp hn.2.2
            rw [𝓧               ]
            refine ⟨𝒢.mpr                 ⟨𝒬.mpr              ⟨hn.1.1.1, hn_le_Nl⟩, hn.1.2⟩, ?_⟩
            intro hmemSt
            have := (𝒬.mp              (𝒢.mp                 hmemSt).1).2
            omega
          · intro _ _ _; positivity
        have hM_Nt_ge : ((K.totient : ℝ) / (K : ℝ)) * (t * α_s) ≤ M_sqf K Nt := by
          have hlog_ge : t * α_s ≤ 𝒜        ((Nt + 1 : ℕ) : ℝ) := by
            rw [𝔑                      (by positivity)]
            have := 𝔖                    (𝓢        (t * α_s))
            push_cast; linarith
          exact (mul_le_mul_of_nonneg_left (hlog_ge.trans (log_succ_le_H_harm Nt)) hKfrac_nn).trans
            ((H_cop_bounds K Nt hK hNt_ge1).1.trans (M_sqf_bounds K D₀ Nt hK hD hK_primes).1)
        have hM_Nl_le : M_sqf K Nl ≤
            (1 + 2 / (D₀ : ℝ)) * (((K.totient : ℝ) / (K : ℝ)) * (α_s * c l + 1) + E₀) := by
          have hlog_le : 𝒜        (Nl : ℝ) ≤ c l * α_s := by
            rw [𝓎                      (by exact_mod_cast hNl_ge1)]
            exact 𝓺            (𝓛               _)
          have hH_le : H_cop K Nl ≤ ((K.totient : ℝ) / (K : ℝ)) * (α_s * c l + 1) + E₀ := by
            have h1 : H_harm Nl ≤ α_s * c l + 1 := by linarith [H_harm_le_log_add_one Nl hNl_ge1]
            have h2 := mul_le_mul_of_nonneg_left h1 hKfrac_nn
            dsimp only [E₀]; linarith [hH_Nl.2]
          exact hM_Nl.2.trans (mul_le_mul_of_nonneg_left hH_le (by positivity))
        have h12D : 1 + 2 / (D₀ : ℝ) ≤ 2 := by
          have : 2 / (D₀ : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hD2
          linarith
        nlinarith
      · rw [if_neg htc]
        have hzero : (∑ n ∈ U, if l < h (𝒜        (n : ℝ) / α_s) ∧ t < 𝒜        (n : ℝ) / α_s
            then (1 : ℝ) / (n.totient : ℝ) else 0) = 0 := by
          apply 𝓯                 ; intro n hn
          rw [if_neg]; rintro ⟨hlt_h, hlt_t⟩
          have hu_nn : 0 ≤ 𝒜        (n : ℝ) / α_s :=
            div_nonneg (𝒶               (by exact_mod_cast (𝒬.mp              (𝒢.mp                 hn).1).1)) hα.le
          have hu_leM : 𝒜        (n : ℝ) / α_s ≤ M := by
            by_contra hgt; push Not at hgt
            have h0 := hh_supp _ (Or.inr hgt.le); linarith [hl.1, hlt_h]
          have hu_le_c : 𝒜        (n : ℝ) / α_s ≤ c l :=
            le_csSup (hc_bdd l) (Or.inr ⟨⟨hu_nn, hu_leM⟩, hlt_h⟩)
          linarith
        rw [hzero, mul_zero]
    -- Integrate hpt_t over t ∈ Ioo 0 M
    have hInt_lhs : IntegrableOn (fun t => (k : ℝ) * t ^ (k - 1) *
        (∑ n ∈ U, if l < h (𝒜        (n : ℝ) / α_s) ∧ t < 𝒜        (n : ℝ) / α_s
          then (1 : ℝ) / (n.totient : ℝ) else 0)) (Set.Ioo (0 : ℝ) M) := by
      have hrew : (fun t => (k : ℝ) * t ^ (k - 1) *
          (∑ n ∈ U, if l < h (𝒜        (n : ℝ) / α_s) ∧ t < 𝒜        (n : ℝ) / α_s
            then (1 : ℝ) / (n.totient : ℝ) else 0)) =
          fun t => ∑ n ∈ U, if l < h (𝒜        (n : ℝ) / α_s) ∧ t < 𝒜        (n : ℝ) / α_s
            then (k : ℝ) * t ^ (k - 1) / (n.totient : ℝ) else 0 := by
        ext t; rw [𝒿             ]; apply 𝒩                rfl; intro n _; split_ifs <;> ring
      rw [hrew]
      exact integrable_finsetSum U (hInt_n_t l)
    set A1 : ℝ := (1 + 2 / (D₀ : ℝ)) * ((K.totient : ℝ) / (K : ℝ)) * α_s * c l + 2 * (E₀ + 2)
    set A2 : ℝ := ((K.totient : ℝ) / (K : ℝ)) * α_s
    have hInt_rhs : IntegrableOn (fun t : ℝ => if t < c l then
        (k : ℝ) * t ^ (k - 1) * (A1 - A2 * t) else 0) (Set.Ioo (0 : ℝ) M) := by
      refine Integrable.of_bound ?_ ((k : ℝ) * M ^ (k - 1) * (|A1| + |A2| * M)) ?_
      · exact (Measurable.ite measurableSet_Iio
          ((measurable_const.mul (measurable_id.pow_const (k - 1))).mul
            (measurable_const.sub (measurable_const.mul measurable_id)))
          measurable_const).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [𝒸               ]; split_ifs
        · rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg ht.1.le _))]
          have h1 : (k : ℝ) * t ^ (k - 1) ≤ (k : ℝ) * M ^ (k - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le _) (by positivity)
          have h2 : |A1 - A2 * t| ≤ |A1| + |A2| * M := by
            calc |A1 - A2 * t| ≤ |A1| + |A2 * t| := abs_sub _ _
              _ = |A1| + |A2| * t := by rw [abs_mul, abs_of_nonneg ht.1.le]
              _ ≤ |A1| + |A2| * M := by nlinarith [abs_nonneg A2, ht.2]
          exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        · rw [abs_zero]; positivity
    have hmono := 𝓅                                 hInt_lhs hInt_rhs measurableSet_Ioo (fun t ht => by
      have := hpt_t t ht
      dsimp only [A1, A2] at this ⊢
      simpa [sub_add_eq_add_sub, add_sub_assoc] using this)
    -- Evaluate RHS integral explicitly!
    have hEval : ∫ t in Set.Ioo (0 : ℝ) M, (if t < c l then (k : ℝ) * t ^ (k - 1) * (A1 - A2 * t) else 0) =
        A1 * (c l) ^ k - A2 * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * (c l) ^ (k + 1) := by
      have hrew : (fun t : ℝ => if t < c l then (k : ℝ) * t ^ (k - 1) * (A1 - A2 * t) else 0) =
          fun t => (k : ℝ) * A1 * (if t < c l then t ^ (k - 1) else 0) -
            (k : ℝ) * A2 * (if t < c l then t ^ k else 0) := by
        ext t
        split_ifs
        · have hk1 : k - 1 + 1 = k := by omega
          have hpow : t ^ (k - 1) * t = t ^ k := by rw [← pow_succ, hk1]
          calc (k : ℝ) * t ^ (k - 1) * (A1 - A2 * t)
              = (k : ℝ) * A1 * t ^ (k - 1) - (k : ℝ) * A2 * (t ^ (k - 1) * t) := by ring
            _ = (k : ℝ) * A1 * t ^ (k - 1) - (k : ℝ) * A2 * t ^ k := by rw [hpow]
        · ring
      rw [hrew]
      have hI1 : IntegrableOn (fun t : ℝ => (k : ℝ) * A1 * (if t < c l then t ^ (k - 1) else 0)) (Set.Ioo (0 : ℝ) M) := by
        refine Integrable.of_bound ?_ (|(k : ℝ) * A1| * M ^ (k - 1)) ?_
        · exact (measurable_const.mul (Measurable.ite measurableSet_Iio (measurable_id.pow_const _) measurable_const)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [𝒸               , abs_mul]; split_ifs
          · rw [abs_of_nonneg (pow_nonneg ht.1.le _)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le _) (abs_nonneg _)
          · rw [abs_zero, mul_zero]; positivity
      have hI2 : IntegrableOn (fun t : ℝ => (k : ℝ) * A2 * (if t < c l then t ^ k else 0)) (Set.Ioo (0 : ℝ) M) := by
        refine Integrable.of_bound ?_ (|(k : ℝ) * A2| * M ^ k) ?_
        · exact (measurable_const.mul (Measurable.ite measurableSet_Iio (measurable_id.pow_const _) measurable_const)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [𝒸               , abs_mul]; split_ifs
          · rw [abs_of_nonneg (pow_nonneg ht.1.le _)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le _) (abs_nonneg _)
          · rw [abs_zero, mul_zero]; positivity
      rw [𝓲                          hI1 hI2, 𝒦                               , 𝒦                               ]
      have h1 : ∫ t in Set.Ioo (0 : ℝ) M, (if t < c l then t ^ (k - 1) else 0) = (c l) ^ k / (k : ℝ) := by
        rw [← 𝓈                                         , ← 𝓉                                         ,
          integral_Icc_pow_lt hM.le (hc_bounds l).1 (hc_bounds l).2 (k - 1)]
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1, show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast hk1]
      have h2 : ∫ t in Set.Ioo (0 : ℝ) M, (if t < c l then t ^ k else 0) = (c l) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
        rw [← 𝓈                                         , ← 𝓉                                         ,
          integral_Icc_pow_lt hM.le (hc_bounds l).1 (hc_bounds l).2 k]
        push_cast; rfl
      rw [h1, h2]
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hk10 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hk0, hk10]
    rw [hEval] at hmono
    have hck_le : (c l) ^ k ≤ M ^ k := pow_le_pow_left₀ (hc_bounds l).1 (hc_bounds l).2 k
    have halg : A1 * (c l) ^ k - A2 * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * (c l) ^ (k + 1) =
        (1 + 2 * ((k + 1 : ℕ) : ℝ) / (D₀ : ℝ)) * ((K.totient : ℝ) / (K : ℝ)) * α_s *
          ((c l) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) + 2 * (c l) ^ k * (E₀ + 2) := by
      dsimp only [A1, A2]
      have hpow : (c l) ^ (k + 1) = (c l) ^ k * c l := pow_succ (c l) k
      have hk10 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hD0 : (D₀ : ℝ) ≠ 0 := by linarith
      rw [hpow]; push_cast; field_simp [hk10, hD0]; ring
    rw [halg] at hmono
    push_cast at hmono ⊢
    nlinarith [hck_le, hE0_nn]
  -- Integrate hpt_l over l ∈ Ioo 0 1!
  have hc_pow_int : IntegrableOn (fun l => (c l) ^ (k + 1) / (k + 1 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    Integrable.of_bound
      ((hc_anti.measurable.pow_const (k + 1)).div_const _).aestronglyMeasurable
      (M ^ (k + 1) / (k + 1 : ℝ))
      (𝓊                           fun l => by
        rw [𝒸               , abs_of_nonneg (div_nonneg (pow_nonneg (hc_bounds l).1 _) (by positivity))]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hc_bounds l).1 (hc_bounds l).2 _) (by positivity))
  have hlhs_int : IntegrableOn (fun l => ∫ t in Set.Ioo (0 : ℝ) M,
      (k : ℝ) * t ^ (k - 1) *
        (∑ n ∈ U, if l < h (𝒜        (n : ℝ) / α_s) ∧ t < 𝒜        (n : ℝ) / α_s
          then (1 : ℝ) / (n.totient : ℝ) else 0)) (Set.Ioo (0 : ℝ) 1) := by
    have hrew : (fun l => ∫ t in Set.Ioo (0 : ℝ) M,
        (k : ℝ) * t ^ (k - 1) *
          (∑ n ∈ U, if l < h (𝒜        (n : ℝ) / α_s) ∧ t < 𝒜        (n : ℝ) / α_s
            then (1 : ℝ) / (n.totient : ℝ) else 0)) =
        fun l => ∑ n ∈ U, if l < h (𝒜        (n : ℝ) / α_s) then
          ∫ t in Set.Ioo (0 : ℝ) M,
            (if t < 𝒜        (n : ℝ) / α_s then (k : ℝ) * t ^ (k - 1) / (n.totient : ℝ) else 0)
        else 0 := by
      ext l
      have hrew_n : ∀ n ∈ U,
          (if l < h (𝒜        (n : ℝ) / α_s) then
            ∫ t in Set.Ioo (0 : ℝ) M,
              (if t < 𝒜        (n : ℝ) / α_s then (k : ℝ) * t ^ (k - 1) / (n.totient : ℝ) else 0)
          else 0) =
          ∫ t in Set.Ioo (0 : ℝ) M,
            (if l < h (𝒜        (n : ℝ) / α_s) ∧ t < 𝒜        (n : ℝ) / α_s
              then (k : ℝ) * t ^ (k - 1) / (n.totient : ℝ) else 0) := by
        intro n _; by_cases hlh : l < h (𝒜        (n : ℝ) / α_s) <;> simp [hlh]
      rw [𝒩                rfl hrew_n, ← 𝓆                                U (hInt_n_t l)]
      apply 𝒷                                   measurableSet_Ioo
      intro t _; dsimp only; rw [𝒿             ]; apply 𝒩                rfl; intro n _; split_ifs <;> ring
    rw [hrew]
    apply integrable_finsetSum; intro n _
    refine Integrable.of_bound ?_ (|∫ t in Set.Ioo (0 : ℝ) M,
        (if t < 𝒜        (n : ℝ) / α_s then (k : ℝ) * t ^ (k - 1) / (n.totient : ℝ) else 0)|)
      (𝓊                           fun l => by
        rw [𝒸               ]; split_ifs; exact le_rfl; rw [abs_zero]; exact abs_nonneg _)
    exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
  have hrhs_int : IntegrableOn
      (fun l => (1 + 2 * ((k + 1 : ℕ) : ℝ) / (D₀ : ℝ)) * ((K.totient : ℝ) / (K : ℝ)) * α_s *
        ((c l) ^ (k + 1) / (k + 1 : ℝ)) + 2 * M ^ k * (E₀ + 2)) (Set.Ioo (0 : ℝ) 1) :=
    (hc_pow_int.const_mul ((1 + 2 * ((k + 1 : ℕ) : ℝ) / (D₀ : ℝ)) * ((K.totient : ℝ) / (K : ℝ)) * α_s)).add
      (integrableOn_const (by simp))
  have hmono := 𝓅                                 hlhs_int hrhs_int measurableSet_Ioo hpt_l
  have hvol1 : volume.real (Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [𝓣                          (by norm_num)]; norm_num
  have hrhs_eval : ∫ l in Set.Ioo (0 : ℝ) 1,
        ((1 + 2 * ((k + 1 : ℕ) : ℝ) / (D₀ : ℝ)) * ((K.totient : ℝ) / (K : ℝ)) * α_s *
          ((c l) ^ (k + 1) / (k + 1 : ℝ)) + 2 * M ^ k * (E₀ + 2)) =
      (1 + 2 * ((k + 1 : ℕ) : ℝ) / (D₀ : ℝ)) * ((K.totient : ℝ) / (K : ℝ)) * α_s *
        (∫ u : ℝ, u ^ k * h u) + 2 * M ^ k * (E₀ + 2) := by
    rw [𝓙                          (hc_pow_int.const_mul _) (integrableOn_const (by simp)),
      𝒦                               , 𝒽                              , smul_eq_mul, hvol1, one_mul,
      layer_cake_level_integral hM hh_meas hh01 hh_anti hh_supp k]
  linarith

end SelbergPart1

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  refine ⟨SelbergPart1.primorial_le_four_pow,
    fun A B hA hAB => SelbergPart1.sum_inv_primes_sdiff_le hA hAB, ?_⟩
  intro K D₀ α_s M h hD hα hM hK_primes hh_meas hh01 hh_anti hh_supp U E₀
  rcases 𝓶                  K with rfl | hK
  · have hU_sub : U ⊆ {1} := by
      intro n hn
      have hcop : 𝒱           n 0 := (𝒢.mp                 hn).2.2
      rw [𝔓                   ]
      exact (Nat.coprime_zero_right n).mp hcop
    have hE0_eq : E₀ = 1 := by simp [E₀]
    have hS_nn : 0 ≤ ∑ n ∈ U, h (𝒜        (n : ℝ) / α_s) / (n.totient : ℝ) :=
      𝓀                 fun n _ => div_nonneg (hh01 _).1 (𝓃               _)
    have hS_le1 : ∑ n ∈ U, h (𝒜        (n : ℝ) / α_s) / (n.totient : ℝ) ≤ 1 := by
      calc ∑ n ∈ U, h (𝒜        (n : ℝ) / α_s) / (n.totient : ℝ)
          ≤ ∑ n ∈ ({1} : Finset ℕ), h (𝒜        (n : ℝ) / α_s) / (n.totient : ℝ) :=
            𝒥                                     hU_sub fun n _ _ =>
              div_nonneg (hh01 _).1 (𝓃               _)
        _ = h 0 := by simp
        _ ≤ 1 := (hh01 0).2
    refine ⟨?_, ?_, ?_⟩
    · simp; linarith
    · simp only [𝔣               , 𝓴            , div_zero, zero_mul, zero_add, mul_zero, hE0_eq]
      linarith
    · intro k hk
      have hsum0 : ∑ n ∈ U, (𝒜        (n : ℝ) / α_s) ^ k * h (𝒜        (n : ℝ) / α_s) / (n.totient : ℝ) = 0 := by
        apply 𝓯                 ; intro n hn
        have hn1 : n = 1 := 𝔓.mp                    (hU_sub hn)
        rw [hn1, Nat.cast_one, 𝕗           , zero_div, zero_pow (by omega), zero_mul, zero_div]
      rw [hsum0]
      simp only [𝔣               , 𝓴            , div_zero, zero_mul, zero_add, mul_zero, hE0_eq]
      positivity
  · have h12 := SelbergPart1.sum_1d_antitone_bounds hK hD hK_primes hM hα hh_meas hh01 hh_anti hh_supp
    refine ⟨h12.1, ?_, fun k hk =>
      SelbergPart1.sum_1d_moment_le hK hD hK_primes hM hα hh_meas hh01 hh_anti hh_supp k hk⟩
    have hD2 : (1 + 2 / (D₀ : ℝ)) ≤ 2 := by
      have : (2 : ℝ) / (D₀ : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < D₀))]
        exact_mod_cast hD
      linarith
    have hK_le1 : (K.totient : ℝ) / (K : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hK)]
      exact_mod_cast 𝔄              K
    have hE0_nn : 0 ≤ E₀ := by
      dsimp only [E₀]
      have hsum_nn : 0 ≤ ∑ p ∈ K.primeFactors, 𝒜        (p : ℝ) / ((p : ℝ) - 1) :=
        𝓀                 fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (𝒞                             hp).two_le
          exact div_nonneg (𝒶               (by linarith)) (by linarith)
      linarith
    have hrem : (1 + 2 / (D₀ : ℝ)) * ((K.totient : ℝ) / (K : ℝ) + E₀) ≤ 2 * (E₀ + 2) := by
      have h1 : (K.totient : ℝ) / (K : ℝ) + E₀ ≤ E₀ + 2 := by linarith
      exact mul_le_mul hD2 h1 (add_nonneg (by positivity) hE0_nn) (by norm_num)
    have hexpand : (1 + 2 / (D₀ : ℝ)) * (((K.totient : ℝ) / (K : ℝ)) * (α_s * (∫ u : ℝ, h u) + 1) + E₀) =
        (1 + 2 / (D₀ : ℝ)) * ((K.totient : ℝ) / (K : ℝ)) * α_s * (∫ u : ℝ, h u) +
          (1 + 2 / (D₀ : ℝ)) * ((K.totient : ℝ) / (K : ℝ) + E₀) := by ring
    linarith [h12.2, hexpand, hrem]
