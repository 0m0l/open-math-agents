import OMAReductions.R_oeis_a298483_R1
open ArithmeticFunction renaming moebius → 𝒞,moebius_sq_eq_one_of_squarefree → 𝒷,zeta_apply → 𝔒,one_apply → 𝔓,natCoe_apply → 𝔔,mul_apply → 𝔖,moebius_mul_coe_zeta → 𝔗,isMultiplicative_moebius → 𝔘,abs_moebius_eq_one_of_squarefree → 𝔙
open Finset renaming mem_filter → 𝒜,Icc → 𝒢,mem_Icc → 𝒥,sum_congr → 𝒩,sum_le_sum_of_subset_of_nonneg → 𝒰,sum_filter → 𝒸,mul_sum → 𝓁,filter_subset → 𝓂,mem_insert_of_mem → 𝓅,sum_le_sum → 𝓇,mem_insert_self → 𝓉,sum_comm → 𝓌,card_le_card → 𝓏,mem_product → 𝓑,filter_eq_empty_iff → 𝓒,sum_nonneg → 𝓔,mem_insert → 𝓖,sum_const → 𝓚,range → 𝓛,sum_add_distrib → 𝓜,sum_mul → 𝓦,sum_bij → 𝓧,notMem_empty → 𝓨,induction_on → 𝓩,sum_mul_sum → 𝓬,prod_insert → 𝓭,sum_insert → 𝓮,card_empty → 𝓯,mem_range → 𝓲,mem_union_right → 𝓼,card_biUnion_le → 𝓽,sum_const_zero → 𝓿,mem_union_left → 𝔀,mem_singleton → 𝔃,card_union_le → 𝔄,mem_biUnion → 𝔅,prod_congr → 𝔇,sum_image → 𝔉,sum_empty → 𝔊,mem_image → 𝔍,card_bij → 𝔐,sum_div → 𝔑,sum_singleton → 𝔰,sum_product' → 𝔱,sum_product → 𝔲,sum_ite_eq' → 𝔳,sum_filter_add_sum_filter_not → 𝔴,sum_fiberwise_of_maps_to → 𝔵,single_le_sum → 𝔶,prod_ne_zero_iff → 𝔷,prod_empty → 𝔸,prod_div_distrib → 𝔹,prod_const_one → 𝔾,mem_coe → 𝕀,filter_true → 𝕁
open Nat renaming totient → 𝒦,mul_div_cancel' → 𝒪,sqrt → 𝒯,pos_of_ne_zero → 𝒲,one_le_iff_ne_zero → 𝒳,prime_of_mem_primeFactors → 𝒴,dvd_of_mem_divisors → 𝒵,pow_le_pow_left → 𝒶,mul_le_mul_left → 𝒹,eq_of_mul_eq_mul_right → 𝒻,mem_divisors → 𝒽,cast_ne_zero → 𝒾,coprime_primes → 𝒿,mul_ne_zero → 𝓀,cast_mul → 𝓃,div_dvd_of_dvd → 𝓆,mul_div_cancel_left → 𝓈,mod_eq_of_lt → 𝓊,le_of_dvd → 𝓋,mem_primeFactors → 𝓍,div_le_div_right → 𝓎,div_mul_le_self → 𝓐,dvd_of_mem_primeFactors → 𝓓,coprime_iff_gcd_eq_one → 𝓗,le_sqrt → 𝓘,gcd_dvd_right → 𝓙,lt_succ_sqrt → 𝓠,gcd_dvd_left → 𝓢,dvd_of_mod_eq_zero → 𝓣,ordProj_dvd → 𝓥,isUnit_iff → 𝓪,mul_le_mul_right → 𝓫,squarefree_mul → 𝓰,modEq_and_modEq_iff_modEq_mul → 𝓳,cast_sub → 𝓴,cast_one → 𝓵,totient_pos → 𝓷,totient_mul → 𝓸,mul_div_le → 𝓺,eq_of_mul_eq_mul_left → 𝓻,cast_zero → 𝓾,pos_of_mem_divisors → 𝔂,lt_mul_div_succ → 𝔈,div_mul_cancel → 𝔏,sub_sub_self → 𝔛,mul_mod_left → 𝔜,div_div_self → 𝔞,sum_totient → 𝔟,lcm_ne_zero → 𝔡,gcd_eq_left → 𝔢,div_le_self → 𝔣,mul_le_mul → 𝔤,zero_mod → 𝔨,sqrt_le → 𝔩,mul_pos → 𝔪,dvd_sub → 𝔫,cast_le → 𝔬
open Real renaming log → 𝒬,sqrt → 𝒱,sq_sqrt → 𝓱,sqrt_nonneg → 𝓶,log_le_sub_one_of_pos → 𝓹,log_pow → 𝔁,sqrt_le_left → 𝔎,log_le_log → 𝔚,log_pos → 𝔥,le_sqrt → 𝔦,sqrt_pos → 𝕌,sqrt_mul → 𝕍,log_two_gt_d9 → 𝕎,log_div → 𝕏


open scoped BigOperators

namespace OEISA298483H2

/-! ### Section 1: Elementary Congruence and Telescoping Bounds -/

private lemma card_Icc_mod_zero (X M : ℕ) (hM : 0 < M) :
    ((𝒢          1 X).filter (fun n => n % M = 0)).card = X / M := by
  symm
  have h1 : (𝒢          1 (X / M)).card = X / M := by simp
  rw [← h1]
  refine 𝔐               (fun k _ => k * M) ?_ ?_ ?_
  · intro k hk
    rw [𝒥             ] at hk
    rw [𝒜                , 𝒥             ]
    refine ⟨⟨?_, ?_⟩, 𝔜                k M⟩
    · exact 𝒳.mpr                      (𝓀               (by omega) (by omega))
    · calc k * M ≤ (X / M) * M := 𝓫                    M hk.2
        _ ≤ X := 𝓐                   X M
  · intro k₁ _ k₂ _ h
    exact 𝒻                          hM h
  · intro n hn
    rw [𝒜                , 𝒥             ] at hn
    refine ⟨n / M, ?_, ?_⟩
    · rw [𝒥             ]
      refine ⟨?_, 𝓎                    hn.1.2⟩
      have hdvd : M ∣ n := 𝓣                      hn.2
      have hne : n / M ≠ 0 := by
        intro hz
        have hmul : (n / M) * M = n := 𝔏                  hdvd
        rw [hz, zero_mul] at hmul
        omega
      exact 𝒳.mpr                      hne
    · exact 𝔏                  (𝓣                      hn.2)

private lemma card_Icc_mod_pos (X M r : ℕ) (hM : 0 < M) (hr0 : 0 < r) (hr : r < M) (hX : r ≤ X) :
    ((𝒢          1 X).filter (fun n => n % M = r)).card = (X - r) / M + 1 := by
  symm
  have h1 : (𝓛            ((X - r) / M + 1)).card = (X - r) / M + 1 := by simp
  rw [← h1]
  refine 𝔐               (fun k _ => k * M + r) ?_ ?_ ?_
  · intro k hk
    rw [𝓲               ] at hk
    rw [𝒜                , 𝒥             ]
    have hk_le : k ≤ (X - r) / M := by omega
    have hmul : k * M ≤ X - r :=
      (𝓫                    M hk_le).trans (𝓐                   (X - r) M)
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.add_mod, 𝔜               , zero_add, Nat.mod_mod, 𝓊                hr]
  · intro k₁ _ k₂ _ h
    exact 𝒻                          hM (by omega)
  · intro n hn
    rw [𝒜                , 𝒥             ] at hn
    have hdiv : M * (n / M) + n % M = n := Nat.div_add_mod n M
    have hnr : r ≤ n := by omega
    have hsub : n - r = (n / M) * M := by
      have : n = (n / M) * M + r := by linarith [hn.2, mul_comm M (n / M)]
      omega
    refine ⟨n / M, ?_, ?_⟩
    · rw [𝓲               ]
      have hle : n / M ≤ (X - r) / M := by
        have h2 : n / M = (n - r) / M := by
          rw [hsub, Nat.mul_div_cancel _ hM]
        rw [h2]
        exact 𝓎                    (by omega)
      omega
    · linarith [hn.2, mul_comm M (n / M)]

private lemma card_Icc_mod_sub_div_le (X M r : ℕ) (hM : 0 < M) (hr : r < M) :
    |(((𝒢          1 X).filter (fun n => n % M = r)).card : ℝ) - (X : ℝ) / (M : ℝ)| ≤ 1 := by
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [abs_le]
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rw [card_Icc_mod_zero X M hM]
    have hlo : ((X / M : ℕ) : ℝ) * (M : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast 𝓐                   X M
    have hhi : (X : ℝ) < (((X / M : ℕ) : ℝ) + 1) * (M : ℝ) := by
      have hlt : X < (X / M + 1) * M := by
        have := 𝔈                   X hM
        nlinarith
      exact_mod_cast hlt
    constructor
    · have hdiv : (X : ℝ) / (M : ℝ) < ((X / M : ℕ) : ℝ) + 1 := (div_lt_iff₀ hMr).mpr hhi
      linarith
    · have hdiv : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := (le_div_iff₀ hMr).mpr hlo
      linarith
  · by_cases hX : r ≤ X
    · rw [card_Icc_mod_pos X M r hM hr0 hr hX]
      have hlo : (((X - r) / M : ℕ) : ℝ) * (M : ℝ) ≤ (X : ℝ) - (r : ℝ) := by
        have h1 : ((X - r) / M) * M ≤ X - r := 𝓐                   (X - r) M
        have h2 : (((X - r) / M) * M : ℕ) ≤ X - r := h1
        have h3 : ((((X - r) / M) * M : ℕ) : ℝ) ≤ ((X - r : ℕ) : ℝ) := by exact_mod_cast h2
        rw [𝓃           , 𝓴            hX] at h3
        exact h3
      have hhi : (X : ℝ) - (r : ℝ) < ((((X - r) / M : ℕ) : ℝ) + 1) * (M : ℝ) := by
        have hlt : X - r < ((X - r) / M + 1) * M := by
          have := 𝔈                   (X - r) hM
          nlinarith
        have h3 : ((X - r : ℕ) : ℝ) < ((((X - r) / M + 1) * M : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [𝓴            hX, 𝓃           , Nat.cast_add, 𝓵           ] at h3
        exact h3
      have hrr : (r : ℝ) < (M : ℝ) := by exact_mod_cast hr
      have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
      push_cast
      constructor
      · have hdiv : (X : ℝ) / (M : ℝ) ≤ (((X - r) / M : ℕ) : ℝ) + 1 + 1 := by
          rw [div_le_iff₀ hMr]; linarith
        linarith
      · have hdiv : (((X - r) / M : ℕ) : ℝ) + 1 - 1 ≤ (X : ℝ) / (M : ℝ) := by
          rw [le_div_iff₀ hMr]; linarith
        linarith
    · have hempty : ((𝒢          1 X).filter (fun n => n % M = r)) = ∅ := by
        rw [𝓒                         ]
        intro n hn
        rw [𝒥             ] at hn
        rw [𝓊                (by omega)]
        omega
      rw [hempty, 𝓯                , 𝓾            , zero_sub]
      have hXM : (X : ℝ) / (M : ℝ) ≤ 1 := by
        rw [div_le_one hMr]
        exact_mod_cast (show X ≤ M by omega)
      have hnonneg : (0 : ℝ) ≤ (X : ℝ) / (M : ℝ) := by positivity
      constructor <;> linarith

private lemma card_Icc_mod_le (X M r : ℕ) (hM : 0 < M) (hr : r < M) :
    (((𝒢          1 X).filter (fun n => n % M = r)).card : ℝ) ≤ (X : ℝ) / (M : ℝ) + 1 := by
  have h := (abs_le.mp (card_Icc_mod_sub_div_le X M r hM hr)).2
  linarith

private lemma exists_mod_of_dvd_mul_sub_one (p m : ℕ) (hp : 0 < p) (hm : 1 < m)
    (hcop : p.Coprime m) :
    ∃ r < m, ∀ q : ℕ, 1 ≤ q → (m ∣ p * q - 1 ↔ q % m = r) := by
  have : NeZero m := ⟨by omega⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime p hcop
  refine ⟨(u⁻¹ : (ZMod m)ˣ).val.val, ZMod.val_lt _, ?_⟩
  intro q hq
  have hpq1 : 1 ≤ p * q := 𝒳.mpr                      (𝓀               (by omega) (by omega))
  have h1 : m ∣ p * q - 1 ↔ ((p * q - 1 : ℕ) : ZMod m) = 0 :=
    (ZMod.natCast_eq_zero_iff (p * q - 1) m).symm
  rw [h1, 𝓴            hpq1, 𝓃           , 𝓵           , sub_eq_zero]
  have hu : (u : ZMod m) = (p : ZMod m) := by simp [u, ZMod.coe_unitOfCoprime]
  have h2 : (p : ZMod m) * (q : ZMod m) = 1 ↔ (q : ZMod m) = (u⁻¹ : (ZMod m)ˣ).val := by
    rw [← hu]
    constructor
    · intro h
      calc (q : ZMod m) = (u⁻¹ : (ZMod m)ˣ).val * ((u : ZMod m) * (q : ZMod m)) := by
            rw [← mul_assoc]; simp
        _ = (u⁻¹ : (ZMod m)ˣ).val := by rw [h, mul_one]
    · intro h
      rw [h]; simp
  rw [h2]
  have h3 : (q : ZMod m) = ((u⁻¹ : (ZMod m)ˣ).val.val : ZMod m) ↔
      q % m = (u⁻¹ : (ZMod m)ˣ).val.val % m := ZMod.natCast_eq_natCast_iff' q _ m
  rw [ZMod.natCast_zmod_val] at h3
  rw [h3, 𝓊                (ZMod.val_lt _)]

private lemma sum_inv_sq_Icc_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ d ∈ 𝒢          (a + 1) b, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  have hsub : ∀ n : ℕ, a ≤ n →
      ∑ d ∈ 𝒢          (a + 1) n, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 1 / (a : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : a ≤ m
      · have hsplit : 𝒢          (a + 1) (m + 1) = insert (m + 1) (𝒢          (a + 1) m) := by
          ext x; simp only [𝒥             , 𝓖                ]; omega
        rw [hsplit, 𝓮                 (by simp)]
        have hih := ih hm
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ hmpos.ne' hm1pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      · have hma : m + 1 = a := by omega
        have hempty : 𝒢          (a + 1) (m + 1) = ∅ := by
          ext x; simp only [𝒥             , 𝓨                  , iff_false]; omega
        rw [hempty, 𝔊               , hma, sub_self]
  by_cases hb : a ≤ b
  · have h := hsub b hb
    have hnonneg : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  · have hempty : 𝒢          (a + 1) b = ∅ := by
      ext x; simp only [𝒥             , 𝓨                  , iff_false]; omega
    rw [hempty, 𝔊               ]
    positivity

/-! ### Section 2: Harmonic Sum and Lower Bound for Selberg's `S(d, z)` -/

private lemma log_le_harmonic (z : ℕ) :
    𝒬        ((z : ℝ) + 1) ≤ ∑ n ∈ 𝒢          1 z, (1 : ℝ) / (n : ℝ) := by
  induction z with
  | zero => simp
  | succ m ih =>
    have hsplit : 𝒢          1 (m + 1) = insert (m + 1) (𝒢          1 m) := by
      ext x; simp only [𝒥             , 𝓖                ]; omega
    rw [hsplit, 𝓮                 (by simp)]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hstep : 𝒬        (((m + 1 : ℕ) : ℝ) + 1) - 𝒬        ((m : ℝ) + 1) ≤
        1 / ((m + 1 : ℕ) : ℝ) := by
      push_cast
      rw [← 𝕏            (by linarith) hm1.ne']
      have hlog := 𝓹                          (div_pos (by linarith : (0 : ℝ) < (m : ℝ) + 1 + 1) hm1)
      have hdiv : ((m : ℝ) + 1 + 1) / ((m : ℝ) + 1) - 1 = 1 / ((m : ℝ) + 1) := by
        field_simp; ring
      linarith
    linarith

private lemma half_harmonic_le_coprime_harmonic (d z : ℕ) (hd : 2 ≤ d) :
    (1 / 2 : ℝ) * ∑ n ∈ 𝒢          1 z, (1 : ℝ) / (n : ℝ) ≤
      ∑ n ∈ (𝒢          1 z).filter (fun n => ¬ d ∣ n), (1 : ℝ) / (n : ℝ) := by
  have hsplit := 𝔴                                    (𝒢          1 z) (fun n => d ∣ n)
    (fun n => (1 : ℝ) / (n : ℝ))
  have hd_part : ∑ n ∈ (𝒢          1 z).filter (fun n => d ∣ n), (1 : ℝ) / (n : ℝ) =
      (1 / (d : ℝ)) * ∑ k ∈ 𝒢          1 (z / d), (1 : ℝ) / (k : ℝ) := by
    rw [𝓁             ]
    symm
    refine 𝓧              (fun k _ => d * k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [𝒥             ] at hk
      rw [𝒜                , 𝒥             ]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · exact 𝒳.mpr                      (𝓀               (by omega) (by omega))
      · calc d * k ≤ d * (z / d) := 𝒹                   d hk.2
          _ ≤ z := 𝓺              z d
    · intro k₁ _ k₂ _ h
      exact 𝓻                         (by omega) h
    · intro n hn
      rw [𝒜                , 𝒥             ] at hn
      refine ⟨n / d, ?_, 𝒪                   hn.2⟩
      rw [𝒥             ]
      have hne : n / d ≠ 0 := by
        intro hz
        have := 𝒪                   hn.2
        rw [hz, mul_zero] at this
        omega
      exact ⟨𝒳.mpr                      hne, 𝓎                    hn.1.2⟩
    · intro k _
      push_cast
      ring
  have hsub : 𝒢          1 (z / d) ⊆ 𝒢          1 z := by
    intro k hk
    rw [𝒥             ] at hk ⊢
    exact ⟨hk.1, hk.2.trans (𝔣               z d)⟩
  have hsum_le : ∑ k ∈ 𝒢          1 (z / d), (1 : ℝ) / (k : ℝ) ≤
      ∑ n ∈ 𝒢          1 z, (1 : ℝ) / (n : ℝ) :=
    𝒰                                     hsub (fun _ _ _ => by positivity)
  have hd_inv : (1 : ℝ) / (d : ℝ) ≤ 1 / 2 := by
    rw [one_div_le_one_div (by exact_mod_cast (show 0 < d by omega)) (by norm_num)]
    exact_mod_cast hd
  have hsum_nonneg : 0 ≤ ∑ n ∈ 𝒢          1 z, (1 : ℝ) / (n : ℝ) :=
    𝓔                 (fun _ _ => by positivity)
  have h1 : ∑ n ∈ (𝒢          1 z).filter (fun n => d ∣ n), (1 : ℝ) / (n : ℝ) ≤
      (1 / 2 : ℝ) * ∑ n ∈ 𝒢          1 z, (1 : ℝ) / (n : ℝ) := by
    rw [hd_part]
    calc (1 / (d : ℝ)) * ∑ k ∈ 𝒢          1 (z / d), (1 : ℝ) / (k : ℝ)
        ≤ (1 / (d : ℝ)) * ∑ n ∈ 𝒢          1 z, (1 : ℝ) / (n : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / 2 : ℝ) * ∑ n ∈ 𝒢          1 z, (1 : ℝ) / (n : ℝ) :=
          mul_le_mul_of_nonneg_right hd_inv hsum_nonneg
  linarith

private lemma geom_sum_inv_prime_le (q M : ℕ) (hq : 2 ≤ q) :
    ∑ k ∈ 𝒢          1 M, (1 : ℝ) / ((q : ℝ) ^ k) ≤ 1 / ((q : ℝ) - 1) := by
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have heq : ∑ k ∈ 𝒢          1 M, (1 : ℝ) / ((q : ℝ) ^ k) =
      (1 - 1 / ((q : ℝ) ^ M)) / ((q : ℝ) - 1) := by
    induction M with
    | zero => simp
    | succ m ih =>
      have hsplit : 𝒢          1 (m + 1) = insert (m + 1) (𝒢          1 m) := by
        ext x; simp only [𝒥             , 𝓖                ]; omega
      rw [hsplit, 𝓮                 (by simp), ih]
      have hqm : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m hq0.ne'
      have hqm1 : (q : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hq0.ne'
      field_simp [hq1.ne', hqm, hqm1]
      ring
  rw [heq, div_le_div_iff_of_pos_right hq1]
  have : (0 : ℝ) ≤ 1 / ((q : ℝ) ^ M) := by positivity
  linarith

private lemma sum_inv_of_primeFactors_eq_le (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (M : ℕ) :
    ∑ n ∈ (𝒢          1 M).filter (fun n => n.primeFactors = S), (1 : ℝ) / (n : ℝ) ≤
      ∏ q ∈ S, (1 : ℝ) / ((q : ℝ) - 1) := by
  induction S using 𝓩                   with
  | empty =>
    rw [𝔸                ]
    have hsub : (𝒢          1 M).filter (fun n => n.primeFactors = ∅) ⊆ {1} := by
      intro n hn
      rw [𝒜                , 𝒥             ] at hn
      rw [𝔃                   ]
      by_contra hne
      have hne0 : n ≠ 0 := by omega
      have hmem : n.minFac ∈ n.primeFactors :=
        𝓍.mpr                    ⟨Nat.minFac_prime hne, Nat.minFac_dvd n, hne0⟩
      rw [hn.2] at hmem
      exact 𝓨                   _ hmem
    calc ∑ n ∈ (𝒢          1 M).filter (fun n => n.primeFactors = ∅), (1 : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / (n : ℝ) :=
          𝒰                                     hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert q S hq_not_mem ih =>
    have hq : q.Prime := hS q (𝓉                      q S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (𝓅                        hr)
    rw [𝓭                  hq_not_mem]
    let A := (𝒢          1 M).filter (fun n => n.primeFactors = insert q S)
    let B := (𝒢          1 M) ×ˢ ((𝒢          1 M).filter (fun m => m.primeFactors = S))
    let f : ℕ → ℕ × ℕ := fun n => (n.factorization q, n / q ^ (n.factorization q))
    have hf_maps : ∀ n ∈ A, f n ∈ B := by
      intro n hn
      simp only [A, 𝒜                , 𝒥             ] at hn
      have hn0 : n ≠ 0 := by omega
      have hq_in : q ∈ n.primeFactors := by rw [hn.2]; exact 𝓉                      q S
      have hk_pos : 1 ≤ n.factorization q := by
        have := Nat.Prime.dvd_iff_one_le_factorization hq hn0
        exact this.mp (𝓓                           hq_in)
      have hdvd : q ^ (n.factorization q) ∣ n := 𝓥               n q
      have hk_le : n.factorization q ≤ M := by
        have h1 : n.factorization q < 2 ^ (n.factorization q) := Nat.lt_two_pow_self
        have h2 : 2 ^ (n.factorization q) ≤ q ^ (n.factorization q) :=
          𝒶                   hq.two_le _
        have h3 : q ^ (n.factorization q) ≤ n := 𝓋             (by omega) hdvd
        omega
      set k := n.factorization q
      set m := n / q ^ k
      have hmul : q ^ k * m = n := 𝒪                   hdvd
      have hm_pos : 1 ≤ m :=
        𝒲                  fun hm0 => by rw [hm0, mul_zero] at hmul; omega
      have hm_le : m ≤ M := (𝔣               n _).trans hn.1.2
      have hq_ndvd_m : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn0
      have hm_pf : m.primeFactors = S := by
        ext r
        constructor
        · intro hr
          have hr' := 𝓍.mp                    hr
          have hr_in_n : r ∈ n.primeFactors :=
            𝓍.mpr                    ⟨hr'.1, hr'.2.1.trans (by rw [← hmul]; exact dvd_mul_left m _), hn0⟩
          rw [hn.2, 𝓖                ] at hr_in_n
          rcases hr_in_n with rfl | hrS
          · exact absurd hr'.2.1 hq_ndvd_m
          · exact hrS
        · intro hrS
          have hr_prime : r.Prime := hS' r hrS
          have hr_ne_q : r ≠ q := fun heq => hq_not_mem (heq ▸ hrS)
          have hr_in_n : r ∈ n.primeFactors := by rw [hn.2]; exact 𝓅                        hrS
          have hr_dvd_n : r ∣ q ^ k * m := by rw [hmul]; exact 𝓓                           hr_in_n
          have hcop : r.Coprime (q ^ k) :=
            ((𝒿                  hr_prime hq).mpr hr_ne_q).pow_right k
          have hr_dvd_m : r ∣ m := hcop.dvd_of_dvd_mul_left hr_dvd_n
          exact 𝓍.mpr                    ⟨hr_prime, hr_dvd_m, by omega⟩
      simp only [B, f, 𝓑                 , 𝒥             , 𝒜                ]
      exact ⟨⟨hk_pos, hk_le⟩, ⟨⟨hm_pos, hm_le⟩, hm_pf⟩⟩
    have hf_inj : Set.InjOn f A := by
      intro n₁ _ n₂ _ heq
      have h1 : q ^ (n₁.factorization q) * (n₁ / q ^ (n₁.factorization q)) = n₁ :=
        𝒪                   (𝓥               n₁ q)
      have h2 : q ^ (n₂.factorization q) * (n₂ / q ^ (n₂.factorization q)) = n₂ :=
        𝒪                   (𝓥               n₂ q)
      have hk := congrArg Prod.fst heq
      have hm := congrArg Prod.snd heq
      dsimp only [f] at hk hm
      rw [← h1, ← h2, hm, hk]
    have hsum_img : ∑ n ∈ A, (1 : ℝ) / (n : ℝ) =
        ∑ p ∈ A.image f, (1 : ℝ) / ((q : ℝ) ^ p.1) * ((1 : ℝ) / (p.2 : ℝ)) := by
      rw [𝔉                hf_inj]
      refine 𝒩                rfl fun n hn => ?_
      have hmul : q ^ (n.factorization q) * (n / q ^ (n.factorization q)) = n :=
        𝒪                   (𝓥               n q)
      have hmulR : ((q : ℝ) ^ (n.factorization q)) * ((n / q ^ (n.factorization q) : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast hmul
      dsimp only [f]
      rw [← hmulR]
      ring
    have hsub_img : A.image f ⊆ B := by
      intro x hx
      rcases 𝔍.mp                hx with ⟨n, hn, rfl⟩
      exact hf_maps n hn
    calc ∑ n ∈ A, (1 : ℝ) / (n : ℝ)
        = ∑ p ∈ A.image f, (1 : ℝ) / ((q : ℝ) ^ p.1) * ((1 : ℝ) / (p.2 : ℝ)) := hsum_img
      _ ≤ ∑ p ∈ B, (1 : ℝ) / ((q : ℝ) ^ p.1) * ((1 : ℝ) / (p.2 : ℝ)) :=
          𝒰                                     hsub_img (fun _ _ _ => by positivity)
      _ = (∑ k ∈ 𝒢          1 M, (1 : ℝ) / ((q : ℝ) ^ k)) *
            (∑ m ∈ (𝒢          1 M).filter (fun m => m.primeFactors = S), (1 : ℝ) / (m : ℝ)) := by
          rw [𝔲                 ]
          dsimp only
          rw [← 𝓬                 ]
      _ ≤ (1 / ((q : ℝ) - 1)) * ∏ r ∈ S, (1 : ℝ) / ((r : ℝ) - 1) := by
          refine mul_le_mul (geom_sum_inv_prime_le q M hq.two_le) (ih hS') ?_ ?_
          · exact 𝓔                 (fun _ _ => by positivity)
          · have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
            exact div_nonneg (by norm_num) (by linarith)

private def sieveSet (d z : ℕ) : Finset ℕ :=
  (𝒢          1 z).filter (fun r => Squarefree r ∧ ¬ d ∣ r)

private noncomputable def selbergS (d z : ℕ) : ℝ :=
  ∑ r ∈ sieveSet d z, (1 : ℝ) / (𝒦           r : ℝ)

private lemma one_mem_sieveSet {d z : ℕ} (hd : 2 ≤ d) (hz : 1 ≤ z) :
    1 ∈ sieveSet d z := by
  simp only [sieveSet, 𝒜                , 𝒥             ]
  refine ⟨⟨le_rfl, hz⟩, squarefree_one, ?_⟩
  intro h
  have := 𝓋             (by norm_num) h
  omega

private lemma mem_sieveSet_of_dvd {d z r k : ℕ} (hr : r ∈ sieveSet d z) (hk : k ∣ r) :
    k ∈ sieveSet d z := by
  simp only [sieveSet, 𝒜                , 𝒥             ] at hr ⊢
  have hk_pos : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, zero_dvd_iff] at hk
    omega
  have hk_le : k ≤ z := (𝓋             (by omega) hk).trans hr.1.2
  exact ⟨⟨hk_pos, hk_le⟩, hr.2.1.squarefree_of_dvd hk, fun hdvd => hr.2.2 (hdvd.trans hk)⟩

private lemma selbergS_pos {d z : ℕ} (hd : 2 ≤ d) (hz : 1 ≤ z) :
    0 < selbergS d z := by
  have h1 : (1 : ℝ) ≤ selbergS d z := by
    have hmem := one_mem_sieveSet hd hz
    calc (1 : ℝ) = (1 : ℝ) / (𝒦           1 : ℝ) := by simp
      _ ≤ ∑ r ∈ sieveSet d z, (1 : ℝ) / (𝒦           r : ℝ) :=
          𝔶                    (f := fun r => (1 : ℝ) / (𝒦           r : ℝ))
            (fun _ _ => by positivity) hmem
  linarith

private lemma prod_primeFactors_of_squarefree {r : ℕ} (hr : Squarefree r) :
    ∏ q ∈ r.primeFactors, q = r := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hfact := Nat.prod_factorization_pow_eq_self hr0
  conv_rhs => rw [← hfact, Finsupp.prod, Nat.support_factorization]
  refine 𝔇                 rfl fun q hq => ?_
  have hqp : q.Prime := 𝒴                             hq
  have hdvd : q ∣ r := 𝓓                           hq
  have hle : r.factorization q ≤ 1 := by
    by_contra hgt
    have hsq : q * q ∣ r := by
      have h2 : q ^ 2 ∣ r := (hqp.pow_dvd_iff_le_factorization hr0).mpr (by omega)
      simpa [sq] using h2
    have hq1 := 𝓪.mp              (hr q hsq)
    have hq2 := hqp.two_le
    omega
  have hge : 1 ≤ r.factorization q :=
    (hqp.dvd_iff_one_le_factorization hr0).mp hdvd
  have heq : r.factorization q = 1 := by omega
  rw [heq, pow_one]

private lemma totient_eq_prod_sub_one_of_squarefree {r : ℕ} (hr : Squarefree r) :
    (𝒦           r : ℝ) = ∏ q ∈ r.primeFactors, ((q : ℝ) - 1) := by
  have hmul := Nat.totient_mul_prod_primeFactors r
  rw [prod_primeFactors_of_squarefree hr] at hmul
  have hr0 : r ≠ 0 := hr.ne_zero
  have hnat : 𝒦           r = ∏ q ∈ r.primeFactors, (q - 1) :=
    𝒻                          (𝒲                  hr0) (by rw [hmul, mul_comm])
  rw [hnat, Nat.cast_prod]
  refine 𝔇                 rfl fun q hq => ?_
  have hqp : q.Prime := 𝒴                             hq
  rw [𝓴            hqp.one_le, 𝓵           ]

private lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    Squarefree (∏ q ∈ S, q) := by
  induction S using 𝓩                   with
  | empty => simp
  | @insert q S hq_not_mem ih =>
    have hq : q.Prime := hS q (𝓉                      q S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (𝓅                        hr)
    rw [𝓭                  hq_not_mem]
    have hcop : q.Coprime (∏ r ∈ S, r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      exact (𝒿                  hq (hS' r hr)).mpr (fun heq => hq_not_mem (heq ▸ hr))
    exact (𝓰                  hcop).mpr ⟨hq.squarefree, ih hS'⟩

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q).primeFactors = S := by
  induction S using 𝓩                   with
  | empty => simp
  | @insert q S hq_not_mem ih =>
    have hq : q.Prime := hS q (𝓉                      q S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (𝓅                        hr)
    have hprod_ne : ∏ r ∈ S, r ≠ 0 :=
      𝔷.mpr                       fun r hr => (hS' r hr).ne_zero
    rw [𝓭                  hq_not_mem, Nat.primeFactors_mul hq.ne_zero hprod_ne,
      hq.primeFactors, ih hS']
    ext x; simp

private lemma half_log_le_selbergS (d z : ℕ) (hd : d.Prime) :
    (1 / 2 : ℝ) * 𝒬        ((z : ℝ) + 1) ≤ selbergS d z := by
  let rad : ℕ → ℕ := fun n => ∏ q ∈ n.primeFactors, q
  have hmaps : ∀ n ∈ (𝒢          1 z).filter (fun n => ¬ d ∣ n), rad n ∈ sieveSet d z := by
    intro n hn
    rw [𝒜                , 𝒥             ] at hn
    have hn0 : n ≠ 0 := by omega
    have hsf : Squarefree (rad n) :=
      squarefree_prod_primes (fun q hq => 𝒴                             hq)
    have hdvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    have hpos : 1 ≤ rad n := 𝒲                  hsf.ne_zero
    have hle : rad n ≤ z := (𝓋             (by omega) hdvd).trans hn.1.2
    have hndvd : ¬ d ∣ rad n := fun h => hn.2 (h.trans hdvd)
    simp only [sieveSet, 𝒜                , 𝒥             ]
    exact ⟨⟨hpos, hle⟩, hsf, hndvd⟩
  have h1 : (1 / 2 : ℝ) * 𝒬        ((z : ℝ) + 1) ≤
      ∑ n ∈ (𝒢          1 z).filter (fun n => ¬ d ∣ n), (1 : ℝ) / (n : ℝ) := by
    calc (1 / 2 : ℝ) * 𝒬        ((z : ℝ) + 1)
        ≤ (1 / 2 : ℝ) * ∑ n ∈ 𝒢          1 z, (1 : ℝ) / (n : ℝ) :=
          mul_le_mul_of_nonneg_left (log_le_harmonic z) (by norm_num)
      _ ≤ ∑ n ∈ (𝒢          1 z).filter (fun n => ¬ d ∣ n), (1 : ℝ) / (n : ℝ) :=
          half_harmonic_le_coprime_harmonic d z hd.two_le
  refine h1.trans ?_
  rw [← 𝔵                               hmaps]
  unfold selbergS
  refine 𝓇                 fun r hr => ?_
  simp only [sieveSet, 𝒜                , 𝒥             ] at hr
  have hsub : ((𝒢          1 z).filter (fun n => ¬ d ∣ n)).filter (fun n => rad n = r) ⊆
      (𝒢          1 z).filter (fun n => n.primeFactors = r.primeFactors) := by
    intro n hn
    simp only [𝒜                ] at hn ⊢
    refine ⟨hn.1.1, ?_⟩
    have hpf : (rad n).primeFactors = n.primeFactors :=
      primeFactors_prod_primes (fun q hq => 𝒴                             hq)
    rw [← hpf, hn.2]
  have hle1 : ∑ n ∈ ((𝒢          1 z).filter (fun n => ¬ d ∣ n)).filter (fun n => rad n = r),
      (1 : ℝ) / (n : ℝ) ≤
      ∑ n ∈ (𝒢          1 z).filter (fun n => n.primeFactors = r.primeFactors), (1 : ℝ) / (n : ℝ) :=
    𝒰                                     hsub (fun _ _ _ => by positivity)
  have hle2 := sum_inv_of_primeFactors_eq_le r.primeFactors
    (fun q hq => 𝒴                             hq) z
  have hprod_eq : ∏ q ∈ r.primeFactors, (1 : ℝ) / ((q : ℝ) - 1) = (1 : ℝ) / (𝒦           r : ℝ) := by
    rw [totient_eq_prod_sub_one_of_squarefree hr.2.1, 𝔹                      , 𝔾                    ]
  linarith

/-! ### Section 3: Selberg's Upper-Bound Sieve -/

private noncomputable def selbergY (d z r : ℕ) : ℝ :=
  if r ∈ sieveSet d z then
    (𝒞                          r : ℝ) / ((𝒦           r : ℝ) * selbergS d z)
  else 0

private noncomputable def selbergLam (d z e : ℕ) : ℝ :=
  (e : ℝ) * ∑ r ∈ (sieveSet d z).filter (fun r => e ∣ r),
    (𝒞                          (r / e) : ℝ) * selbergY d z r

private lemma selbergLam_one (d z : ℕ) (hd : 2 ≤ d) (hz : 1 ≤ z) :
    selbergLam d z 1 = 1 := by
  have hS : selbergS d z ≠ 0 := (selbergS_pos hd hz).ne'
  unfold selbergLam
  simp only [𝓵           , one_mul, one_dvd, 𝕁                 , Nat.div_one]
  have hterm : ∀ r ∈ sieveSet d z,
      (𝒞                          r : ℝ) * selbergY d z r =
        ((1 : ℝ) / (𝒦           r : ℝ)) / selbergS d z := by
    intro r hr
    have hsf : Squarefree r := (𝒜.mp                 hr).2.1
    have hmu2 : ((𝒞                          r : ℝ)) ^ 2 = 1 := by
      have := 𝒷                                                  hsf
      exact_mod_cast this
    simp only [selbergY, hr, ite_true]
    have : (𝒞                          r : ℝ) *
        ((𝒞                          r : ℝ) / ((𝒦           r : ℝ) * selbergS d z)) =
        ((𝒞                          r : ℝ) ^ 2) / ((𝒦           r : ℝ) * selbergS d z) := by ring
    rw [this, hmu2]
    ring
  rw [𝒩                rfl hterm, ← 𝔑             ]
  change selbergS d z / selbergS d z = 1
  exact div_self hS

private lemma sum_moebius_divisors (m : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ m.divisors, (𝒞                          t : ℝ) = if m = 1 then 1 else 0 := by
  have hint : ∑ t ∈ m.divisors, (𝒞                          t : ℤ) = if m = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f m) 𝔗                                      
    simp only [𝔖                           , 𝔔                              ,
      𝔒                            , 𝔓                           ] at h
    rw [← h]
    rw [Nat.sum_divisorsAntidiagonal (f := fun x y =>
      𝒞                          x * ((if y = 0 then (0 : ℕ) else 1 : ℕ) : ℤ))]
    refine 𝒩                rfl fun t ht => ?_
    have hm0 : m ≠ 0 := by omega
    have htdvd : t ∣ m := 𝒵                       ht
    have hdiv_ne : m / t ≠ 0 := by
      intro h0
      have := 𝒪                   htdvd
      rw [h0, mul_zero] at this
      omega
    simp [hdiv_ne]
  have hcast : ((∑ t ∈ m.divisors, (𝒞                          t : ℤ) : ℤ) : ℝ) =
      ((if m = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast hint
  push_cast at hcast
  split_ifs at hcast ⊢ <;> simpa using hcast

private lemma selbergLam_inversion (d z k : ℕ) (hk : k ∈ sieveSet d z) :
    ∑ e ∈ (sieveSet d z).filter (fun e => k ∣ e), selbergLam d z e / (e : ℝ) =
      selbergY d z k := by
  have hk_pos : 1 ≤ k := (𝒥.mp              (𝒜.mp                 hk).1).1
  have hcancel : ∀ e ∈ (sieveSet d z).filter (fun e => k ∣ e),
      selbergLam d z e / (e : ℝ) =
        ∑ r ∈ (sieveSet d z).filter (fun r => e ∣ r),
          (𝒞                          (r / e) : ℝ) * selbergY d z r := by
    intro e he
    have he_pos : 1 ≤ e := (𝒥.mp              (𝒜.mp                 (𝒜.mp                 he).1).1).1
    have he0 : (e : ℝ) ≠ 0 := 𝒾.mpr                (by omega)
    unfold selbergLam
    exact mul_div_cancel_left₀ _ he0
  rw [𝒩                rfl hcancel]
  -- Swap sums over e and r
  have hswap :
      ∑ e ∈ (sieveSet d z).filter (fun e => k ∣ e),
        ∑ r ∈ (sieveSet d z).filter (fun r => e ∣ r),
          (𝒞                          (r / e) : ℝ) * selbergY d z r =
      ∑ r ∈ (sieveSet d z).filter (fun r => k ∣ r),
        (∑ e ∈ (sieveSet d z).filter (fun e => k ∣ e ∧ e ∣ r),
          (𝒞                          (r / e) : ℝ)) * selbergY d z r := by
    trans (∑ e ∈ (sieveSet d z).filter (fun e => k ∣ e),
      ∑ r ∈ (sieveSet d z).filter (fun r => k ∣ r),
        if e ∣ r then (𝒞                          (r / e) : ℝ) * selbergY d z r else 0)
    · refine 𝒩                rfl fun e he => ?_
      have hke : k ∣ e := (𝒜.mp                 he).2
      rw [← 𝒸                ]
      refine 𝒩                ?_ (fun _ _ => rfl)
      ext r
      simp only [𝒜                ]
      exact ⟨fun ⟨hr, her⟩ => ⟨⟨hr, hke.trans her⟩, her⟩, fun ⟨⟨hr, _⟩, her⟩ => ⟨hr, her⟩⟩
    · rw [𝓌              ]
      refine 𝒩                rfl fun r hr => ?_
      rw [𝓦             , ← 𝒸                ]
      refine 𝒩                ?_ (fun _ _ => rfl)
      ext e
      simp only [𝒜                ]
      tauto
  rw [hswap]
  have hinner : ∀ r ∈ (sieveSet d z).filter (fun r => k ∣ r),
      (∑ e ∈ (sieveSet d z).filter (fun e => k ∣ e ∧ e ∣ r),
        (𝒞                          (r / e) : ℝ)) * selbergY d z r =
      if r = k then selbergY d z k else 0 := by
    intro r hr
    have hrD : r ∈ sieveSet d z := (𝒜.mp                 hr).1
    have hkr : k ∣ r := (𝒜.mp                 hr).2
    have hr_pos : 1 ≤ r := (𝒥.mp              (𝒜.mp                 hrD).1).1
    have hrk_pos : 1 ≤ r / k := by
      have := 𝒪                   hkr
      exact 𝒲                  fun h0 => by rw [h0, mul_zero] at this; omega
    have hbij : ∑ e ∈ (sieveSet d z).filter (fun e => k ∣ e ∧ e ∣ r),
        (𝒞                          (r / e) : ℝ) =
        ∑ t ∈ (r / k).divisors, (𝒞                          t : ℝ) := by
      refine 𝓧              (fun e _ => r / e) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro e he
        simp only [𝒜                ] at he
        rw [𝒽               ]
        refine ⟨?_, by omega⟩
        obtain ⟨u, rfl⟩ := he.2.1
        obtain ⟨v, hv⟩ := he.2.2
        have hv' : r / k = u * v := by
          rw [hv, mul_assoc, 𝓈                       _ (by omega)]
        have hre : r / (k * u) = v := by
          rw [hv, 𝓈                       _ (by
            have := (𝒥.mp              (𝒜.mp                 he.1).1).1; omega)]
        rw [hv', hre]
        exact dvd_mul_left v u
      · intro e₁ he₁ e₂ he₂ heq
        simp only [𝒜                ] at he₁ he₂
        have h1 : e₁ * (r / e₁) = r := 𝒪                   he₁.2.2
        have h2 : e₂ * (r / e₂) = r := 𝒪                   he₂.2.2
        have hpos : 0 < r / e₁ :=
          𝒲                  fun h0 => by rw [h0, mul_zero] at h1; omega
        exact 𝒻                          hpos
          (calc e₁ * (r / e₁) = r := h1
            _ = e₂ * (r / e₂) := h2.symm
            _ = e₂ * (r / e₁) := by rw [heq])
      · intro t ht
        have htdvd : t ∣ r / k := 𝒵                       ht
        have ht_pos : 0 < t := 𝔂                       ht
        let e := r / t
        have ht_dvd_r : t ∣ r := by
          obtain ⟨v, hv⟩ := htdvd
          exact ⟨k * v, by rw [← 𝒪                   hkr, hv]; ring⟩
        have he_dvd_r : e ∣ r := 𝓆                  ht_dvd_r
        have hk_dvd_e : k ∣ e := by
          obtain ⟨v, hv⟩ := htdvd
          have hmul : r = t * (k * v) := by rw [← 𝒪                   hkr, hv]; ring
          refine ⟨v, ?_⟩
          show r / t = k * v
          rw [hmul, 𝓈                       _ ht_pos]
        have heD : e ∈ sieveSet d z := mem_sieveSet_of_dvd hrD he_dvd_r
        refine ⟨e, 𝒜.mpr                 ⟨heD, hk_dvd_e, he_dvd_r⟩, ?_⟩
        exact 𝔞                ht_dvd_r (by omega)
    rw [hbij, sum_moebius_divisors (r / k) hrk_pos]
    by_cases hrk1 : r / k = 1
    · have hr_eq : r = k := by
        have := 𝒪                   hkr
        rw [hrk1, mul_one] at this
        exact this.symm
      rw [if_pos hrk1, if_pos hr_eq, one_mul, hr_eq]
    · have hr_ne : r ≠ k := by
        intro heq; subst heq; rw [Nat.div_self (by omega)] at hrk1; exact hrk1 rfl
      rw [if_neg hrk1, if_neg hr_ne, zero_mul]
  rw [𝒩                rfl hinner, 𝔳                 ]
  simp [hk]

private lemma selberg_diag (d z : ℕ) (hd : 2 ≤ d) (hz : 1 ≤ z) :
    ∑ e₁ ∈ sieveSet d z, ∑ e₂ ∈ sieveSet d z,
      selbergLam d z e₁ * selbergLam d z e₂ / (Nat.lcm e₁ e₂ : ℝ) =
      1 / selbergS d z := by
  let D := sieveSet d z
  have hS : selbergS d z ≠ 0 := (selbergS_pos hd hz).ne'
  have hlcm : ∀ e₁ ∈ D, ∀ e₂ ∈ D,
      selbergLam d z e₁ * selbergLam d z e₂ / (Nat.lcm e₁ e₂ : ℝ) =
        ∑ k ∈ D, if k ∣ e₁ ∧ k ∣ e₂ then
          (𝒦           k : ℝ) * (selbergLam d z e₁ / (e₁ : ℝ)) * (selbergLam d z e₂ / (e₂ : ℝ))
        else 0 := by
    intro e₁ he₁ e₂ he₂
    have he₁_pos : 1 ≤ e₁ := (𝒥.mp              (𝒜.mp                 he₁).1).1
    have he₂_pos : 1 ≤ e₂ := (𝒥.mp              (𝒜.mp                 he₂).1).1
    have he₁R : (e₁ : ℝ) ≠ 0 := 𝒾.mpr                (by omega)
    have he₂R : (e₂ : ℝ) ≠ 0 := 𝒾.mpr                (by omega)
    have hlcm_mul : (Nat.gcd e₁ e₂ : ℝ) * (Nat.lcm e₁ e₂ : ℝ) = (e₁ : ℝ) * (e₂ : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm e₁ e₂
    have hlcm_ne : (Nat.lcm e₁ e₂ : ℝ) ≠ 0 := by
      exact 𝒾.mpr                (𝔡               (by omega) (by omega))
    have hgcd_sum : (Nat.gcd e₁ e₂ : ℝ) = ∑ k ∈ (Nat.gcd e₁ e₂).divisors, (𝒦           k : ℝ) := by
      exact_mod_cast (𝔟               (Nat.gcd e₁ e₂)).symm
    have hdiv_eq : D.filter (fun k => k ∣ e₁ ∧ k ∣ e₂) = (Nat.gcd e₁ e₂).divisors := by
      ext k
      simp only [𝒜                , 𝒽               ]
      have hgcd_ne : Nat.gcd e₁ e₂ ≠ 0 := Nat.gcd_ne_zero_left (by omega)
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨Nat.dvd_gcd h1 h2, hgcd_ne⟩
      · rintro ⟨hk, _⟩
        have h1 : k ∣ e₁ := hk.trans (𝓢                e₁ e₂)
        have h2 : k ∣ e₂ := hk.trans (𝓙                 e₁ e₂)
        exact ⟨mem_sieveSet_of_dvd he₁ h1, h1, h2⟩
    rw [← 𝒸                , hdiv_eq]
    have hfactor : ∑ k ∈ (Nat.gcd e₁ e₂).divisors,
        (𝒦           k : ℝ) * (selbergLam d z e₁ / (e₁ : ℝ)) * (selbergLam d z e₂ / (e₂ : ℝ)) =
        (∑ k ∈ (Nat.gcd e₁ e₂).divisors, (𝒦           k : ℝ)) *
          ((selbergLam d z e₁ / (e₁ : ℝ)) * (selbergLam d z e₂ / (e₂ : ℝ))) := by
      rw [𝓦             ]
      refine 𝒩                rfl fun k _ => by ring
    rw [hfactor, ← hgcd_sum]
    field_simp [he₁R, he₂R, hlcm_ne]
    linear_combination (selbergLam d z e₁ * selbergLam d z e₂) * hlcm_mul.symm
  calc ∑ e₁ ∈ D, ∑ e₂ ∈ D, selbergLam d z e₁ * selbergLam d z e₂ / (Nat.lcm e₁ e₂ : ℝ)
      = ∑ e₁ ∈ D, ∑ e₂ ∈ D, ∑ k ∈ D,
          if k ∣ e₁ ∧ k ∣ e₂ then
            (𝒦           k : ℝ) * (selbergLam d z e₁ / (e₁ : ℝ)) * (selbergLam d z e₂ / (e₂ : ℝ))
          else 0 := by
        refine 𝒩                rfl fun e₁ he₁ => 𝒩                rfl fun e₂ he₂ => hlcm e₁ he₁ e₂ he₂
    _ = ∑ k ∈ D, ∑ e₁ ∈ D, ∑ e₂ ∈ D,
          if k ∣ e₁ ∧ k ∣ e₂ then
            (𝒦           k : ℝ) * (selbergLam d z e₁ / (e₁ : ℝ)) * (selbergLam d z e₂ / (e₂ : ℝ))
          else 0 := by
        trans ∑ e₁ ∈ D, ∑ k ∈ D, ∑ e₂ ∈ D,
            if k ∣ e₁ ∧ k ∣ e₂ then
              (𝒦           k : ℝ) * (selbergLam d z e₁ / (e₁ : ℝ)) * (selbergLam d z e₂ / (e₂ : ℝ))
            else 0
        · refine 𝒩                rfl fun e₁ _ => 𝓌              
        · exact 𝓌              
    _ = ∑ k ∈ D, (𝒦           k : ℝ) *
          (∑ e₁ ∈ D.filter (fun e => k ∣ e), selbergLam d z e₁ / (e₁ : ℝ)) *
          (∑ e₂ ∈ D.filter (fun e => k ∣ e), selbergLam d z e₂ / (e₂ : ℝ)) := by
        refine 𝒩                rfl fun k _ => ?_
        have hinner : ∀ e₁ ∈ D,
            (∑ e₂ ∈ D, if k ∣ e₁ ∧ k ∣ e₂ then
              (𝒦           k : ℝ) * (selbergLam d z e₁ / (e₁ : ℝ)) * (selbergLam d z e₂ / (e₂ : ℝ))
            else 0) =
            if k ∣ e₁ then
              (𝒦           k : ℝ) * (selbergLam d z e₁ / (e₁ : ℝ)) *
                (∑ e₂ ∈ D.filter (fun e => k ∣ e), selbergLam d z e₂ / (e₂ : ℝ))
            else 0 := by
          intro e₁ _
          by_cases h1 : k ∣ e₁
          · simp only [h1, true_and, ite_true, ← 𝒸                , 𝓁             ]
          · simp only [h1, false_and, ite_false, 𝓿                    ]
        rw [𝒩                rfl hinner, ← 𝒸                , ← 𝓦             , ← 𝓁             ]
    _ = ∑ k ∈ D, (𝒦           k : ℝ) * selbergY d z k * selbergY d z k := by
        refine 𝒩                rfl fun k hk => ?_
        rw [selbergLam_inversion d z k hk]
    _ = ∑ k ∈ D, ((1 : ℝ) / (𝒦           k : ℝ)) / (selbergS d z) ^ 2 := by
        refine 𝒩                rfl fun k hk => ?_
        have hk' : k ∈ sieveSet d z := hk
        have hsf : Squarefree k := (𝒜.mp                 hk).2.1
        have hk_pos : 0 < k := (𝒥.mp              (𝒜.mp                 hk).1).1
        have hphi_ne : (𝒦           k : ℝ) ≠ 0 :=
          𝒾.mpr                (𝓷.mpr               hk_pos).ne'
        have hmu2 : (𝒞                          k : ℝ) ^ 2 = 1 := by
          have := 𝒷                                                  hsf
          exact_mod_cast this
        simp only [selbergY, hk', ite_true]
        field_simp [hphi_ne, hS]
        linear_combination hmu2
    _ = 1 / selbergS d z := by
        rw [← 𝔑             ]
        change selbergS d z / (selbergS d z) ^ 2 = 1 / selbergS d z
        field_simp [hS]

private lemma div_totient_eq_sum_inv_totient {e : ℕ} (he : Squarefree e) :
    (e : ℝ) / (𝒦           e : ℝ) = ∑ a ∈ e.divisors, (1 : ℝ) / (𝒦           a : ℝ) := by
  have he0 : e ≠ 0 := he.ne_zero
  have hphi_ne : (𝒦           e : ℝ) ≠ 0 :=
    𝒾.mpr                (𝓷.mpr               (𝒲                  he0)).ne'
  rw [div_eq_iff hphi_ne, 𝓦             ]
  have hterm : ∀ a ∈ e.divisors,
      (1 : ℝ) / (𝒦           a : ℝ) * (𝒦           e : ℝ) = (𝒦           (e / a) : ℝ) := by
    intro a ha
    have hadvd : a ∣ e := 𝒵                       ha
    have ha0 : a ≠ 0 := (𝔂                       ha).ne'
    have hphi_a_ne : (𝒦           a : ℝ) ≠ 0 :=
      𝒾.mpr                (𝓷.mpr               (𝒲                  ha0)).ne'
    have hcop : a.Coprime (e / a) := by
      rw [𝓗                         ]
      by_contra hne
      let g := a.gcd (e / a)
      have hg_dvd_a : g ∣ a := 𝓢                a (e / a)
      have hg_dvd_ea : g ∣ e / a := 𝓙                 a (e / a)
      have hgsq : g * g ∣ e := by
        rw [← 𝒪                   hadvd]
        exact mul_dvd_mul hg_dvd_a hg_dvd_ea
      have hunit := he g hgsq
      exact hne (𝓪.mp              hunit)
    have hmul : 𝒦           e = 𝒦           a * 𝒦           (e / a) := by
      conv_lhs => rw [← 𝒪                   hadvd]
      exact 𝓸               hcop
    have hmulR : (𝒦           e : ℝ) = (𝒦           a : ℝ) * (𝒦           (e / a) : ℝ) := by
      exact_mod_cast hmul
    rw [hmulR]
    field_simp [hphi_a_ne]
  rw [𝒩                rfl hterm]
  have hbij : ∑ a ∈ e.divisors, (𝒦           (e / a) : ℝ) =
      ∑ b ∈ e.divisors, (𝒦           b : ℝ) := by
    refine 𝓧              (fun a _ => e / a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a ha
      exact 𝒽.mpr                ⟨𝓆                  (𝒵                       ha), he0⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := 𝒪                   (𝒵                       ha₁)
      have h2 := 𝒪                   (𝒵                       ha₂)
      have hpos : 0 < e / a₁ :=
        𝒲                  fun h0 => by rw [h0, mul_zero] at h1; exact he0 h1.symm
      exact 𝒻                          hpos
        (calc a₁ * (e / a₁) = e := h1
          _ = a₂ * (e / a₂) := h2.symm
          _ = a₂ * (e / a₁) := by rw [heq])
    · intro b hb
      have hbdvd := 𝒵                       hb
      exact ⟨e / b, 𝒽.mpr                ⟨𝓆                  hbdvd, he0⟩,
        𝔞                hbdvd he0⟩
  rw [hbij]
  exact_mod_cast (𝔟               e).symm

private lemma abs_selbergLam_le_one (d z e : ℕ) (hd : d.Prime) (hz : 1 ≤ z)
    (he : e ∈ sieveSet d z) :
    |selbergLam d z e| ≤ 1 := by
  let D := sieveSet d z
  have hSpos : 0 < selbergS d z := selbergS_pos hd.two_le hz
  have he_info := 𝒜.mp                 he
  have he_sf : Squarefree e := he_info.2.1
  have he_ndvd : ¬ d ∣ e := he_info.2.2
  have he_pos : 1 ≤ e := (𝒥.mp              he_info.1).1
  let T := D.filter (fun t => t ≤ z / e ∧ e.Coprime t)
  have hlam_eq : selbergLam d z e =
      ((𝒞                          e : ℝ) / selbergS d z) *
        ((e : ℝ) / (𝒦           e : ℝ)) *
        (∑ t ∈ T, (1 : ℝ) / (𝒦           t : ℝ)) := by
    unfold selbergLam
    have hbij : ∑ r ∈ D.filter (fun r => e ∣ r),
        (𝒞                          (r / e) : ℝ) * selbergY d z r =
        ∑ t ∈ T, ((𝒞                          e : ℝ) /
          ((𝒦           e : ℝ) * selbergS d z)) * ((1 : ℝ) / (𝒦           t : ℝ)) := by
      refine 𝓧              (fun r _ => r / e) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [𝒜                ] at hr
        have hr_info := 𝒜.mp                 hr.1
        have hmul : e * (r / e) = r := 𝒪                   hr.2
        have htD : r / e ∈ D := mem_sieveSet_of_dvd hr.1 (𝓆                  hr.2)
        have htle : r / e ≤ z / e := 𝓎                    (𝒥.mp              hr_info.1).2
        have hcop : e.Coprime (r / e) := by
          rw [𝓗                         ]
          by_contra hne
          let g := e.gcd (r / e)
          have hgsq : g * g ∣ r := by
            rw [← hmul]; exact mul_dvd_mul (𝓢                _ _) (𝓙                 _ _)
          exact hne (𝓪.mp              (hr_info.2.1 g hgsq))
        exact 𝒜.mpr                 ⟨htD, htle, hcop⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 := 𝒪                   (𝒜.mp                 hr₁).2
        have h2 := 𝒪                   (𝒜.mp                 hr₂).2
        rw [← h1, ← h2, heq]
      · intro t ht
        simp only [T, 𝒜                ] at ht
        have ht_info := 𝒜.mp                 ht.1
        have ht_pos : 1 ≤ t := (𝒥.mp              ht_info.1).1
        have het_pos : 1 ≤ e * t := 𝒳.mpr                      (𝓀               (by omega) (by omega))
        have het_le : e * t ≤ z := (𝒹                   e ht.2.1).trans (𝓺              z e)
        have het_sf : Squarefree (e * t) := (𝓰                  ht.2.2).mpr ⟨he_sf, ht_info.2.1⟩
        have het_ndvd : ¬ d ∣ e * t := fun hdvd =>
          (hd.dvd_mul.mp hdvd).elim he_ndvd ht_info.2.2
        have hetD : e * t ∈ D :=
          𝒜.mpr                 ⟨𝒥.mpr              ⟨het_pos, het_le⟩, het_sf, het_ndvd⟩
        refine ⟨e * t, 𝒜.mpr                 ⟨hetD, dvd_mul_right e t⟩,
          𝓈                       t (by omega)⟩
      · intro r hr
        have hrD : r ∈ D := (𝒜.mp                 hr).1
        have her : e ∣ r := (𝒜.mp                 hr).2
        have hr_sf : Squarefree r := (𝒜.mp                 hrD).2.1
        have hmul : e * (r / e) = r := 𝒪                   her
        have hcop : e.Coprime (r / e) := by
          rw [𝓗                         ]
          by_contra hne
          let g := e.gcd (r / e)
          have hgsq : g * g ∣ r := by
            rw [← hmul]; exact mul_dvd_mul (𝓢                _ _) (𝓙                 _ _)
          exact hne (𝓪.mp              (hr_sf g hgsq))
        have ht_sf : Squarefree (r / e) := hr_sf.squarefree_of_dvd (𝓆                  her)
        have hmu_mul : 𝒞                          r =
            𝒞                          e * 𝒞                          (r / e) := by
          conv_lhs => rw [← hmul]
          exact 𝔘.map_mul_of_coprime                                           hcop
        have hmu_sq : (𝒞                          (r / e) : ℝ) ^ 2 = 1 := by
          exact_mod_cast 𝒷                                                  ht_sf
        have hphi_mul : (𝒦           r : ℝ) = (𝒦           e : ℝ) * (𝒦           (r / e) : ℝ) := by
          have : 𝒦           r = 𝒦           e * 𝒦           (r / e) := by
            conv_lhs => rw [← hmul]
            exact 𝓸               hcop
          exact_mod_cast this
        have hrD' : r ∈ sieveSet d z := hrD
        simp only [selbergY, hrD', ite_true]
        rw [hmu_mul, Int.cast_mul, hphi_mul]
        have hre : (𝒞                          (r / e) : ℝ) *
            ((𝒞                          e : ℝ) * (𝒞                          (r / e) : ℝ)) =
            (𝒞                          e : ℝ) * (𝒞                          (r / e) : ℝ) ^ 2 := by ring
        calc (𝒞                          (r / e) : ℝ) *
              ((𝒞                          e : ℝ) * (𝒞                          (r / e) : ℝ) /
                ((𝒦           e : ℝ) * (𝒦           (r / e) : ℝ) * selbergS d z))
            = (𝒞                          e : ℝ) * (𝒞                          (r / e) : ℝ) ^ 2 /
                ((𝒦           e : ℝ) * (𝒦           (r / e) : ℝ) * selbergS d z) := by ring
          _ = (𝒞                          e : ℝ) / ((𝒦           e : ℝ) * selbergS d z) *
                (1 / (𝒦           (r / e) : ℝ)) := by rw [hmu_sq]; ring
    rw [hbij, ← 𝓁             ]
    ring
  rw [hlam_eq, abs_mul, abs_mul, abs_div]
  have hmu_abs : |(𝒞                          e : ℝ)| = 1 := by
    have := 𝔙                                                   he_sf
    exact_mod_cast this
  rw [hmu_abs, abs_of_pos hSpos, div_totient_eq_sum_inv_totient he_sf]
  have hnonneg1 : 0 ≤ ∑ a ∈ e.divisors, (1 : ℝ) / (𝒦           a : ℝ) :=
    𝓔                 (fun _ _ => by positivity)
  have hnonneg2 : 0 ≤ ∑ t ∈ T, (1 : ℝ) / (𝒦           t : ℝ) :=
    𝓔                 (fun _ _ => by positivity)
  rw [abs_of_nonneg hnonneg1, abs_of_nonneg hnonneg2]
  -- Map (a, t) ↦ a * t injectively into D
  have hprod_le : (∑ a ∈ e.divisors, (1 : ℝ) / (𝒦           a : ℝ)) *
      (∑ t ∈ T, (1 : ℝ) / (𝒦           t : ℝ)) ≤ selbergS d z := by
    rw [𝓬                 , ← 𝔱                  ]
    let P := e.divisors ×ˢ T
    have hmaps : ∀ p ∈ P, p.1 * p.2 ∈ D := by
      rintro ⟨a, t⟩ hp
      simp only [P, T, 𝓑                 , 𝒽               , 𝒜                ] at hp
      have ha_pos : 1 ≤ a := 𝒲                  (fun h0 => by
        rw [h0, zero_dvd_iff] at hp; exact hp.1.2 hp.1.1)
      have ha_le : a ≤ e := 𝓋             (by omega) hp.1.1
      have ha_sf : Squarefree a := he_sf.squarefree_of_dvd hp.1.1
      have ha_ndvd : ¬ d ∣ a := fun h => he_ndvd (h.trans hp.1.1)
      have ht_info := 𝒜.mp                 hp.2.1
      have ht_pos : 1 ≤ t := (𝒥.mp              ht_info.1).1
      have hcop : a.Coprime t := hp.2.2.2.coprime_dvd_left hp.1.1
      have hpos : 1 ≤ a * t := 𝒳.mpr                      (𝓀               (by omega) (by omega))
      have hle : a * t ≤ z := by
        calc a * t ≤ e * t := 𝓫                    t ha_le
          _ ≤ e * (z / e) := 𝒹                   e hp.2.2.1
          _ ≤ z := 𝓺              z e
      have hsf : Squarefree (a * t) := (𝓰                  hcop).mpr ⟨ha_sf, ht_info.2.1⟩
      have hndvd : ¬ d ∣ a * t := fun h => (hd.dvd_mul.mp h).elim ha_ndvd ht_info.2.2
      exact 𝒜.mpr                 ⟨𝒥.mpr              ⟨hpos, hle⟩, hsf, hndvd⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) P := by
      rintro ⟨a₁, t₁⟩ hp₁ ⟨a₂, t₂⟩ hp₂ heq
      simp only [𝕀             , P, T, 𝓑                 , 𝒽               , 𝒜                ] at hp₁ hp₂
      dsimp only at heq
      have ha1_eq : (a₁ * t₁).gcd e = a₁ := by
        have hcop : t₁.Coprime e := hp₁.2.2.2.symm
        rw [hcop.gcd_mul_right_cancel a₁, 𝔢               hp₁.1.1]
      have ha2_eq : (a₂ * t₂).gcd e = a₂ := by
        have hcop : t₂.Coprime e := hp₂.2.2.2.symm
        rw [hcop.gcd_mul_right_cancel a₂, 𝔢               hp₂.1.1]
      have ha_eq : a₁ = a₂ := by rw [← ha1_eq, heq, ha2_eq]
      have ha1_pos : 0 < a₁ := 𝒲                  (fun h0 => by
        rw [h0, zero_dvd_iff] at hp₁; exact hp₁.1.2 hp₁.1.1)
      have ht_eq : t₁ = t₂ := 𝓻                         ha1_pos (by rw [heq, ha_eq])
      exact Prod.ext ha_eq ht_eq
    have hrew : ∑ p ∈ P, (1 : ℝ) / (𝒦           p.1 : ℝ) * ((1 : ℝ) / (𝒦           p.2 : ℝ)) =
        ∑ r ∈ P.image (fun p : ℕ × ℕ => p.1 * p.2), (1 : ℝ) / (𝒦           r : ℝ) := by
      rw [𝔉                hinj]
      refine 𝒩                rfl fun ⟨a, t⟩ hp => ?_
      simp only [P, T, 𝓑                 , 𝒽               , 𝒜                ] at hp
      have hcop : a.Coprime t := hp.2.2.2.coprime_dvd_left hp.1.1
      rw [𝓸               hcop, 𝓃           ]
      ring
    rw [hrew]
    unfold selbergS
    refine 𝒰                                     ?_ (fun _ _ _ => by positivity)
    intro r hr
    rcases 𝔍.mp                hr with ⟨p, hp, rfl⟩
    exact hmaps p hp
  calc (1 / selbergS d z) * (∑ a ∈ e.divisors, (1 : ℝ) / (𝒦           a : ℝ)) *
        (∑ t ∈ T, (1 : ℝ) / (𝒦           t : ℝ))
      = (1 / selbergS d z) *
          ((∑ a ∈ e.divisors, (1 : ℝ) / (𝒦           a : ℝ)) *
            (∑ t ∈ T, (1 : ℝ) / (𝒦           t : ℝ))) := by ring
    _ ≤ (1 / selbergS d z) * selbergS d z :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = 1 := one_div_mul_cancel hSpos.ne'

private lemma selberg_sieve_ap (d z X r₀ : ℕ) (hd : d.Prime) (hz : 1 ≤ z) (hr₀ : r₀ < d * d) :
    (((𝒢          1 X).filter (fun q => q.Prime ∧ z < q ∧ q % (d * d) = r₀)).card : ℝ) ≤
      (X : ℝ) / (((d : ℝ) ^ 2) * selbergS d z) + (z : ℝ) ^ 2 := by
  let D := sieveSet d z
  let A := (𝒢          1 X).filter (fun n => n % (d * d) = r₀)
  let Q := (𝒢          1 X).filter (fun q => q.Prime ∧ z < q ∧ q % (d * d) = r₀)
  have hQ_sub : Q ⊆ A := by
    intro q hq
    simp only [Q, A, 𝒜                ] at hq ⊢
    exact ⟨hq.1, hq.2.2.2⟩
  have hQ_one : ∀ q ∈ Q, (∑ e ∈ D.filter (fun e => e ∣ q), selbergLam d z e) ^ 2 = 1 := by
    intro q hq
    simp only [Q, 𝒜                ] at hq
    have hfilt : D.filter (fun e => e ∣ q) = {1} := by
      ext e
      simp only [D, sieveSet, 𝒜                , 𝒥             , 𝔃                   ]
      constructor
      · rintro ⟨⟨⟨_, hez⟩, _, _⟩, hedvd⟩
        rcases (Nat.dvd_prime hq.2.1).mp hedvd with rfl | rfl
        · rfl
        · omega
      · rintro rfl
        exact ⟨⟨⟨le_rfl, hz⟩, squarefree_one, fun h => hd.not_dvd_one h⟩, one_dvd q⟩
    rw [hfilt, 𝔰                   , selbergLam_one d z hd.two_le hz, one_pow]
  have hle_sq : (Q.card : ℝ) ≤ ∑ n ∈ A, (∑ e ∈ D.filter (fun e => e ∣ n), selbergLam d z e) ^ 2 := by
    calc (Q.card : ℝ) = ∑ q ∈ Q, (1 : ℝ) := by simp
      _ = ∑ q ∈ Q, (∑ e ∈ D.filter (fun e => e ∣ q), selbergLam d z e) ^ 2 :=
          𝒩                rfl fun q hq => (hQ_one q hq).symm
      _ ≤ ∑ n ∈ A, (∑ e ∈ D.filter (fun e => e ∣ n), selbergLam d z e) ^ 2 :=
          𝒰                                     hQ_sub (fun _ _ _ => sq_nonneg _)
  -- Expand the square and swap sums
  have hexpand : ∑ n ∈ A, (∑ e ∈ D.filter (fun e => e ∣ n), selbergLam d z e) ^ 2 =
      ∑ e₁ ∈ D, ∑ e₂ ∈ D, selbergLam d z e₁ * selbergLam d z e₂ *
        ((A.filter (fun n => Nat.lcm e₁ e₂ ∣ n)).card : ℝ) := by
    have hstep1 : ∀ n ∈ A,
        (∑ e ∈ D.filter (fun e => e ∣ n), selbergLam d z e) ^ 2 =
        ∑ e₁ ∈ D, ∑ e₂ ∈ D,
          if Nat.lcm e₁ e₂ ∣ n then selbergLam d z e₁ * selbergLam d z e₂ else 0 := by
      intro n _
      rw [sq, 𝓬                 ]
      trans ∑ e₁ ∈ D, ∑ e₂ ∈ D,
          if e₁ ∣ n ∧ e₂ ∣ n then selbergLam d z e₁ * selbergLam d z e₂ else 0
      · symm
        have hinner : ∀ e₁ ∈ D,
            (∑ e₂ ∈ D, if e₁ ∣ n ∧ e₂ ∣ n then selbergLam d z e₁ * selbergLam d z e₂ else 0) =
            if e₁ ∣ n then
              ∑ e₂ ∈ D.filter (fun e => e ∣ n), selbergLam d z e₁ * selbergLam d z e₂
            else 0 := by
          intro e₁ _
          by_cases h1 : e₁ ∣ n
          · simp only [h1, true_and, ite_true, ← 𝒸                ]
          · simp only [h1, false_and, ite_false, 𝓿                    ]
        rw [𝒩                rfl hinner, ← 𝒸                ]
      · refine 𝒩                rfl fun e₁ _ => 𝒩                rfl fun e₂ _ => ?_
        simp only [Nat.lcm_dvd_iff]
    rw [𝒩                rfl hstep1, 𝓌              ]
    refine 𝒩                rfl fun e₁ _ => ?_
    rw [𝓌              ]
    refine 𝒩                rfl fun e₂ _ => ?_
    rw [← 𝒸                , 𝓚               , nsmul_eq_mul, mul_comm]
  -- CRT estimate for each pair (e₁, e₂) ∈ D × D
  have hcrt : ∀ e₁ ∈ D, ∀ e₂ ∈ D,
      |((A.filter (fun n => Nat.lcm e₁ e₂ ∣ n)).card : ℝ) -
        (X : ℝ) / ((d * d : ℕ) * (Nat.lcm e₁ e₂ : ℕ) : ℝ)| ≤ 1 := by
    intro e₁ he₁ e₂ he₂
    have he₁_ndvd : ¬ d ∣ e₁ := (𝒜.mp                 he₁).2.2
    have he₂_ndvd : ¬ d ∣ e₂ := (𝒜.mp                 he₂).2.2
    have he₁_pos : 1 ≤ e₁ := (𝒥.mp              (𝒜.mp                 he₁).1).1
    have he₂_pos : 1 ≤ e₂ := (𝒥.mp              (𝒜.mp                 he₂).1).1
    set L := Nat.lcm e₁ e₂
    have hL_pos : 0 < L := 𝒲                  (𝔡               (by omega) (by omega))
    have hd_ndvd_L : ¬ d ∣ L := by
      intro hdvd
      have hd_dvd_mul : d ∣ e₁ * e₂ := hdvd.trans (Nat.lcm_dvd_mul e₁ e₂)
      exact (hd.dvd_mul.mp hd_dvd_mul).elim he₁_ndvd he₂_ndvd
    have hcop : (d * d).Coprime L :=
      ((hd.coprime_iff_not_dvd.mpr hd_ndvd_L).mul_left (hd.coprime_iff_not_dvd.mpr hd_ndvd_L))
    have hM_pos : 0 < d * d * L := 𝔪           (𝔪           hd.pos hd.pos) hL_pos
    let cr := Nat.chineseRemainder hcop r₀ 0
    let r₁ := cr.val % (d * d * L)
    have hr₁_lt : r₁ < d * d * L := Nat.mod_lt _ hM_pos
    have hfilt_eq : A.filter (fun n => L ∣ n) =
        (𝒢          1 X).filter (fun n => n % (d * d * L) = r₁) := by
      ext n
      simp only [A, 𝒜                ]
      constructor
      · rintro ⟨⟨hn, hmod⟩, hLdvd⟩
        refine ⟨hn, ?_⟩
        have hc1 : n ≡ cr.val [MOD d * d] := by
          change n % (d * d) = cr.val % (d * d)
          rw [hmod, cr.property.1, 𝓊                hr₀]
        have hc2 : n ≡ cr.val [MOD L] := by
          change n % L = cr.val % L
          rw [Nat.mod_eq_zero_of_dvd hLdvd, cr.property.2, 𝔨           ]
        have hc : n ≡ cr.val [MOD d * d * L] :=
          (𝓳                                 hcop).mp ⟨hc1, hc2⟩
        exact hc
      · rintro ⟨hn, hmod⟩
        have hc : n ≡ cr.val [MOD d * d * L] := hmod
        have h12 := (𝓳                                 hcop).mpr hc
        refine ⟨⟨hn, ?_⟩, ?_⟩
        · rw [h12.1, cr.property.1, 𝓊                hr₀]
        · exact 𝓣                      (by rw [h12.2, cr.property.2, 𝔨           ])
    rw [hfilt_eq]
    have hbound := card_Icc_mod_sub_div_le X (d * d * L) r₁ hM_pos hr₁_lt
    simpa [𝓃           ] using hbound
  -- Combine main term + error term
  have hmain_err : ∑ e₁ ∈ D, ∑ e₂ ∈ D, selbergLam d z e₁ * selbergLam d z e₂ *
      ((A.filter (fun n => Nat.lcm e₁ e₂ ∣ n)).card : ℝ) ≤
      (X : ℝ) / (((d : ℝ) ^ 2) * selbergS d z) + (z : ℝ) ^ 2 := by
    have hterm_le : ∀ e₁ ∈ D, ∀ e₂ ∈ D,
        selbergLam d z e₁ * selbergLam d z e₂ *
          ((A.filter (fun n => Nat.lcm e₁ e₂ ∣ n)).card : ℝ) ≤
        ((X : ℝ) / ((d : ℝ) ^ 2)) *
          (selbergLam d z e₁ * selbergLam d z e₂ / (Nat.lcm e₁ e₂ : ℝ)) + 1 := by
      intro e₁ he₁ e₂ he₂
      have h1 := abs_selbergLam_le_one d z e₁ hd hz he₁
      have h2 := abs_selbergLam_le_one d z e₂ hd hz he₂
      have h3 := hcrt e₁ he₁ e₂ he₂
      set w := selbergLam d z e₁ * selbergLam d z e₂
      set c := ((A.filter (fun n => Nat.lcm e₁ e₂ ∣ n)).card : ℝ)
      set m := (X : ℝ) / (((d * d : ℕ) * (Nat.lcm e₁ e₂ : ℕ) : ℝ))
      have hw : |w| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (selbergLam d z e₁), abs_nonneg (selbergLam d z e₂)]
      have hdiff : w * c - w * m ≤ 1 := by
        calc w * c - w * m = w * (c - m) := by ring
          _ ≤ |w * (c - m)| := le_abs_self _
          _ = |w| * |c - m| := abs_mul _ _
          _ ≤ 1 * 1 := mul_le_mul hw h3 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hm_eq : w * m = ((X : ℝ) / ((d : ℝ) ^ 2)) * (w / (Nat.lcm e₁ e₂ : ℝ)) := by
        simp only [m, 𝓃           ]; ring
      linarith
    calc ∑ e₁ ∈ D, ∑ e₂ ∈ D, selbergLam d z e₁ * selbergLam d z e₂ *
            ((A.filter (fun n => Nat.lcm e₁ e₂ ∣ n)).card : ℝ)
        ≤ ∑ e₁ ∈ D, ∑ e₂ ∈ D,
            (((X : ℝ) / ((d : ℝ) ^ 2)) *
              (selbergLam d z e₁ * selbergLam d z e₂ / (Nat.lcm e₁ e₂ : ℝ)) + 1) :=
          𝓇                 fun e₁ he₁ => 𝓇                 fun e₂ he₂ => hterm_le e₁ he₁ e₂ he₂
      _ = ((X : ℝ) / ((d : ℝ) ^ 2)) *
            (∑ e₁ ∈ D, ∑ e₂ ∈ D, selbergLam d z e₁ * selbergLam d z e₂ / (Nat.lcm e₁ e₂ : ℝ)) +
            (D.card : ℝ) ^ 2 := by
          simp only [𝓜                     , ← 𝓁             , 𝓚               , nsmul_eq_mul,
            mul_one]
          ring
      _ = (X : ℝ) / (((d : ℝ) ^ 2) * selbergS d z) + (D.card : ℝ) ^ 2 := by
          rw [selberg_diag d z hd.two_le hz]
          ring
      _ ≤ (X : ℝ) / (((d : ℝ) ^ 2) * selbergS d z) + (z : ℝ) ^ 2 := by
          have hDcard : D.card ≤ z := by
            calc D.card ≤ (𝒢          1 z).card := 𝓏                   (𝓂                    _ _)
              _ = z := by simp
          have hDcardR : (D.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hDcard
          nlinarith
  linarith

/-! ### Section 4: Assembly of `OMA.R_oeis_a298483_R1.H2` -/

private lemma log_le_two_sqrt {u : ℝ} (hu : 0 < u) :
    𝒬        u ≤ 2 * 𝒱         u := by
  have hsq_pos : 0 < 𝒱         u := 𝕌.mpr             hu
  have h := 𝓹                          hsq_pos
  have hlog : 𝒬        u = 2 * 𝒬        (𝒱         u) := by
    have h1 : 𝒬        ((𝒱         u) ^ (2 : ℕ)) = (2 : ℕ) * 𝒬        (𝒱         u) :=
      𝔁            (𝒱         u) 2
    rw [𝓱            hu.le] at h1
    simpa using h1
  linarith

private lemma four_log_succ_gt_log (X : ℕ) (hX : 1 ≤ X) :
    𝒬        (X : ℝ) ≤ 4 * 𝒬        (((𝒯        (𝒯        X) : ℝ) + 1)) := by
  set Y := 𝒯        (𝒯        X)
  have hlt1 : 𝒯        X < (Y + 1) ^ 2 := by
    have := 𝓠                (𝒯        X)
    nlinarith
  have hlt2 : X < (Y + 1) ^ 4 := by
    have h1 : 𝒯        X + 1 ≤ (Y + 1) ^ 2 := by omega
    have h2 : X < (𝒯        X + 1) ^ 2 := by
      have := 𝓠                X
      nlinarith
    have h3 : (𝒯        X + 1) ^ 2 ≤ ((Y + 1) ^ 2) ^ 2 := 𝒶                   h1 2
    nlinarith
  have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hleR : (X : ℝ) ≤ ((Y : ℝ) + 1) ^ 4 := by
    have : (X : ℝ) < ((Y + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast hlt2
    push_cast at this
    exact this.le
  calc 𝒬        (X : ℝ) ≤ 𝒬        (((Y : ℝ) + 1) ^ 4) := 𝔚               hXR hleR
    _ = 4 * 𝒬        ((Y : ℝ) + 1) := by rw [𝔁           ]; ring

private lemma bad_primes_upper (p B X : ℕ) (hp : p.Prime) (hB : 1 ≤ B) (hX : 16 ≤ X) :
    (((𝓛            (X + 1)).filter (fun q =>
      q.Prime ∧ ∃ d ∈ (p * q - 1).primeFactors, B < d ∧ d * d ∣ p * q - 1)).card : ℝ) ≤
      8 * (X : ℝ) / ((B : ℝ) * 𝒬        (X : ℝ)) +
        (𝒯        (𝒯        X) : ℝ) +
        (𝒯        (𝒯        X) : ℝ) ^ 3 +
        (X : ℝ) / (𝒯        (𝒯        X) : ℝ) +
        (𝒯        (p * X) : ℝ) := by
  set Y := 𝒯        (𝒯        X)
  have hY2 : 2 ≤ Y := by
    have h1 : 4 ≤ 𝒯        X := by
      rw [𝓘          ]; omega
    rw [𝓘          ]; omega
  have hY1 : 1 ≤ Y := by omega
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hlogX_pos : 0 < 𝒬        (X : ℝ) := 𝔥            (by exact_mod_cast (show 1 < X by omega))
  set S := (𝓛            (X + 1)).filter (fun q =>
    q.Prime ∧ ∃ d ∈ (p * q - 1).primeFactors, B < d ∧ d * d ∣ p * q - 1)
  set S_small := 𝒢          1 Y
  set S_med := ((𝒢          (B + 1) Y).filter Nat.Prime).biUnion (fun d =>
    (𝒢          1 X).filter (fun q => q.Prime ∧ Y < q ∧ d * d ∣ p * q - 1))
  set S_large := ((𝒢          (Y + 1) (𝒯        (p * X))).filter Nat.Prime).biUnion (fun d =>
    (𝒢          1 X).filter (fun q => d * d ∣ p * q - 1))
  have hsub : S ⊆ S_small ∪ (S_med ∪ S_large) := by
    intro q hq
    simp only [S, 𝒜                , 𝓲               ] at hq
    rcases hq with ⟨hqX, hqp, d, hd_pf, hBd, hdd⟩
    have hq1 : 1 ≤ q := hqp.one_le
    have hq_le : q ≤ X := by omega
    by_cases hqY : q ≤ Y
    · exact 𝔀                     _ (𝒥.mpr              ⟨hq1, hqY⟩)
    · apply 𝓼                     
      have hd_prime : d.Prime := 𝒴                             hd_pf
      have hd_le_sqrt : d ≤ 𝒯        (p * X) := by
        rw [𝓘          ]
        have hpos : 0 < p * q - 1 := by
          have : 4 ≤ p * q := 𝔤              hp.two_le hqp.two_le
          omega
        have h1 : d * d ≤ p * q - 1 := 𝓋             hpos hdd
        have h2 : p * q ≤ p * X := 𝒹                   p hq_le
        omega
      by_cases hdY : d ≤ Y
      · apply 𝔀                    
        rw [𝔅                 ]
        exact ⟨d, 𝒜.mpr                 ⟨𝒥.mpr              ⟨by omega, hdY⟩, hd_prime⟩,
          𝒜.mpr                 ⟨𝒥.mpr              ⟨hq1, hq_le⟩, hqp, by omega, hdd⟩⟩
      · apply 𝓼                     
        rw [𝔅                 ]
        exact ⟨d, 𝒜.mpr                 ⟨𝒥.mpr              ⟨by omega, hd_le_sqrt⟩, hd_prime⟩,
          𝒜.mpr                 ⟨𝒥.mpr              ⟨hq1, hq_le⟩, hdd⟩⟩
  have hcard_union : (S.card : ℝ) ≤ (S_small.card : ℝ) + (S_med.card : ℝ) + (S_large.card : ℝ) := by
    have h1 : S.card ≤ S_small.card + (S_med.card + S_large.card) :=
      (𝓏                   hsub).trans
        ((𝔄                    _ _).trans (Nat.add_le_add_left (𝔄                    _ _) _))
    have h1R : (S.card : ℝ) ≤ ((S_small.card + (S_med.card + S_large.card) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h1R
    linarith
  have hsmall_card : (S_small.card : ℝ) = (Y : ℝ) := by simp [S_small]
  -- Bound S_med via Selberg sieve
  have hmed_card : (S_med.card : ℝ) ≤
      8 * (X : ℝ) / ((B : ℝ) * 𝒬        (X : ℝ)) + (Y : ℝ) ^ 3 := by
    have hbu : (S_med.card : ℝ) ≤ ∑ d ∈ (𝒢          (B + 1) Y).filter Nat.Prime,
        (((𝒢          1 X).filter (fun q => q.Prime ∧ Y < q ∧ d * d ∣ p * q - 1)).card : ℝ) := by
      exact_mod_cast 𝓽                     
    have hterm : ∀ d ∈ (𝒢          (B + 1) Y).filter Nat.Prime,
        (((𝒢          1 X).filter (fun q => q.Prime ∧ Y < q ∧ d * d ∣ p * q - 1)).card : ℝ) ≤
          (8 * (X : ℝ) / 𝒬        (X : ℝ)) * (1 / ((d : ℝ) ^ 2)) + (Y : ℝ) ^ 2 := by
      intro d hd
      have hd_prime : d.Prime := (𝒜.mp                 hd).2
      by_cases hdp : p = d
      · have hempty : (𝒢          1 X).filter (fun q => q.Prime ∧ Y < q ∧ d * d ∣ p * q - 1) = ∅ := by
          rw [𝓒                         ]
          intro q _ hq
          have hdvd1 : d ∣ p * q - 1 := (dvd_mul_left d d).trans hq.2.2
          have hdvd2 : d ∣ p * q := by rw [hdp]; exact dvd_mul_right d q
          have hpq1 : 1 ≤ p * q := 𝒳.mpr                      (𝓀               hp.ne_zero hq.1.ne_zero)
          have h1 : d ∣ 1 := by
            have := 𝔫           hdvd2 hdvd1
            rwa [𝔛                hpq1] at this
          exact hd_prime.not_dvd_one h1
        rw [hempty, 𝓯                , 𝓾            ]
        positivity
      · have hcop : p.Coprime (d * d) :=
          ((𝒿                  hp hd_prime).mpr hdp).mul_right
            ((𝒿                  hp hd_prime).mpr hdp)
        have hdd_gt : 1 < d * d := by nlinarith [hd_prime.two_le]
        obtain ⟨r₀, hr₀, hiff⟩ := exists_mod_of_dvd_mul_sub_one p (d * d) hp.pos hdd_gt hcop
        have hfeq : (𝒢          1 X).filter (fun q => q.Prime ∧ Y < q ∧ d * d ∣ p * q - 1) =
            (𝒢          1 X).filter (fun q => q.Prime ∧ Y < q ∧ q % (d * d) = r₀) := by
          ext q
          simp only [𝒜                , 𝒥             ]
          exact ⟨fun ⟨hq, hpq, hYq, hdvd⟩ => ⟨hq, hpq, hYq, (hiff q hq.1).mp hdvd⟩,
            fun ⟨hq, hpq, hYq, hmod⟩ => ⟨hq, hpq, hYq, (hiff q hq.1).mpr hmod⟩⟩
        rw [hfeq]
        have hsieve := selberg_sieve_ap d Y X r₀ hd_prime hY1 hr₀
        have hS_ge : (1 / 8 : ℝ) * 𝒬        (X : ℝ) ≤ selbergS d Y := by
          have h1 := half_log_le_selbergS d Y hd_prime
          have h2 := four_log_succ_gt_log X (by omega)
          linarith
        have hS_pos : 0 < selbergS d Y := selbergS_pos hd_prime.two_le hY1
        have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by
          have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_prime.pos
          positivity
        have hdiv_le : (X : ℝ) / (((d : ℝ) ^ 2) * selbergS d Y) ≤
            (8 * (X : ℝ) / 𝒬        (X : ℝ)) * (1 / ((d : ℝ) ^ 2)) := by
          have hrhs : (8 * (X : ℝ) / 𝒬        (X : ℝ)) * (1 / ((d : ℝ) ^ 2)) =
              (X : ℝ) / (((d : ℝ) ^ 2) * ((1 / 8 : ℝ) * 𝒬        (X : ℝ))) := by
            field_simp [hlogX_pos.ne', hd2_pos.ne']
          rw [hrhs]
          exact div_le_div_of_nonneg_left (by positivity)
            (mul_pos hd2_pos (by positivity))
            (mul_le_mul_of_nonneg_left hS_ge hd2_pos.le)
        linarith
    calc (S_med.card : ℝ)
        ≤ ∑ d ∈ (𝒢          (B + 1) Y).filter Nat.Prime,
            ((8 * (X : ℝ) / 𝒬        (X : ℝ)) * (1 / ((d : ℝ) ^ 2)) + (Y : ℝ) ^ 2) :=
          hbu.trans (𝓇                 hterm)
      _ = (8 * (X : ℝ) / 𝒬        (X : ℝ)) *
            (∑ d ∈ (𝒢          (B + 1) Y).filter Nat.Prime, (1 : ℝ) / ((d : ℝ) ^ 2)) +
            (((𝒢          (B + 1) Y).filter Nat.Prime).card : ℝ) * (Y : ℝ) ^ 2 := by
          rw [𝓜                     , ← 𝓁             , 𝓚               , nsmul_eq_mul]
      _ ≤ (8 * (X : ℝ) / 𝒬        (X : ℝ)) * (1 / (B : ℝ)) + (Y : ℝ) * (Y : ℝ) ^ 2 := by
          have hsum_d : ∑ d ∈ (𝒢          (B + 1) Y).filter Nat.Prime, (1 : ℝ) / ((d : ℝ) ^ 2) ≤
              1 / (B : ℝ) :=
            (𝒰                                     (𝓂                    _ _)
              (fun _ _ _ => by positivity)).trans (sum_inv_sq_Icc_le B Y hB)
          have hcard_d : (((𝒢          (B + 1) Y).filter Nat.Prime).card : ℝ) ≤ (Y : ℝ) := by
            have h1 : ((𝒢          (B + 1) Y).filter Nat.Prime).card ≤ (𝒢          1 Y).card :=
              𝓏                   ((𝓂                    _ _).trans (by
                intro x hx; rw [𝒥             ] at hx ⊢; omega))
            simpa using (𝔬           (α := ℝ)).mpr h1
          have h1 := mul_le_mul_of_nonneg_left hsum_d (show 0 ≤ 8 * (X : ℝ) / 𝒬        (X : ℝ) by positivity)
          have h2 := mul_le_mul_of_nonneg_right hcard_d (show 0 ≤ (Y : ℝ) ^ 2 by positivity)
          linarith
      _ = 8 * (X : ℝ) / ((B : ℝ) * 𝒬        (X : ℝ)) + (Y : ℝ) ^ 3 := by ring
  -- Bound S_large via trivial congruence bound
  have hlarge_card : (S_large.card : ℝ) ≤
      (X : ℝ) / (Y : ℝ) + (𝒯        (p * X) : ℝ) := by
    have hbu : (S_large.card : ℝ) ≤ ∑ d ∈ (𝒢          (Y + 1) (𝒯        (p * X))).filter Nat.Prime,
        (((𝒢          1 X).filter (fun q => d * d ∣ p * q - 1)).card : ℝ) := by
      exact_mod_cast 𝓽                     
    have hterm : ∀ d ∈ (𝒢          (Y + 1) (𝒯        (p * X))).filter Nat.Prime,
        (((𝒢          1 X).filter (fun q => d * d ∣ p * q - 1)).card : ℝ) ≤
          (X : ℝ) * (1 / ((d : ℝ) ^ 2)) + 1 := by
      intro d hd
      have hd_prime : d.Prime := (𝒜.mp                 hd).2
      by_cases hdp : p = d
      · have hempty : (𝒢          1 X).filter (fun q => d * d ∣ p * q - 1) = ∅ := by
          rw [𝓒                         ]
          intro q hq hdvd
          have hq1 : 1 ≤ q := (𝒥.mp              hq).1
          have hdvd1 : d ∣ p * q - 1 := (dvd_mul_left d d).trans hdvd
          have hdvd2 : d ∣ p * q := by rw [hdp]; exact dvd_mul_right d q
          have hpq1 : 1 ≤ p * q := 𝒳.mpr                      (𝓀               hp.ne_zero (by omega))
          have h1 : d ∣ 1 := by
            have := 𝔫           hdvd2 hdvd1
            rwa [𝔛                hpq1] at this
          exact hd_prime.not_dvd_one h1
        rw [hempty, 𝓯                , 𝓾            ]
        positivity
      · have hcop : p.Coprime (d * d) :=
          ((𝒿                  hp hd_prime).mpr hdp).mul_right
            ((𝒿                  hp hd_prime).mpr hdp)
        have hdd_gt : 1 < d * d := by nlinarith [hd_prime.two_le]
        obtain ⟨r₀, hr₀, hiff⟩ := exists_mod_of_dvd_mul_sub_one p (d * d) hp.pos hdd_gt hcop
        have hfeq : (𝒢          1 X).filter (fun q => d * d ∣ p * q - 1) =
            (𝒢          1 X).filter (fun q => q % (d * d) = r₀) := by
          ext q
          simp only [𝒜                , 𝒥             ]
          exact ⟨fun ⟨hq, hdvd⟩ => ⟨hq, (hiff q hq.1).mp hdvd⟩,
            fun ⟨hq, hmod⟩ => ⟨hq, (hiff q hq.1).mpr hmod⟩⟩
        rw [hfeq]
        have hbound := card_Icc_mod_le X (d * d) r₀ (by omega) hr₀
        have heq : (X : ℝ) / ((d * d : ℕ) : ℝ) = (X : ℝ) * (1 / ((d : ℝ) ^ 2)) := by
          rw [𝓃           ]; ring
        linarith
    calc (S_large.card : ℝ)
        ≤ ∑ d ∈ (𝒢          (Y + 1) (𝒯        (p * X))).filter Nat.Prime,
            ((X : ℝ) * (1 / ((d : ℝ) ^ 2)) + 1) :=
          hbu.trans (𝓇                 hterm)
      _ = (X : ℝ) * (∑ d ∈ (𝒢          (Y + 1) (𝒯        (p * X))).filter Nat.Prime,
            (1 : ℝ) / ((d : ℝ) ^ 2)) +
            (((𝒢          (Y + 1) (𝒯        (p * X))).filter Nat.Prime).card : ℝ) := by
          rw [𝓜                     , ← 𝓁             , 𝓚               , nsmul_eq_mul, mul_one]
      _ ≤ (X : ℝ) * (1 / (Y : ℝ)) + (𝒯        (p * X) : ℝ) := by
          have hsum_d : ∑ d ∈ (𝒢          (Y + 1) (𝒯        (p * X))).filter Nat.Prime,
              (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 1 / (Y : ℝ) :=
            (𝒰                                     (𝓂                    _ _)
              (fun _ _ _ => by positivity)).trans (sum_inv_sq_Icc_le Y (𝒯        (p * X)) hY1)
          have hcard_d : (((𝒢          (Y + 1) (𝒯        (p * X))).filter Nat.Prime).card : ℝ) ≤
              (𝒯        (p * X) : ℝ) := by
            have h1 : ((𝒢          (Y + 1) (𝒯        (p * X))).filter Nat.Prime).card ≤
                (𝒢          1 (𝒯        (p * X))).card :=
              𝓏                   ((𝓂                    _ _).trans (by
                intro x hx; rw [𝒥             ] at hx ⊢; omega))
            simpa using (𝔬           (α := ℝ)).mpr h1
          have h1 := mul_le_mul_of_nonneg_left hsum_d (show (0 : ℝ) ≤ (X : ℝ) by positivity)
          linarith
      _ = (X : ℝ) / (Y : ℝ) + (𝒯        (p * X) : ℝ) := by ring
  linarith

private lemma chebyshev_lower (X : ℕ) (hX : 1024 ≤ X) :
    (3 / 8 : ℝ) * (X : ℝ) ≤ (X.primeCounting : ℝ) * 𝒬        (X : ℝ) := by
  have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hcheb1 := Chebyshev.psi_ge X
  have hcheb2 := Chebyshev.psi_le_primeCounting_mul_log X
  have hlog2 : (1 / 2 : ℝ) ≤ 𝒬        2 := by
    have := 𝕎                 
    linarith
  have hlogX1 : 𝒬        ((X : ℝ) + 1) ≤ (1 / 8 : ℝ) * (X : ℝ) := by
    have h1 : 𝒬        ((X : ℝ) + 1) ≤ 2 * 𝒱         ((X : ℝ) + 1) :=
      log_le_two_sqrt (by positivity)
    have h2 : 𝒱         ((X : ℝ) + 1) ≤ 2 * 𝒱         (X : ℝ) := by
      rw [𝔎                 (by positivity)]
      have : (2 * 𝒱         (X : ℝ)) ^ 2 = 4 * (X : ℝ) := by
        rw [mul_pow, 𝓱            hXR_pos.le]; ring
      rw [this]
      have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      linarith
    have h3 : (32 : ℝ) ≤ 𝒱         (X : ℝ) := by
      rw [𝔦            (by norm_num) hXR_pos.le]
      have hX_bigR : (1024 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have h4 : 4 * 𝒱         (X : ℝ) ≤ (1 / 8 : ℝ) * (X : ℝ) := by
      have hsq : (𝒱         (X : ℝ)) ^ 2 = (X : ℝ) := 𝓱            hXR_pos.le
      have hsq_nonneg : 0 ≤ 𝒱         (X : ℝ) := 𝓶                (X : ℝ)
      nlinarith
    linarith
  have hmul : (1 / 2 : ℝ) * (X : ℝ) ≤ (X : ℝ) * 𝒬        2 :=
    mul_le_mul_of_nonneg_left hlog2 hXR_pos.le |> fun h => by linarith
  linarith

private lemma final_bound (p C B M X : ℕ) (hp : p.Prime) (hC : 0 < C)
    (hB_ge_nat : 64 * C ≤ B) (hB1 : 1 ≤ B)
    (hM_ge_nat : 128 * C * (20 + 4 * p) ≤ M) (hM_128 : 128 ≤ M)
    (hX : (M ^ 2) ^ 4 ≤ X) :
    C * ((𝓛            (X + 1)).filter (fun q =>
      q.Prime ∧ ∃ d ∈ (p * q - 1).primeFactors, B < d ∧ d * d ∣ p * q - 1)).card <
      X.primeCounting := by
  set Y := 𝒯        (𝒯        X)
  have hY_ge : M ^ 2 ≤ Y := by
    have h1 : (M ^ 2) ^ 2 ≤ 𝒯        X := by
      rw [𝓘          ]
      have : ((M ^ 2) ^ 2) * ((M ^ 2) ^ 2) = (M ^ 2) ^ 4 := by ring
      omega
    rw [𝓘          ]
    nlinarith
  have hY_pos : 1 ≤ Y := by nlinarith
  have hX16 : 16 ≤ X := by
    have hM2 : 2 ≤ M := by omega
    have h2 : 16 ≤ (M ^ 2) ^ 4 := by
      calc 16 = (2 ^ 2) ^ 2 := by decide
        _ ≤ (M ^ 2) ^ 2 := 𝒶                   (𝒶                   hM2 2) 2
        _ ≤ (M ^ 2) ^ 4 := Nat.pow_le_pow_right (by nlinarith) (by omega)
    omega
  have hlogX_pos : 0 < 𝒬        (X : ℝ) := 𝔥            (by exact_mod_cast (show 1 < X by omega))
  have hY4_le_X_nat : Y ^ 4 ≤ X := by
    have h1 : Y ^ 2 ≤ 𝒯        X := by
      have := 𝔩           (𝒯        X)
      nlinarith
    have := 𝔩           X
    nlinarith
  have hY4_le_X : (Y : ℝ) ^ 4 ≤ (X : ℝ) := by exact_mod_cast hY4_le_X_nat
  have hX_le_16Y4_nat : X ≤ 16 * Y ^ 4 := by
    have h1 : 𝒯        X < (Y + 1) ^ 2 := by
      have := 𝓠                (𝒯        X)
      nlinarith
    have h2 : X < (Y + 1) ^ 4 := by
      have h1' : 𝒯        X + 1 ≤ (Y + 1) ^ 2 := by omega
      have h2' : X < (𝒯        X + 1) ^ 2 := by
        have := 𝓠                X
        nlinarith
      have h3 : (𝒯        X + 1) ^ 2 ≤ ((Y + 1) ^ 2) ^ 2 := 𝒶                   h1' 2
      nlinarith
    have h3 : Y + 1 ≤ 2 * Y := by omega
    have hpow : (Y + 1) ^ 4 ≤ (2 * Y) ^ 4 := 𝒶                   h3 4
    have h4 : (2 * Y) ^ 4 = 16 * Y ^ 4 := by ring
    omega
  have hX_lt_16Y4 : (X : ℝ) ≤ 16 * (Y : ℝ) ^ 4 := by exact_mod_cast hX_le_16Y4_nat
  have hYR_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY_pos
  have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_le : 𝒬        (X : ℝ) ≤ 12 * 𝒱         (Y : ℝ) := by
    have h1 : 𝒬        (X : ℝ) ≤ 𝒬        (16 * (Y : ℝ) ^ 4) :=
      𝔚               hXR_pos hX_lt_16Y4
    have h2 : 𝒬        (16 * (Y : ℝ) ^ 4) = 4 * 𝒬        (2 * (Y : ℝ)) := by
      have : 16 * (Y : ℝ) ^ 4 = (2 * (Y : ℝ)) ^ (4 : ℕ) := by ring
      rw [this, 𝔁           ]
      norm_num
    have h3 : 𝒬        (2 * (Y : ℝ)) ≤ 2 * 𝒱         (2 * (Y : ℝ)) :=
      log_le_two_sqrt (by positivity)
    have h4 : 𝒱         (2 * (Y : ℝ)) ≤ (3 / 2 : ℝ) * 𝒱         (Y : ℝ) := by
      rw [𝕍             (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq2 : 𝒱         2 ≤ 3 / 2 := by
        rw [𝔎                 (by norm_num)]
        norm_num
      nlinarith [𝓶                (Y : ℝ)]
    linarith
  have hsqrt_pX : (𝒯        (p * X) : ℝ) ≤ 4 * (p : ℝ) * (Y : ℝ) ^ 3 := by
    have h1 : p * X ≤ (4 * p * Y ^ 3) ^ 2 := by
      have hp1 : 1 ≤ p := hp.one_le
      have hY2_le : Y ^ 4 ≤ Y ^ 6 := by
        calc Y ^ 4 = Y ^ 4 * 1 := (mul_one _).symm
          _ ≤ Y ^ 4 * Y ^ 2 := 𝒹                   _ (by nlinarith)
          _ = Y ^ 6 := by ring
      have hp_le : p ≤ p ^ 2 := by nlinarith
      calc p * X ≤ p * (16 * Y ^ 4) := 𝒹                   p hX_le_16Y4_nat
        _ ≤ p ^ 2 * (16 * Y ^ 6) := 𝔤              hp_le (𝒹                   16 hY2_le)
        _ = (4 * p * Y ^ 3) ^ 2 := by ring
    have h2 : 𝒯        (p * X) ≤ 4 * p * Y ^ 3 := by
      by_contra hlt
      have hge : 4 * p * Y ^ 3 + 1 ≤ 𝒯        (p * X) := by omega
      have hsq : (4 * p * Y ^ 3 + 1) * (4 * p * Y ^ 3 + 1) ≤ p * X := 𝓘.mp           hge
      nlinarith
    exact_mod_cast h2
  set bad := ((𝓛            (X + 1)).filter (fun q =>
    q.Prime ∧ ∃ d ∈ (p * q - 1).primeFactors, B < d ∧ d * d ∣ p * q - 1)).card
  have hbad := bad_primes_upper p B X hp hB1 hX16
  have hXdivY : (X : ℝ) / (Y : ℝ) ≤ 16 * (Y : ℝ) ^ 3 := by
    rw [div_le_iff₀ hYR_pos]
    nlinarith [hX_lt_16Y4]
  have hY_le_Y3 : (Y : ℝ) ≤ (Y : ℝ) ^ 3 := by
    have hY1R : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_pos
    have hY2R : (1 : ℝ) ≤ (Y : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hbad' : (bad : ℝ) ≤
      8 * (X : ℝ) / ((B : ℝ) * 𝒬        (X : ℝ)) + (20 + 4 * (p : ℝ)) * (Y : ℝ) ^ 3 := by
    linarith
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hB_ge : 64 * (C : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge_nat
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
  have hmain_term : (C : ℝ) * (8 * (X : ℝ) / ((B : ℝ) * 𝒬        (X : ℝ))) * 𝒬        (X : ℝ) ≤
      (1 / 8 : ℝ) * (X : ℝ) := by
    have hsimp : (C : ℝ) * (8 * (X : ℝ) / ((B : ℝ) * 𝒬        (X : ℝ))) * 𝒬        (X : ℝ) =
        (8 * (C : ℝ) / (B : ℝ)) * (X : ℝ) := by
      field_simp [hBpos.ne', hlogX_pos.ne']
    rw [hsimp]
    have hfrac : 8 * (C : ℝ) / (B : ℝ) ≤ 1 / 8 := by
      rw [div_le_iff₀ hBpos]
      linarith
    nlinarith
  have hsqrtY_ge : (M : ℝ) ≤ 𝒱         (Y : ℝ) := by
    rw [𝔦            (by positivity) hYR_pos.le]
    exact_mod_cast hY_ge
  have herr_term : (C : ℝ) * ((20 + 4 * (p : ℝ)) * (Y : ℝ) ^ 3) * 𝒬        (X : ℝ) ≤
      (1 / 8 : ℝ) * (X : ℝ) := by
    have hM_bound : 128 * (C : ℝ) * (20 + 4 * (p : ℝ)) ≤ (M : ℝ) := by exact_mod_cast hM_ge_nat
    have h1 : (C : ℝ) * ((20 + 4 * (p : ℝ)) * (Y : ℝ) ^ 3) * 𝒬        (X : ℝ) ≤
        12 * (C : ℝ) * (20 + 4 * (p : ℝ)) * (Y : ℝ) ^ 3 * 𝒱         (Y : ℝ) := by
      have hpos : 0 ≤ (C : ℝ) * ((20 + 4 * (p : ℝ)) * (Y : ℝ) ^ 3) := by positivity
      have := mul_le_mul_of_nonneg_left hlogX_le hpos
      linarith
    have h2 : 12 * (C : ℝ) * (20 + 4 * (p : ℝ)) * 𝒱         (Y : ℝ) ≤ (1 / 8 : ℝ) * (Y : ℝ) := by
      have hsq : (𝒱         (Y : ℝ)) ^ 2 = (Y : ℝ) := 𝓱            hYR_pos.le
      have hcoeff : 96 * (C : ℝ) * (20 + 4 * (p : ℝ)) ≤ 𝒱         (Y : ℝ) := by linarith
      nlinarith [𝓶                (Y : ℝ)]
    have hY3_nonneg : (0 : ℝ) ≤ (Y : ℝ) ^ 3 := by positivity
    have h3 : 12 * (C : ℝ) * (20 + 4 * (p : ℝ)) * (Y : ℝ) ^ 3 * 𝒱         (Y : ℝ) ≤
        (1 / 8 : ℝ) * (Y : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left h2 hY3_nonneg
      linarith
    linarith
  have hlhs_le : ((C * bad : ℕ) : ℝ) * 𝒬        (X : ℝ) ≤ (1 / 4 : ℝ) * (X : ℝ) := by
    rw [𝓃           ]
    have h1 : (C : ℝ) * (bad : ℝ) * 𝒬        (X : ℝ) ≤
        (C : ℝ) * (8 * (X : ℝ) / ((B : ℝ) * 𝒬        (X : ℝ)) +
          (20 + 4 * (p : ℝ)) * (Y : ℝ) ^ 3) * 𝒬        (X : ℝ) := by
      have := mul_le_mul_of_nonneg_left hbad' hCpos.le
      exact mul_le_mul_of_nonneg_right this hlogX_pos.le
    linarith
  have hX_big : 1024 ≤ X := by
    have hY128 : 128 ≤ Y :=
      calc 128 ≤ 128 ^ 2 := by decide
        _ ≤ M ^ 2 := 𝒶                   hM_128 2
        _ ≤ Y := hY_ge
    calc 1024 ≤ 128 ^ 4 := by decide
      _ ≤ Y ^ 4 := 𝒶                   hY128 4
      _ ≤ X := hY4_le_X_nat
  have hrhs_ge : (3 / 8 : ℝ) * (X : ℝ) ≤ (X.primeCounting : ℝ) * 𝒬        (X : ℝ) :=
    chebyshev_lower X hX_big
  have hstrict : ((C * bad : ℕ) : ℝ) * 𝒬        (X : ℝ) < (X.primeCounting : ℝ) * 𝒬        (X : ℝ) :=
    lt_of_le_of_lt hlhs_le (lt_of_lt_of_le (by linarith : (1 / 4 : ℝ) * (X : ℝ) < (3 / 8 : ℝ) * (X : ℝ)) hrhs_ge)
  have hstrict' : ((C * bad : ℕ) : ℝ) < (X.primeCounting : ℝ) :=
    lt_of_mul_lt_mul_right hstrict hlogX_pos.le
  exact_mod_cast hstrict'

end OEISA298483H2

theorem OMA.solution : OMA.R_oeis_a298483_R1.H2 := by
  intro p hp C hC
  refine ⟨64 * C + 1, ((128 * C * (20 + 4 * p) + 128) ^ 2) ^ 4, fun X hX => ?_⟩
  exact OEISA298483H2.final_bound p C (64 * C + 1) (128 * C * (20 + 4 * p) + 128) X
    hp hC (by omega) (by omega) (by omega) (by omega) hX
