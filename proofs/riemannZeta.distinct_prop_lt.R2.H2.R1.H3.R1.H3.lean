import OMAReductions.R_riemannZeta_distinct_prop_lt_R2_H2_R1_H3_R1
open ArithmeticFunction renaming vonMangoldt_nonneg → 𝒠,vonMangoldt_le_log → 𝒹,vonMangoldt_apply_prime → 𝓈,vonMangoldt_apply_one → 𝓋,vonMangoldt_sum → 𝓾,vonMangoldt_eq_zero_iff → 𝓿,vonMangoldt_apply_pow → 𝔀
open Complex renaming norm_real → 𝒶,norm_exp → 𝓇,reCLM → 𝓩,real_smul → 𝔎,reCLM_apply → 𝔏,re → 𝔐,norm_exp_ofReal_mul_I → 𝔑,ext → 𝔒,exp_add → 𝔓,exp → 𝔔,I → 𝔕
open Finset renaming Ioc → 𝒝,Icc → 𝒞,sum_congr → 𝒤,mem_Icc → 𝒥,mul_sum → 𝒦,sum_le_sum → 𝒧,mem_Ioc → 𝒨,sum_insert → 𝒪,sum_le_sum_of_subset_of_nonneg → 𝒬,abs_sum_le_sum_abs → 𝒲,sum_sub_distrib → 𝒻,sum_add_distrib → 𝓁,sum_filter → 𝓎,mem_filter → 𝓏,disjoint_left → 𝓗,sum_union → 𝓡,mem_union → 𝓢,mem_image → 𝓣,sum_mul → 𝓨,sum_range_succ → 𝓬,Icc_eq_empty → 𝓯,sum_nonneg → 𝓲,sum_image → 𝓸,sum_const → 𝓹,sum_comm → 𝓺,range → 𝔃,sum_subset → 𝔖,sum_product → 𝔗,sum_ite_eq → 𝔘,sum_filter_add_sum_filter_not → 𝔙,sum_eq_zero → 𝔚,sum_div → 𝔛,sum_bij → 𝔜,mem_product → 𝔝,mem_insert → 𝔞,coe_filter → 𝔟,card_image_of_injective → 𝔡,Ioc_subset_Ioc_right → 𝔢,Icc_subset_Icc_right → 𝔣
open Function renaming mem_support → 𝓫
open Nat renaming cast_nonneg → 𝒳,centralBinom → 𝒵,factorial → 𝒼,add_sub_cancel → 𝒽,le_induction → 𝓀,floor_le → 𝓃,cast_ne_zero → 𝓒,cast_pos → 𝓔,le_div_iff_mul_le → 𝓘,Prime → 𝓙,pos_of_ne_zero → 𝓛,eq_zero_or_pos → 𝓜,strong_induction_on → 𝓮,factorial_ne_zero → 𝓰,centralBinom_pos → 𝓱,div_mul_le_self → 𝓷,minFac_prime → 𝔁,div_eq_of_lt → 𝔂,le_floor → 𝔈,cast_sub → 𝔉,cast_pow → 𝔊,two_mul → 𝔋
open Real renaming log → 𝒜,cos → 𝒡,continuous_cos → 𝒢,norm_eq_abs → 𝒣,log_le_sub_one_of_pos → 𝒭,sqrt_nonneg → 𝒯,smoothTransition → 𝒰,log_le_log → 𝒱,mul_self_sqrt → 𝒴,volume_real_Icc_of_le → 𝒷,add_one_le_exp → 𝒸,sqrt_pos → 𝒺,sq_sqrt → 𝒾,abs_cos_le_one → 𝒿,log_pow → 𝓂,log_exp → 𝓄,lt_log_iff_exp_lt → 𝓅,log_le_iff_le_exp → 𝓆,log_nonneg → 𝓉,cos_le_one → 𝓊,log_div → 𝓌,exp_one_lt_d9 → 𝓍,sin → 𝓑,le_log_iff_exp_le → 𝓓,continuousOn_log → 𝓖,abs_sin_le_one → 𝓚,sqrt_le_sqrt → 𝓠,pow_div_factorial_le_exp → 𝓥,one_le_exp → 𝓦,exp_le_exp → 𝓧,exp → 𝓪,log_mul → 𝓭,log_pos → 𝔄,exp_log → 𝔅,cos_neg → 𝔆,cos_add → 𝔇,volume_Ioo → 𝔤,volume_Ioc → 𝔥,sum_le_exp_of_nonneg → 𝔦,sqrt_le_one → 𝔧,sin_neg → 𝔨,rpow_neg → 𝔩,rpow_natCast → 𝔪,hasDerivAt_log → 𝔫,fourier_eq' → 𝔬,fourierInv_eq' → 𝔭,exp_zero → 𝔮,exp_pos → 𝔯,exp_add → 𝔰,div_sqrt → 𝔱,dist_eq → 𝔲,cos_zero → 𝔳,cos_sub → 𝔴,cos_pos_of_mem_Ioo → 𝔵,continuous_sin → 𝔶,abs_cos_sub_cos_le → 𝔷
open Real.smoothTransition renaming nonneg → 𝓐,zero_of_nonpos → 𝓳,one_of_one_le → 𝓴,le_one → 𝓵,continuous → 𝓶
open Set renaming indicator → 𝒩,mem_ofPred_eq → 𝓼,disjoint_left → 𝓽,InjOn → 𝔌


/-!
Ultra-compact 3-for-1 proof of `riemannZeta.distinct_prop_lt.R2.H2.R1.H3.R1.{H1,H2,H3}`:
digamma second moment, discrete-to-continuous Gram reduction, trace and bilinear splitting,
and Montgomery–Taylor window prime-side assembly.
-/

namespace OMA_RZMeanSq

open Real MeasureTheory Complex Filter Topology Set Metric Asymptotics
open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff Convolution FourierTransform

noncomputable section

/- Section 1: Digamma `O(1/|τ|)` Asymptotic, `μ` Bounds, and `∫ μ`, `∫ μ²` -/

lemma sum_vonMangoldt_floor (n : ℕ) :
    ∑ k ∈ 𝒞 1 n, 𝒜 k = ∑ d ∈ 𝒞 1 n, Λ d * ((n / d : ℕ) : ℝ) := by
  have h1 : ∑ k ∈ 𝒞 1 n, 𝒜 k = ∑ k ∈ 𝒞 1 n, ∑ d ∈ k.divisors, Λ d := 𝒤 rfl fun k _ => (𝓾).symm
  rw [h1]
  have h2 : ∀ k ∈ 𝒞 1 n, ∑ d ∈ k.divisors, Λ d =
      ∑ d ∈ 𝒞 1 n, if d ∣ k then Λ d else 0 := fun k hk => by
    have hk0 : k ≠ 0 := by have := (𝒥.mp hk).1; omega
    have hkn : k ≤ n := (𝒥.mp hk).2
    rw [← 𝓎]
    refine 𝒤 ?_ fun _ _ => rfl
    ext d; simp only [Nat.mem_divisors, 𝓏, 𝒥]
    exact ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd (𝓛 hk0), (Nat.le_of_dvd (𝓛 hk0) hd).trans hkn⟩, hd⟩,
      fun ⟨_, hd⟩ => ⟨hd, hk0⟩⟩
  rw [𝒤 rfl h2, 𝓺]
  refine 𝒤 rfl fun d hd => ?_
  have hd_pos : 0 < d := (𝒥.mp hd).1
  rw [← 𝓎, 𝓹, nsmul_eq_mul, mul_comm]
  congr 2
  have hcard : (𝒞 1 n).filter (fun k => d ∣ k) = (𝒞 1 (n / d)).image (fun q => d * q) := by
    ext k; simp only [𝓏, 𝒥, 𝓣]
    constructor
    · rintro ⟨⟨hk1, hkn⟩, q, rfl⟩
      exact ⟨q, ⟨by nlinarith, (𝓘 hd_pos).mpr (by linarith)⟩, rfl⟩
    · rintro ⟨q, ⟨hq1, hqn⟩, rfl⟩
      exact ⟨⟨by nlinarith, by have := (𝓘 hd_pos).mp hqn; linarith⟩, dvd_mul_right d q⟩
  rw [hcard, 𝔡 _ (fun a b h => mul_left_cancel₀ hd_pos.ne' h), Nat.card_Icc]
  simp

lemma chebyshev_psi_le (n : ℕ) : ∑ d ∈ 𝒞 1 n, Λ d ≤ 4 * 𝒜 2 * n := by
  have hl2p : 0 < 𝒜 2 := 𝔄 (by norm_num)
  have hstep : ∀ m : ℕ, ∑ d ∈ 𝒝 m (2 * m), Λ d ≤ 2 * 𝒜 2 * m := fun m => by
    have hlog_cb : 𝒜 (𝒵 m : ℝ) ≤ 2 * 𝒜 2 * m := by
      have hcb_pos : (0 : ℝ) < 𝒵 m := 𝓔.mpr (𝓱 m)
      have hcb_le : (𝒵 m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast Nat.centralBinom_le_four_pow m
      calc 𝒜 (𝒵 m : ℝ) ≤ 𝒜 ((4 : ℝ) ^ m) := 𝒱 hcb_pos hcb_le
        _ = m * 𝒜 ((2 : ℝ) ^ 2) := by rw [𝓂]; norm_num
        _ = 2 * 𝒜 2 * m := by rw [𝓂]; push_cast; ring
    have hfac : ∀ k : ℕ, 𝒜 (𝒼 k : ℝ) = ∑ j ∈ 𝒞 1 k, 𝒜 j := fun k => by
      induction k with
      | zero => simp
      | succ r ih =>
        rw [Nat.factorial_succ, Nat.cast_mul, 𝓭 (𝓒.mpr (Nat.succ_ne_zero r))
          (𝓒.mpr (𝓰 r)), ih,
          show 𝒞 1 (r + 1) = insert (r + 1) (𝒞 1 r) by ext x; simp; omega, 𝒪 (by simp)]
    have hcb_id : 𝒜 (𝒵 m : ℝ) =
        ∑ k ∈ 𝒞 1 (2 * m), 𝒜 k - 2 * ∑ k ∈ 𝒞 1 m, 𝒜 k := by
      have hmul_nat : 𝒵 m * (𝒼 m) ^ 2 = 𝒼 (2 * m) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        rw [𝔋, 𝒽, ← 𝔋] at h
        rw [Nat.centralBinom_eq_two_mul_choose, sq, ← mul_assoc]; exact h
      have hmul : (𝒵 m : ℝ) * (𝒼 m : ℝ) ^ 2 = 𝒼 (2 * m) := by
        exact_mod_cast hmul_nat
      have h1 : 𝒜 (𝒼 (2 * m) : ℝ) = 𝒜 (𝒵 m : ℝ) + 2 * 𝒜 (𝒼 m : ℝ) := by
        rw [← hmul, 𝓭 (𝓒.mpr (𝓱 m).ne')
          (pow_ne_zero 2 (𝓒.mpr (𝓰 m))), 𝓂]; push_cast; ring
      rw [hfac (2 * m), hfac m] at h1; linarith
    have hdiff_eq : 𝒜 (𝒵 m : ℝ) =
        ∑ d ∈ 𝒞 1 (2 * m), Λ d * (((2 * m / d : ℕ) : ℝ) - 2 * ((m / d : ℕ) : ℝ)) := by
      rw [hcb_id, sum_vonMangoldt_floor (2 * m), sum_vonMangoldt_floor m]
      have hsub : ∑ d ∈ 𝒞 1 m, Λ d * ((m / d : ℕ) : ℝ) =
          ∑ d ∈ 𝒞 1 (2 * m), Λ d * ((m / d : ℕ) : ℝ) := by
        refine 𝔖 (𝔣 (by omega)) fun d hd hnd => ?_
        have hdm : m < d := by simp only [𝒥] at hd hnd; omega
        rw [𝔂 hdm]; simp
      rw [hsub, 𝒦, ← 𝒻]
      refine 𝒤 rfl fun d _ => by ring
    have hge : ∑ d ∈ 𝒝 m (2 * m), Λ d ≤ 𝒜 (𝒵 m : ℝ) := by
      rw [hdiff_eq]
      have hsub : 𝒝 m (2 * m) ⊆ 𝒞 1 (2 * m) := fun d hd => by
        simp only [𝒨, 𝒥] at hd ⊢; omega
      calc ∑ d ∈ 𝒝 m (2 * m), Λ d
          = ∑ d ∈ 𝒝 m (2 * m), Λ d * (((2 * m / d : ℕ) : ℝ) - 2 * ((m / d : ℕ) : ℝ)) := by
            refine 𝒤 rfl fun d hd => ?_
            simp only [𝒨] at hd
            have h1 : m / d = 0 := 𝔂 hd.1
            have h2 : 2 * m / d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
            rw [h1, h2]; simp
        _ ≤ ∑ d ∈ 𝒞 1 (2 * m), Λ d * (((2 * m / d : ℕ) : ℝ) - 2 * ((m / d : ℕ) : ℝ)) := by
            refine 𝒬 hsub fun d _ _ => ?_
            refine mul_nonneg 𝒠 ?_
            have hnat : 2 * (m / d) ≤ 2 * m / d := by
              rcases 𝓜 d with rfl | hd0
              · simp
              · rw [𝓘 hd0]; linarith [𝓷 m d]
            have hreal : (2 : ℝ) * ((m / d : ℕ) : ℝ) ≤ ((2 * m / d : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
    exact hge.trans hlog_cb
  induction n using 𝓮 with
  | h n ih =>
    rcases 𝓜 n with rfl | hn
    · simp
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have ihk := ih k (by omega)
        have hsp : 𝒞 1 (2 * k) = 𝒞 1 k ∪ 𝒝 k (2 * k) := by
          ext d; simp only [𝒥, 𝓢, 𝒨]; omega
        have hdj : Disjoint (𝒞 1 k) (𝒝 k (2 * k)) := by
          rw [𝓗]; intro d h1 h2; simp only [𝒥, 𝒨] at h1 h2; omega
        rw [hsp, 𝓡 hdj]
        have h2 := hstep k; push_cast; nlinarith [𝒳 (α := ℝ) k]
      · rcases eq_or_ne k 0 with rfl | hk0
        · simp; linarith
        · have ihk1 := ih (k + 1) (by omega)
          have hsp : 𝒞 1 (2 * k + 1) = 𝒞 1 (k + 1) ∪ 𝒝 (k + 1) (2 * k + 1) := by
            ext d; simp only [𝒥, 𝓢, 𝒨]; omega
          have hdj : Disjoint (𝒞 1 (k + 1)) (𝒝 (k + 1) (2 * k + 1)) := by
            rw [𝓗]; intro d h1 h2; simp only [𝒥, 𝒨] at h1 h2; omega
          have hsub : 𝒝 (k + 1) (2 * k + 1) ⊆ 𝒝 (k + 1) (2 * (k + 1)) := 𝔢 (by omega)
          have h2 := (𝒬 hsub fun _ _ _ => 𝒠).trans (hstep (k + 1))
          rw [hsp, 𝓡 hdj]
          have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [hk1] at ihk1 h2
          have hk1' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (𝓛 hk0)
          have : 6 * 𝒜 2 * ((k : ℝ) + 1) ≤ 4 * 𝒜 2 * (2 * (k : ℝ) + 1) := by nlinarith
          push_cast; linarith

lemma mertens_first {n : ℕ} (hn : 1 ≤ n) :
    |(∑ d ∈ 𝒞 1 n, Λ d / d) - 𝒜 n| ≤ 4 := by
  have hlog_sum : n * 𝒜 n - n ≤ ∑ k ∈ 𝒞 1 n, 𝒜 k ∧
      ∑ k ∈ 𝒞 1 n, 𝒜 k ≤ n * 𝒜 n := by
    constructor
    · have h1 : ∫ t in (1 : ℝ)..(n : ℝ), 𝒜 t ≤ ∑ k ∈ 𝒞 1 n, 𝒜 k := by
        induction n, hn using 𝓀 with
        | base => simp
        | succ r hr ih =>
          have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
          have hi1 : IntervalIntegrable 𝒜 volume (1 : ℝ) (r : ℝ) :=
            (𝓖.mono fun x hx => by rw [uIcc_of_le hr1] at hx; show x ≠ 0; linarith [hx.1]).intervalIntegrable
          have hi2 : IntervalIntegrable 𝒜 volume (r : ℝ) ((r : ℝ) + 1) :=
            (𝓖.mono fun x hx => by rw [uIcc_of_le (by linarith)] at hx; show x ≠ 0; linarith [hx.1]).intervalIntegrable
          rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
            show 𝒞 1 (r + 1) = insert (r + 1) (𝒞 1 r) by ext x; simp; omega, 𝒪 (by simp)]
          have htop : ∫ t in (r : ℝ)..((r : ℝ) + 1), 𝒜 t ≤ 𝒜 ((r : ℝ) + 1) := by
            have h := intervalIntegral.integral_mono_on (μ := volume) (a := (r : ℝ)) (b := (r : ℝ) + 1) (by linarith)
              hi2 intervalIntegrable_const fun x hx => 𝒱 (by linarith [hx.1]) hx.2
            simpa only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] using h
          push_cast; linarith
      have hint_val : ∫ t in (1 : ℝ)..(n : ℝ), 𝒜 t = n * 𝒜 n - n + 1 := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        let F : ℝ → ℝ := fun t => t * 𝒜 t - t
        have hF : ∀ t ∈ uIcc (1 : ℝ) n, HasDerivAt F (𝒜 t) t := fun t ht => by
          rw [uIcc_of_le hn1] at ht
          have htp : 0 < t := by linarith [ht.1]
          exact (((hasDerivAt_id t).mul (𝔫 htp.ne')).sub (hasDerivAt_id t)).congr_deriv (by simp only [id, one_mul]; rw [mul_inv_cancel₀ htp.ne']; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          (𝓖.mono fun x hx => by rw [uIcc_of_le hn1] at hx; show x ≠ 0; linarith [hx.1]).intervalIntegrable]
        simp [F]
      linarith
    · calc ∑ k ∈ 𝒞 1 n, 𝒜 k ≤ ∑ _k ∈ 𝒞 1 n, 𝒜 n := 𝒧 fun k hk => 𝒱 (𝓔.mpr (𝒥.mp hk).1)
              (Nat.cast_le.mpr (𝒥.mp hk).2)
        _ = n * 𝒜 n := by simp
  have hfl : ∀ d ∈ 𝒞 1 n, (n : ℝ) / d - 1 ≤ ((n / d : ℕ) : ℝ) ∧ ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := fun d hd => by
    have hd_pos : 0 < d := (𝒥.mp hd).1
    have h1 : (n / d : ℕ) * d ≤ n := 𝓷 n d
    have h2 : n < ((n / d : ℕ) + 1) * d := by linarith [Nat.div_add_mod n d, Nat.mod_lt n hd_pos]
    constructor
    · rw [sub_le_iff_le_add, div_le_iff₀ (𝓔.mpr hd_pos)]; exact_mod_cast h2.le
    · rw [le_div_iff₀ (𝓔.mpr hd_pos)]; exact_mod_cast h1
  have hlo : (n : ℝ) * (∑ d ∈ 𝒞 1 n, Λ d / d) - ∑ d ∈ 𝒞 1 n, Λ d ≤ ∑ k ∈ 𝒞 1 n, 𝒜 k := by
    rw [sum_vonMangoldt_floor, 𝒦, ← 𝒻]
    refine 𝒧 fun d hd => ?_
    have h := (hfl d hd).1
    have hΛ := 𝒠 (n := d)
    calc (n : ℝ) * (Λ d / d) - Λ d = Λ d * ((n : ℝ) / d - 1) := by ring
      _ ≤ Λ d * ((n / d : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h hΛ
  have hhi : ∑ k ∈ 𝒞 1 n, 𝒜 k ≤ (n : ℝ) * (∑ d ∈ 𝒞 1 n, Λ d / d) := by
    rw [sum_vonMangoldt_floor, 𝒦]
    refine 𝒧 fun d hd => ?_
    have h := (hfl d hd).2
    have hΛ := 𝒠 (n := d)
    calc Λ d * ((n / d : ℕ) : ℝ) ≤ Λ d * ((n : ℝ) / d) := mul_le_mul_of_nonneg_left h hΛ
      _ = (n : ℝ) * (Λ d / d) := by ring
  have hnp : (0 : ℝ) < n := 𝓔.mpr hn
  have hpsi := chebyshev_psi_le n
  have hlog2 : 𝒜 2 ≤ 1 := by have := 𝒭 (by norm_num : (0 : ℝ) < 2); linarith
  rw [abs_le]; constructor
  · nlinarith [hlog_sum.1, hhi]
  · nlinarith [hlog_sum.2, hlo, hpsi]

def PX (X τ : ℝ) : ℝ :=
  -(1 / π) * ∑ n ∈ 𝒝 0 ⌊X⌋₊, Λ n / √n * 𝒡 (τ * 𝒜 n)

lemma sum_vonMangoldt_div_sqrt_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ 𝒝 0 ⌊X⌋₊, Λ n / √n ≤ 16 * √X := by
  set N := ⌊X⌋₊
  have hN_le : (N : ℝ) ≤ X := 𝓃 (by linarith)
  have hstep : ∀ M : ℕ, ∑ n ∈ 𝒞 1 M, Λ n / √n ≤ 16 * √M := fun M => by
    induction M using 𝓮 with
    | h M ih =>
      rcases 𝓜 M with rfl | hM
      · simp
      · let k := M / 2
        have hsp : 𝒞 1 M = 𝒞 1 k ∪ 𝒝 k M := by
          ext d; simp only [𝒥, 𝓢, 𝒨]; omega
        have hdj : Disjoint (𝒞 1 k) (𝒝 k M) := by
          rw [𝓗]; intro d h1 h2; simp only [𝒥, 𝒨] at h1 h2; omega
        rw [hsp, 𝓡 hdj]
        have hih := ih k (Nat.div_lt_self hM (by norm_num))
        have hk_le : (k : ℝ) ≤ (M : ℝ) / 2 := by
          have : 2 * k ≤ M := Nat.mul_div_le M 2
          have : (2 * k : ℝ) ≤ M := by exact_mod_cast this
          linarith
        have hsqrt_k : √(k : ℝ) ≤ √(M : ℝ) / √2 := by
          rw [← sqrt_div (𝒳 M)]; exact sqrt_le_sqrt hk_le
        have htop : ∑ n ∈ 𝒝 k M, Λ n / √n ≤ 4 * √2 * 𝒜 2 * √M := by
          have hden : ∀ n ∈ 𝒝 k M, √(M : ℝ) / √2 ≤ √(n : ℝ) := fun n hn => by
            rw [← sqrt_div (𝒳 M)]
            refine sqrt_le_sqrt ?_
            have : M < 2 * n := by have := (𝒨.mp hn).1; omega
            have : (M : ℝ) ≤ 2 * n := by exact_mod_cast this.le
            linarith
          calc ∑ n ∈ 𝒝 k M, Λ n / √n
              ≤ ∑ n ∈ 𝒝 k M, Λ n / (√(M : ℝ) / √2) := 𝒧 fun n hn => div_le_div_of_nonneg_left 𝒠
                  (by positivity) (hden n hn)
            _ = (∑ n ∈ 𝒝 k M, Λ n) / (√(M : ℝ) / √2) := (𝔛 _ _ _).symm
            _ ≤ (∑ n ∈ 𝒞 1 M, Λ n) / (√(M : ℝ) / √2) :=
                div_le_div_of_nonneg_right (𝒬
                  (fun d hd => by simp only [𝒨, 𝒥] at hd ⊢; omega)
                  fun _ _ _ => 𝒠) (by positivity)
            _ ≤ (4 * 𝒜 2 * M) / (√(M : ℝ) / √2) :=
                div_le_div_of_nonneg_right (chebyshev_psi_le M) (by positivity)
            _ = 4 * √2 * 𝒜 2 * ((M : ℝ) / √(M : ℝ)) := by rw [div_div_eq_mul_div]; ring
            _ = 4 * √2 * 𝒜 2 * √M := by rw [𝔱]
        have hs2_gt : (1.4 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
        have hs2_lt : √2 < 1.5 := by rw [sqrt_lt' (by norm_num)]; norm_num
        have hl2 : 𝒜 2 ≤ 0.7 := by
          have h2 : (2 : ℝ) ≤ 𝓪 0.7 := by
            have := 𝔦 (by norm_num : (0 : ℝ) ≤ 0.7) 4
            norm_num [𝓬, 𝒼] at this; linarith
          exact (𝓆 (by norm_num)).mpr h2
        have hcoef : 16 / √2 + 4 * √2 * 𝒜 2 ≤ 16 := by
          have h1 : 16 / √2 ≤ 16 / 1.4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs2_gt.le
          nlinarith [𝔄 (by norm_num : (1 : ℝ) < 2)]
        have h16k : 16 * √(k : ℝ) ≤ (16 / √2) * √M := by
          calc 16 * √(k : ℝ) ≤ 16 * (√(M : ℝ) / √2) := mul_le_mul_of_nonneg_left hsqrt_k (by norm_num)
            _ = (16 / √2) * √M := by ring
        have hcomb : 16 * √(k : ℝ) + 4 * √2 * 𝒜 2 * √M ≤ (16 / √2 + 4 * √2 * 𝒜 2) * √M := by
          linarith
        nlinarith [sqrt_nonneg (M : ℝ)]
  have heq : 𝒝 0 N = 𝒞 1 N := by ext n; simp; omega
  rw [heq]
  exact (hstep N).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hN_le) (by norm_num))

lemma abs_PX_le {X : ℝ} (hX : 1 ≤ X) (τ : ℝ) : |PX X τ| ≤ 6 * √X := by
  unfold PX
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
  calc 1 / π * |∑ n ∈ 𝒝 0 ⌊X⌋₊, Λ n / √n * 𝒡 (τ * 𝒜 n)|
      ≤ 1 / π * ∑ n ∈ 𝒝 0 ⌊X⌋₊, |Λ n / √n * 𝒡 (τ * 𝒜 n)| :=
        mul_le_mul_of_nonneg_left (𝒲 _ _) (by positivity)
    _ ≤ 1 / π * ∑ n ∈ 𝒝 0 ⌊X⌋₊, Λ n / √n := by
        refine mul_le_mul_of_nonneg_left (𝒧 fun n _ => ?_) (by positivity)
        rw [abs_mul, abs_of_nonneg (div_nonneg 𝒠 (sqrt_nonneg _))]
        exact mul_le_of_le_one_right (div_nonneg 𝒠 (sqrt_nonneg _)) (abs_cos_le_one _)
    _ ≤ 1 / π * (16 * √X) := mul_le_mul_of_nonneg_left (sum_vonMangoldt_div_sqrt_le hX) (by positivity)
    _ ≤ 6 * √X := by
        rw [one_div_mul_eq_div, div_le_iff₀ pi_pos]; nlinarith [pi_gt_three, sqrt_nonneg X]

lemma continuous_PX (X : ℝ) : Continuous (PX X) := by
  unfold PX; fun_prop

structure Adm (v : ℝ → ℝ) (L c : ℝ) : Prop where
  hL8 : 8 ≤ L
  hc4 : 4 ≤ c
  even : ∀ u, v (-u) = v u
  nonneg : ∀ u, 0 ≤ v u
  le_one : ∀ u, v u ≤ 1
  smooth : ContDiff ℝ 2 v
  supp : ∀ u, L / 2 ≤ |u| → v u = 0
  dv1 : ∫ u, |deriv v u| ≤ 2
  dv2 : ∫ u, |deriv (fun u => v u ^ 2) u| ≤ 2
  ddv1 : ∫ u, |deriv (deriv v) u| ≤ c
  ddv2 : ∫ u, |deriv (deriv (fun u => v u ^ 2)) u| ≤ c

def Phi (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  (∫ u : ℝ, ((v u ^ 2 : ℝ) : ℂ) * cexp (I * r * u)).re

def psiEnv (L c r : ℝ) : ℝ :=
  if |r| ≤ 2 / L then L else if |r| ≤ c / 2 then 2 / |r| else c / r ^ 2

lemma psiEnv_even (L c r : ℝ) : psiEnv L c (-r) = psiEnv L c r := by
  simp only [psiEnv, abs_neg, neg_sq]

lemma psiEnv_nonneg {L c : ℝ} (hL : 0 < L) (hc : 0 < c) (r : ℝ) : 0 ≤ psiEnv L c r := by
  unfold psiEnv; split_ifs <;> positivity

lemma psiEnv_le_L {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) (r : ℝ) : psiEnv L c r ≤ L := by
  unfold psiEnv
  split_ifs with h1 h2
  · exact le_rfl
  · push Not at h1
    rw [div_le_iff₀ (by linarith [show (0 : ℝ) < 2 / L by positivity])]
    have h1' : 2 < |r| * L := (div_lt_iff₀ (by linarith : (0 : ℝ) < L)).mp h1
    linarith
  · push Not at h1 h2
    have h2' : 2 ≤ |r| := by linarith
    have hr2 : c ^ 2 / 4 ≤ r ^ 2 := by rw [← sq_abs r]; nlinarith
    calc c / r ^ 2 ≤ c / (c ^ 2 / 4) := div_le_div_of_nonneg_left (by linarith) (by positivity) hr2
      _ = 4 / c := by field_simp [show c ≠ 0 by linarith]
      _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      _ ≤ L := by linarith

lemma psiEnv_le_two_div {L c : ℝ} (hL : 8 ≤ L) (_hc : 4 ≤ c) {r : ℝ} (hr : r ≠ 0) :
    psiEnv L c r ≤ 2 / |r| := by
  have hab : 0 < |r| := abs_pos.mpr hr
  unfold psiEnv
  split_ifs with h1 h2
  · rw [le_div_iff₀ hab]; have := (le_div_iff₀ (by linarith : (0 : ℝ) < L)).mp h1; linarith
  · exact le_rfl
  · push Not at h2
    rw [div_le_div_iff₀ (by positivity) hab, ← sq_abs r]; nlinarith

lemma psiEnv_le_c_div {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) {r : ℝ} (hr : r ≠ 0) :
    psiEnv L c r ≤ c / r ^ 2 := by
  have hab : 0 < |r| := abs_pos.mpr hr
  unfold psiEnv
  split_ifs with h1 h2
  · rw [le_div_iff₀ (by positivity), ← sq_abs r]
    have h1' : |r| ≤ 2 / L := h1
    have hsq : |r| ^ 2 ≤ (2 / L) ^ 2 := pow_le_pow_left₀ hab.le h1' 2
    have : L * (2 / L) ^ 2 = 4 / L := by field_simp [show L ≠ 0 by linarith]; ring
    have h4L : 4 / L ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  · rw [div_le_div_iff₀ hab (by positivity), ← sq_abs r]; nlinarith
  · exact le_rfl

lemma continuous_psiEnv {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) : Continuous (psiEnv L c) := by
  have hbr : 2 / L ≤ c / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h2L : (0 : ℝ) < 2 / L := by positivity
  have hcl_le : ∀ t : ℝ, closure {r : ℝ | |r| ≤ t} = {r : ℝ | |r| ≤ t} := fun t =>
    (isClosed_le continuous_abs continuous_const).closure_eq
  have hcl_gt : ∀ t : ℝ, closure {r : ℝ | ¬ |r| ≤ t} ⊆ {r : ℝ | t ≤ |r|} := fun t =>
    closure_minimal (fun r hr => le_of_not_ge hr) (isClosed_le continuous_const continuous_abs)
  have hnot_int : ∀ t r : ℝ, r ∉ interior {a : ℝ | |a| ≤ t} → t ≤ |r| := fun t r hr => by
    have hmem : r ∈ closure {a : ℝ | |a| ≤ t}ᶜ := by rwa [closure_compl]
    exact hcl_gt t hmem
  let g2 : ℝ → ℝ := fun r => if |r| ≤ c / 2 then 2 / |r| else c / r ^ 2
  have hg2_cont : ContinuousOn g2 {r : ℝ | 2 / L ≤ |r|} := by
    refine ContinuousOn.if (fun r hr => ?_) ?_ ?_
    · have h1 : |r| ≤ c / 2 := by have := hr.2.1; rwa [hcl_le] at this
      have h2 : c / 2 ≤ |r| := hnot_int (c / 2) r hr.2.2
      have hfr : |r| = c / 2 := le_antisymm h1 h2
      rw [hfr, ← sq_abs r, hfr]; field_simp [show c ≠ 0 by linarith]
    · exact continuousOn_const.div continuous_abs.continuousOn fun r hr => by
        have h' : 2 / L ≤ |r| := hr.1; linarith
    · exact continuousOn_const.div (continuous_pow 2).continuousOn fun r hr => by
        have h' : 2 / L ≤ |r| := hr.1
        exact pow_ne_zero 2 (abs_ne_zero.mp (by linarith))
  refine continuousOn_univ.mp (ContinuousOn.if (fun r hr => ?_) continuousOn_const ?_)
  · have h1 : |r| ≤ 2 / L := by have := hr.2.1; rwa [hcl_le] at this
    have h2 : 2 / L ≤ |r| := hnot_int (2 / L) r hr.2.2
    have hfr : |r| = 2 / L := le_antisymm h1 h2
    rw [if_pos (by linarith), hfr]; field_simp [show L ≠ 0 by linarith]
  · exact hg2_cont.mono fun r hr => hcl_gt (2 / L) hr.2

lemma integrable_psiEnv {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) : Integrable (psiEnv L c) := by
  refine (integrable_inv_one_add_sq.const_mul (2 * (L + c))).mono' (continuous_psiEnv hL hc).aestronglyMeasurable
    (Eventually.of_forall fun r => ?_)
  rw [𝒣, abs_of_nonneg (psiEnv_nonneg (by linarith) (by linarith) r)]
  by_cases hr : |r| ≤ 1
  · have h1 : (1 / 2 : ℝ) ≤ (1 + r ^ 2)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) (by positivity), ← sq_abs r]
      nlinarith [abs_nonneg r]
    have h2 : psiEnv L c r ≤ L := psiEnv_le_L hL hc r
    nlinarith
  · push Not at hr
    have hne : r ≠ 0 := abs_ne_zero.mp (by linarith)
    have h1 := psiEnv_le_c_div hL hc hne
    have h2 : 1 + r ^ 2 ≤ 2 * r ^ 2 := by rw [← sq_abs r]; nlinarith
    have h3 : c / r ^ 2 ≤ 2 * c * (1 + r ^ 2)⁻¹ := by
      rw [div_eq_mul_inv, inv_eq_one_div, inv_eq_one_div,
        show 2 * c * (1 / (1 + r ^ 2)) = c * (2 / (1 + r ^ 2)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    nlinarith [show (0 : ℝ) ≤ (1 + r ^ 2)⁻¹ by positivity]

lemma int_psiEnv_Ioi {L c a : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) (ha : 0 ≤ a) :
    ∫ r in Ioi a, psiEnv L c r ≤
      if a ≤ 2 / L then 4 + 2 * 𝒜 (c * L / 4)
      else if a ≤ c / 2 then 2 + 2 * 𝒜 (c / (2 * a))
      else c / a := by
  have hbr : 2 / L ≤ c / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hi_tail : ∀ b : ℝ, c / 2 ≤ b → ∫ r in Ioi b, psiEnv L c r = c / b := fun b hb => by
    have hbp : 0 < b := by linarith
    have heq : EqOn (psiEnv L c) (fun r : ℝ => c * r ^ (-2 : ℝ)) (Ioi b) := fun r hr => by
      dsimp only
      have hrb : b < r := hr
      have hrp : 0 < r := lt_trans hbp hrb
      have hr1 : ¬ |r| ≤ 2 / L := by rw [abs_of_pos hrp]; linarith
      have hr2 : ¬ |r| ≤ c / 2 := by rw [abs_of_pos hrp]; linarith
      rw [psiEnv, if_neg hr1, if_neg hr2, rpow_neg hrp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        rpow_natCast, div_eq_mul_inv]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hbp]
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]; ring
  have hi_mid : ∀ x y : ℝ, 2 / L ≤ x → x ≤ y → y ≤ c / 2 →
      ∫ r in Ioc x y, psiEnv L c r = 2 * 𝒜 (y / x) := fun x y hx hxy hy => by
    have hxp : 0 < x := lt_of_lt_of_le (by positivity) hx
    have hyp : 0 < y := lt_of_lt_of_le hxp hxy
    have heq : EqOn (psiEnv L c) (fun r : ℝ => 2 * r⁻¹) (Ioc x y) := fun r hr => by
      dsimp only
      have hrp : 0 < r := lt_trans hxp hr.1
      have hr1 : ¬ |r| ≤ 2 / L := by rw [abs_of_pos hrp]; linarith [hr.1]
      have hr2 : |r| ≤ c / 2 := by rw [abs_of_pos hrp]; exact hr.2.trans hy
      rw [psiEnv, if_neg hr1, if_pos hr2, abs_of_pos hrp, div_eq_mul_inv]
    rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le hxy,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hxp hyp]
  have hi_lo : ∀ x : ℝ, 0 ≤ x → x ≤ 2 / L → ∫ r in Ioc x (2 / L), psiEnv L c r ≤ 2 := fun x hx hx2 => by
    have heq : EqOn (psiEnv L c) (fun _ : ℝ => L) (Ioc x (2 / L)) := fun r hr => by
      dsimp only
      have hrp : 0 < r := lt_of_le_of_lt hx hr.1
      have hr1 : |r| ≤ 2 / L := by rw [abs_of_pos hrp]; exact hr.2
      rw [psiEnv, if_pos hr1]
    rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le hx2,
      intervalIntegral.integral_const, smul_eq_mul]
    have : (2 / L - x) * L = 2 - x * L := by field_simp [show L ≠ 0 by linarith]
    nlinarith
  have hint := integrable_psiEnv hL hc
  split_ifs with h1 h2
  · have hsp1 : Ioi a = Ioc a (2 / L) ∪ Ioi (2 / L) := (Ioc_union_Ioi_eq_Ioi h1).symm
    have hsp2 : Ioi (2 / L) = Ioc (2 / L) (c / 2) ∪ Ioi (c / 2) := (Ioc_union_Ioi_eq_Ioi hbr).symm
    rw [hsp1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn hint.integrableOn,
      hsp2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn hint.integrableOn,
      hi_mid (2 / L) (c / 2) le_rfl hbr le_rfl, hi_tail (c / 2) le_rfl]
    have hct : c / (c / 2) = 2 := by field_simp [show c ≠ 0 by linarith]
    have hrat : (c / 2) / (2 / L) = c * L / 4 := by field_simp [show L ≠ 0 by linarith]; ring
    rw [hct, hrat]; linarith [hi_lo a ha h1]
  · push Not at h1
    have hsp : Ioi a = Ioc a (c / 2) ∪ Ioi (c / 2) := (Ioc_union_Ioi_eq_Ioi h2).symm
    rw [hsp, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn hint.integrableOn,
      hi_mid a (c / 2) h1.le h2 le_rfl, hi_tail (c / 2) le_rfl]
    have hct : c / (c / 2) = 2 := by field_simp [show c ≠ 0 by linarith]
    have hrat : (c / 2) / a = c / (2 * a) := by ring
    rw [hct, hrat]; linarith
  · push Not at h2
    rw [hi_tail a h2.le]

lemma int_psiEnv_le {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) :
    ∫ r : ℝ, psiEnv L c r ≤ 8 + 4 * 𝒜 (c * L) := by
  have hint := integrable_psiEnv hL hc
  have heven : ∫ r in Iic (0 : ℝ), psiEnv L c r = ∫ r in Ioi (0 : ℝ), psiEnv L c r := by
    have h1 := integral_comp_neg_Ioi (f := psiEnv L c) (0 : ℝ)
    simp only [neg_zero, psiEnv_even] at h1
    exact h1.symm
  have hsp : ∫ r : ℝ, psiEnv L c r = (∫ r in Iic (0 : ℝ), psiEnv L c r) + ∫ r in Ioi (0 : ℝ), psiEnv L c r := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn]
  rw [hsp, heven]
  have h0 := int_psiEnv_Ioi hL hc le_rfl
  rw [if_pos (by positivity)] at h0
  have hlog : 𝒜 (c * L / 4) ≤ 𝒜 (c * L) := 𝒱 (by positivity) (by linarith [show (0 : ℝ) < c * L by positivity])
  linarith

lemma int_abs_mul_psiEnv_sq_le {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) :
    Integrable (fun r : ℝ => |r| * psiEnv L c r ^ 2) ∧
    ∫ r : ℝ, |r| * psiEnv L c r ^ 2 ≤ 16 + 8 * 𝒜 (c * L) := by
  have hint : Integrable (fun r : ℝ => |r| * psiEnv L c r ^ 2) := by
    refine ((integrable_psiEnv hL hc).const_mul 2).mono'
      (continuous_abs.mul ((continuous_psiEnv hL hc).pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun r => ?_)
    rw [𝒣, abs_of_nonneg (mul_nonneg (abs_nonneg r) (sq_nonneg _))]
    by_cases hr : r = 0
    · subst hr; simp; exact psiEnv_nonneg (by linarith) (by linarith) 0
    · have h1 := psiEnv_le_two_div hL hc hr
      have h2 : |r| * psiEnv L c r ≤ 2 := by rwa [le_div_iff₀ (abs_pos.mpr hr), mul_comm] at h1
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (psiEnv_nonneg (by linarith) (by linarith) r)
  refine ⟨hint, ?_⟩
  have hle : ∫ r : ℝ, |r| * psiEnv L c r ^ 2 ≤ 2 * ∫ r : ℝ, psiEnv L c r := by
    rw [← integral_const_mul]
    refine integral_mono hint ((integrable_psiEnv hL hc).const_mul 2) fun r => ?_
    by_cases hr : r = 0
    · subst hr; simp; exact psiEnv_nonneg (by linarith) (by linarith) 0
    · have h1 := psiEnv_le_two_div hL hc hr
      have h2 : |r| * psiEnv L c r ≤ 2 := by rwa [le_div_iff₀ (abs_pos.mpr hr), mul_comm] at h1
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (psiEnv_nonneg (by linarith) (by linarith) r)
  linarith [int_psiEnv_le hL hc]

lemma wHat_im_zero {w : ℝ → ℝ} (heven : ∀ u, w (-u) = w u) (r : ℝ) :
    (∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)).im = 0 := by
  have hconj : conj (∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)) = ∫ u : ℝ, (w u : ℂ) * cexp (I * r * u) := by
    rw [← integral_conj, ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [heven, map_mul, conj_ofReal, ← exp_conj, map_neg, conj_I, ofReal_neg]
    congr 2; ring
  exact conj_eq_iff_im.mp hconj

lemma wHat_eq_complex {w : ℝ → ℝ} (heven : ∀ u, w (-u) = w u) (r : ℝ) :
    (((∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)).re : ℝ) : ℂ) =
      ∫ u : ℝ, (w u : ℂ) * cexp (I * r * u) := by
  apply 𝔒
  · simp
  · simp [wHat_im_zero heven r]

lemma wHat_decay_le {w : ℝ → ℝ} {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c)
    (heven : ∀ u, w (-u) = w u) (hnn : ∀ u, 0 ≤ w u) (hle : ∀ u, w u ≤ 1)
    (hsm : ContDiff ℝ 2 w) (hsupp : ∀ u, L / 2 ≤ |u| → w u = 0)
    (hd1 : ∫ u, |deriv w u| ≤ 2) (hd2 : ∫ u, |deriv (deriv w) u| ≤ c) (r : ℝ) :
    |(∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)).re| ≤ psiEnv L c r := by
  have hcs : HasCompactSupport w := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(L / 2)) (b := L / 2)) fun u hu => ?_
    apply hsupp u
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with h | h
    · linarith [neg_le_abs u]
    · linarith [le_abs_self u]
  have hw_eq : |(∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)).re| = ‖∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)‖ := by
    calc |(∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)).re|
        = ‖(((∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)).re : ℝ) : ℂ)‖ := by rw [𝒶, 𝒣]
      _ = ‖∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)‖ := by rw [wHat_eq_complex heven r]
  rw [hw_eq]
  have hibp : ∀ (g : ℝ → ℝ), ContDiff ℝ 1 g → HasCompactSupport g →
      I * (r : ℂ) * ∫ u : ℝ, (g u : ℂ) * cexp (I * r * u) = -∫ u : ℝ, ((deriv g u : ℝ) : ℂ) * cexp (I * r * u) := fun g hg hgs => by
    obtain ⟨R, hR⟩ := hgs.isCompact.isBounded.subset_closedBall (0 : ℝ)
    have hF : ∀ u : ℝ, HasDerivAt (fun x : ℝ => (g x : ℂ) * cexp (I * r * x))
        (((deriv g u : ℝ) : ℂ) * cexp (I * r * u) + I * r * ((g u : ℂ) * cexp (I * r * u))) u := fun u => by
      have h1 : HasDerivAt (fun x : ℝ => (g x : ℂ)) ((deriv g u : ℝ) : ℂ) u :=
        ((hg.differentiable (by decide) u).hasDerivAt).ofReal_comp
      have h2 : HasDerivAt (fun x : ℝ => cexp (I * r * x)) (cexp (I * r * u) * (I * r)) u := by
        have ha : HasDerivAt (fun x : ℝ => I * (r : ℂ) * (x : ℂ)) (I * r) u := by
          simpa using (ofRealCLM.hasDerivAt (x := u)).const_mul (I * (r : ℂ))
        exact ha.cexp
      exact (h1.mul h2).congr_deriv (by ring)
    have hi1 : Integrable (fun u : ℝ => ((deriv g u : ℝ) : ℂ) * cexp (I * r * u)) :=
      ((continuous_ofReal.comp (hg.continuous_deriv (by decide))).mul (by fun_prop)).integrable_of_hasCompactSupport
        ((hgs.deriv.comp_left ofReal_zero).mul_right)
    have hi2 : Integrable (fun u : ℝ => I * (r : ℂ) * ((g u : ℂ) * cexp (I * r * u))) :=
      (((continuous_ofReal.comp hg.continuous).mul (by fun_prop)).integrable_of_hasCompactSupport
        ((hgs.comp_left ofReal_zero).mul_right)).const_mul _
    have hzero : ∫ u : ℝ, (((deriv g u : ℝ) : ℂ) * cexp (I * r * u) + I * r * ((g u : ℂ) * cexp (I * r * u))) = 0 := by
      have htop : Tendsto (fun x : ℝ => (g x : ℂ) * cexp (I * r * x)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_gt_atTop R] with x hx
          have hgx : g x = 0 := by
            by_contra hne; have hm := hR (subset_tsupport g (𝓫.mpr hne))
            rw [mem_closedBall, dist_zero_right, 𝒣] at hm; linarith [le_abs_self x]
          simp [hgx])
      have hbot : Tendsto (fun x : ℝ => (g x : ℂ) * cexp (I * r * x)) atBot (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_lt_atBot (-R)] with x hx
          have hgx : g x = 0 := by
            by_contra hne; have hm := hR (subset_tsupport g (𝓫.mpr hne))
            rw [mem_closedBall, dist_zero_right, 𝒣] at hm; linarith [neg_le_abs x]
          simp [hgx])
      simpa using integral_of_hasDerivAt_of_tendsto hF (hi1.add hi2) hbot htop
    rw [integral_add hi1 hi2, integral_const_mul] at hzero
    linear_combination hzero
  have hbd0 : ‖∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)‖ ≤ L := by
    have hind : (fun u : ℝ => ‖(w u : ℂ) * cexp (I * r * u)‖) = fun u => w u := by
      ext u; rw [norm_mul, 𝒶, 𝒣, abs_of_nonneg (hnn u), 𝓇]
      simp
    calc ‖∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)‖
        ≤ ∫ u : ℝ, ‖(w u : ℂ) * cexp (I * r * u)‖ := norm_integral_le_integral_norm _
      _ = ∫ u : ℝ, w u := by rw [hind]
      _ = ∫ u in Icc (-(L / 2)) (L / 2), w u := by
          rw [← integral_indicator measurableSet_Icc]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          by_cases hu : u ∈ Icc (-(L / 2)) (L / 2)
          · simp [hu]
          · simp only [indicator_of_notMem hu]
            apply hsupp u
            rw [mem_Icc, not_and_or, not_le, not_le] at hu
            rcases hu with h | h
            · linarith [neg_le_abs u]
            · linarith [le_abs_self u]
      _ ≤ ∫ _u in Icc (-(L / 2)) (L / 2), (1 : ℝ) :=
          setIntegral_mono_on (hsm.continuous.integrable_of_hasCompactSupport hcs).integrableOn
            (integrableOn_const (by simp)) measurableSet_Icc fun u _ => hle u
      _ = L := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_const, smul_eq_mul]; ring
  have hbd1 : |r| * ‖∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)‖ ≤ 2 := by
    have h1 := congrArg norm (hibp w (hsm.of_le (by norm_num)) hcs)
    simp only [norm_mul, norm_I, one_mul, 𝒶, 𝒣, norm_neg] at h1
    rw [h1]
    calc ‖∫ u : ℝ, ((deriv w u : ℝ) : ℂ) * cexp (I * r * u)‖
        ≤ ∫ u : ℝ, ‖((deriv w u : ℝ) : ℂ) * cexp (I * r * u)‖ := norm_integral_le_integral_norm _
      _ = ∫ u : ℝ, |deriv w u| := by
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          dsimp only; rw [norm_mul, 𝒶, 𝒣, 𝓇]; simp
      _ ≤ 2 := hd1
  have hbd2 : r ^ 2 * ‖∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)‖ ≤ c := by
    have hdw1 : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ∞) + 1) w by exact_mod_cast hsm)).2.2
    have h1 := hibp w (hsm.of_le (by norm_num)) hcs
    have h2 := hibp (deriv w) hdw1 hcs.deriv
    have hcomb : (I * (r : ℂ)) ^ 2 * ∫ u : ℝ, (w u : ℂ) * cexp (I * r * u) =
        ∫ u : ℝ, ((deriv (deriv w) u : ℝ) : ℂ) * cexp (I * r * u) := by
      rw [sq, mul_assoc, h1, mul_neg, h2, neg_neg]
    have hn := congrArg norm hcomb
    simp only [norm_mul, norm_pow, norm_I, one_mul, 𝒶, 𝒣, sq_abs] at hn
    rw [hn]
    calc ‖∫ u : ℝ, ((deriv (deriv w) u : ℝ) : ℂ) * cexp (I * r * u)‖
        ≤ ∫ u : ℝ, ‖((deriv (deriv w) u : ℝ) : ℂ) * cexp (I * r * u)‖ := norm_integral_le_integral_norm _
      _ = ∫ u : ℝ, |deriv (deriv w) u| := by
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          dsimp only; rw [norm_mul, 𝒶, 𝒣, 𝓇]; simp
      _ ≤ c := hd2
  unfold psiEnv
  split_ifs with h1 h2
  · exact hbd0
  · push Not at h1
    rw [le_div_iff₀ (by linarith [show (0 : ℝ) < 2 / L by positivity]), mul_comm]
    exact hbd1
  · push Not at h1 h2
    have hrp : 0 < |r| := by linarith [show (0 : ℝ) < c / 2 by positivity]
    rw [le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hrp)), mul_comm]
    exact hbd2

lemma Adm.Phi_le {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) (r : ℝ) : |Phi v r| ≤ psiEnv L c r :=
  wHat_decay_le hv.hL8 hv.hc4 (fun u => by simp [hv.even u]) (fun u => sq_nonneg _)
    (fun u => by nlinarith [hv.nonneg u, hv.le_one u]) (hv.smooth.pow 2)
    (fun u hu => by simp [hv.supp u hu]) hv.dv2 hv.ddv2 r

lemma Adm.Phi_even {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) (r : ℝ) : Phi v (-r) = Phi v r := by
  unfold Phi; rw [← integral_neg_eq_self]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [hv.even, ofReal_neg]; congr 2; ring

lemma Adm.hasCompactSupport {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) : HasCompactSupport v := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(L / 2)) (b := L / 2)) fun u hu => ?_
  apply hv.supp u
  rw [mem_Icc, not_and_or, not_le, not_le] at hu
  rcases hu with h | h
  · linarith [neg_le_abs u]
  · linarith [le_abs_self u]

lemma Adm.continuous_Phi {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) : Continuous (Phi v) := by
  have hcs2 : HasCompactSupport (fun u => v u ^ 2) :=
    HasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) hv.hasCompactSupport (by norm_num)
  have h1 : Continuous (fun r : ℝ => ∫ u : ℝ, ((v u ^ 2 : ℝ) : ℂ) * cexp (I * r * u)) := by
    refine continuous_of_dominated (bound := fun u => v u ^ 2) ?_ ?_ ?_ ?_
    · intro r; exact ((continuous_ofReal.comp (hv.smooth.continuous.pow 2)).mul (by fun_prop)).aestronglyMeasurable
    · intro r; refine Eventually.of_forall fun u => ?_
      rw [norm_mul, 𝒶, 𝒣, abs_of_nonneg (sq_nonneg _), 𝓇]; simp
    · exact (hv.smooth.continuous.pow 2).integrable_of_hasCompactSupport hcs2
    · exact Eventually.of_forall fun u => by fun_prop
  exact continuous_re.comp h1

lemma fourier_inv_real_conv {w : ℝ → ℝ} {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c)
    (heven : ∀ u, w (-u) = w u) (hnn : ∀ u, 0 ≤ w u) (hle : ∀ u, w u ≤ 1)
    (hsm : ContDiff ℝ 2 w) (hsupp : ∀ u, L / 2 ≤ |u| → w u = 0)
    (hd1 : ∫ u, |deriv w u| ≤ 2) (hd2 : ∫ u, |deriv (deriv w) u| ≤ c) (y : ℝ) :
    ∫ r : ℝ, ((∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)).re) ^ 2 * 𝒡 (r * y) =
      2 * π * ∫ u : ℝ, w u * w (u + y) := by
  have hcs : HasCompactSupport w := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(L / 2)) (b := L / 2)) fun u hu => ?_
    apply hsupp u
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with h | h <;> linarith [neg_le_abs u, le_abs_self u]
  let g : ℝ → ℂ := fun x => ((∫ u : ℝ, w u * w (x - u) : ℝ) : ℂ)
  have hg_conv : g = (fun u => (w u : ℂ)) ⋆[ContinuousLinearMap.mul ℝ ℂ] (fun u => (w u : ℂ)) := by
    ext x; dsimp only [g]; rw [convolution_def, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_); simp [ContinuousLinearMap.mul_apply']
  have hgc : Continuous g := by
    rw [hg_conv]; exact (hcs.comp_left ofReal_zero).continuous_convolution_left (ContinuousLinearMap.mul ℝ ℂ)
      (continuous_ofReal.comp hsm.continuous) (continuous_ofReal.comp hsm.continuous).locallyIntegrable
  have hgs : HasCompactSupport g := by
    rw [hg_conv]; exact (hcs.comp_left ofReal_zero).convolution _ (hcs.comp_left ofReal_zero)
  have hg_int : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  let W : ℝ → ℂ := fun r => ∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)
  have hFg : ∀ ξ : ℝ, 𝓕 g ξ = W (-2 * π * ξ) ^ 2 := fun ξ => by
    rw [𝔬]
    let F : ℝ × ℝ → ℂ := fun p => (w p.2 : ℂ) * (w (p.1 - p.2) : ℂ) * cexp (-2 * π * I * ξ * p.1)
    have hFc : Continuous F := by
      change Continuous fun p : ℝ × ℝ => (w p.2 : ℂ) * (w (p.1 - p.2) : ℂ) * cexp (-2 * π * I * ξ * p.1)
      fun_prop
    have hFs : HasCompactSupport F := by
      refine HasCompactSupport.intro ((hcs.isCompact.add hcs.isCompact).prod hcs.isCompact) ?_
      rintro ⟨x, t⟩ hxt
      by_cases ht : t ∈ tsupport w
      · have hxt' : x - t ∉ tsupport w := fun h => hxt ⟨by simpa using Set.add_mem_add h ht, ht⟩
        simp [F, image_eq_zero_of_notMem_tsupport hxt']
      · simp [F, image_eq_zero_of_notMem_tsupport ht]
    have h1 : ∫ x : ℝ, cexp ((-2 * π * inner ℝ x ξ : ℝ) * I) • g x = ∫ x : ℝ, ∫ t : ℝ, F (x, t) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [g]
      rw [smul_eq_mul, ← integral_complex_ofReal, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [F, RCLike.inner_apply, conj_trivial, ofReal_mul]
      rw [mul_comm]; congr 1; congr 1; push_cast; ring
    rw [h1, integral_integral_swap (hFc.integrable_of_hasCompactSupport hFs)]
    have hinner : ∀ t : ℝ, ∫ x : ℝ, F (x, t) = (w t : ℂ) * cexp (I * (-2 * π * ξ) * t) * W (-2 * π * ξ) := fun t => by
      rw [← integral_add_right_eq_self (fun x => F (x, t)) t]
      have hfac : (fun s : ℝ => F (s + t, t)) = fun s => ((w t : ℂ) * cexp (I * (-2 * π * ξ) * t)) *
          ((w s : ℂ) * cexp (I * (-2 * π * ξ) * s)) := by
        ext s; simp only [F, add_sub_cancel_right]
        rw [show (w t : ℂ) * cexp (I * (-2 * π * ξ) * t) * ((w s : ℂ) * cexp (I * (-2 * π * ξ) * s)) =
          (w t : ℂ) * (w s : ℂ) * (cexp (I * (-2 * π * ξ) * t) * cexp (I * (-2 * π * ξ) * s)) by ring,
          ← 𝔓]
        congr 2; push_cast; ring
      rw [hfac, integral_const_mul]; dsimp only [W]; congr 1
      refine integral_congr_ae (Eventually.of_forall fun s => ?_); push_cast; rfl
    simp_rw [hinner, integral_mul_const, sq]; dsimp only [W]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun a => ?_); push_cast; rfl
  have hcW : Continuous W := by
    refine continuous_of_dominated (bound := fun u => |w u|)
      (fun r => ((continuous_ofReal.comp hsm.continuous).mul (by fun_prop)).aestronglyMeasurable)
      (fun r => Eventually.of_forall fun u => by rw [norm_mul, 𝒶, 𝒣, 𝓇]; simp)
      (hsm.continuous.abs.integrable_of_hasCompactSupport hcs.abs) (Eventually.of_forall fun u => by fun_prop)
  have hFg_int : Integrable (𝓕 g) := by
    have hW_bd : ∀ r : ℝ, ‖W r‖ ≤ psiEnv L c r := fun r => by
      dsimp only [W]
      rw [← wHat_eq_complex heven r, 𝒶, 𝒣]
      exact wHat_decay_le hL hc heven hnn hle hsm hsupp hd1 hd2 r
    have hsq_int : Integrable (fun r : ℝ => psiEnv L c r ^ 2) := by
      refine ((integrable_psiEnv hL hc).const_mul L).mono' ((continuous_psiEnv hL hc).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun r => ?_)
      rw [𝒣, abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (psiEnv_le_L hL hc r) (psiEnv_nonneg (by linarith) (by linarith) r)
    have hcomp : Integrable (fun ξ : ℝ => psiEnv L c (-2 * π * ξ) ^ 2) :=
      hsq_int.comp_mul_left' (show (-2 * π : ℝ) ≠ 0 by linarith [pi_pos])
    have hcFg : Continuous (𝓕 g) := by
      have : 𝓕 g = fun ξ => W (-2 * π * ξ) ^ 2 := funext hFg
      rw [this]; exact (hcW.comp (continuous_const.mul continuous_id)).pow 2
    refine hcomp.mono' hcFg.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [hFg ξ, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hW_bd _) 2
  have hinv := congrFun (hgc.fourierInv_fourier_eq hg_int hFg_int) y
  rw [𝔭] at hinv
  have hch := Measure.integral_comp_mul_left (fun r : ℝ => W r ^ 2 * cexp (I * r * (-y))) (-2 * π : ℝ)
  have habs : |-2 * π| = 2 * π := by rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos pi_pos]
  rw [abs_inv, habs] at hch
  have heq_ch : (∫ ξ : ℝ, W (-2 * π * ξ) ^ 2 * cexp (I * ((-2 * π * ξ : ℝ) : ℂ) * (-y))) = g y := by
    rw [← hinv]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [hFg ξ, smul_eq_mul, mul_comm, RCLike.inner_apply]; simp only [conj_trivial]
    congr 2; push_cast; ring
  rw [heq_ch] at hch
  have hre_ch := congrArg 𝔐 hch
  have hW_int : Integrable (fun r : ℝ => W r ^ 2 * cexp (I * r * (-y))) := by
    have h1 : Integrable (fun r : ℝ => 𝓕 g ((-2 * π)⁻¹ * r)) :=
      hFg_int.comp_mul_left' (show (-2 * π : ℝ)⁻¹ ≠ 0 by positivity)
    refine h1.norm.mono' ((hcW.pow 2).mul (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun r => by
        rw [norm_mul, show I * (r : ℂ) * (-(y : ℂ)) = ((-(r * y) : ℝ) : ℂ) * I by push_cast; ring, 𝔑, mul_one, hFg,
          show -2 * π * ((-2 * π)⁻¹ * r) = r by field_simp [pi_ne_zero]])
  rw [𝔎, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    show (∫ r : ℝ, W r ^ 2 * cexp (I * r * (-y))).re = ∫ r : ℝ, 𝓩 (W r ^ 2 * cexp (I * r * (-y))) from
      (ContinuousLinearMap.integral_comp_comm 𝓩 hW_int).symm] at hre_ch
  have hpt : ∀ r : ℝ, 𝓩 (W r ^ 2 * cexp (I * r * (-y))) = (W r).re ^ 2 * 𝒡 (r * y) := fun r => by
    rw [𝔏]
    have h1 : W r ^ 2 = (((W r).re ^ 2 : ℝ) : ℂ) := by
      dsimp only [W]; rw [← wHat_eq_complex heven r]; push_cast; rfl
    rw [h1, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      show I * (r : ℂ) * (-(y : ℂ)) = ((-(r * y) : ℝ) : ℂ) * I by push_cast; ring,
      exp_ofReal_mul_I_re, 𝔆]
  simp_rw [hpt] at hre_ch
  have hgy : ∫ u : ℝ, w u * w (y - u) = ∫ u : ℝ, w u * w (u + y) := by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only; rw [heven, show y - -u = u + y by ring]
  rw [hgy, ofReal_re] at hre_ch
  have hmul := congrArg ((2 * π : ℝ) * ·) hre_ch
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0), one_mul] at hmul
  exact hmul.symm

lemma Adm.int_Phi_sq_cos {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) (y : ℝ) :
    ∫ r : ℝ, Phi v r ^ 2 * 𝒡 (r * y) = 2 * π * ∫ u : ℝ, v u ^ 2 * v (u + y) ^ 2 :=
  fourier_inv_real_conv hv.hL8 hv.hc4 (fun u => by simp [hv.even u]) (fun u => sq_nonneg _)
    (fun u => by nlinarith [hv.nonneg u, hv.le_one u]) (hv.smooth.pow 2)
    (fun u hu => by simp [hv.supp u hu]) hv.dv2 hv.ddv2 y

lemma sum_inv_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ 𝒞 1 N, (1 : ℝ) / m ≤ 1 + 𝒜 N := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    rw [show 𝒞 1 (k + 1) = insert (k + 1) (𝒞 1 k) by ext x; simp; omega, 𝒪 (by simp)]
    have hstep : (1 : ℝ) / (k + 1 : ℕ) ≤ 𝒜 ((k + 1 : ℕ) : ℝ) - 𝒜 (k : ℝ) := by
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
      rw [← 𝓌 (by positivity) hkpos.ne']
      have hsub : (1 : ℝ) - ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
      have hlog := 𝒭 (show (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
      rw [𝓌 hkpos.ne' (by positivity)] at hlog
      rw [𝓌 (by positivity) hkpos.ne']
      linarith
    linarith [ih hk1]

lemma integrable_psiEnv_sq {L c : ℝ} (hL8 : 8 ≤ L) (hc4 : 4 ≤ c) :
    Integrable (fun r : ℝ => psiEnv L c r ^ 2) :=
  ((integrable_psiEnv hL8 hc4).const_mul L).mono' ((continuous_psiEnv hL8 hc4).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun r => by
      rw [𝒣, abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (psiEnv_le_L hL8 hc4 r) (psiEnv_nonneg (by linarith) (by linarith) r))

lemma integrable_abs_mul_psiEnv_sq {L c : ℝ} (hL8 : 8 ≤ L) (hc4 : 4 ≤ c) :
    Integrable (fun r : ℝ => |r| * psiEnv L c r ^ 2) := by
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hcomp : IntegrableOn (fun r : ℝ => |r| * psiEnv L c r ^ 2) (Icc (-1) 1) :=
    (continuous_abs.mul ((continuous_psiEnv hL8 hc4).pow 2)).continuousOn.integrableOn_compact isCompact_Icc
  have hpos : IntegrableOn (fun r : ℝ => c ^ 2 * |r| ^ (-3 : ℝ)) (Ioi 1) :=
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul (c ^ 2)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by dsimp only; rw [abs_of_pos (lt_trans zero_lt_one hr)])
  have hneg : IntegrableOn (fun r : ℝ => c ^ 2 * |r| ^ (-3 : ℝ)) (Iio (-1)) := by
    rw [← integrable_indicator_iff measurableSet_Iio]
    refine (((integrable_indicator_iff measurableSet_Ioi).mpr hpos).comp_neg).congr (Eventually.of_forall fun r => ?_)
    simp only [𝒩, mem_Iio, mem_Ioi, abs_neg]; split_ifs <;> first | rfl | linarith
  have hset : (Icc (-1 : ℝ) 1)ᶜ = Iio (-1) ∪ Ioi 1 := by
    ext r; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have hfar : IntegrableOn (fun r : ℝ => |r| * psiEnv L c r ^ 2) (Icc (-1) 1)ᶜ :=
    (hset ▸ hneg.union hpos).mono' (continuous_abs.mul ((continuous_psiEnv hL8 hc4).pow 2)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc.compl fun r hr => by
        have hr1 : 1 < |r| := by
          simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hr
          rcases hr with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hr0 : 0 < |r| := lt_trans zero_lt_one hr1
        rw [𝒣, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
        have h1 : psiEnv L c r ^ 2 ≤ c ^ 2 / |r| ^ 4 := by
          calc psiEnv L c r ^ 2 ≤ (c / r ^ 2) ^ 2 :=
                pow_le_pow_left₀ (psiEnv_nonneg hL0 hc0 r) (psiEnv_le_c_div hL8 hc4 (abs_pos.mp hr0)) 2
            _ = c ^ 2 / |r| ^ 4 := by rw [div_pow, ← sq_abs r]; ring
        calc |r| * psiEnv L c r ^ 2 ≤ |r| * (c ^ 2 / |r| ^ 4) := mul_le_mul_of_nonneg_left h1 hr0.le
          _ = c ^ 2 * |r| ^ (-3 : ℝ) := by
              rw [𝔩 hr0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, 𝔪]
              field_simp [hr0.ne'])
  exact integrableOn_univ.mp (by rw [← union_compl_self (Icc (-1 : ℝ) 1)]; exact hcomp.union hfar)

lemma Adm.integrable_Phi_sq {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) :
    Integrable (fun r : ℝ => Phi v r ^ 2) :=
  (integrable_psiEnv_sq hv.hL8 hv.hc4).mono' (hv.continuous_Phi.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun r => by
      rw [𝒣, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv.Phi_le r) 2)

lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ n ∈ 𝒝 0 N, (1 / √(n : ℝ)) ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hI : 𝒝 0 (k + 1) = insert (k + 1) (𝒝 0 k) := by
      ext m; simp only [𝒨, 𝔞]; omega
    rw [hI, 𝒪 (by simp)]
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsq : 1 / √((k + 1 : ℕ) : ℝ) ≤ 2 * √((k + 1 : ℕ) : ℝ) - 2 * √(k : ℝ) := by
      rw [div_le_iff₀ (sqrt_pos.mpr hk1)]
      have h1 : √((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by push_cast; exact sq_sqrt (by positivity)
      have h2 : √(k : ℝ) ^ 2 = (k : ℝ) := sq_sqrt (𝒳 k)
      nlinarith [sq_nonneg (√((k + 1 : ℕ) : ℝ) - √(k : ℝ))]
    linarith

lemma lem_bilin_tail_int {L c T : ℝ} (hL8 : 8 ≤ L) (hc4 : 4 ≤ c) (hT : 0 < T) :
    ∫ q₂ in Icc T (2 * T), ∫ q₁ in (Icc T (2 * T))ᶜ, psiEnv L c (q₁ - q₂) ^ 2 ≤
      32 + 16 * 𝒜 (c * L) := by
  have hpsi2 := integrable_psiEnv_sq hL8 hc4
  have hr_psi2 := integrable_abs_mul_psiEnv_sq hL8 hc4
  have h1D : ∫ u in Ioc 0 T, ∫ r in Ioi u, psiEnv L c r ^ 2 ≤ 16 + 8 * 𝒜 (c * L) := by
    let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
    have hEm : MeasurableSet E := measurableSet_lt measurable_fst measurable_snd
    let F : ℝ × ℝ → ℝ := E.indicator (fun p => psiEnv L c p.2 ^ 2)
    have hF_meas : AEStronglyMeasurable F ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioi 0))) :=
      (((continuous_psiEnv hL8 hc4).pow 2).comp continuous_snd).aestronglyMeasurable.indicator hEm
    have hvol_eq : ∀ r : ℝ, 0 < r → volume.real (Ioc 0 T ∩ Iio r) = min T r := fun r hr => by
      have h1 : Ioo 0 (min T r) ⊆ Ioc 0 T ∩ Iio r := fun u hu => ⟨⟨hu.1, le_trans hu.2.le (min_le_left _ _)⟩, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩
      have h2 : Ioc 0 T ∩ Iio r ⊆ Ioc 0 (min T r) := fun u hu => ⟨hu.1.1, le_min hu.1.2 hu.2.le⟩
      have hvol : volume (Ioc 0 T ∩ Iio r) = ENNReal.ofReal (min T r) :=
        le_antisymm ((measure_mono h2).trans_eq (by rw [𝔥, sub_zero]))
          ((by rw [𝔤, sub_zero] : ENNReal.ofReal (min T r) = volume (Ioo 0 (min T r))).trans_le (measure_mono h1))
      rw [Measure.real, hvol, ENNReal.toReal_ofReal (le_min hT.le hr.le)]
    have hinner_eq : ∀ r : ℝ, 0 < r → ∫ u in Ioc 0 T, ‖F (u, r)‖ = min T r * psiEnv L c r ^ 2 := fun r hr => by
      have heq : ∫ u in Ioc 0 T, ‖F (u, r)‖ = ∫ u in Ioc 0 T ∩ Iio r, psiEnv L c r ^ 2 := by
        rw [← setIntegral_indicator measurableSet_Iio]
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
        dsimp [F, 𝒩, E]; by_cases h1 : u < r <;> simp [h1, mem_Iio, abs_of_nonneg (sq_nonneg (psiEnv L c r))]
      rw [heq, setIntegral_const, smul_eq_mul, hvol_eq r hr]
    have hF_int : Integrable F ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioi 0))) := by
      rw [integrable_prod_iff' hF_meas]
      refine ⟨Eventually.of_forall fun r => ?_, ?_⟩
      · have hFr : (fun u : ℝ => F (u, r)) = (Iio r).indicator (fun _ => psiEnv L c r ^ 2) := by
          ext u; simp [F, E, 𝒩, mem_Iio]
        rw [hFr]
        exact ((integrableOn_const (C := psiEnv L c r ^ 2) (hs := isCompact_Icc.measure_lt_top.ne)).mono_set Ioc_subset_Icc_self).indicator measurableSet_Iio
      · have hmin_int : IntegrableOn (fun r : ℝ => min T r * psiEnv L c r ^ 2) (Ioi 0) :=
          hr_psi2.integrableOn.mono'
            ((continuous_const.min continuous_id).mul ((continuous_psiEnv hL8 hc4).pow 2)).aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
              rw [𝒣, abs_of_nonneg (mul_nonneg (le_min hT.le hr.le) (sq_nonneg _)), abs_of_pos hr]
              exact mul_le_mul_of_nonneg_right (min_le_right T r) (sq_nonneg _))
        exact hmin_int.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => (hinner_eq r hr).symm)
    have hsw := integral_integral_swap (f := fun u r => F (u, r)) hF_int
    have hlhs : ∫ u in Ioc 0 T, ∫ r in Ioi u, psiEnv L c r ^ 2 = ∫ u in Ioc 0 T, ∫ r in Ioi 0, F (u, r) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only [F, E, 𝒩, mem_Ioi, 𝓼]
      by_cases h1 : u < r
      · have h2 : 0 < r := lt_trans hu.1 h1
        simp [h1, h2]
      · simp [h1]
    rw [hlhs, hsw]
    calc ∫ r in Ioi 0, ∫ u in Ioc 0 T, F (u, r)
        ≤ ∫ r in Ioi 0, |r| * psiEnv L c r ^ 2 := by
          refine setIntegral_mono_on hF_int.integral_prod_right hr_psi2.integrableOn measurableSet_Ioi fun r hr => ?_
          have heq : ∫ u in Ioc 0 T, F (u, r) = min T r * psiEnv L c r ^ 2 := by
            rw [← hinner_eq r hr]
            refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
            by_cases h1 : u < r
            · simp [F, E, h1, 𝒣]
            · simp [F, E, h1]
          rw [heq, abs_of_pos hr]
          exact mul_le_mul_of_nonneg_right (min_le_right T r) (sq_nonneg _)
      _ ≤ ∫ r : ℝ, |r| * psiEnv L c r ^ 2 :=
          setIntegral_le_integral hr_psi2 (Eventually.of_forall fun r => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      _ ≤ 16 + 8 * 𝒜 (c * L) := (int_abs_mul_psiEnv_sq_le hL8 hc4).2
  have hinner : ∀ q₂ ∈ Icc T (2 * T),
      ∫ q₁ in (Icc T (2 * T))ᶜ, psiEnv L c (q₁ - q₂) ^ 2 =
        (∫ r in Ioi (q₂ - T), psiEnv L c r ^ 2) + ∫ r in Ioi (2 * T - q₂), psiEnv L c r ^ 2 := fun q₂ _ => by
    have hset : (Icc T (2 * T))ᶜ = Iio T ∪ Ioi (2 * T) := by
      ext q₁; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
    rw [hset, setIntegral_union (by rw [𝓽]; intro r h1 h2; simp at h1 h2; linarith)
      measurableSet_Ioi (hpsi2.comp_sub_right q₂).integrableOn (hpsi2.comp_sub_right q₂).integrableOn]
    congr 1
    · rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
      rw [← integral_sub_left_eq_self ((Ioi (q₂ - T)).indicator (fun r => psiEnv L c r ^ 2)) volume q₂]
      refine integral_congr_ae (Eventually.of_forall fun q₁ => ?_)
      simp only [𝒩, mem_Iio, mem_Ioi]; by_cases hc : q₁ < T
      · rw [if_pos hc, if_pos (by linarith), ← psiEnv_even, neg_sub]
      · rw [if_neg hc, if_neg (by linarith)]
    · rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      rw [← integral_sub_right_eq_self ((Ioi (2 * T - q₂)).indicator (fun r => psiEnv L c r ^ 2)) q₂]
      refine integral_congr_ae (Eventually.of_forall fun q₁ => ?_)
      simp only [𝒩, mem_Ioi]; by_cases hc : 2 * T < q₁
      · rw [if_pos hc, if_pos (by linarith)]
      · rw [if_neg hc, if_neg (by linarith)]
  rw [setIntegral_congr_fun measurableSet_Icc hinner, integral_Icc_eq_integral_Ioc]
  have hanti : AntitoneOn (fun q₂ : ℝ => ∫ r in Ioi (q₂ - T), psiEnv L c r ^ 2) (Icc T (2 * T)) :=
    fun a _ b _ hab => setIntegral_mono_set hpsi2.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (Ioi_subset_Ioi (by linarith)))
  have hmono : MonotoneOn (fun q₂ : ℝ => ∫ r in Ioi (2 * T - q₂), psiEnv L c r ^ 2) (Icc T (2 * T)) :=
    fun a _ b _ hab => setIntegral_mono_set hpsi2.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (Ioi_subset_Ioi (by linarith)))
  have hint_a : IntegrableOn (fun q₂ : ℝ => ∫ r in Ioi (q₂ - T), psiEnv L c r ^ 2) (Ioc T (2 * T)) :=
    (hanti.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint_b : IntegrableOn (fun q₂ : ℝ => ∫ r in Ioi (2 * T - q₂), psiEnv L c r ^ 2) (Ioc T (2 * T)) :=
    (hmono.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [integral_add hint_a hint_b]
  have ha : ∫ q₂ in Ioc T (2 * T), ∫ r in Ioi (q₂ - T), psiEnv L c r ^ 2 = ∫ u in Ioc 0 T, ∫ r in Ioi u, psiEnv L c r ^ 2 := by
    rw [← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_comp_sub_right (fun u => ∫ r in Ioi u, psiEnv L c r ^ 2) T]
    congr 1 <;> ring
  have hb : ∫ q₂ in Ioc T (2 * T), ∫ r in Ioi (2 * T - q₂), psiEnv L c r ^ 2 = ∫ u in Ioc 0 T, ∫ r in Ioi u, psiEnv L c r ^ 2 := by
    rw [← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_comp_sub_left (fun u => ∫ r in Ioi u, psiEnv L c r ^ 2) (2 * T)]
    congr 1 <;> ring
  rw [ha, hb]; linarith

lemma sum_vonMangoldt_pp_le (N : ℕ) :
    ∑ n ∈ 𝒝 0 N, (Λ n * 𝒜 n - Λ n ^ 2) / (n : ℝ) ≤ 192 := by
  have hterm_nn : ∀ n : ℕ, 0 ≤ (Λ n * 𝒜 n - Λ n ^ 2) / (n : ℝ) := fun n => by
    have h1 : 0 ≤ Λ n := 𝒠
    have h2 : Λ n ≤ 𝒜 n := 𝒹
    exact div_nonneg (by nlinarith) (𝒳 n)
  let S := (𝒝 0 N).filter fun n => IsPrimePow n ∧ ¬ 𝓙 n
  have hS_eq : ∑ n ∈ 𝒝 0 N, (Λ n * 𝒜 n - Λ n ^ 2) / (n : ℝ) =
      ∑ n ∈ S, (Λ n * 𝒜 n - Λ n ^ 2) / (n : ℝ) := by
    rw [← 𝔙 (𝒝 0 N) (fun n => IsPrimePow n ∧ ¬ 𝓙 n)]
    have hzero : ∑ n ∈ (𝒝 0 N).filter (fun n => ¬ (IsPrimePow n ∧ ¬ 𝓙 n)),
        (Λ n * 𝒜 n - Λ n ^ 2) / (n : ℝ) = 0 := by
      refine 𝔚 fun n hn => ?_
      simp only [𝓏] at hn
      by_cases hp : IsPrimePow n
      · have hpr : 𝓙 n := by tauto
        rw [𝓈 hpr]; ring
      · rw [𝓿.mpr hp]; ring
    linarith
  rw [hS_eq]
  have hf_eq : ∀ n ∈ S, n.minFac ^ (n.factorization n.minFac) = n ∧
      2 ≤ n.minFac ∧ n.minFac ≤ N ∧ 2 ≤ n.factorization n.minFac ∧ n.factorization n.minFac ≤ N ∧
      𝓙 n.minFac := fun n hn => by
    simp only [S, 𝓏, 𝒨] at hn
    obtain ⟨⟨hn0, hnN⟩, hpp, hnp⟩ := hn
    obtain ⟨p, k, hp, hk, hpk⟩ := hpp
    have hp_nat : 𝓙 p := Nat.prime_iff.mpr hp
    have hne1 : n ≠ 1 := by
      intro h1; subst h1
      have hgt : 1 < p ^ k := one_lt_pow₀ hp_nat.one_lt hk.ne'
      omega
    have hmin_dvd : n.minFac ∣ p := (𝔁 hne1).dvd_of_dvd_pow (show n.minFac ∣ p ^ k by rw [hpk]; exact Nat.minFac_dvd n)
    have hmin_eq : n.minFac = p :=
      (hp_nat.eq_one_or_self_of_dvd _ hmin_dvd).resolve_left (𝔁 hne1).ne_one
    have hfac_eq : n.factorization n.minFac = k := by
      rw [hmin_eq, ← hpk, hp_nat.factorization_pow]; simp
    have hk2 : 2 ≤ k := by
      by_contra hlt; have hk1 : k = 1 := by omega
      subst hk1; rw [pow_one] at hpk; exact hnp (hpk ▸ hp_nat)
    have hp2 : 2 ≤ p := hp_nat.two_le
    have hpN : p ≤ N := le_trans (by simpa using Nat.le_self_pow hk.ne' p) (hpk.le.trans hnN)
    have hkN : k ≤ N := by
      have h1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
      have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
      omega
    exact ⟨by rw [hfac_eq, hmin_eq, hpk], hmin_eq ▸ hp2, hmin_eq ▸ hpN, hfac_eq ▸ hk2, hfac_eq ▸ hkN, hmin_eq ▸ hp_nat⟩
  let f : ℕ → ℕ × ℕ := fun n => (n.minFac, n.factorization n.minFac)
  have hinj : 𝔌 f S := fun a ha b hb hab => by
    have h1 := (hf_eq a ha).1; have h2 := (hf_eq b hb).1
    have h12 : a.minFac = b.minFac ∧ a.factorization a.minFac = b.factorization b.minFac :=
      Prod.mk.inj hab
    rw [← h1, ← h2, h12.2, h12.1]
  have hsub : S.image f ⊆ 𝒞 2 N ×ˢ 𝒞 2 N := fun pk hpk => by
    obtain ⟨n, hn, rfl⟩ := 𝓣.mp hpk
    have h := hf_eq n hn
    exact 𝔝.mpr ⟨𝒥.mpr ⟨h.2.1, h.2.2.1⟩, 𝒥.mpr ⟨h.2.2.2.1, h.2.2.2.2.1⟩⟩
  have hpt : ∀ n ∈ S, (Λ n * 𝒜 n - Λ n ^ 2) / (n : ℝ) ≤
      ((𝒜 (f n).1) ^ 2 / ((f n).1 : ℝ) ^ 2) * (((f n).2 : ℝ) / (2 : ℝ) ^ ((f n).2 - 2)) := fun n hn => by
    obtain ⟨heq, hp2, _, hk2, _, hpr⟩ := hf_eq n hn
    set p := n.minFac; set k := n.factorization p
    have hΛ : Λ n = 𝒜 p := by
      rw [← heq, 𝔀 (by omega), 𝓈 hpr]
    have hlogn : 𝒜 n = (k : ℝ) * 𝒜 p := by
      rw [← heq, 𝔊, 𝓂]
    have hpk_ge : ((p : ℝ) ^ 2) * (2 : ℝ) ^ (k - 2) ≤ (n : ℝ) := by
      rw [← heq, 𝔊]
      conv_rhs => rw [show k = 2 + (k - 2) by omega, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by exact_mod_cast hp2 : (2 : ℝ) ≤ (p : ℝ)) _) (sq_nonneg _)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hnum : Λ n * 𝒜 n - Λ n ^ 2 ≤ (k : ℝ) * (𝒜 p) ^ 2 := by
      rw [hΛ, hlogn]; nlinarith [sq_nonneg (𝒜 p)]
    calc (Λ n * 𝒜 n - Λ n ^ 2) / (n : ℝ)
        ≤ ((k : ℝ) * (𝒜 p) ^ 2) / (n : ℝ) := div_le_div_of_nonneg_right hnum (𝒳 _)
      _ ≤ ((k : ℝ) * (𝒜 p) ^ 2) / (((p : ℝ) ^ 2) * (2 : ℝ) ^ (k - 2)) :=
          div_le_div_of_nonneg_left (mul_nonneg (𝒳 _) (sq_nonneg _)) (by positivity) hpk_ge
      _ = ((𝒜 p) ^ 2 / (p : ℝ) ^ 2) * ((k : ℝ) / (2 : ℝ) ^ (k - 2)) := by ring
  have hsum_k : ∑ k ∈ 𝒞 2 N, ((k : ℝ) / (2 : ℝ) ^ (k - 2)) ≤ 6 := by
    have hclosed : ∀ m : ℕ, ∑ j ∈ 𝔃 m, ((j : ℝ) + 2) / (2 : ℝ) ^ j = 6 - (2 * (m : ℝ) + 6) / (2 : ℝ) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ r ih =>
        rw [𝓬, ih, pow_succ]; push_cast
        have h2 : (2 : ℝ) ^ r ≠ 0 := by positivity
        field_simp [h2]; ring
    by_cases hN2 : N < 2
    · have : 𝒞 2 N = ∅ := 𝓯 (by omega)
      rw [this]; simp
    · have heq_k : ∑ k ∈ 𝒞 2 N, ((k : ℝ) / (2 : ℝ) ^ (k - 2)) =
          ∑ j ∈ 𝔃 (N - 1), ((j : ℝ) + 2) / (2 : ℝ) ^ j := by
        refine 𝔜 (fun k _ => k - 2) (fun k hk => by simp at hk ⊢; omega)
          (fun a ha b hb hab => by simp at ha hb; omega)
          (fun j hj => ⟨j + 2, by simp at hj ⊢; omega, by omega⟩) fun k hk => by
          simp at hk; congr 1; exact_mod_cast (by omega : k = k - 2 + 2)
      rw [heq_k, hclosed]
      linarith [show (0 : ℝ) ≤ (2 * ((N - 1 : ℕ) : ℝ) + 6) / (2 : ℝ) ^ (N - 1) by positivity]
  have hsum_p : ∑ p ∈ 𝒞 2 N, (𝒜 (p : ℝ)) ^ 2 / (p : ℝ) ^ 2 ≤ 32 := by
    have hlog4 : ∀ x : ℝ, 1 ≤ x → 𝒜 x ≤ 4 * √(√x) := fun x hx => by
      have hx0 : 0 < x := by linarith
      have hsq : √(√x) ^ 4 = x := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, 𝒾 (𝒯 _), 𝒾 hx0.le]
      have h1 : 𝒜 x = 4 * 𝒜 (√(√x)) := by
        conv_lhs => rw [← hsq]
        rw [𝓂]; norm_num
      have h2 := 𝒭 (𝒺.mpr (𝒺.mpr hx0))
      linarith
    have htel : ∀ m : ℕ, 2 ≤ m → 1 / ((m : ℝ) * √(m : ℝ)) ≤ 2 * (1 / √((m - 1 : ℕ) : ℝ) - 1 / √(m : ℝ)) := fun m hm => by
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hm1 : (0 : ℝ) < (m - 1 : ℕ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [𝔉 (by omega : 1 ≤ m), Nat.cast_one]
      have hs1 : 0 < √((m - 1 : ℕ) : ℝ) := 𝒺.mpr hm1
      have hs2 : 0 < √(m : ℝ) := 𝒺.mpr hm0
      have hdiff : (√(m : ℝ) - √((m - 1 : ℕ) : ℝ)) * (√(m : ℝ) + √((m - 1 : ℕ) : ℝ)) = 1 := by
        rw [mul_comm, ← sq_sub_sq, 𝒾 hm0.le, 𝒾 hm1.le, hcast]; ring
      have hle_sum : √(m : ℝ) + √((m - 1 : ℕ) : ℝ) ≤ 2 * √(m : ℝ) := by
        have := 𝓠 (show ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) by rw [hcast]; linarith)
        linarith
      have hle_prod : √((m - 1 : ℕ) : ℝ) * √(m : ℝ) ≤ (m : ℝ) := by
        have := 𝓠 (show ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) by rw [hcast]; linarith)
        nlinarith [𝒴 hm0.le]
      have hprod : 2 * (1 / √((m - 1 : ℕ) : ℝ) - 1 / √(m : ℝ)) =
          2 * (√(m : ℝ) - √((m - 1 : ℕ) : ℝ)) / (√((m - 1 : ℕ) : ℝ) * √(m : ℝ)) := by
        field_simp [hs1.ne', hs2.ne']
      rw [hprod, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : 2 * (√(m : ℝ) - √((m - 1 : ℕ) : ℝ)) * ((m : ℝ) * √(m : ℝ)) ≥
          (√(m : ℝ) - √((m - 1 : ℕ) : ℝ)) * (√(m : ℝ) + √((m - 1 : ℕ) : ℝ)) * (√((m - 1 : ℕ) : ℝ) * √(m : ℝ)) := by
        have hnn : 0 ≤ √(m : ℝ) - √((m - 1 : ℕ) : ℝ) := by
          have := 𝓠 (show ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) by rw [hcast]; linarith); linarith
        calc (√(m : ℝ) - √((m - 1 : ℕ) : ℝ)) * (√(m : ℝ) + √((m - 1 : ℕ) : ℝ)) * (√((m - 1 : ℕ) : ℝ) * √(m : ℝ))
            ≤ (√(m : ℝ) - √((m - 1 : ℕ) : ℝ)) * (2 * √(m : ℝ)) * (m : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hle_sum hnn) hle_prod (by positivity) (by positivity)
          _ = 2 * (√(m : ℝ) - √((m - 1 : ℕ) : ℝ)) * ((m : ℝ) * √(m : ℝ)) := by ring
      rw [hdiff] at h2; linarith
    have hsum_inv : ∑ m ∈ 𝒞 2 N, (1 / ((m : ℝ) * √(m : ℝ))) ≤ 2 := by
      have htel_sum : ∀ M : ℕ, ∑ m ∈ 𝒞 2 M, (1 / √((m - 1 : ℕ) : ℝ) - 1 / √(m : ℝ)) ≤ 1 := by
        intro M
        by_cases hM : M < 2
        · rw [𝓯 (by omega)]; simp
        · have hexact : ∀ K : ℕ, 2 ≤ K → ∑ m ∈ 𝒞 2 K, (1 / √((m - 1 : ℕ) : ℝ) - 1 / √(m : ℝ)) = 1 - 1 / √(K : ℝ) := by
            intro K hK; induction K, hK using 𝓀 with
            | base => simp
            | succ j hj ihj =>
              rw [show 𝒞 2 (j + 1) = insert (j + 1) (𝒞 2 j) by ext x; simp; omega, 𝒪 (by simp), ihj, 𝒽]; ring
          rw [hexact M (by omega)]
          linarith [show (0 : ℝ) ≤ 1 / √(M : ℝ) by positivity]
      calc ∑ m ∈ 𝒞 2 N, (1 / ((m : ℝ) * √(m : ℝ)))
          ≤ ∑ m ∈ 𝒞 2 N, 2 * (1 / √((m - 1 : ℕ) : ℝ) - 1 / √(m : ℝ)) := 𝒧 fun m hm => htel m (𝒥.mp hm).1
        _ = 2 * ∑ m ∈ 𝒞 2 N, (1 / √((m - 1 : ℕ) : ℝ) - 1 / √(m : ℝ)) := (𝒦 _ _ _).symm
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (htel_sum N) (by norm_num)
        _ = 2 := mul_one _
    calc ∑ p ∈ 𝒞 2 N, (𝒜 (p : ℝ)) ^ 2 / (p : ℝ) ^ 2
        ≤ ∑ p ∈ 𝒞 2 N, 16 * (1 / ((p : ℝ) * √(p : ℝ))) := by
          refine 𝒧 fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒥.mp hp).1
          have h1 := hlog4 p (by linarith)
          have h2 : (𝒜 (p : ℝ)) ^ 2 ≤ 16 * √(p : ℝ) := by
            calc (𝒜 (p : ℝ)) ^ 2 ≤ (4 * √(√(p : ℝ))) ^ 2 :=
                  pow_le_pow_left₀ (𝓉 (by linarith)) h1 2
              _ = 16 * (√(√(p : ℝ))) ^ 2 := by ring
              _ = 16 * √(p : ℝ) := by rw [𝒾 (𝒯 _)]
          calc (𝒜 (p : ℝ)) ^ 2 / (p : ℝ) ^ 2
              ≤ (16 * √(p : ℝ)) / (p : ℝ) ^ 2 := div_le_div_of_nonneg_right h2 (sq_nonneg _)
            _ = 16 * (1 / ((p : ℝ) * √(p : ℝ))) := by
                have hp0 : (0 : ℝ) < p := by linarith
                have hsq : √(p : ℝ) * √(p : ℝ) = p := 𝒴 hp0.le
                have hs0 : √(p : ℝ) ≠ 0 := (𝒺.mpr hp0).ne'
                field_simp [hp0.ne', hs0]; nlinarith
      _ = 16 * ∑ p ∈ 𝒞 2 N, (1 / ((p : ℝ) * √(p : ℝ))) := (𝒦 _ _ _).symm
      _ ≤ 16 * 2 := mul_le_mul_of_nonneg_left hsum_inv (by norm_num)
      _ = 32 := by norm_num
  calc ∑ n ∈ S, (Λ n * 𝒜 n - Λ n ^ 2) / (n : ℝ)
      ≤ ∑ n ∈ S, ((𝒜 (f n).1) ^ 2 / ((f n).1 : ℝ) ^ 2) * (((f n).2 : ℝ) / (2 : ℝ) ^ ((f n).2 - 2)) := 𝒧 hpt
    _ = ∑ pk ∈ S.image f, ((𝒜 pk.1) ^ 2 / (pk.1 : ℝ) ^ 2) * ((pk.2 : ℝ) / (2 : ℝ) ^ (pk.2 - 2)) :=
        (𝓸 (f := fun pk : ℕ × ℕ => ((𝒜 pk.1) ^ 2 / (pk.1 : ℝ) ^ 2) * ((pk.2 : ℝ) / (2 : ℝ) ^ (pk.2 - 2))) hinj).symm
    _ ≤ ∑ pk ∈ 𝒞 2 N ×ˢ 𝒞 2 N,
          ((𝒜 pk.1) ^ 2 / (pk.1 : ℝ) ^ 2) * ((pk.2 : ℝ) / (2 : ℝ) ^ (pk.2 - 2)) := 𝒬 hsub fun _ _ _ => by positivity
    _ = (∑ p ∈ 𝒞 2 N, (𝒜 (p : ℝ)) ^ 2 / (p : ℝ) ^ 2) *
          (∑ k ∈ 𝒞 2 N, ((k : ℝ) / (2 : ℝ) ^ (k - 2))) := by
        rw [𝔗, 𝓨]
        exact 𝒤 rfl fun p _ => by dsimp only; exact (𝒦 _ _ _).symm
    _ ≤ 32 * 6 := mul_le_mul hsum_p hsum_k (𝓲 fun _ _ => by positivity) (by norm_num)
    _ = 192 := by norm_num

lemma abel_mertens_smooth {g : ℝ → ℝ} {L K B : ℝ} (hL : 2 ≤ L) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hg1 : g 1 = 0) (hgc : ContinuousOn g (Icc 0 1))
    (hglip : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |g x - g y| ≤ K * |x - y|)
    (hgbd : ∀ x ∈ Icc 0 1, |g x| ≤ B) :
    |(∑ n ∈ 𝒝 0 ⌊rexp L⌋₊, (Λ n / (n : ℝ)) * g (𝒜 n / L)) -
      L * ∫ t in (0 : ℝ)..1, g t| ≤ 9 * K + B := by
  have hL0 : 0 < L := by linarith
  set X := rexp L; set N := ⌊X⌋₊
  have hX3 : 3 ≤ X := le_trans (by linarith [𝒸 (2 : ℝ)]) (𝓧.mpr hL)
  have hN2 : 2 ≤ N := 𝔈 (by norm_num; linarith)
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNX : (N : ℝ) ≤ X := 𝓃 (by positivity)
  have hXN1 : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  let a : ℕ → ℝ := fun n => 𝒜 n / L
  have ha_mem : ∀ n, 1 ≤ n → n ≤ N → a n ∈ Icc (0 : ℝ) 1 := fun n hn1 hnN => by
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hlogN : 𝒜 n ≤ L := by
      calc 𝒜 n ≤ 𝒜 X := 𝒱 (by linarith) (le_trans (by exact_mod_cast hnN) hNX)
        _ = L := 𝓄 L
    exact ⟨div_nonneg (𝓉 hn1') hL0.le, (div_le_one hL0).mpr hlogN⟩
  have ha_mono : ∀ n, 1 ≤ n → a n ≤ a (n + 1) := fun n hn =>
    div_le_div_of_nonneg_right (𝒱 (by exact_mod_cast (by omega : 0 < n)) (by push_cast; linarith)) hL0.le
  let S : ℕ → ℝ := fun k => ∑ d ∈ 𝒞 1 k, Λ d / (d : ℝ)
  have habel : ∀ (F : ℕ → ℝ), F 0 = 0 →
      ∑ n ∈ 𝒞 1 N, (F n - F (n - 1)) * g (a n) =
        F N * g (a N) + ∑ n ∈ 𝒞 1 (N - 1), F n * (g (a n) - g (a (n + 1))) := by
    intro F hF0
    have hind : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ 𝒞 1 M, (F n - F (n - 1)) * g (a n) =
        F M * g (a M) + ∑ n ∈ 𝒞 1 (M - 1), F n * (g (a n) - g (a (n + 1))) := by
      intro M hM; induction M, hM using 𝓀 with
      | base => simp [hF0]
      | succ r hr ih =>
        rw [show 𝒞 1 (r + 1) = insert (r + 1) (𝒞 1 r) by ext x; simp; omega, 𝒪 (by simp), ih, 𝒽]
        have hr_eq : 𝒞 1 r = insert r (𝒞 1 (r - 1)) := by ext x; simp; omega
        rw [hr_eq, 𝒪 (by simp; omega)]; ring
    exact hind N hN1
  have hsum_S : ∑ n ∈ 𝒝 0 N, (Λ n / (n : ℝ)) * g (a n) =
      S N * g (a N) + ∑ n ∈ 𝒞 1 (N - 1), S n * (g (a n) - g (a (n + 1))) := by
    rw [show 𝒝 0 N = 𝒞 1 N by ext x; simp; omega, ← habel S (by simp [S])]
    refine 𝒤 rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (𝒥.mp hn).1
    have hdiff : S n - S (n - 1) = Λ n / (n : ℝ) := by
      dsimp [S]
      rw [show 𝒞 1 n = insert n (𝒞 1 (n - 1)) by ext x; simp; omega, 𝒪 (by simp; omega)]; ring
    rw [hdiff]
  have hsum_log : 𝒜 N * g (a N) + ∑ n ∈ 𝒞 1 (N - 1), 𝒜 n * (g (a n) - g (a (n + 1))) =
      L * ∑ n ∈ 𝒞 1 (N - 1), (a (n + 1) - a n) * g (a (n + 1)) := by
    have hind : ∀ M : ℕ, 1 ≤ M → 𝒜 M * g (a M) + ∑ n ∈ 𝒞 1 (M - 1), 𝒜 n * (g (a n) - g (a (n + 1))) =
        ∑ n ∈ 𝒞 1 (M - 1), (𝒜 (n + 1 : ℕ) - 𝒜 n) * g (a (n + 1)) := by
      intro M hM; induction M, hM using 𝓀 with
      | base => simp
      | succ r hr ih =>
        rw [𝒽, show 𝒞 1 r = insert r (𝒞 1 (r - 1)) by ext x; simp; omega, 𝒪 (by simp; omega), 𝒪 (by simp; omega)]; linarith
    rw [hind N hN1, 𝒦]
    refine 𝒤 rfl fun n _ => ?_
    dsimp [a]; field_simp [hL0.ne']
  have herr_mertens : |(S N * g (a N) + ∑ n ∈ 𝒞 1 (N - 1), S n * (g (a n) - g (a (n + 1)))) -
      (𝒜 N * g (a N) + ∑ n ∈ 𝒞 1 (N - 1), 𝒜 n * (g (a n) - g (a (n + 1))))| ≤ 8 * K := by
    have hre : (S N * g (a N) + ∑ n ∈ 𝒞 1 (N - 1), S n * (g (a n) - g (a (n + 1)))) -
        (𝒜 N * g (a N) + ∑ n ∈ 𝒞 1 (N - 1), 𝒜 n * (g (a n) - g (a (n + 1)))) =
        (S N - 𝒜 N) * g (a N) + ∑ n ∈ 𝒞 1 (N - 1), (S n - 𝒜 n) * (g (a n) - g (a (n + 1))) := by
      have h1 : (S N * g (a N) + ∑ n ∈ 𝒞 1 (N - 1), S n * (g (a n) - g (a (n + 1)))) -
          (𝒜 N * g (a N) + ∑ n ∈ 𝒞 1 (N - 1), 𝒜 n * (g (a n) - g (a (n + 1)))) =
          (S N - 𝒜 N) * g (a N) + ((∑ n ∈ 𝒞 1 (N - 1), S n * (g (a n) - g (a (n + 1)))) -
            ∑ n ∈ 𝒞 1 (N - 1), 𝒜 n * (g (a n) - g (a (n + 1)))) := by ring
      rw [h1, ← 𝒻]; congr 1
      exact 𝒤 rfl fun n _ => by ring
    rw [hre]
    have hb1 : |(S N - 𝒜 N) * g (a N)| ≤ 4 * K := by
      rw [abs_mul]
      have h1 : |g (a N)| ≤ K := by
        rw [← sub_zero (g (a N)), ← hg1]
        have hlip := hglip (a N) (ha_mem N hN1 le_rfl) 1 ⟨by norm_num, le_rfl⟩
        have habs : |a N - 1| ≤ 1 := by
          have := ha_mem N hN1 le_rfl; rw [abs_of_nonpos (by linarith [this.2])]; linarith [this.1]
        exact hlip.trans (by nlinarith)
      exact mul_le_mul (mertens_first hN1) h1 (abs_nonneg _) (by norm_num)
    have hb2 : |∑ n ∈ 𝒞 1 (N - 1), (S n - 𝒜 n) * (g (a n) - g (a (n + 1)))| ≤ 4 * K := by
      have htel : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ 𝒞 1 (M - 1), (a (n + 1) - a n) = a M := by
        intro M hM; induction M, hM using 𝓀 with
        | base => simp [a]
        | succ r hr ih =>
          rw [𝒽, show 𝒞 1 r = insert r (𝒞 1 (r - 1)) by ext x; simp; omega, 𝒪 (by simp; omega), ih]; ring
      calc _ ≤ ∑ n ∈ 𝒞 1 (N - 1), |(S n - 𝒜 n) * (g (a n) - g (a (n + 1)))| := 𝒲 _ _
        _ ≤ ∑ n ∈ 𝒞 1 (N - 1), 4 * (K * (a (n + 1) - a n)) := by
            refine 𝒧 fun n hn => ?_
            have hn1 : 1 ≤ n := (𝒥.mp hn).1
            have hnN : n + 1 ≤ N := by have := (𝒥.mp hn).2; omega
            rw [abs_mul]
            have hlip := hglip (a n) (ha_mem n hn1 (by omega)) (a (n + 1)) (ha_mem (n + 1) (by omega) hnN)
            rw [abs_of_nonpos (sub_nonpos.mpr (ha_mono n hn1)), neg_sub] at hlip
            exact mul_le_mul (mertens_first hn1) hlip (abs_nonneg _) (by norm_num)
        _ = 4 * K * ∑ n ∈ 𝒞 1 (N - 1), (a (n + 1) - a n) := by
            rw [𝒦]; exact 𝒤 rfl fun n _ => by ring
        _ = 4 * K * a N := by rw [htel N hN1]
        _ ≤ 4 * K * 1 := mul_le_mul_of_nonneg_left (ha_mem N hN1 le_rfl).2 (by positivity)
        _ = 4 * K := mul_one _
    exact (abs_add_le _ _).trans (by linarith)
  have hgi : ∀ u v : ℝ, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → IntervalIntegrable g volume u v := fun u v hu hv =>
    (hgc.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hriem : |L * (∑ n ∈ 𝒞 1 (N - 1), (a (n + 1) - a n) * g (a (n + 1))) - L * ∫ t in (0 : ℝ)..(a N), g t| ≤ K := by
    have hpart : ∫ t in (0 : ℝ)..(a N), g t = ∑ n ∈ 𝒞 1 (N - 1), ∫ t in (a n)..(a (n + 1)), g t := by
      have hind : ∀ M : ℕ, 1 ≤ M → M ≤ N →
          ∫ t in (0 : ℝ)..(a M), g t = ∑ n ∈ 𝒞 1 (M - 1), ∫ t in (a n)..(a (n + 1)), g t := by
        intro M hM hMN; induction M, hM using 𝓀 with
        | base => simp [a]
        | succ r hr ih =>
          rw [𝒽, show 𝒞 1 r = insert r (𝒞 1 (r - 1)) by ext x; simp; omega, 𝒪 (by simp; omega), ← ih (by omega), add_comm (∫ t in (a r)..(a (r + 1)), g t)]
          exact (intervalIntegral.integral_add_adjacent_intervals
            (hgi 0 (a r) ⟨le_rfl, by norm_num⟩ (ha_mem r hr (by omega)))
            (hgi (a r) (a (r + 1)) (ha_mem r hr (by omega)) (ha_mem (r + 1) (by omega) hMN))).symm
      exact hind N hN1 le_rfl
    rw [hpart, ← mul_sub, abs_mul, abs_of_pos hL0, ← 𝒻]
    have hstep : ∀ n ∈ 𝒞 1 (N - 1), |(a (n + 1) - a n) * g (a (n + 1)) - ∫ t in (a n)..(a (n + 1)), g t| ≤
        (K / L) * (a (n + 1) - a n) := fun n hn => by
      have hn1 : 1 ≤ n := (𝒥.mp hn).1
      have hnN : n + 1 ≤ N := by have := (𝒥.mp hn).2; omega
      have hle := ha_mono n hn1
      have hconst : (a (n + 1) - a n) * g (a (n + 1)) = ∫ _t in (a n)..(a (n + 1)), g (a (n + 1)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hgi (a n) (a (n + 1)) (ha_mem n hn1 (by omega)) (ha_mem (n + 1) (by omega) hnN))]
      have hda : a (n + 1) - a n ≤ 1 / L := by
        dsimp [a]; rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ hL0.le
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        rw [← 𝓌 (by positivity) hn0.ne']
        have := 𝒭 (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) by positivity)
        have hq : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by push_cast; field_simp [hn0.ne']; ring
        have h1 : (1 : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hn1
        linarith
      calc |∫ t in (a n)..(a (n + 1)), (g (a (n + 1)) - g t)|
          ≤ ∫ t in (a n)..(a (n + 1)), |g (a (n + 1)) - g t| := intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ _t in (a n)..(a (n + 1)), (K * (a (n + 1) - a n)) := by
            refine intervalIntegral.integral_mono_on hle
              (intervalIntegrable_const.sub (hgi (a n) (a (n + 1)) (ha_mem n hn1 (by omega)) (ha_mem (n + 1) (by omega) hnN))).abs
              intervalIntegrable_const fun t ht => ?_
            have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans (ha_mem n hn1 (by omega)).1 ht.1, le_trans ht.2 (ha_mem (n + 1) (by omega) hnN).2⟩
            have hlip := hglip (a (n + 1)) (ha_mem (n + 1) (by omega) hnN) t ht_mem
            rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at hlip
            exact hlip.trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hK)
        _ = K * (a (n + 1) - a n) * (a (n + 1) - a n) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ K * (1 / L) * (a (n + 1) - a n) := by gcongr
        _ = (K / L) * (a (n + 1) - a n) := by ring
    have htel : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ 𝒞 1 (M - 1), (a (n + 1) - a n) = a M := by
      intro M hM; induction M, hM using 𝓀 with
      | base => simp [a]
      | succ r hr ih =>
        rw [𝒽, show 𝒞 1 r = insert r (𝒞 1 (r - 1)) by ext x; simp; omega, 𝒪 (by simp; omega), ih]; ring
    calc L * |∑ n ∈ 𝒞 1 (N - 1), ((a (n + 1) - a n) * g (a (n + 1)) - ∫ t in (a n)..(a (n + 1)), g t)|
        ≤ L * ∑ n ∈ 𝒞 1 (N - 1), |(a (n + 1) - a n) * g (a (n + 1)) - ∫ t in (a n)..(a (n + 1)), g t| :=
          mul_le_mul_of_nonneg_left (𝒲 _ _) hL0.le
      _ ≤ L * ∑ n ∈ 𝒞 1 (N - 1), (K / L) * (a (n + 1) - a n) :=
          mul_le_mul_of_nonneg_left (𝒧 hstep) hL0.le
      _ = K * a N := by rw [← 𝒦, htel N hN1]; field_simp [hL0.ne']
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left (ha_mem N hN1 le_rfl).2 hK
      _ = K := mul_one _
  have htail : |L * ∫ t in (a N)..(1 : ℝ), g t| ≤ B := by
    have haN := ha_mem N hN1 le_rfl
    have h1a : L * (1 - a N) ≤ 1 := by
      have h1 : L * (1 - a N) = 𝒜 (X / N) := by
        dsimp [a]; rw [𝓌 (by positivity) hNpos.ne', 𝓄]; field_simp [hL0.ne']
      rw [h1]
      have h2 := 𝒭 (show (0 : ℝ) < X / N by positivity)
      have h3 : X / N - 1 < 1 / N := by rw [div_sub_one hNpos.ne']; exact div_lt_div_of_pos_right (by linarith) hNpos
      have h4 : (1 : ℝ) / N ≤ 1 := by rw [div_le_one hNpos]; exact_mod_cast hN1
      linarith
    rw [abs_mul, abs_of_pos hL0]
    calc L * |∫ t in (a N)..(1 : ℝ), g t|
        ≤ L * ∫ t in (a N)..(1 : ℝ), |g t| := mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs haN.2) hL0.le
      _ ≤ L * ∫ _t in (a N)..(1 : ℝ), B := mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on haN.2 (hgi (a N) 1 haN ⟨by norm_num, le_rfl⟩).abs intervalIntegrable_const
            fun t ht => hgbd t ⟨le_trans haN.1 ht.1, ht.2⟩) hL0.le
      _ = L * (1 - a N) * B := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right h1a hB
      _ = B := one_mul _
  have hsplit_int : ∫ t in (0 : ℝ)..1, g t = (∫ t in (0 : ℝ)..(a N), g t) + ∫ t in (a N)..(1 : ℝ), g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hgi 0 (a N) ⟨le_rfl, by norm_num⟩ (ha_mem N hN1 le_rfl))
      (hgi (a N) 1 (ha_mem N hN1 le_rfl) ⟨by norm_num, le_rfl⟩)).symm
  rw [hsum_S, hsplit_int]
  have hcomb : (S N * g (a N) + ∑ n ∈ 𝒞 1 (N - 1), S n * (g (a n) - g (a (n + 1)))) -
      L * ((∫ t in (0 : ℝ)..(a N), g t) + ∫ t in (a N)..(1 : ℝ), g t) =
      ((S N * g (a N) + ∑ n ∈ 𝒞 1 (N - 1), S n * (g (a n) - g (a (n + 1)))) -
        (𝒜 N * g (a N) + ∑ n ∈ 𝒞 1 (N - 1), 𝒜 n * (g (a n) - g (a (n + 1))))) +
      (L * (∑ n ∈ 𝒞 1 (N - 1), (a (n + 1) - a n) * g (a (n + 1))) - L * ∫ t in (0 : ℝ)..(a N), g t) -
      L * ∫ t in (a N)..(1 : ℝ), g t := by linarith [hsum_log]
  rw [hcomb]
  calc _ ≤ |(S N * g (a N) + ∑ n ∈ 𝒞 1 (N - 1), S n * (g (a n) - g (a (n + 1)))) -
          (𝒜 N * g (a N) + ∑ n ∈ 𝒞 1 (N - 1), 𝒜 n * (g (a n) - g (a (n + 1))))| +
        |L * (∑ n ∈ 𝒞 1 (N - 1), (a (n + 1) - a n) * g (a (n + 1))) - L * ∫ t in (0 : ℝ)..(a N), g t| +
        |L * ∫ t in (a N)..(1 : ℝ), g t| := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 8 * K + K + B := add_le_add (add_le_add herr_mertens hriem) htail
    _ = 9 * K + B := by ring

lemma mt_psi_pos {s : ℝ} (hs : s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) : 0 < 𝒡 (√2 * s) := by
  have hsq2 : √2 < 2 := by nlinarith [𝒾 (by norm_num : (0 : ℝ) ≤ 2), 𝒯 2]
  have h1 : -(π / 2) < √2 * s := by nlinarith [hs.1, pi_gt_three, 𝒯 2]
  have h2 : √2 * s < π / 2 := by nlinarith [hs.2, pi_gt_three, 𝒯 2]
  exact 𝔵 ⟨h1, h2⟩

lemma mt_int_psi_pos : 0 < ∫ s in (-(1 / 2 : ℝ))..(1 / 2), 𝒡 (√2 * s) := by
  have hcont : Continuous (fun s : ℝ => 𝒡 (√2 * s)) :=
    𝒢.comp (continuous_const.mul continuous_id)
  exact intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
    (fun s hs => (mt_psi_pos ⟨hs.1.le, hs.2⟩).le) ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩

lemma mt_fubini_psi :
    let ψ : ℝ → ℝ := fun s => 𝒡 (√2 * s)
    2 * ∫ y in (0 : ℝ)..1, y * ∫ s in (-(1 / 2 : ℝ))..(1 / 2 - y), ψ s * ψ (s + y) =
      ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v := by
  intro ψ
  have hψc : Continuous ψ := 𝒢.comp (continuous_const.mul continuous_id)
  let I : Set ℝ := Icc (-(1 / 2 : ℝ)) (1 / 2)
  let J : Set ℝ := Icc (0 : ℝ) 1
  have hsymm : ∫ u in I, ∫ v in I, |u - v| * ψ u * ψ v =
      2 * ∫ u in I, ∫ v in I, (if u ≤ v then (v - u) * ψ u * ψ v else 0) := by
    let F : ℝ × ℝ → ℝ := fun p => if p.1 ≤ p.2 then (p.2 - p.1) * ψ p.1 * ψ p.2 else 0
    have hFm : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
    have hFc : Continuous (fun p : ℝ × ℝ => (p.2 - p.1) * ψ p.1 * ψ p.2) :=
      ((continuous_snd.sub continuous_fst).mul (hψc.comp continuous_fst)).mul (hψc.comp continuous_snd)
    have hFint : Integrable F ((volume.restrict I).prod (volume.restrict I)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have h1 : F = {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => (p.2 - p.1) * ψ p.1 * ψ p.2) := by
        ext p; simp [F, 𝒩]
      rw [h1]; exact (hFc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).indicator hFm
    let G : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then (p.1 - p.2) * ψ p.1 * ψ p.2 else 0
    have hGm : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} := measurableSet_le measurable_snd measurable_fst
    have hGint : Integrable G ((volume.restrict I).prod (volume.restrict I)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have h1 : G = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => (p.1 - p.2) * ψ p.1 * ψ p.2) := by
        ext p; simp [G, 𝒩]
      rw [h1]
      exact ((((continuous_fst.sub continuous_snd).mul (hψc.comp continuous_fst)).mul (hψc.comp continuous_snd)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).indicator hGm
    have hsw : ∫ u in I, ∫ v in I, G (u, v) = ∫ u in I, ∫ v in I, F (u, v) := by
      rw [integral_integral_swap (f := fun u v => G (u, v)) hGint]
      refine setIntegral_congr_fun measurableSet_Icc fun u _ => setIntegral_congr_fun measurableSet_Icc fun v _ => ?_
      dsimp [G, F]; split_ifs <;> ring
    have hadd_pt : ∀ u v : ℝ, |u - v| * ψ u * ψ v = F (u, v) + G (u, v) := fun u v => by
      dsimp [F, G]; by_cases h1 : u ≤ v
      · by_cases h2 : v ≤ u
        · have : u = v := le_antisymm h1 h2; subst this; simp
        · rw [if_pos h1, if_neg h2, abs_of_nonpos (by linarith)]; ring
      · rw [if_neg h1, if_pos (by linarith), abs_of_pos (by linarith)]; ring
    have hsum : ∫ u in I, ∫ v in I, |u - v| * ψ u * ψ v =
        (∫ u in I, ∫ v in I, F (u, v)) + ∫ u in I, ∫ v in I, G (u, v) := by
      rw [← integral_add hFint.integral_prod_left hGint.integral_prod_left]
      refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
      have huF : IntegrableOn (fun v => F (u, v)) I := by
        have : (fun v => F (u, v)) = (Ici u).indicator (fun v => (v - u) * ψ u * ψ v) := by ext v; simp [F, 𝒩]
        rw [this]
        exact (((continuous_id.sub continuous_const).mul continuous_const).mul hψc).continuousOn.integrableOn_compact isCompact_Icc |>.indicator measurableSet_Ici
      have huG : IntegrableOn (fun v => G (u, v)) I := by
        have : (fun v => G (u, v)) = (Iic u).indicator (fun v => (u - v) * ψ u * ψ v) := by ext v; simp [G, 𝒩]
        rw [this]
        exact (((continuous_const.sub continuous_id).mul continuous_const).mul hψc).continuousOn.integrableOn_compact isCompact_Icc |>.indicator measurableSet_Iic
      rw [← integral_add huF huG]
      exact setIntegral_congr_fun measurableSet_Icc fun v _ => hadd_pt u v
    rw [hsum, hsw, two_mul]
  have hrhs_eq : ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v =
      ∫ u in I, ∫ v in I, |u - v| * ψ u * ψ v := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  rw [hrhs_eq, hsymm]; congr 1
  let H : ℝ × ℝ → ℝ := fun p => if p.1 + p.2 ≤ 1 / 2 then p.2 * ψ p.1 * ψ (p.1 + p.2) else 0
  have hHm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ 1 / 2} :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hHc : Continuous (fun p : ℝ × ℝ => p.2 * ψ p.1 * ψ (p.1 + p.2)) :=
    (continuous_snd.mul (hψc.comp continuous_fst)).mul (hψc.comp (continuous_fst.add continuous_snd))
  have hHint : Integrable H ((volume.restrict I).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have h1 : H = {p : ℝ × ℝ | p.1 + p.2 ≤ 1 / 2}.indicator (fun p => p.2 * ψ p.1 * ψ (p.1 + p.2)) := by
      ext p; simp [H, 𝒩]
    rw [h1]; exact (hHc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).indicator hHm
  have hstep1 : ∫ u in I, ∫ v in I, (if u ≤ v then (v - u) * ψ u * ψ v else 0) =
      ∫ u in I, ∫ y in J, H (u, y) := by
    refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    have h0 := integral_sub_right_eq_self (μ := volume) (I.indicator fun v => if u ≤ v then (v - u) * ψ u * ψ v else 0) (-u)
    rw [← h0]; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [sub_neg_eq_add, add_comm y u, 𝒩, I, H, mem_Icc]
    by_cases h1 : 0 ≤ y ∧ y ≤ 1 ∧ u + y ≤ 1 / 2
    · have ha : -(1 / 2 : ℝ) ≤ u + y ∧ u + y ≤ 1 / 2 := ⟨by linarith [hu.1, h1.1], h1.2.2⟩
      have hb : u ≤ u + y := by linarith [h1.1]
      rw [if_pos ha, if_pos hb, if_pos ⟨h1.1, h1.2.1⟩, if_pos h1.2.2]; ring
    · by_cases h2 : -(1 / 2 : ℝ) ≤ u + y ∧ u + y ≤ 1 / 2
      · by_cases h3 : u ≤ u + y
        · exfalso; exact h1 ⟨by linarith, by linarith [hu.1, h2.2], h2.2⟩
        · rw [if_pos h2, if_neg h3]
          by_cases h4 : 0 ≤ y ∧ y ≤ 1
          · exfalso; exact h3 (by linarith [h4.1])
          · rw [if_neg h4]
      · rw [if_neg h2]
        by_cases h4 : 0 ≤ y ∧ y ≤ 1
        · rw [if_pos h4, if_neg (fun h5 => h2 ⟨by linarith [hu.1, h4.1], h5⟩)]
        · rw [if_neg h4]
  rw [hstep1, integral_integral_swap (f := fun u y => H (u, y)) hHint,
    intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  rw [intervalIntegral.integral_of_le (by linarith [hy.2]), ← integral_Icc_eq_integral_Ioc, ← integral_const_mul,
    ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [𝒩, H, mem_Icc]
  by_cases h1 : -(1 / 2 : ℝ) ≤ u ∧ u ≤ 1 / 2 - y
  · rw [if_pos h1, if_pos ⟨h1.1, by linarith [h1.2, hy.1]⟩, if_pos (by linarith [h1.2])]; ring
  · rw [if_neg h1]
    by_cases h2 : -(1 / 2 : ℝ) ≤ u ∧ u ≤ 1 / 2
    · rw [if_pos h2, if_neg (fun h3 => h1 ⟨h2.1, by linarith⟩)]
    · rw [if_neg h2]

lemma mt_window_moments {L : ℝ} (hL8 : 8 ≤ L) :
    let V : ℝ → ℝ := fun u => √(max 0 (𝒡 (√2 * (u / L)))) * 𝒰 (L / 2 - |u|)
    let ψ : ℝ → ℝ := fun s => 𝒡 (√2 * s)
    |(∫ u : ℝ, V u ^ 2) - L * ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ψ s| ≤ 4 ∧
    |(∫ u : ℝ, V u ^ 4) - L * ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ψ s ^ 2| ≤ 4 ∧
    ∀ y ∈ Icc (0 : ℝ) 1,
      |(∫ u : ℝ, V u ^ 2 * V (u + y * L) ^ 2) - L * ∫ s in (-(1 / 2 : ℝ))..(1 / 2 - y), ψ s * ψ (s + y)| ≤ 8 := by
  intro V ψ
  have hL0 : 0 < L := by linarith
  have hVc : Continuous V :=
    ((continuous_const.max (𝒢.comp (continuous_const.mul (continuous_id.div_const L)))).sqrt).mul
      (𝓶.comp (continuous_const.sub continuous_abs))
  have hV_supp : ∀ u, L / 2 ≤ |u| → V u = 0 := fun u hu => by
    dsimp [V]; rw [𝓳 (by linarith)]; ring
  have hV_sq_eq : ∀ u, |u| ≤ L / 2 - 1 → V u ^ 2 = ψ (u / L) := fun u hu => by
    have hmem : u / L ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      have ha := abs_le.mp hu
      exact ⟨by rw [le_div_iff₀ hL0]; linarith, by rw [div_le_iff₀ hL0]; linarith⟩
    have hpos := (mt_psi_pos hmem).le
    dsimp [V, ψ]; rw [𝓴 (by linarith), mul_one, 𝒾 (le_max_left _ _), max_eq_right hpos]
  have hV_01 : ∀ u, 0 ≤ V u ^ 2 ∧ V u ^ 2 ≤ 1 := fun u => by
    have h1 : 0 ≤ V u := mul_nonneg (𝒯 _) (𝓐 _)
    have h2 : V u ≤ 1 := by
      have ha : √(max 0 (𝒡 (√2 * (u / L)))) ≤ 1 := by
        rw [𝔧]; exact max_le (by norm_num) (𝓊 _)
      exact (mul_le_mul ha (𝓵 _) (𝓐 _) (by norm_num)).trans_eq (mul_one _)
    exact ⟨sq_nonneg _, by nlinarith⟩
  have hψ_01 : ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), 0 ≤ ψ s ∧ ψ s ≤ 1 := fun s hs =>
    ⟨(mt_psi_pos hs).le, 𝓊 _⟩
  have hsupp_int : ∀ (f : ℝ → ℝ), (∀ u, L / 2 ≤ |u| → f u = 0) → ∫ u : ℝ, f u = ∫ u in Icc (-L / 2) (L / 2), f u := fun f hf => by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [𝒩, mem_Icc]; split_ifs with hu
    · rfl
    · rw [not_and_or, not_le, not_le] at hu
      exact hf u (by rcases hu with h1 | h2; rw [abs_of_neg (by linarith)]; linarith; rw [abs_of_pos (by linarith)]; linarith)
  have hscale : ∀ (a b : ℝ) (g : ℝ → ℝ), a ≤ b →
      L * ∫ s in a..b, g s = ∫ u in (a * L)..(b * L), g (u / L) := fun a b g _ => by
    have h := intervalIntegral.integral_comp_div (f := g) (a := a * L) (b := b * L) hL0.ne'
    simp only [mul_div_cancel_right₀ _ hL0.ne', smul_eq_mul] at h; exact h.symm
  have hbd_meas : ∀ (g : ℝ → ℝ), Continuous g → (∀ u ∈ Icc (-L / 2) (L / 2), |g u| ≤ 2) →
      (∀ u ∈ Icc (-(L / 2 - 1)) (L / 2 - 1), g u = 0) →
      |∫ u in Icc (-L / 2) (L / 2), g u| ≤ 4 := fun g hgc hg2 hg0 => by
    have hle : ∫ u in Icc (-L / 2) (L / 2), |g u| ≤
        (∫ u in Icc (-L / 2) (-(L / 2 - 1)), (2 : ℝ)) + ∫ u in Icc (L / 2 - 1) (L / 2), (2 : ℝ) := by
      have h1 : ∫ u in Icc (-L / 2) (L / 2), |g u| =
          (∫ u in (-L / 2)..(-(L / 2 - 1)), |g u|) + (∫ u in (-(L / 2 - 1))..(L / 2 - 1), |g u|) +
          ∫ u in (L / 2 - 1)..(L / 2), |g u| := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
        have hi := fun a b => hgc.abs.intervalIntegrable (μ := volume) a b
        rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
          intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
      have hmid : ∫ u in (-(L / 2 - 1))..(L / 2 - 1), |g u| = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
        exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => by simp [hg0 u hu]
      rw [h1, hmid, add_zero, intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
      refine add_le_add
        (setIntegral_mono_on (hgc.abs.continuousOn.integrableOn_compact isCompact_Icc)
          (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
          fun u hu => hg2 u ⟨hu.1, by linarith [hu.2]⟩)
        (setIntegral_mono_on (hgc.abs.continuousOn.integrableOn_compact isCompact_Icc)
          (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
          fun u hu => hg2 u ⟨by linarith [hu.1], hu.2⟩)
    calc |∫ u in Icc (-L / 2) (L / 2), g u| ≤ ∫ u in Icc (-L / 2) (L / 2), |g u| := abs_integral_le_integral_abs
      _ ≤ (∫ _u in Icc (-L / 2) (-(L / 2 - 1)), (2 : ℝ)) + ∫ _u in Icc (L / 2 - 1) (L / 2), (2 : ℝ) := hle
      _ = 4 := by
          rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, 𝒷 (by linarith), 𝒷 (by linarith)]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hsupp_int (fun u => V u ^ 2) (fun u hu => by simp [hV_supp u hu]),
      hscale (-(1 / 2)) (1 / 2) ψ (by norm_num), show -(1 / 2 : ℝ) * L = -L / 2 by ring,
      show (1 / 2 : ℝ) * L = L / 2 by ring, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc]
    have hi1 : IntegrableOn (fun u : ℝ => V u ^ 2) (Icc (-L / 2) (L / 2)) :=
      (hVc.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have hi2 : IntegrableOn (fun u : ℝ => ψ (u / L)) (Icc (-L / 2) (L / 2)) :=
      (𝒢.comp (continuous_const.mul (continuous_id.div_const L))).continuousOn.integrableOn_compact isCompact_Icc
    rw [← integral_sub hi1 hi2]
    refine hbd_meas _ ((hVc.pow 2).sub (𝒢.comp (continuous_const.mul (continuous_id.div_const L))))
      (fun u hu => by
        have h1 := hV_01 u
        have h2 := hψ_01 (u / L) ⟨by rw [le_div_iff₀ hL0]; linarith [hu.1], by rw [div_le_iff₀ hL0]; linarith [hu.2]⟩
        rw [abs_le]; constructor <;> linarith)
      (fun u hu => by rw [hV_sq_eq u (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩), sub_self])
  · rw [hsupp_int (fun u => V u ^ 4) (fun u hu => by simp [hV_supp u hu]),
      hscale (-(1 / 2)) (1 / 2) (fun s => ψ s ^ 2) (by norm_num), show -(1 / 2 : ℝ) * L = -L / 2 by ring,
      show (1 / 2 : ℝ) * L = L / 2 by ring, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc]
    have hi1 : IntegrableOn (fun u : ℝ => V u ^ 4) (Icc (-L / 2) (L / 2)) :=
      (hVc.pow 4).continuousOn.integrableOn_compact isCompact_Icc
    have hi2 : IntegrableOn (fun u : ℝ => ψ (u / L) ^ 2) (Icc (-L / 2) (L / 2)) :=
      ((𝒢.comp (continuous_const.mul (continuous_id.div_const L))).pow 2).continuousOn.integrableOn_compact isCompact_Icc
    rw [← integral_sub hi1 hi2]
    refine hbd_meas _ ((hVc.pow 4).sub ((𝒢.comp (continuous_const.mul (continuous_id.div_const L))).pow 2))
      (fun u hu => by
        have h1 := hV_01 u
        have h2 := hψ_01 (u / L) ⟨by rw [le_div_iff₀ hL0]; linarith [hu.1], by rw [div_le_iff₀ hL0]; linarith [hu.2]⟩
        have h4 : 0 ≤ V u ^ 4 ∧ V u ^ 4 ≤ 1 := ⟨by positivity, by nlinarith [show V u ^ 4 = (V u ^ 2) ^ 2 by ring]⟩
        have hψ2 : 0 ≤ ψ (u / L) ^ 2 ∧ ψ (u / L) ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith⟩
        rw [abs_le]; constructor <;> linarith)
      (fun u hu => by
        have hsq := hV_sq_eq u (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩)
        rw [show V u ^ 4 = (V u ^ 2) ^ 2 by ring, hsq, sub_self])
  · intro y hy
    have hV_conv_supp : ∫ u : ℝ, V u ^ 2 * V (u + y * L) ^ 2 =
        ∫ u in Icc (-L / 2) (L / 2 - y * L), V u ^ 2 * V (u + y * L) ^ 2 := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [𝒩, mem_Icc]; split_ifs with hu
      · rfl
      · rw [not_and_or, not_le, not_le] at hu
        rcases hu with h1 | h2
        · have : L / 2 ≤ |u| := by rw [abs_of_neg (by linarith)]; linarith
          simp [hV_supp u this]
        · have : L / 2 ≤ |u + y * L| := by rw [abs_of_pos (by linarith)]; linarith
          simp [hV_supp (u + y * L) this]
    have hscale_y : L * ∫ s in (-(1 / 2 : ℝ))..(1 / 2 - y), ψ s * ψ (s + y) =
        ∫ u in Icc (-L / 2) (L / 2 - y * L), ψ (u / L) * ψ ((u + y * L) / L) := by
      rw [hscale (-(1 / 2)) (1 / 2 - y) (fun s => ψ s * ψ (s + y)) (by linarith [hy.2]),
        show -(1 / 2 : ℝ) * L = -L / 2 by ring, show (1 / 2 - y) * L = L / 2 - y * L by ring,
        intervalIntegral.integral_of_le (by nlinarith [hy.2]), ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
      rw [show (u + y * L) / L = u / L + y by field_simp [hL0.ne']]
    rw [hV_conv_supp, hscale_y]
    have hψcL : Continuous (fun u : ℝ => ψ (u / L) * ψ ((u + y * L) / L)) :=
      (𝒢.comp (continuous_const.mul (continuous_id.div_const L))).mul
        (𝒢.comp (continuous_const.mul ((continuous_id.add continuous_const).div_const L)))
    have hVc2 : Continuous (fun u : ℝ => V u ^ 2 * V (u + y * L) ^ 2) :=
      (hVc.pow 2).mul ((hVc.comp (continuous_id.add continuous_const)).pow 2)
    rw [← integral_sub (hVc2.continuousOn.integrableOn_compact isCompact_Icc) (hψcL.continuousOn.integrableOn_compact isCompact_Icc)]
    let diff : ℝ → ℝ := fun u => V u ^ 2 * V (u + y * L) ^ 2 - ψ (u / L) * ψ ((u + y * L) / L)
    have hdiff_bd : ∀ u ∈ Icc (-L / 2) (L / 2 - y * L), |diff u| ≤ 2 := fun u hu => by
      have h1 := hV_01 u; have h2 := hV_01 (u + y * L)
      have ha : u / L ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
        ⟨by rw [le_div_iff₀ hL0]; linarith [hu.1], by rw [div_le_iff₀ hL0]; nlinarith [hu.2, hy.1]⟩
      have hb : (u + y * L) / L ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
        ⟨by rw [le_div_iff₀ hL0]; nlinarith [hu.1, hy.1], by rw [div_le_iff₀ hL0]; linarith [hu.2]⟩
      have h3 := hψ_01 _ ha; have h4 := hψ_01 _ hb
      have hp1 : 0 ≤ V u ^ 2 * V (u + y * L) ^ 2 ∧ V u ^ 2 * V (u + y * L) ^ 2 ≤ 1 :=
        ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩
      have hp2 : 0 ≤ ψ (u / L) * ψ ((u + y * L) / L) ∧ ψ (u / L) * ψ ((u + y * L) / L) ≤ 1 :=
        ⟨mul_nonneg h3.1 h4.1, mul_le_one₀ h3.2 h4.1 h4.2⟩
      dsimp [diff]; rw [abs_le]; constructor <;> linarith
    have hdiff_zero : ∀ u ∈ Icc (-L / 2 + 1) (L / 2 - y * L - 1), diff u = 0 := fun u hu => by
      have hu1 : |u| ≤ L / 2 - 1 := abs_le.mpr ⟨by linarith [hu.1], by nlinarith [hu.2, hy.1]⟩
      have hu2 : |u + y * L| ≤ L / 2 - 1 := abs_le.mpr ⟨by nlinarith [hu.1, hy.1], by linarith [hu.2]⟩
      dsimp [diff]; rw [hV_sq_eq u hu1, hV_sq_eq (u + y * L) hu2, sub_self]
    by_cases hlen : L / 2 - y * L - (-L / 2) ≤ 4
    · calc |∫ u in Icc (-L / 2) (L / 2 - y * L), diff u|
          ≤ ∫ u in Icc (-L / 2) (L / 2 - y * L), |diff u| := abs_integral_le_integral_abs
        _ ≤ ∫ _u in Icc (-L / 2) (L / 2 - y * L), (2 : ℝ) :=
            setIntegral_mono_on ((hVc2.sub hψcL).abs.continuousOn.integrableOn_compact isCompact_Icc)
              (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc hdiff_bd
        _ = (L / 2 - y * L - (-L / 2)) * 2 := by
            rw [setIntegral_const, smul_eq_mul, 𝒷 (by nlinarith [hy.2])]
        _ ≤ 8 := by linarith
    · push Not at hlen
      have h1 : ∫ u in Icc (-L / 2) (L / 2 - y * L), |diff u| =
          (∫ u in (-L / 2)..(-L / 2 + 1), |diff u|) + (∫ u in (-L / 2 + 1)..(L / 2 - y * L - 1), |diff u|) +
          ∫ u in (L / 2 - y * L - 1)..(L / 2 - y * L), |diff u| := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
        have hi : ∀ a b, IntervalIntegrable (fun u => |diff u|) volume a b :=
          fun a b => (hVc2.sub hψcL).abs.intervalIntegrable (μ := volume) a b
        rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
          intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
      have hmid : ∫ u in (-L / 2 + 1)..(L / 2 - y * L - 1), |diff u| = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
        exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => by simp [hdiff_zero u hu]
      calc |∫ u in Icc (-L / 2) (L / 2 - y * L), diff u|
          ≤ ∫ u in Icc (-L / 2) (L / 2 - y * L), |diff u| := abs_integral_le_integral_abs
        _ = (∫ u in Icc (-L / 2) (-L / 2 + 1), |diff u|) + ∫ u in Icc (L / 2 - y * L - 1) (L / 2 - y * L), |diff u| := by
            rw [h1, hmid, add_zero, intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
              intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
        _ ≤ (∫ _u in Icc (-L / 2) (-L / 2 + 1), (2 : ℝ)) + ∫ _u in Icc (L / 2 - y * L - 1) (L / 2 - y * L), (2 : ℝ) :=
            add_le_add
              (setIntegral_mono_on ((hVc2.sub hψcL).abs.continuousOn.integrableOn_compact isCompact_Icc)
                (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
                fun u hu => hdiff_bd u ⟨hu.1, by linarith [hu.2]⟩)
              (setIntegral_mono_on ((hVc2.sub hψcL).abs.continuousOn.integrableOn_compact isCompact_Icc)
                (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
                fun u hu => hdiff_bd u ⟨by linarith [hu.1], hu.2⟩)
        _ = 4 := by
            rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, 𝒷 (by linarith), 𝒷 (by linarith)]; ring
        _ ≤ 8 := by norm_num

lemma lem_MPP_offdiag {L T : ℝ} {conv : ℝ → ℝ} (hL8 : 8 ≤ L) (_hT0 : 0 < T)
    (hconv_nn : ∀ y, 0 ≤ conv y) (hconv_le : ∀ y, conv y ≤ L) :
    let X := rexp L
    let N := ⌊X⌋₊
    |(1 / π) * ∑ m ∈ 𝒝 0 N, ∑ n ∈ 𝒝 0 N,
      (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
        ((if m = n then 0 else ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m - 𝒜 n))) +
         ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m + 𝒜 n)))| ≤ 100 * L ^ 4 * X := by
  intro X N
  have hL0 : 0 < L := by linarith
  have hX1 : 1 ≤ X := 𝓦 hL0.le
  have hcos_int : ∀ w : ℝ, w ≠ 0 → |∫ q₂ in T..(2 * T), 𝒡 (q₂ * w)| ≤ 2 / |w| := fun w hw => by
    have hderiv : ∀ x ∈ uIcc T (2 * T), HasDerivAt (fun t => 𝓑 (t * w) / w) (𝒡 (x * w)) x := fun x _ =>
      (((by simpa using (hasDerivAt_id x).mul_const w : HasDerivAt (fun t => t * w) w x).sin).div_const w).congr_deriv
        (by rw [mul_div_cancel_right₀ _ hw])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((𝒢.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _),
      ← sub_div, abs_div]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith [𝓚 (2 * T * w), 𝓚 (T * w)])) (abs_nonneg _)
  have hplus_bd : ∑ m ∈ 𝒝 0 N, ∑ n ∈ 𝒝 0 N,
      |(Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
        ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m + 𝒜 n))| ≤ 512 * L * X := by
    calc _ ≤ ∑ m ∈ 𝒝 0 N, ∑ n ∈ 𝒝 0 N, (2 * L) * ((Λ m / √(m : ℝ)) * (Λ n / √(n : ℝ))) := by
          refine 𝒧 fun m hm => 𝒧 fun n hn => ?_
          by_cases hm1 : m = 1
          · subst hm1; simp [𝓋]
          · by_cases hn1 : n = 1
            · subst hn1; simp [𝓋]
            · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by have := (𝒨.mp hm).1; omega : 2 ≤ m)
              have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by have := (𝒨.mp hn).1; omega : 2 ≤ n)
              have hlog4 : 1 ≤ 𝒜 m + 𝒜 n := by
                rw [← 𝓭 (by linarith) (by linarith), 𝓓 (by positivity)]
                linarith [𝓍, show (4 : ℝ) ≤ (m : ℝ) * n by nlinarith]
              have hci : |∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m + 𝒜 n))| ≤ 2 :=
                (hcos_int _ (by linarith)).trans (by rw [abs_of_pos (by linarith)]; exact div_le_self (by norm_num) hlog4)
              have hΛm : 0 ≤ Λ m := 𝒠
              have hΛn : 0 ≤ Λ n := 𝒠
              rw [abs_mul, abs_mul, abs_of_nonneg (hconv_nn _), abs_of_nonneg (by positivity : 0 ≤ Λ m * Λ n / (√(m : ℝ) * √(n : ℝ)))]
              calc (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
                    |∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m + 𝒜 n))|
                  ≤ (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * L * 2 := by gcongr; exact hconv_le _
                _ = 2 * L * ((Λ m / √(m : ℝ)) * (Λ n / √(n : ℝ))) := by ring
      _ = (2 * L) * (∑ m ∈ 𝒝 0 N, Λ m / √(m : ℝ)) * (∑ n ∈ 𝒝 0 N, Λ n / √(n : ℝ)) := by
          simp_rw [← 𝒦, ← 𝓨]; ring
      _ ≤ (2 * L) * (16 * √X) * (16 * √X) := by
          have hs := sum_vonMangoldt_div_sqrt_le hX1
          have hnn : 0 ≤ ∑ m ∈ 𝒝 0 N, Λ m / √(m : ℝ) := 𝓲 fun _ _ => div_nonneg 𝒠 (𝒯 _)
          gcongr
      _ = 512 * L * X := by nlinarith [𝒴 (by positivity : (0 : ℝ) ≤ X)]
  have hlt_bd : ∀ a b : ℕ, a ∈ 𝒝 0 N → b ∈ 𝒝 0 N → a < b →
      (Λ a * Λ b / (√(a : ℝ) * √(b : ℝ))) * L * |∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 a - 𝒜 b))| ≤
      2 * L ^ 3 * (√(b : ℝ) / (√(a : ℝ) * ((b : ℝ) - a))) := fun a b ha hb hab => by
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (𝒨.mp ha).1
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (𝒨.mp hb).1
    have hab_r : (a : ℝ) < b := by exact_mod_cast hab
    have hba0 : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr hab_r
    have haX : (a : ℝ) ≤ X := le_trans (by exact_mod_cast (𝒨.mp ha).2) (𝓃 (by positivity))
    have hbX : (b : ℝ) ≤ X := le_trans (by exact_mod_cast (𝒨.mp hb).2) (𝓃 (by positivity))
    have hΛa : Λ a ≤ L := 𝒹.trans ((𝒱 ha0 haX).trans_eq (𝓄 L))
    have hΛb : Λ b ≤ L := 𝒹.trans ((𝒱 hb0 hbX).trans_eq (𝓄 L))
    have hΛab : Λ a * Λ b ≤ L ^ 2 := by
      have := 𝒠 (n := a); have := 𝒠 (n := b)
      nlinarith only [hΛa, hΛb, this, ‹0 ≤ Λ a›]
    have hlg : ((b : ℝ) - a) / b ≤ 𝒜 b - 𝒜 a := by
      have h1 := 𝒭 (div_pos ha0 hb0)
      rw [𝓌 ha0.ne' hb0.ne'] at h1
      have h2 : 1 - (a : ℝ) / b = ((b : ℝ) - a) / b := by field_simp [hb0.ne']
      linarith
    have hne : 𝒜 a - 𝒜 b ≠ 0 := by
      have : (0 : ℝ) < ((b : ℝ) - a) / b := div_pos hba0 hb0
      linarith
    have habs : ((b : ℝ) - a) / b ≤ |𝒜 a - 𝒜 b| := by
      have : (0 : ℝ) < ((b : ℝ) - a) / b := div_pos hba0 hb0
      rw [abs_of_neg (by linarith)]; linarith
    have hci : |∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 a - 𝒜 b))| ≤ 2 * (b : ℝ) / ((b : ℝ) - a) := by
      calc _ ≤ 2 / |𝒜 a - 𝒜 b| := hcos_int _ hne
        _ ≤ 2 / (((b : ℝ) - a) / b) := div_le_div_of_nonneg_left (by norm_num) (div_pos hba0 hb0) habs
        _ = 2 * (b : ℝ) / ((b : ℝ) - a) := by field_simp [hb0.ne', hba0.ne']
    calc (Λ a * Λ b / (√(a : ℝ) * √(b : ℝ))) * L * |∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 a - 𝒜 b))|
        ≤ (L ^ 2 / (√(a : ℝ) * √(b : ℝ))) * L * (2 * (b : ℝ) / ((b : ℝ) - a)) := by gcongr
      _ = 2 * L ^ 3 * (√(b : ℝ) / (√(a : ℝ) * ((b : ℝ) - a))) := by
          have hsq : √(b : ℝ) * √(b : ℝ) = b := 𝒴 hb0.le
          have hs0 : √(b : ℝ) ≠ 0 := (𝒺.mpr hb0).ne'
          have has0 : √(a : ℝ) ≠ 0 := (𝒺.mpr ha0).ne'
          field_simp [hs0, has0, hba0.ne']; nlinarith only [hsq]
  have hhalf : ∑ n ∈ 𝒝 0 N, ∑ m ∈ 𝒝 0 N,
      (if m < n then √(n : ℝ) / (√(m : ℝ) * ((n : ℝ) - m)) else 0) ≤ 4 * L * X := by
    have hrow : ∀ n ∈ 𝒝 0 N,
        ∑ m ∈ 𝒝 0 N, (if m < n then √(n : ℝ) / (√(m : ℝ) * ((n : ℝ) - m)) else 0) ≤ 4 * L := fun n hn => by
      have hn1 : 1 ≤ n := (𝒨.mp hn).1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hnX : (n : ℝ) ≤ X := le_trans (by exact_mod_cast (𝒨.mp hn).2) (𝓃 (by positivity))
      have hlogn : 𝒜 n ≤ L := (𝒱 hn0 hnX).trans_eq (𝓄 L)
      have hpt : ∀ m ∈ 𝒝 0 N,
          (if m < n then √(n : ℝ) / (√(m : ℝ) * ((n : ℝ) - m)) else 0) ≤
          (2 / √(n : ℝ)) * (if m < n then 1 / √(m : ℝ) else 0) +
          2 * (if m < n then 1 / ((n - m : ℕ) : ℝ) else 0) := fun m hm => by
        by_cases hlt : m < n
        · simp only [if_pos hlt]
          have hm0 : (0 : ℝ) < m := by exact_mod_cast (𝒨.mp hm).1
          have hsub : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := 𝔉 hlt.le
          have hnm : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (by exact_mod_cast hlt)
          rw [hsub]
          by_cases hmid : (m : ℝ) ≤ (n : ℝ) / 2
          · have h1 : √(n : ℝ) / (√(m : ℝ) * ((n : ℝ) - m)) ≤ (2 / √(n : ℝ)) * (1 / √(m : ℝ)) := by
              have hsq : √(n : ℝ) * √(n : ℝ) = n := 𝒴 hn0.le
              have hsn : 0 < √(n : ℝ) := 𝒺.mpr hn0
              have hsm : 0 < √(m : ℝ) := 𝒺.mpr hm0
              rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith only [hsq, hmid, hsm, hsn]
            linarith only [h1, show (0 : ℝ) ≤ 2 * (1 / ((n : ℝ) - m)) by positivity]
          · push Not at hmid
            have hsm : √(n : ℝ) / 2 ≤ √(m : ℝ) := by
              have h1 : (√(n : ℝ) / 2) ^ 2 ≤ (√(m : ℝ)) ^ 2 := by
                rw [div_pow, 𝒾 hn0.le, 𝒾 hm0.le]; linarith only [hmid, hn0]
              nlinarith only [h1, 𝒯 (n : ℝ), 𝒯 (m : ℝ)]
            have h1 : √(n : ℝ) / (√(m : ℝ) * ((n : ℝ) - m)) ≤ 2 * (1 / ((n : ℝ) - m)) := by
              have hsm0 : 0 < √(m : ℝ) := 𝒺.mpr hm0
              rw [mul_one_div, div_le_div_iff₀ (by positivity) hnm]; nlinarith only [hsm, hnm]
            linarith only [h1, show (0 : ℝ) ≤ (2 / √(n : ℝ)) * (1 / √(m : ℝ)) by positivity]
        · simp [if_neg hlt]
      have hs1 : ∑ m ∈ 𝒝 0 N, (if m < n then 1 / √(m : ℝ) else 0) ≤ 2 * √(n : ℝ) := by
        calc _ ≤ ∑ m ∈ 𝒝 0 n, (1 / √(m : ℝ)) := by
              rw [← 𝓎]
              exact 𝒬 (fun m hm => by simp at hm ⊢; omega) fun _ _ _ => by positivity
          _ ≤ 2 * √(n : ℝ) := sum_inv_sqrt_le n
      have hs2 : ∑ m ∈ 𝒝 0 N, (if m < n then 1 / ((n - m : ℕ) : ℝ) else 0) ≤ 1 + 𝒜 n := by
        rw [← 𝓎]
        have hinj : 𝔌 (fun m : ℕ => n - m) ((𝒝 0 N).filter fun m => m < n) := fun a ha b hb hab => by
          simp only [𝔟, 𝓼, 𝒨] at ha hb; dsimp only at hab; omega
        rw [show ∑ m ∈ (𝒝 0 N).filter (fun m => m < n), 1 / ((n - m : ℕ) : ℝ) =
            ∑ k ∈ ((𝒝 0 N).filter fun m => m < n).image (fun m => n - m), 1 / (k : ℝ) from
            (𝓸 (f := fun k : ℕ => 1 / (k : ℝ)) hinj).symm]
        calc _ ≤ ∑ k ∈ 𝒞 1 n, (1 / (k : ℝ)) := 𝒬 (fun k hk => by
                obtain ⟨m, hm, rfl⟩ := 𝓣.mp hk; simp at hm ⊢; omega) fun _ _ _ => by positivity
          _ ≤ 1 + 𝒜 n := sum_inv_Icc_le n hn1
      calc ∑ m ∈ 𝒝 0 N, (if m < n then √(n : ℝ) / (√(m : ℝ) * ((n : ℝ) - m)) else 0)
          ≤ ∑ m ∈ 𝒝 0 N, ((2 / √(n : ℝ)) * (if m < n then 1 / √(m : ℝ) else 0) +
              2 * (if m < n then 1 / ((n - m : ℕ) : ℝ) else 0)) := 𝒧 hpt
        _ = (2 / √(n : ℝ)) * (∑ m ∈ 𝒝 0 N, (if m < n then 1 / √(m : ℝ) else 0)) +
              2 * (∑ m ∈ 𝒝 0 N, (if m < n then 1 / ((n - m : ℕ) : ℝ) else 0)) := by
              rw [𝓁, 𝒦, 𝒦]
        _ ≤ (2 / √(n : ℝ)) * (2 * √(n : ℝ)) + 2 * (1 + 𝒜 n) :=
              add_le_add (mul_le_mul_of_nonneg_left hs1 (by positivity)) (mul_le_mul_of_nonneg_left hs2 (by norm_num))
        _ = 4 + 2 * (1 + 𝒜 n) := by field_simp [(𝒺.mpr hn0).ne']; ring
        _ ≤ 4 * L := by linarith only [hlogn, hL8]
    calc _ ≤ ∑ _n ∈ 𝒝 0 N, (4 * L) := 𝒧 hrow
      _ = (N : ℝ) * (4 * L) := by rw [𝓹, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      _ ≤ X * (4 * L) := mul_le_mul_of_nonneg_right (𝓃 (by positivity)) (by positivity)
      _ = 4 * L * X := by ring
  have hminus_bd : ∑ m ∈ 𝒝 0 N, ∑ n ∈ 𝒝 0 N,
      |(Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
        (if m = n then 0 else ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m - 𝒜 n)))| ≤ 40 * L ^ 4 * X := by
    have hterm : ∀ m ∈ 𝒝 0 N, ∀ n ∈ 𝒝 0 N,
        |(Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
          (if m = n then 0 else ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m - 𝒜 n)))| ≤
        (if m < n then 2 * L ^ 3 * (√(n : ℝ) / (√(m : ℝ) * ((n : ℝ) - m))) else 0) +
        (if n < m then 2 * L ^ 3 * (√(m : ℝ) / (√(n : ℝ) * ((m : ℝ) - n))) else 0) := fun m hm n hn => by
      by_cases hmn : m = n
      · subst hmn; simp
      · have hΛm : 0 ≤ Λ m := 𝒠
        have hΛn : 0 ≤ Λ n := 𝒠
        simp only [if_neg hmn, abs_mul, abs_of_nonneg (hconv_nn _),
          abs_of_nonneg (by positivity : 0 ≤ Λ m * Λ n / (√(m : ℝ) * √(n : ℝ)))]
        have hcL : (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
              |∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m - 𝒜 n))| ≤
            (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * L *
              |∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m - 𝒜 n))| := by gcongr; exact hconv_le _
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · rw [if_pos hlt, if_neg (not_lt_of_gt hlt), add_zero]
          exact hcL.trans (hlt_bd m n hm hn hlt)
        · rw [if_neg (not_lt_of_gt hgt), if_pos hgt, zero_add]
          have hcos_eq : ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m - 𝒜 n)) =
              ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 n - 𝒜 m)) :=
            intervalIntegral.integral_congr fun q₂ _ => by
              rw [show q₂ * (𝒜 m - 𝒜 n) = -(q₂ * (𝒜 n - 𝒜 m)) by ring, 𝔆]
          rw [hcos_eq, mul_comm (Λ m) (Λ n), mul_comm (√(m : ℝ)) (√(n : ℝ))]
          rw [hcos_eq, mul_comm (Λ m) (Λ n), mul_comm (√(m : ℝ)) (√(n : ℝ))] at hcL
          exact hcL.trans (hlt_bd n m hn hm hgt)
    calc _ ≤ ∑ m ∈ 𝒝 0 N, ∑ n ∈ 𝒝 0 N,
            ((if m < n then 2 * L ^ 3 * (√(n : ℝ) / (√(m : ℝ) * ((n : ℝ) - m))) else 0) +
             (if n < m then 2 * L ^ 3 * (√(m : ℝ) / (√(n : ℝ) * ((m : ℝ) - n))) else 0)) := 𝒧 fun m hm => 𝒧 fun n hn => hterm m hm n hn
      _ = (2 * L ^ 3) * (∑ n ∈ 𝒝 0 N, ∑ m ∈ 𝒝 0 N,
            (if m < n then √(n : ℝ) / (√(m : ℝ) * ((n : ℝ) - m)) else 0)) +
          (2 * L ^ 3) * (∑ m ∈ 𝒝 0 N, ∑ n ∈ 𝒝 0 N,
            (if n < m then √(m : ℝ) / (√(n : ℝ) * ((m : ℝ) - n)) else 0)) := by
          simp_rw [𝓁]; congr 1
          · rw [𝓺, 𝒦]; refine 𝒤 rfl fun n _ => ?_
            rw [𝒦]; exact 𝒤 rfl fun m _ => by split_ifs <;> ring
          · rw [𝒦]; refine 𝒤 rfl fun m _ => ?_
            rw [𝒦]; exact 𝒤 rfl fun n _ => by split_ifs <;> ring
      _ ≤ (2 * L ^ 3) * (4 * L * X) + (2 * L ^ 3) * (4 * L * X) :=
          add_le_add (mul_le_mul_of_nonneg_left hhalf (by positivity)) (mul_le_mul_of_nonneg_left hhalf (by positivity))
      _ = 16 * L ^ 4 * X := by ring
      _ ≤ 40 * L ^ 4 * X := by nlinarith only [show (0 : ℝ) ≤ L ^ 4 * X by positivity]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
  have htri : |∑ m ∈ 𝒝 0 N, ∑ n ∈ 𝒝 0 N,
      (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
        ((if m = n then 0 else ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m - 𝒜 n))) +
         ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m + 𝒜 n)))| ≤
      40 * L ^ 4 * X + 512 * L * X := by
    calc _ ≤ ∑ m ∈ 𝒝 0 N, |∑ n ∈ 𝒝 0 N, _| := 𝒲 _ _
      _ ≤ ∑ m ∈ 𝒝 0 N, ∑ n ∈ 𝒝 0 N,
            (|(Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
              (if m = n then 0 else ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m - 𝒜 n)))| +
             |(Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
              ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m + 𝒜 n))|) := by
          refine 𝒧 fun m _ => (𝒲 _ _).trans (𝒧 fun n _ => ?_)
          rw [mul_add]; exact abs_add_le _ _
      _ = (∑ m ∈ 𝒝 0 N, ∑ n ∈ 𝒝 0 N, _) + (∑ m ∈ 𝒝 0 N, ∑ n ∈ 𝒝 0 N, _) := by
          simp_rw [𝓁]
      _ ≤ 40 * L ^ 4 * X + 512 * L * X := add_le_add hminus_bd hplus_bd
  have h1pi : 1 / π ≤ 1 := by rw [div_le_one pi_pos]; linarith [pi_gt_three]
  have hL3 : 512 * L * X ≤ 60 * L ^ 4 * X := by
    have hL2 : 64 ≤ L ^ 2 := by nlinarith only [hL8]
    have : 512 ≤ 60 * L ^ 3 := by nlinarith only [hL8, hL2]
    calc 512 * L * X = 512 * (L * X) := by ring
      _ ≤ (60 * L ^ 3) * (L * X) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 60 * L ^ 4 * X := by ring
  exact (mul_le_mul h1pi htri (abs_nonneg _) (by norm_num)).trans (by linarith only [hL3])

lemma lem_MPP_asymp {L c T : ℝ} (hL8 : 8 ≤ L) (hc4 : 4 ≤ c) (hT0 : 0 < T) :
    let V : ℝ → ℝ := fun u => √(max 0 (𝒡 (√2 * (u / L)))) * 𝒰 (L / 2 - |u|)
    Adm V L c →
    let X := rexp L
    let ψ : ℝ → ℝ := fun s => 𝒡 (√2 * s)
    |(∫ q : ℝ × ℝ in Icc T (2 * T) ×ˢ Icc T (2 * T), Phi V (q.1 - q.2) ^ 2 * PX X q.1 * PX X q.2) -
      (T / (2 * π)) * L ^ 3 * ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v| ≤
      300 * T * L ^ 2 + 100 * L ^ 4 * X + 1200 * X * (2 + 𝒜 (c * L)) := by
  intro V hv X ψ
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hX1 : 1 ≤ X := 𝓦 hL0.le
  set N := ⌊X⌋₊
  let I₁ : Set ℝ := Icc T (2 * T)
  let I : Set (ℝ × ℝ) := I₁ ×ˢ I₁
  let conv : ℝ → ℝ := fun y => ∫ u : ℝ, V u ^ 2 * V (u + y) ^ 2
  have hconv_nn : ∀ y, 0 ≤ conv y := fun y => integral_nonneg fun u => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hconv_le : ∀ y, conv y ≤ L := fun y => by
    have h0 : conv y = ∫ u in Icc (-L / 2) (L / 2), V u ^ 2 * V (u + y) ^ 2 := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [𝒩, mem_Icc]; split_ifs with hu
      · rfl
      · rw [not_and_or, not_le, not_le] at hu
        have hge : L / 2 ≤ |u| := by
          rcases hu with h1 | h2; rw [abs_of_neg (by linarith)]; linarith; rw [abs_of_pos (by linarith)]; linarith
        simp [hv.supp u hge]
    rw [h0]
    calc ∫ u in Icc (-L / 2) (L / 2), V u ^ 2 * V (u + y) ^ 2
        ≤ ∫ _u in Icc (-L / 2) (L / 2), (1 : ℝ) :=
          setIntegral_mono_on (((hv.smooth.continuous.pow 2).mul ((hv.smooth.continuous.comp (continuous_id.add continuous_const)).pow 2)).continuousOn.integrableOn_compact isCompact_Icc)
            (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc fun u _ => by
              have h1 : V u ^ 2 ≤ 1 := by nlinarith [hv.nonneg u, hv.le_one u]
              have h2 : V (u + y) ^ 2 ≤ 1 := by nlinarith [hv.nonneg (u + y), hv.le_one (u + y)]
              exact mul_le_one₀ h1 (sq_nonneg _) h2
      _ = L := by rw [setIntegral_const, smul_eq_mul, mul_one, 𝒷 (by linarith)]; ring
  have hPhi2_int : Integrable (fun r : ℝ => Phi V r ^ 2) := hv.integrable_Phi_sq
  have hpsi2_int : Integrable (fun r : ℝ => psiEnv L c r ^ 2) := integrable_psiEnv_sq hL8 hc4
  have hinner_eval : ∀ q₂ : ℝ, ∫ q₁ : ℝ, Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂ =
      (2 / π) * ∑ m ∈ 𝒝 0 N, ∑ n ∈ 𝒝 0 N,
        (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
          (𝒡 (q₂ * 𝒜 m) * 𝒡 (q₂ * 𝒜 n)) := fun q₂ => by
    have hsh : ∫ q₁ : ℝ, Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂ =
        (∫ r : ℝ, Phi V r ^ 2 * PX X (q₂ + r)) * PX X q₂ := by
      rw [integral_mul_const]
      have h0 := integral_sub_right_eq_self (μ := volume) (fun r => Phi V r ^ 2 * PX X (q₂ + r)) q₂
      rw [← h0]; congr 1
      exact integral_congr_ae (Eventually.of_forall fun q₁ => by dsimp only; rw [show q₂ + (q₁ - q₂) = q₁ by ring])
    have hint_r : ∀ a : ℝ, ∫ r : ℝ, Phi V r ^ 2 * 𝒡 ((q₂ + r) * a) = 𝒡 (q₂ * a) * (2 * π * conv a) := fun a => by
      have htrig : (fun r : ℝ => Phi V r ^ 2 * 𝒡 ((q₂ + r) * a)) =
          fun r => 𝒡 (q₂ * a) * (Phi V r ^ 2 * 𝒡 (r * a)) - 𝓑 (q₂ * a) * (Phi V r ^ 2 * 𝓑 (r * a)) := by
        ext r; rw [add_mul, 𝔇]; ring
      have hi_cos : Integrable (fun r : ℝ => Phi V r ^ 2 * 𝒡 (r * a)) :=
        hPhi2_int.mono' ((hv.continuous_Phi.pow 2).mul (𝒢.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
          (Eventually.of_forall fun r => by
            rw [𝒣, abs_mul, abs_of_nonneg (sq_nonneg _)]
            exact (mul_le_mul_of_nonneg_left (𝒿 _) (sq_nonneg _)).trans_eq (mul_one _))
      have hi_sin : Integrable (fun r : ℝ => Phi V r ^ 2 * 𝓑 (r * a)) :=
        hPhi2_int.mono' ((hv.continuous_Phi.pow 2).mul (𝔶.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
          (Eventually.of_forall fun r => by
            rw [𝒣, abs_mul, abs_of_nonneg (sq_nonneg _)]
            exact (mul_le_mul_of_nonneg_left (𝓚 _) (sq_nonneg _)).trans_eq (mul_one _))
      have hsin0 : ∫ r : ℝ, Phi V r ^ 2 * 𝓑 (r * a) = 0 := by
        have h0 := integral_sub_left_eq_self (fun r : ℝ => Phi V r ^ 2 * 𝓑 (r * a)) volume 0
        have hneg : ∫ r : ℝ, Phi V (0 - r) ^ 2 * 𝓑 ((0 - r) * a) = -∫ r : ℝ, Phi V r ^ 2 * 𝓑 (r * a) := by
          rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun r => ?_)
          dsimp only; rw [zero_sub, hv.Phi_even, neg_mul, 𝔨]; ring
        linarith
      rw [htrig, integral_sub (hi_cos.const_mul _) (hi_sin.const_mul _),
        integral_const_mul, integral_const_mul, hsin0, mul_zero, sub_zero, hv.int_Phi_sq_cos a]
    have hP_int : ∫ r : ℝ, Phi V r ^ 2 * PX X (q₂ + r) =
        -2 * ∑ m ∈ 𝒝 0 N, (Λ m / √(m : ℝ)) * conv (𝒜 m) * 𝒡 (q₂ * 𝒜 m) := by
      have hexp : (fun r : ℝ => Phi V r ^ 2 * PX X (q₂ + r)) =
          fun r => -(1 / π) * ∑ m ∈ 𝒝 0 N, (Λ m / √(m : ℝ)) * (Phi V r ^ 2 * 𝒡 ((q₂ + r) * 𝒜 m)) := by
        ext r; dsimp [PX]; rw [← mul_assoc, mul_comm (Phi V r ^ 2) (-(1 / π)), mul_assoc, 𝒦]
        congr 1; exact 𝒤 rfl fun m _ => by ring
      have hint_m : ∀ m ∈ 𝒝 0 N, Integrable (fun r : ℝ => (Λ m / √(m : ℝ)) * (Phi V r ^ 2 * 𝒡 ((q₂ + r) * 𝒜 m))) := fun m _ =>
        (hPhi2_int.mono' ((hv.continuous_Phi.pow 2).mul (𝒢.comp ((continuous_const.add continuous_id).mul continuous_const))).aestronglyMeasurable
          (Eventually.of_forall fun r => by
            change ‖Phi V r ^ 2 * 𝒡 ((q₂ + r) * 𝒜 m)‖ ≤ Phi V r ^ 2
            rw [𝒣, abs_mul, abs_of_nonneg (sq_nonneg _)]
            exact (mul_le_mul_of_nonneg_left (𝒿 _) (sq_nonneg _)).trans_eq (mul_one _))).const_mul _
      rw [hexp, integral_const_mul, integral_finsetSum _ hint_m]
      have hterm : ∀ m ∈ 𝒝 0 N,
          ∫ r : ℝ, (Λ m / √(m : ℝ)) * (Phi V r ^ 2 * 𝒡 ((q₂ + r) * 𝒜 m)) =
            (2 * π) * ((Λ m / √(m : ℝ)) * conv (𝒜 m) * 𝒡 (q₂ * 𝒜 m)) := fun m _ => by
        rw [integral_const_mul, hint_r]; ring
      rw [𝒤 rfl hterm, ← 𝒦]; field_simp [pi_ne_zero]
    rw [hsh, hP_int]
    have hPX_q : PX X q₂ = -(1 / π) * ∑ n ∈ 𝒝 0 N, Λ n / √(n : ℝ) * 𝒡 (q₂ * 𝒜 n) := rfl
    rw [hPX_q, show (-2 * ∑ m ∈ 𝒝 0 N, (Λ m / √(m : ℝ)) * conv (𝒜 m) * 𝒡 (q₂ * 𝒜 m)) *
        (-(1 / π) * ∑ n ∈ 𝒝 0 N, Λ n / √(n : ℝ) * 𝒡 (q₂ * 𝒜 n)) =
        (2 / π) * ((∑ m ∈ 𝒝 0 N, (Λ m / √(m : ℝ)) * conv (𝒜 m) * 𝒡 (q₂ * 𝒜 m)) *
          ∑ n ∈ 𝒝 0 N, Λ n / √(n : ℝ) * 𝒡 (q₂ * 𝒜 n)) by ring, 𝓨]
    congr 1; refine 𝒤 rfl fun m _ => ?_
    rw [𝒦]; refine 𝒤 rfl fun n _ => by ring
  have htrunc : |(∫ q in I, Phi V (q.1 - q.2) ^ 2 * PX X q.1 * PX X q.2) -
      ∫ q₂ in I₁, ∫ q₁ : ℝ, Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂| ≤
      1200 * X * (2 + 𝒜 (c * L)) := by
    have hI_int : IntegrableOn (fun q : ℝ × ℝ => Phi V (q.1 - q.2) ^ 2 * PX X q.1 * PX X q.2) I :=
      ((((hv.continuous_Phi.comp (continuous_fst.sub continuous_snd)).pow 2).mul
        ((continuous_PX X).comp continuous_fst)).mul ((continuous_PX X).comp continuous_snd)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hI_prod : Integrable (fun q : ℝ × ℝ => Phi V (q.1 - q.2) ^ 2 * PX X q.1 * PX X q.2)
        ((volume.restrict I₁).prod (volume.restrict I₁)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hI_int
    have hLHS : ∫ q in I, Phi V (q.1 - q.2) ^ 2 * PX X q.1 * PX X q.2 =
        ∫ q₂ in I₁, ∫ q₁ in I₁, Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂ := by
      dsimp only [I]
      rw [Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hI_int),
        integral_integral_swap (f := fun q₁ q₂ => Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂) hI_prod]
    have hfull_int : ∀ q₂ : ℝ, Integrable (fun q₁ : ℝ => Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂) := fun q₂ =>
      ((hPhi2_int.comp_sub_right q₂).const_mul (36 * X)).mono'
        ((((hv.continuous_Phi.comp (continuous_id.sub continuous_const)).pow 2).mul (continuous_PX X)).mul continuous_const).aestronglyMeasurable
        (Eventually.of_forall fun q₁ => by
          rw [𝒣, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
          have h1 := abs_PX_le hX1 q₁; have h2 := abs_PX_le hX1 q₂
          calc Phi V (q₁ - q₂) ^ 2 * |PX X q₁| * |PX X q₂|
              ≤ Phi V (q₁ - q₂) ^ 2 * (6 * √X) * (6 * √X) := by gcongr
            _ = 36 * X * Phi V (q₁ - q₂) ^ 2 := by nlinarith [𝒴 (by positivity : (0 : ℝ) ≤ X)])
    have hRHS_cont : Continuous (fun q₂ : ℝ => ∫ q₁ : ℝ, Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂) := by
      have : (fun q₂ : ℝ => ∫ q₁ : ℝ, Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂) =
          fun q₂ => (2 / π) * ∑ m ∈ 𝒝 0 N, ∑ n ∈ 𝒝 0 N,
            (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
              (𝒡 (q₂ * 𝒜 m) * 𝒡 (q₂ * 𝒜 n)) := funext hinner_eval
      rw [this]
      exact continuous_const.mul (continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun n _ =>
        continuous_const.mul ((𝒢.comp (continuous_id.mul continuous_const)).mul
          (𝒢.comp (continuous_id.mul continuous_const))))
    have htail_int : IntegrableOn (fun q₂ : ℝ => ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - q₂) ^ 2) I₁ := by
      have h1 : EqOn (fun q₂ : ℝ => ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - q₂) ^ 2)
          (fun q₂ => (∫ r in Ioi (q₂ - T), psiEnv L c r ^ 2) + ∫ r in Ioi (2 * T - q₂), psiEnv L c r ^ 2) I₁ := fun q₂ _ => by
        dsimp only
        have hset : I₁ᶜ = Iio T ∪ Ioi (2 * T) := by
          ext q₁; simp only [I₁, mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
        rw [hset, setIntegral_union (by rw [𝓽]; intro r h1 h2; simp at h1 h2; linarith)
          measurableSet_Ioi (hpsi2_int.comp_sub_right q₂).integrableOn (hpsi2_int.comp_sub_right q₂).integrableOn]
        congr 1
        · rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
            ← integral_sub_left_eq_self ((Ioi (q₂ - T)).indicator (fun r => psiEnv L c r ^ 2)) volume q₂]
          refine integral_congr_ae (Eventually.of_forall fun q₁ => ?_)
          simp only [𝒩, mem_Iio, mem_Ioi]; by_cases hc : q₁ < T
          · rw [if_pos hc, if_pos (by linarith), ← psiEnv_even, neg_sub]
          · rw [if_neg hc, if_neg (by linarith)]
        · rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
            ← integral_sub_right_eq_self (μ := volume) ((Ioi (2 * T - q₂)).indicator (fun r => psiEnv L c r ^ 2)) q₂]
          refine integral_congr_ae (Eventually.of_forall fun q₁ => ?_)
          simp only [𝒩, mem_Ioi]; by_cases hc : 2 * T < q₁
          · rw [if_pos hc, if_pos (by linarith)]
          · rw [if_neg hc, if_neg (by linarith)]
      have hanti : AntitoneOn (fun q₂ : ℝ => ∫ r in Ioi (q₂ - T), psiEnv L c r ^ 2) I₁ :=
        fun a _ b _ hab => setIntegral_mono_set hpsi2_int.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall (Ioi_subset_Ioi (by linarith)))
      have hmono : MonotoneOn (fun q₂ : ℝ => ∫ r in Ioi (2 * T - q₂), psiEnv L c r ^ 2) I₁ :=
        fun a _ b _ hab => setIntegral_mono_set hpsi2_int.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall (Ioi_subset_Ioi (by linarith)))
      exact ((hanti.integrableOn_isCompact isCompact_Icc).add (hmono.integrableOn_isCompact isCompact_Icc)).congr
        (ae_restrict_of_forall_mem measurableSet_Icc fun q₂ hq₂ => (h1 hq₂).symm)
    rw [hLHS, ← integral_sub hI_prod.integral_prod_right (hRHS_cont.continuousOn.integrableOn_compact isCompact_Icc)]
    calc _ ≤ ∫ q₂ in I₁, |(∫ q₁ in I₁, Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂) -
            ∫ q₁ : ℝ, Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂| := abs_integral_le_integral_abs
      _ ≤ ∫ q₂ in I₁, (36 * X) * ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - q₂) ^ 2 := by
          refine setIntegral_mono_on (hI_prod.integral_prod_right.sub (hRHS_cont.continuousOn.integrableOn_compact isCompact_Icc)).abs
            (htail_int.const_mul _) measurableSet_Icc fun q₂ _ => ?_
          have hsub_c : (∫ q₁ in I₁, Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂) -
              ∫ q₁ : ℝ, Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂ =
              -(∫ q₁ in I₁ᶜ, Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂) := by
            rw [← integral_add_compl measurableSet_Icc (hfull_int q₂)]; ring
          rw [hsub_c, abs_neg, ← integral_const_mul]
          calc |∫ q₁ in I₁ᶜ, Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂|
              ≤ ∫ q₁ in I₁ᶜ, |Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂| := abs_integral_le_integral_abs
            _ ≤ ∫ q₁ in I₁ᶜ, (36 * X) * psiEnv L c (q₁ - q₂) ^ 2 := by
                refine setIntegral_mono_on (hfull_int q₂).integrableOn.abs
                  ((hpsi2_int.comp_sub_right q₂).const_mul _).integrableOn measurableSet_Icc.compl fun q₁ _ => ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
                have hP : Phi V (q₁ - q₂) ^ 2 ≤ psiEnv L c (q₁ - q₂) ^ 2 := by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv.Phi_le _) 2
                have h1 := abs_PX_le hX1 q₁; have h2 := abs_PX_le hX1 q₂
                calc Phi V (q₁ - q₂) ^ 2 * |PX X q₁| * |PX X q₂|
                    ≤ psiEnv L c (q₁ - q₂) ^ 2 * (6 * √X) * (6 * √X) := by gcongr
                  _ = 36 * X * psiEnv L c (q₁ - q₂) ^ 2 := by nlinarith [𝒴 (by positivity : (0 : ℝ) ≤ X)]
      _ = (36 * X) * ∫ q₂ in I₁, ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - q₂) ^ 2 := integral_const_mul _ _
      _ ≤ (36 * X) * (32 + 16 * 𝒜 (c * L)) := mul_le_mul_of_nonneg_left (lem_bilin_tail_int hL8 hc4 hT0) (by positivity)
      _ ≤ 1200 * X * (2 + 𝒜 (c * L)) := by
          have : 0 ≤ 𝒜 (c * L) := 𝓉 (by nlinarith)
          nlinarith [show (0 : ℝ) ≤ X by positivity]
  have hmain_int : ∫ q₂ in I₁, ∫ q₁ : ℝ, Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂ =
      (T / π) * (∑ n ∈ 𝒝 0 N, (Λ n ^ 2 / (n : ℝ)) * conv (𝒜 n)) +
      (1 / π) * ∑ m ∈ 𝒝 0 N, ∑ n ∈ 𝒝 0 N,
        (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
          ((if m = n then 0 else ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m - 𝒜 n))) +
           ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m + 𝒜 n))) := by
    have hfun : EqOn (fun q₂ : ℝ => ∫ q₁ : ℝ, Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂)
        (fun q₂ => (2 / π) * ∑ m ∈ 𝒝 0 N, ∑ n ∈ 𝒝 0 N,
          (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
            (𝒡 (q₂ * 𝒜 m) * 𝒡 (q₂ * 𝒜 n))) I₁ := fun q₂ _ => hinner_eval q₂
    have hint_m : ∀ m ∈ 𝒝 0 N, IntervalIntegrable (fun q₂ : ℝ => ∑ n ∈ 𝒝 0 N,
        (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
          (𝒡 (q₂ * 𝒜 m) * 𝒡 (q₂ * 𝒜 n))) volume T (2 * T) := fun m _ =>
      (continuous_finsetSum _ fun n _ => continuous_const.mul ((𝒢.comp (continuous_id.mul continuous_const)).mul
        (𝒢.comp (continuous_id.mul continuous_const)))).intervalIntegrable _ _
    rw [setIntegral_congr_fun measurableSet_Icc hfun, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint_m]
    have hpair : ∀ m ∈ 𝒝 0 N, ∀ n ∈ 𝒝 0 N,
        ∫ q₂ in T..(2 * T), (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
            (𝒡 (q₂ * 𝒜 m) * 𝒡 (q₂ * 𝒜 n)) =
          (1 / 2) * ((Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
            ((if m = n then T else ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m - 𝒜 n))) +
             ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m + 𝒜 n)))) := fun m _ n _ => by
      rw [intervalIntegral.integral_const_mul]
      have hcc : EqOn (fun q₂ => 𝒡 (q₂ * 𝒜 m) * 𝒡 (q₂ * 𝒜 n))
          (fun q₂ => (1 / 2) * (𝒡 (q₂ * (𝒜 m - 𝒜 n)) + 𝒡 (q₂ * (𝒜 m + 𝒜 n)))) (uIcc T (2 * T)) :=
        fun q₂ _ => by
          have h1 := 𝔴 (q₂ * 𝒜 m) (q₂ * 𝒜 n)
          have h2 := 𝔇 (q₂ * 𝒜 m) (q₂ * 𝒜 n)
          rw [← mul_sub] at h1; rw [← mul_add] at h2; dsimp only; linarith
      have hi_m : IntervalIntegrable (fun q₂ : ℝ => 𝒡 (q₂ * (𝒜 m - 𝒜 n))) volume T (2 * T) :=
        (𝒢.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
      have hi_p : IntervalIntegrable (fun q₂ : ℝ => 𝒡 (q₂ * (𝒜 m + 𝒜 n))) volume T (2 * T) :=
        (𝒢.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
      rw [intervalIntegral.integral_congr hcc, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hi_m hi_p]
      by_cases hmn : m = n
      · subst hmn; simp only [ite_true, sub_self, mul_zero, 𝔳, intervalIntegral.integral_const, smul_eq_mul,
          show 2 * T - T = T by ring, mul_one]; ring
      · simp only [if_neg hmn]; ring
    have hsum_m : ∀ m ∈ 𝒝 0 N,
        ∫ q₂ in T..(2 * T), ∑ n ∈ 𝒝 0 N, (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
            (𝒡 (q₂ * 𝒜 m) * 𝒡 (q₂ * 𝒜 n)) =
          (1 / 2) * ∑ n ∈ 𝒝 0 N, (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
            ((if m = n then T else ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m - 𝒜 n))) +
             ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m + 𝒜 n))) := fun m hm => by
      have hint_n : ∀ n ∈ 𝒝 0 N, IntervalIntegrable (fun q₂ : ℝ =>
          (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
            (𝒡 (q₂ * 𝒜 m) * 𝒡 (q₂ * 𝒜 n))) volume T (2 * T) := fun n _ =>
        (continuous_const.mul ((𝒢.comp (continuous_id.mul continuous_const)).mul
          (𝒢.comp (continuous_id.mul continuous_const)))).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hint_n, 𝒤 rfl (fun n hn => hpair m hm n hn), ← 𝒦]
    rw [𝒤 rfl hsum_m, ← 𝒦, ← mul_assoc, show (2 / π) * (1 / 2) = 1 / π by ring]
    have hsplit_mn : ∀ m ∈ 𝒝 0 N,
        ∑ n ∈ 𝒝 0 N, (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
            ((if m = n then T else ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m - 𝒜 n))) +
             ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m + 𝒜 n))) =
        T * ((Λ m ^ 2 / (m : ℝ)) * conv (𝒜 m)) +
        ∑ n ∈ 𝒝 0 N, (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
            ((if m = n then 0 else ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m - 𝒜 n))) +
             ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m + 𝒜 n))) := fun m hm => by
      have hterm_eq : ∀ n ∈ 𝒝 0 N,
          (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
              ((if m = n then T else ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m - 𝒜 n))) +
               ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m + 𝒜 n))) =
          (if m = n then T * ((Λ m ^ 2 / (m : ℝ)) * conv (𝒜 m)) else 0) +
          (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
              ((if m = n then 0 else ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m - 𝒜 n))) +
               ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m + 𝒜 n))) := fun n _ => by
        by_cases hmn : m = n
        · subst hmn; simp only [ite_true, 𝒴 (𝒳 m)]; ring
        · simp only [if_neg hmn, zero_add]
      rw [𝒤 rfl hterm_eq, 𝓁, 𝔘, if_pos hm]
    rw [𝒤 rfl hsplit_mn, 𝓁, ← 𝒦]; ring
  have hoff := lem_MPP_offdiag hL8 hT0 hconv_nn hconv_le
  dsimp only at hoff
  have hdiag : |(T / π) * (∑ n ∈ 𝒝 0 N, (Λ n ^ 2 / (n : ℝ)) * conv (𝒜 n)) -
      (T / (2 * π)) * L ^ 3 * ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v| ≤
      300 * T * L ^ 2 := by
    have hwm := mt_window_moments hL8
    let g₀ : ℝ → ℝ := fun y => y * ∫ s in (-(1 / 2 : ℝ))..(1 / 2 - y), ψ s * ψ (s + y)
    have hψc : Continuous ψ := 𝒢.comp (continuous_const.mul continuous_id)
    have hg0_lip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g₀ x - g₀ y| ≤ 4 * |x - y| := fun x hx y hy => by
      have hψ_lip : ∀ a b : ℝ, |ψ a - ψ b| ≤ √2 * |a - b| := fun a b => by
        dsimp [ψ]
        calc |𝒡 (√2 * a) - 𝒡 (√2 * b)| ≤ |√2 * a - √2 * b| := 𝔷 _ _
          _ = √2 * |a - b| := by rw [← mul_sub, abs_mul, abs_of_nonneg (𝒯 _)]
      have hψ_1 : ∀ s, |ψ s| ≤ 1 := fun s => 𝒿 _
      have hh_bd : ∀ z ∈ Icc (0 : ℝ) 1, |∫ s in (-(1 / 2 : ℝ))..(1 / 2 - z), ψ s * ψ (s + z)| ≤ 1 := fun z hz => by
        calc _ ≤ ∫ s in (-(1 / 2 : ℝ))..(1 / 2 - z), |ψ s * ψ (s + z)| :=
              intervalIntegral.abs_integral_le_integral_abs (by linarith [hz.2])
          _ ≤ ∫ _s in (-(1 / 2 : ℝ))..(1 / 2 - z), (1 : ℝ) :=
              intervalIntegral.integral_mono_on (by linarith [hz.2])
                ((hψc.mul (hψc.comp (continuous_id.add continuous_const))).abs.intervalIntegrable _ _)
                intervalIntegrable_const fun s _ => by rw [abs_mul]; exact mul_le_one₀ (hψ_1 _) (abs_nonneg _) (hψ_1 _)
          _ = 1 - z := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
          _ ≤ 1 := by linarith [hz.1]
      have hh_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
          |(∫ s in (-(1 / 2 : ℝ))..(1 / 2 - a), ψ s * ψ (s + a)) -
           (∫ s in (-(1 / 2 : ℝ))..(1 / 2 - b), ψ s * ψ (s + b))| ≤ 3 * (b - a) := fun a b ha hab hb => by
        have hsp : ∫ s in (-(1 / 2 : ℝ))..(1 / 2 - a), ψ s * ψ (s + a) =
            (∫ s in (-(1 / 2 : ℝ))..(1 / 2 - b), ψ s * ψ (s + a)) +
            ∫ s in (1 / 2 - b)..(1 / 2 - a), ψ s * ψ (s + a) :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((hψc.mul (hψc.comp (continuous_id.add continuous_const))).intervalIntegrable _ _)
            ((hψc.mul (hψc.comp (continuous_id.add continuous_const))).intervalIntegrable _ _)).symm
        have hi_a : IntervalIntegrable (fun s : ℝ => ψ s * ψ (s + a)) volume (-(1 / 2 : ℝ)) (1 / 2 - b) :=
          (hψc.mul (hψc.comp (continuous_id.add continuous_const))).intervalIntegrable _ _
        have hi_b : IntervalIntegrable (fun s : ℝ => ψ s * ψ (s + b)) volume (-(1 / 2 : ℝ)) (1 / 2 - b) :=
          (hψc.mul (hψc.comp (continuous_id.add continuous_const))).intervalIntegrable _ _
        rw [hsp, add_sub_right_comm, ← intervalIntegral.integral_sub hi_a hi_b]
        have h1 : |∫ s in (-(1 / 2 : ℝ))..(1 / 2 - b), (ψ s * ψ (s + a) - ψ s * ψ (s + b))| ≤ 2 * (b - a) := by
          calc _ ≤ ∫ s in (-(1 / 2 : ℝ))..(1 / 2 - b), |ψ s * ψ (s + a) - ψ s * ψ (s + b)| :=
                intervalIntegral.abs_integral_le_integral_abs (by linarith)
            _ ≤ ∫ _s in (-(1 / 2 : ℝ))..(1 / 2 - b), (2 * (b - a)) :=
                intervalIntegral.integral_mono_on (by linarith)
                  (((hψc.mul (hψc.comp (continuous_id.add continuous_const))).sub
                    (hψc.mul (hψc.comp (continuous_id.add continuous_const)))).abs.intervalIntegrable _ _)
                  intervalIntegrable_const fun s _ => by
                    rw [← mul_sub, abs_mul]
                    have hsq2 : √2 ≤ 2 := by nlinarith [𝒾 (by norm_num : (0 : ℝ) ≤ 2), 𝒯 2]
                    calc |ψ s| * |ψ (s + a) - ψ (s + b)| ≤ 1 * (√2 * |(s + a) - (s + b)|) :=
                          mul_le_mul (hψ_1 _) (hψ_lip _ _) (abs_nonneg _) (by norm_num)
                      _ = √2 * (b - a) := by rw [one_mul, show (s + a) - (s + b) = -(b - a) by ring, abs_neg, abs_of_nonneg (by linarith)]
                      _ ≤ 2 * (b - a) := mul_le_mul_of_nonneg_right hsq2 (by linarith)
            _ = (1 - b) * (2 * (b - a)) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
            _ ≤ 1 * (2 * (b - a)) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
            _ = 2 * (b - a) := one_mul _
        have h2 : |∫ s in (1 / 2 - b)..(1 / 2 - a), ψ s * ψ (s + a)| ≤ b - a := by
          calc _ ≤ ∫ s in (1 / 2 - b)..(1 / 2 - a), |ψ s * ψ (s + a)| :=
                intervalIntegral.abs_integral_le_integral_abs (by linarith)
            _ ≤ ∫ _s in (1 / 2 - b)..(1 / 2 - a), (1 : ℝ) :=
                intervalIntegral.integral_mono_on (by linarith)
                  ((hψc.mul (hψc.comp (continuous_id.add continuous_const))).abs.intervalIntegrable _ _)
                  intervalIntegrable_const fun s _ => by rw [abs_mul]; exact mul_le_one₀ (hψ_1 _) (abs_nonneg _) (hψ_1 _)
            _ = b - a := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
        exact (abs_add_le _ _).trans (by linarith)
      have hh_sym : |(∫ s in (-(1 / 2 : ℝ))..(1 / 2 - x), ψ s * ψ (s + x)) -
          (∫ s in (-(1 / 2 : ℝ))..(1 / 2 - y), ψ s * ψ (s + y))| ≤ 3 * |x - y| := by
        rcases le_total x y with hxy | hyx
        · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]; exact hh_lip x y hx.1 hxy hy.2
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hh_lip y x hy.1 hyx hx.2
      dsimp [g₀]
      have hre : x * (∫ s in (-(1 / 2 : ℝ))..(1 / 2 - x), ψ s * ψ (s + x)) -
          y * (∫ s in (-(1 / 2 : ℝ))..(1 / 2 - y), ψ s * ψ (s + y)) =
          (x - y) * (∫ s in (-(1 / 2 : ℝ))..(1 / 2 - x), ψ s * ψ (s + x)) +
          y * ((∫ s in (-(1 / 2 : ℝ))..(1 / 2 - x), ψ s * ψ (s + x)) -
               (∫ s in (-(1 / 2 : ℝ))..(1 / 2 - y), ψ s * ψ (s + y))) := by ring
      rw [hre]
      calc _ ≤ |(x - y) * _| + |y * _| := abs_add_le _ _
        _ = |x - y| * |_| + |y| * |_| := by rw [abs_mul, abs_mul]
        _ ≤ |x - y| * 1 + 1 * (3 * |x - y|) :=
            add_le_add (mul_le_mul_of_nonneg_left (hh_bd x hx) (abs_nonneg _))
              (mul_le_mul (by rw [abs_of_nonneg hy.1]; exact hy.2) hh_sym (abs_nonneg _) (by norm_num))
        _ = 4 * |x - y| := by ring
    have hg0_cont : ContinuousOn g₀ (Icc (0 : ℝ) 1) := by
      rw [Metric.continuousOn_iff]; intro x hx ε hε
      refine ⟨ε / 4, by positivity, fun y hy hxy => ?_⟩
      rw [𝔲] at hxy ⊢
      exact (hg0_lip y hy x hx).trans_lt (by linarith)
    have hg0_bd : ∀ y ∈ Icc (0 : ℝ) 1, |g₀ y| ≤ 1 := fun y hy => by
      have h1 := hg0_lip y hy 1 ⟨by norm_num, le_rfl⟩
      have hg1 : g₀ 1 = 0 := by dsimp [g₀]; norm_num
      rw [hg1, sub_zero] at h1
      dsimp [g₀]; rw [abs_mul, abs_of_nonneg hy.1]
      calc y * |∫ s in (-(1 / 2 : ℝ))..(1 / 2 - y), ψ s * ψ (s + y)|
          ≤ 1 * (∫ s in (-(1 / 2 : ℝ))..(1 / 2 - y), (1 : ℝ)) := by
            refine mul_le_mul hy.2 ((intervalIntegral.abs_integral_le_integral_abs (by linarith [hy.2])).trans
              (intervalIntegral.integral_mono_on (by linarith [hy.2])
                ((hψc.mul (hψc.comp (continuous_id.add continuous_const))).abs.intervalIntegrable _ _)
                intervalIntegrable_const fun s _ => by rw [abs_mul]; exact mul_le_one₀ (𝒿 _) (abs_nonneg _) (𝒿 _))) (abs_nonneg _) (by norm_num)
        _ = 1 - y := by rw [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
        _ ≤ 1 := by linarith [hy.1]
    have habel := abel_mertens_smooth (by linarith : (2 : ℝ) ≤ L) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 1)
      (by dsimp [g₀]; norm_num) hg0_cont hg0_lip hg0_bd
    have hstep_pp : |(∑ n ∈ 𝒝 0 N, (Λ n ^ 2 / (n : ℝ)) * conv (𝒜 n)) -
        ∑ n ∈ 𝒝 0 N, (Λ n * 𝒜 n / (n : ℝ)) * conv (𝒜 n)| ≤ 192 * L := by
      rw [← 𝒻]
      calc _ ≤ ∑ n ∈ 𝒝 0 N, |((Λ n ^ 2 / (n : ℝ)) * conv (𝒜 n) - (Λ n * 𝒜 n / (n : ℝ)) * conv (𝒜 n))| := 𝒲 _ _
        _ ≤ ∑ n ∈ 𝒝 0 N, L * ((Λ n * 𝒜 n - Λ n ^ 2) / (n : ℝ)) := by
            refine 𝒧 fun n _ => ?_
            have h1 : (Λ n ^ 2 / (n : ℝ)) * conv (𝒜 n) - (Λ n * 𝒜 n / (n : ℝ)) * conv (𝒜 n) =
                -(conv (𝒜 n) * ((Λ n * 𝒜 n - Λ n ^ 2) / (n : ℝ))) := by ring
            have hnn : 0 ≤ (Λ n * 𝒜 n - Λ n ^ 2) / (n : ℝ) :=
              div_nonneg (by nlinarith [𝒠 (n := n), 𝒹 (n := n)]) (𝒳 _)
            rw [h1, abs_neg, abs_mul, abs_of_nonneg (hconv_nn _), abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_right (hconv_le _) hnn
        _ = L * ∑ n ∈ 𝒝 0 N, (Λ n * 𝒜 n - Λ n ^ 2) / (n : ℝ) := (𝒦 _ _ _).symm
        _ ≤ L * 192 := mul_le_mul_of_nonneg_left (sum_vonMangoldt_pp_le N) hL0.le
        _ = 192 * L := by ring
    have hstep_win : |(∑ n ∈ 𝒝 0 N, (Λ n * 𝒜 n / (n : ℝ)) * conv (𝒜 n)) -
        L ^ 2 * ∑ n ∈ 𝒝 0 N, (Λ n / (n : ℝ)) * g₀ (𝒜 n / L)| ≤ 12 * L ^ 2 := by
      rw [𝒦, ← 𝒻]
      have hN1 : 1 ≤ N := 𝔈 (by norm_num; linarith)
      have hmert : ∑ n ∈ 𝒝 0 N, Λ n / (n : ℝ) ≤ L + 4 := by
        rw [show 𝒝 0 N = 𝒞 1 N by ext x; simp; omega]
        have h1 := (abs_sub_le_iff.mp (mertens_first hN1)).1
        have hlogN : 𝒜 N ≤ L := (𝒱 (by exact_mod_cast hN1) (𝓃 (by positivity))).trans_eq (𝓄 L)
        linarith
      calc _ ≤ ∑ n ∈ 𝒝 0 N, |(Λ n * 𝒜 n / (n : ℝ)) * conv (𝒜 n) - L ^ 2 * ((Λ n / (n : ℝ)) * g₀ (𝒜 n / L))| := 𝒲 _ _
        _ ≤ ∑ n ∈ 𝒝 0 N, (8 * L) * (Λ n / (n : ℝ)) := by
            refine 𝒧 fun n hn => ?_
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (𝒨.mp hn).1
            have hnX : (n : ℝ) ≤ X := le_trans (by exact_mod_cast (𝒨.mp hn).2) (𝓃 (by positivity))
            have hlog_nn : 0 ≤ 𝒜 n := 𝓉 hn1
            have hlog_le : 𝒜 n ≤ L := (𝒱 (by linarith) hnX).trans_eq (𝓄 L)
            have hy_mem : 𝒜 n / L ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hlog_nn hL0.le, (div_le_one hL0).mpr hlog_le⟩
            have hrew : (Λ n * 𝒜 n / (n : ℝ)) * conv (𝒜 n) - L ^ 2 * ((Λ n / (n : ℝ)) * g₀ (𝒜 n / L)) =
                (Λ n / (n : ℝ)) * 𝒜 n * (conv (𝒜 n / L * L) -
                  L * ∫ s in (-(1 / 2 : ℝ))..(1 / 2 - 𝒜 n / L), ψ s * ψ (s + 𝒜 n / L)) := by
              dsimp [g₀]; rw [div_mul_cancel₀ _ hL0.ne']; field_simp [hL0.ne']
            rw [hrew, abs_mul, abs_mul, abs_of_nonneg (div_nonneg 𝒠 (𝒳 _)),
              abs_of_nonneg hlog_nn]
            calc (Λ n / (n : ℝ)) * 𝒜 n * |conv (𝒜 n / L * L) - _|
                ≤ (Λ n / (n : ℝ)) * L * 8 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (div_nonneg 𝒠 (𝒳 _)))
                    (hwm.2.2 _ hy_mem) (abs_nonneg _) (by positivity)
              _ = (8 * L) * (Λ n / (n : ℝ)) := by ring
        _ = (8 * L) * ∑ n ∈ 𝒝 0 N, Λ n / (n : ℝ) := (𝒦 _ _ _).symm
        _ ≤ (8 * L) * (L + 4) := mul_le_mul_of_nonneg_left hmert (by positivity)
        _ ≤ 12 * L ^ 2 := by nlinarith
    have hmain_eq : (T / (2 * π)) * L ^ 3 * ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v =
        (T / π) * (L ^ 2 * (L * ∫ y in (0 : ℝ)..1, g₀ y)) := by
      rw [← mt_fubini_psi]; ring
    rw [hmain_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < T / π)]
    have h3 : |(∑ n ∈ 𝒝 0 N, (Λ n ^ 2 / (n : ℝ)) * conv (𝒜 n)) - L ^ 2 * (L * ∫ y in (0 : ℝ)..1, g₀ y)| ≤
        192 * L + 12 * L ^ 2 + 37 * L ^ 2 := by
      have hre : (∑ n ∈ 𝒝 0 N, (Λ n ^ 2 / (n : ℝ)) * conv (𝒜 n)) - L ^ 2 * (L * ∫ y in (0 : ℝ)..1, g₀ y) =
          ((∑ n ∈ 𝒝 0 N, (Λ n ^ 2 / (n : ℝ)) * conv (𝒜 n)) -
            ∑ n ∈ 𝒝 0 N, (Λ n * 𝒜 n / (n : ℝ)) * conv (𝒜 n)) +
          ((∑ n ∈ 𝒝 0 N, (Λ n * 𝒜 n / (n : ℝ)) * conv (𝒜 n)) -
            L ^ 2 * ∑ n ∈ 𝒝 0 N, (Λ n / (n : ℝ)) * g₀ (𝒜 n / L)) +
          L ^ 2 * ((∑ n ∈ 𝒝 0 N, (Λ n / (n : ℝ)) * g₀ (𝒜 n / L)) - L * ∫ y in (0 : ℝ)..1, g₀ y) := by ring
      rw [hre]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      rw [abs_mul, abs_of_nonneg (sq_nonneg L)]
      have h3c : L ^ 2 * |(∑ n ∈ 𝒝 0 N, (Λ n / (n : ℝ)) * g₀ (𝒜 n / L)) - L * ∫ y in (0 : ℝ)..1, g₀ y| ≤ 37 * L ^ 2 := by
        calc _ ≤ L ^ 2 * (9 * 4 + 1) := mul_le_mul_of_nonneg_left habel (sq_nonneg L)
          _ = 37 * L ^ 2 := by ring
      linarith
    have h4 : 192 * L + 12 * L ^ 2 + 37 * L ^ 2 ≤ 300 * L ^ 2 := by nlinarith
    have hpi : T / π ≤ T := div_le_self hT0.le (by linarith [pi_gt_three])
    calc (T / π) * |(∑ n ∈ 𝒝 0 N, (Λ n ^ 2 / (n : ℝ)) * conv (𝒜 n)) - L ^ 2 * (L * ∫ y in (0 : ℝ)..1, g₀ y)|
        ≤ T * (300 * L ^ 2) := mul_le_mul hpi (h3.trans h4) (abs_nonneg _) hT0.le
      _ = 300 * T * L ^ 2 := by ring
  have hcomb : (∫ q in I, Phi V (q.1 - q.2) ^ 2 * PX X q.1 * PX X q.2) -
      (T / (2 * π)) * L ^ 3 * ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v =
      ((∫ q in I, Phi V (q.1 - q.2) ^ 2 * PX X q.1 * PX X q.2) -
        ∫ q₂ in I₁, ∫ q₁ : ℝ, Phi V (q₁ - q₂) ^ 2 * PX X q₁ * PX X q₂) +
      ((T / π) * (∑ n ∈ 𝒝 0 N, (Λ n ^ 2 / (n : ℝ)) * conv (𝒜 n)) -
        (T / (2 * π)) * L ^ 3 * ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v) +
      (1 / π) * ∑ m ∈ 𝒝 0 N, ∑ n ∈ 𝒝 0 N,
        (Λ m * Λ n / (√(m : ℝ) * √(n : ℝ))) * conv (𝒜 m) *
          ((if m = n then 0 else ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m - 𝒜 n))) +
           ∫ q₂ in T..(2 * T), 𝒡 (q₂ * (𝒜 m + 𝒜 n))) := by linarith [hmain_int]
  rw [hcomb]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  exact (add_le_add (add_le_add htrunc hdiag) hoff).trans (by linarith)

lemma lem_h3_t_main_part {lam T L ℓ M a b I₁₀ I₂₀ J₀ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hL_def : L = lam * ℓ) (hL8 : 8 ≤ L) (hℓ4 : 4 ≤ ℓ) (hT0 : 0 < T)
    (hI₁₀ : 0 < I₁₀) (hI₁₀_le : I₁₀ ≤ 1) (hI₂₀_nn : 0 ≤ I₂₀) (hI₂₀_le : I₂₀ ≤ 1)
    (hJ₀_nn : 0 ≤ J₀) (hJ₀_le : J₀ ≤ 1)
    (hM_def : M = T / (2 * π) * (ℓ + 2 * 𝒜 2 - 1))
    (ha_lb : I₁₀ / 2 ≤ a) (hb_nn : 0 ≤ b)
    (ha_err : |a - I₁₀| ≤ 4 / L) (hb_err : |b - I₂₀| ≤ 4 / L) :
    let D₀ := (I₁₀ / 2) ^ 2
    let R := (I₂₀ + lam ^ 2 * J₀) / (lam * I₁₀ ^ 2)
    let m₀ := T * (ℓ + 2 * 𝒜 2 - 1) ^ 2 / (4 * π ^ 2)
    |(2 * π * b * L * m₀ + (T / (2 * π)) * L ^ 3 * J₀) / (L ^ 2 * a ^ 2) - R * M| ≤
      (200 / (lam ^ 2 * I₁₀ ^ 2) / D₀) * (M / ℓ) := by
  intro D₀ R m₀
  have hL0 : 0 < L := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hD0_pos : 0 < D₀ := by dsimp [D₀]; positivity
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_lb
  have hD0_le : D₀ ≤ a ^ 2 := by dsimp [D₀]; nlinarith only [ha_lb, hI₁₀]
  have h4L : 4 / L ≤ 1 := (div_le_one hL0).mpr (by linarith)
  have ha_le : a ≤ 2 := by linarith only [h4L, hI₁₀_le, (abs_sub_le_iff.mp ha_err).1]
  have hb_le : b ≤ 2 := by linarith only [h4L, hI₂₀_le, (abs_sub_le_iff.mp hb_err).1]
  have hlog2_gt : 1 < 2 * 𝒜 2 := by
    rw [show 2 * 𝒜 2 = 𝒜 (2 ^ 2) by rw [𝓂]; norm_num, 𝓅 (by norm_num)]
    linarith [𝓍]
  have hlog2_le : 2 * 𝒜 2 - 1 ≤ 1 := by
    have : 𝒜 2 ≤ 1 := by rw [𝓆 (by norm_num)]; linarith [𝒸 (1 : ℝ)]
    linarith
  have hM_nn : 0 ≤ M := by rw [hM_def]; exact mul_nonneg (by positivity) (by linarith)
  have hm₀_eq : m₀ = M * (ℓ + 2 * 𝒜 2 - 1) / (2 * π) := by dsimp [m₀]; rw [hM_def]; ring
  have h1 : (2 * π * b * L * m₀) / (L ^ 2 * a ^ 2) =
      (b / (lam * a ^ 2)) * (1 + (2 * 𝒜 2 - 1) / ℓ) * M := by
    rw [hm₀_eq, hL_def]; field_simp [pi_ne_zero, hlam0.ne', ha_pos.ne', hℓ0.ne']; ring
  have h2 : ((T / (2 * π)) * L ^ 3 * J₀) / (L ^ 2 * a ^ 2) =
      (lam ^ 2 * J₀ / (lam * a ^ 2)) * (1 - (2 * 𝒜 2 - 1) / (ℓ + 2 * 𝒜 2 - 1)) * M := by
    rw [hL_def, hM_def]; field_simp [pi_ne_zero, hlam0.ne', ha_pos.ne', (show ℓ + 2 * 𝒜 2 - 1 ≠ 0 by linarith)]; ring
  have hR_split : R * M = (I₂₀ / (lam * I₁₀ ^ 2)) * M + (lam ^ 2 * J₀ / (lam * I₁₀ ^ 2)) * M := by dsimp [R]; ring
  rw [add_div, h1, h2, hR_split]
  let U : ℝ := 1 / (lam ^ 2 * I₁₀ ^ 2 * D₀)
  have hU_nn : 0 ≤ U := by dsimp [U]; positivity
  have hI2_le : I₁₀ ^ 2 ≤ 1 := by nlinarith only [hI₁₀, hI₁₀_le]
  have hlam2_le : lam ^ 2 ≤ lam := by nlinarith only [hlam0, hlam1]
  have hlamI2_le_lam : lam ^ 2 * I₁₀ ^ 2 ≤ lam :=
    (mul_le_of_le_one_right (sq_nonneg lam) hI2_le).trans hlam2_le
  have hlamI2_le_1 : lam ^ 2 * I₁₀ ^ 2 ≤ 1 := hlamI2_le_lam.trans hlam1.le
  have ha2_err : |a ^ 2 - I₁₀ ^ 2| ≤ 12 / L := by
    rw [sq_sub_sq, abs_mul, mul_comm]
    calc |a - I₁₀| * |a + I₁₀| ≤ (4 / L) * 3 :=
          mul_le_mul ha_err (by rw [abs_of_pos (by linarith)]; linarith) (abs_nonneg _) (by positivity)
      _ = 12 / L := by ring
  have hinv_a2 : |1 / a ^ 2 - 1 / I₁₀ ^ 2| ≤ (12 * lam * U) / ℓ := by
    have haI_pos : 0 < a ^ 2 * I₁₀ ^ 2 := mul_pos (sq_pos_of_pos ha_pos) (sq_pos_of_pos hI₁₀)
    rw [div_sub_div _ _ (sq_pos_of_pos ha_pos).ne' (sq_pos_of_pos hI₁₀).ne', one_mul, mul_one,
      abs_div, abs_sub_comm, abs_of_pos haI_pos]
    calc |a ^ 2 - I₁₀ ^ 2| / (a ^ 2 * I₁₀ ^ 2) ≤ (12 / (lam * ℓ)) / (D₀ * I₁₀ ^ 2) :=
          div_le_div₀ (by positivity) (hL_def ▸ ha2_err) (by positivity) (by gcongr)
      _ = (12 * lam * U) / ℓ := by dsimp [U]; field_simp [hlam0.ne', hI₁₀.ne', hℓ0.ne', hD0_pos.ne']
  have hp1_a : |b / (lam * a ^ 2) - I₂₀ / (lam * I₁₀ ^ 2)| ≤ (16 * U) / ℓ := by
    have hre : b / (lam * a ^ 2) - I₂₀ / (lam * I₁₀ ^ 2) =
        (b - I₂₀) / (lam * a ^ 2) + (I₂₀ / lam) * (1 / a ^ 2 - 1 / I₁₀ ^ 2) := by
      field_simp [hlam0.ne', ha_pos.ne', hI₁₀.ne']; ring
    rw [hre]
    have hA : |(b - I₂₀) / (lam * a ^ 2)| ≤ (4 * U) / ℓ := by
      rw [abs_div, abs_of_pos (mul_pos hlam0 (sq_pos_of_pos ha_pos))]
      have hle : lam ^ 2 * I₁₀ ^ 2 * D₀ ≤ lam ^ 2 * D₀ := by nlinarith only [hI2_le, show (0 : ℝ) ≤ lam ^ 2 * D₀ by positivity]
      calc |b - I₂₀| / (lam * a ^ 2) ≤ (4 / (lam * ℓ)) / (lam * D₀) :=
            div_le_div₀ (by positivity) (hL_def ▸ hb_err) (by positivity) (by gcongr)
        _ = (4 / (lam ^ 2 * D₀)) / ℓ := by field_simp [hlam0.ne', hℓ0.ne', hD0_pos.ne']
        _ ≤ (4 * U) / ℓ := div_le_div_of_nonneg_right (by dsimp [U]; rw [mul_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hle) hℓ0.le
    have hB : |(I₂₀ / lam) * (1 / a ^ 2 - 1 / I₁₀ ^ 2)| ≤ (12 * U) / ℓ := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (I₂₀ / lam) * |1 / a ^ 2 - 1 / I₁₀ ^ 2| ≤ (1 / lam) * ((12 * lam * U) / ℓ) :=
            mul_le_mul (div_le_div_of_nonneg_right hI₂₀_le hlam0.le) hinv_a2 (abs_nonneg _) (by positivity)
        _ = (12 * U) / ℓ := by field_simp [hlam0.ne', hℓ0.ne']
    exact (abs_add_le _ _).trans ((add_le_add hA hB).trans_eq (by ring))
  have hp1_b : |(b / (lam * a ^ 2)) * ((2 * 𝒜 2 - 1) / ℓ)| ≤ (2 * U) / ℓ := by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_of_pos (div_pos (by linarith) hℓ0)]
    have hle : lam ^ 2 * I₁₀ ^ 2 * D₀ ≤ lam * D₀ := mul_le_mul_of_nonneg_right hlamI2_le_lam hD0_pos.le
    calc (b / (lam * a ^ 2)) * ((2 * 𝒜 2 - 1) / ℓ)
        ≤ (2 / (lam * D₀)) * (1 / ℓ) := mul_le_mul (div_le_div₀ (by norm_num) hb_le (by positivity) (by gcongr))
            (div_le_div_of_nonneg_right hlog2_le hℓ0.le) (div_nonneg (by linarith) hℓ0.le) (by positivity)
      _ ≤ (2 * U) * (1 / ℓ) := mul_le_mul_of_nonneg_right (by dsimp [U]; rw [mul_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hle) (by positivity)
      _ = (2 * U) / ℓ := by ring
  have hp2_a : |(lam * J₀) * (1 / a ^ 2 - 1 / I₁₀ ^ 2)| ≤ (12 * U) / ℓ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hle : lam * J₀ ≤ 1 := by nlinarith only [hlam1, hJ₀_le, hJ₀_nn, hlam0]
    have hlam_le : 12 * lam * U ≤ 12 * U := by nlinarith only [hlam1, hU_nn]
    calc (lam * J₀) * |1 / a ^ 2 - 1 / I₁₀ ^ 2| ≤ 1 * ((12 * lam * U) / ℓ) := mul_le_mul hle hinv_a2 (abs_nonneg _) (by norm_num)
      _ = (12 * lam * U) / ℓ := one_mul _
      _ ≤ (12 * U) / ℓ := div_le_div_of_nonneg_right hlam_le hℓ0.le
  have hp2_b : |(lam * J₀ / a ^ 2) * ((2 * 𝒜 2 - 1) / (ℓ + 2 * 𝒜 2 - 1))| ≤ U / ℓ := by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_of_pos (div_pos (by linarith) (by linarith))]
    have hle1 : lam * J₀ ≤ 1 := by nlinarith only [hlam1, hJ₀_le, hJ₀_nn, hlam0]
    have hle2 : (2 * 𝒜 2 - 1) / (ℓ + 2 * 𝒜 2 - 1) ≤ 1 / ℓ := div_le_div₀ (by norm_num) hlog2_le hℓ0 (by linarith)
    have hle3 : lam ^ 2 * I₁₀ ^ 2 * D₀ ≤ D₀ := (mul_le_mul_of_nonneg_right hlamI2_le_1 hD0_pos.le).trans_eq (one_mul D₀)
    calc (lam * J₀ / a ^ 2) * ((2 * 𝒜 2 - 1) / (ℓ + 2 * 𝒜 2 - 1))
        ≤ (1 / D₀) * (1 / ℓ) := mul_le_mul (div_le_div₀ (by norm_num) hle1 hD0_pos hD0_le) hle2 (div_nonneg (by linarith) (by linarith)) (by positivity)
      _ ≤ U * (1 / ℓ) := mul_le_mul_of_nonneg_right (by dsimp [U]; exact div_le_div_of_nonneg_left zero_le_one (mul_pos (mul_pos (sq_pos_of_pos hlam0) (sq_pos_of_pos hI₁₀)) hD0_pos) hle3) (by positivity)
      _ = U / ℓ := by ring
  have hre : (b / (lam * a ^ 2)) * (1 + (2 * 𝒜 2 - 1) / ℓ) * M +
      (lam ^ 2 * J₀ / (lam * a ^ 2)) * (1 - (2 * 𝒜 2 - 1) / (ℓ + 2 * 𝒜 2 - 1)) * M -
      ((I₂₀ / (lam * I₁₀ ^ 2)) * M + (lam ^ 2 * J₀ / (lam * I₁₀ ^ 2)) * M) =
      ((b / (lam * a ^ 2) - I₂₀ / (lam * I₁₀ ^ 2)) + (b / (lam * a ^ 2)) * ((2 * 𝒜 2 - 1) / ℓ) +
       (lam * J₀) * (1 / a ^ 2 - 1 / I₁₀ ^ 2) - (lam * J₀ / a ^ 2) * ((2 * 𝒜 2 - 1) / (ℓ + 2 * 𝒜 2 - 1))) * M := by
    have ha1 : lam ^ 2 * J₀ / (lam * a ^ 2) = lam * J₀ / a ^ 2 := by field_simp [hlam0.ne', ha_pos.ne']
    have ha2 : lam ^ 2 * J₀ / (lam * I₁₀ ^ 2) = lam * J₀ / I₁₀ ^ 2 := by field_simp [hlam0.ne', hI₁₀.ne']
    rw [ha1, ha2]; ring
  rw [hre, abs_mul, abs_of_nonneg hM_nn]
  have hsum : |(b / (lam * a ^ 2) - I₂₀ / (lam * I₁₀ ^ 2)) + (b / (lam * a ^ 2)) * ((2 * 𝒜 2 - 1) / ℓ) +
      (lam * J₀) * (1 / a ^ 2 - 1 / I₁₀ ^ 2) - (lam * J₀ / a ^ 2) * ((2 * 𝒜 2 - 1) / (ℓ + 2 * 𝒜 2 - 1))| ≤
      (200 * U) / ℓ := by
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    have hadd := add_le_add (add_le_add (add_le_add hp1_a hp1_b) hp2_a) hp2_b
    have h31 : (16 * U) / ℓ + (2 * U) / ℓ + (12 * U) / ℓ + U / ℓ = 31 * (U / ℓ) := by ring
    have h200 : (200 * U) / ℓ = 200 * (U / ℓ) := by ring
    have hnn : 0 ≤ U / ℓ := div_nonneg hU_nn hℓ0.le
    linarith only [hadd, h31, h200, hnn]
  calc _ ≤ ((200 * U) / ℓ) * M := mul_le_mul_of_nonneg_right hsum hM_nn
    _ = (200 / (lam ^ 2 * I₁₀ ^ 2) / D₀) * (M / ℓ) := by dsimp [U]; ring

lemma lem_h3_t_bound {lam c T L ℓ M t m a b P₂ Ct Cm I₁₀ I₂₀ J₀ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hL_def : L = lam * ℓ) (hL8 : 8 ≤ L) (hc4 : 4 ≤ c)
    (hc_le : c ≤ ℓ) (hℓ4 : 4 ≤ ℓ) (hT0 : 0 < T) (hCt : 0 < Ct) (hCm : 0 < Cm)
    (hI₁₀ : 0 < I₁₀) (hI₁₀_le : I₁₀ ≤ 1) (hI₂₀_nn : 0 ≤ I₂₀) (hI₂₀_le : I₂₀ ≤ 1)
    (hJ₀_nn : 0 ≤ J₀) (hJ₀_le : J₀ ≤ 1)
    (hM_def : M = T / (2 * π) * (ℓ + 2 * 𝒜 2 - 1))
    (ha_lb : I₁₀ / 2 ≤ a) (hb_nn : 0 ≤ b)
    (ha_err : |a - I₁₀| ≤ 4 / L) (hb_err : |b - I₂₀| ≤ 4 / L)
    (hX2 : rexp L ≤ M * (720 / ((1 - lam) ^ 6 * ℓ ^ 7))) (hℓ5 : ℓ ^ 5 ≤ M)
    (ht_bd : |L⁻¹ ^ 2 * t - 2 * π * b * L * m - P₂| ≤ Ct * (L * ℓ * 𝒜 ℓ * (ℓ ^ 2 + rexp L)))
    (hm_bd : |m - T * (ℓ + 2 * 𝒜 2 - 1) ^ 2 / (4 * π ^ 2)| ≤
      Cm * (T * (ℓ + 2 * 𝒜 2 - 1) ^ 2 / (4 * π ^ 2) / ℓ ^ 2))
    (hP_bd : |P₂ - (T / (2 * π)) * L ^ 3 * J₀| ≤
      300 * T * L ^ 2 + 100 * L ^ 4 * rexp L + 1200 * rexp L * (2 + 𝒜 (c * L))) :
    let D₀ := (I₁₀ / 2) ^ 2
    let Q₀ := 720 / (1 - lam) ^ 6
    let R := (I₂₀ + lam ^ 2 * J₀) / (lam * I₁₀ ^ 2)
    |t / (L * (L * a)) ^ 2 - R * M| ≤
      ((Ct * (2 + Q₀) + 2000 * (1 + Q₀) + 8 * Cm / lam + 200 / (lam ^ 2 * I₁₀ ^ 2)) / D₀) * (M / ℓ) := by
  intro D₀ Q₀ R
  have hL0 : 0 < L := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hL_le : L ≤ ℓ := by nlinarith only [hL_def, hlam1, hℓ4]
  have hgap : 0 < 1 - lam := by linarith
  have hD0_pos : 0 < D₀ := by dsimp [D₀]; positivity
  have hQ0_nn : 0 ≤ Q₀ := by dsimp [Q₀]; positivity
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_lb
  have hD0_le : D₀ ≤ a ^ 2 := by dsimp [D₀]; nlinarith only [ha_lb, hI₁₀]
  have h4L : 4 / L ≤ 1 := (div_le_one hL0).mpr (by linarith)
  have hb_le : b ≤ 2 := by linarith only [h4L, hI₂₀_le, (abs_sub_le_iff.mp hb_err).1]
  have hlog2_gt : 1 < 2 * 𝒜 2 := by
    rw [show 2 * 𝒜 2 = 𝒜 (2 ^ 2) by rw [𝓂]; norm_num, 𝓅 (by norm_num)]
    linarith [𝓍]
  have hlog2_le : 2 * 𝒜 2 - 1 ≤ 1 := by
    have : 𝒜 2 ≤ 1 := by rw [𝓆 (by norm_num)]; linarith [𝒸 (1 : ℝ)]
    linarith
  have hM_lb : T * ℓ / (2 * π) ≤ M := by
    rw [hM_def, show T * ℓ / (2 * π) = T / (2 * π) * ℓ by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hM_nn : 0 ≤ M := le_trans (by positivity) hM_lb
  have hX' : rexp L ≤ M * (Q₀ / ℓ ^ 7) := by
    refine hX2.trans_eq ?_; dsimp [Q₀]; field_simp [hgap.ne', hℓ0.ne']
  have hden_pos : 0 < L ^ 2 * a ^ 2 := mul_pos (sq_pos_of_pos hL0) (sq_pos_of_pos ha_pos)
  have ht_rew : t / (L * (L * a)) ^ 2 = (L⁻¹ ^ 2 * t) / (L ^ 2 * a ^ 2) := by
    field_simp [hL0.ne', ha_pos.ne']
  set m₀ := T * (ℓ + 2 * 𝒜 2 - 1) ^ 2 / (4 * π ^ 2)
  have hm₀_eq : m₀ = M * (ℓ + 2 * 𝒜 2 - 1) / (2 * π) := by dsimp [m₀]; rw [hM_def]; ring
  have hterm_t : |(L⁻¹ ^ 2 * t - 2 * π * b * L * m - P₂) / (L ^ 2 * a ^ 2)| ≤
      (Ct * (2 + Q₀) / D₀) * (M / ℓ) := by
    rw [abs_div, abs_of_pos hden_pos]
    have hlogℓ : 𝒜 ℓ ≤ ℓ := by linarith [𝒭 hℓ0]
    have ha1 : L * ℓ * 𝒜 ℓ * ℓ ^ 2 ≤ L ^ 2 * (2 * (M / ℓ)) := by
      have h1 : 𝒜 ℓ * ℓ ^ 2 ≤ ℓ ^ 3 := by nlinarith only [hlogℓ, sq_nonneg ℓ]
      have h2 : L * ℓ * (𝒜 ℓ * ℓ ^ 2) ≤ L * ℓ * ℓ ^ 3 := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : ℓ ^ 4 ≤ L * (2 * (M / ℓ)) := by
        rw [show L * (2 * (M / ℓ)) = (2 * L * M) / ℓ by ring, le_div_iff₀ hℓ0]
        have h4 : ℓ ^ 4 * ℓ = ℓ ^ 5 := by ring
        nlinarith only [h4, hℓ5, hL8, hM_nn]
      calc L * ℓ * 𝒜 ℓ * ℓ ^ 2 = L * ℓ * (𝒜 ℓ * ℓ ^ 2) := by ring
        _ ≤ L * ℓ ^ 4 := by linarith only [h2]
        _ ≤ L * (L * (2 * (M / ℓ))) := mul_le_mul_of_nonneg_left h3 hL0.le
        _ = L ^ 2 * (2 * (M / ℓ)) := by ring
    have ha2 : L * ℓ * 𝒜 ℓ * rexp L ≤ L ^ 2 * (Q₀ * (M / ℓ)) := by
      have h4 : L / ℓ ^ 4 ≤ L ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hℓ1 : (1 : ℝ) ≤ ℓ ^ 4 := one_le_pow₀ (by linarith only [hℓ4])
        have hLℓ : 1 ≤ L * ℓ ^ 4 := by nlinarith only [hℓ1, hL8]
        calc L = L * 1 := (mul_one _).symm
          _ ≤ L * (L * ℓ ^ 4) := mul_le_mul_of_nonneg_left hLℓ hL0.le
          _ = L ^ 2 * ℓ ^ 4 := by ring
      calc L * ℓ * 𝒜 ℓ * rexp L ≤ L * ℓ * ℓ * (M * (Q₀ / ℓ ^ 7)) := by gcongr
        _ = (L / ℓ ^ 4) * (Q₀ * (M / ℓ)) := by field_simp [hℓ0.ne']
        _ ≤ L ^ 2 * (Q₀ * (M / ℓ)) := mul_le_mul_of_nonneg_right h4 (by positivity)
    have h1 : L * ℓ * 𝒜 ℓ * (ℓ ^ 2 + rexp L) ≤ L ^ 2 * ((2 + Q₀) * (M / ℓ)) := by linarith only [ha1, ha2]
    calc |L⁻¹ ^ 2 * t - 2 * π * b * L * m - P₂| / (L ^ 2 * a ^ 2)
        ≤ (Ct * (L ^ 2 * ((2 + Q₀) * (M / ℓ)))) / (L ^ 2 * D₀) :=
          div_le_div₀ (by positivity) (ht_bd.trans (mul_le_mul_of_nonneg_left h1 hCt.le)) (by positivity) (by gcongr)
      _ = (Ct * (2 + Q₀) / D₀) * (M / ℓ) := by field_simp [hL0.ne', hD0_pos.ne']
  have hterm_P : |(P₂ - (T / (2 * π)) * L ^ 3 * J₀) / (L ^ 2 * a ^ 2)| ≤
      (2000 * (1 + Q₀) / D₀) * (M / ℓ) := by
    rw [abs_div, abs_of_pos hden_pos]
    have hlogcL_nn : 0 ≤ 𝒜 (c * L) := 𝓉 (by nlinarith only [hc4, hL8])
    have hlogcL : 2 + 𝒜 (c * L) ≤ 2 * ℓ := by
      have h1 : 𝒜 (c * L) ≤ 2 * 𝒜 ℓ := by
        calc 𝒜 (c * L) ≤ 𝒜 (ℓ ^ 2) := 𝒱 (by positivity) (by nlinarith only [hc4, hL8, hc_le, hL_le])
          _ = 2 * 𝒜 ℓ := by rw [𝓂]; norm_num
      linarith [𝒭 hℓ0]
    have hT_M : T ≤ 2 * π * (M / ℓ) := by
      rw [show 2 * π * (M / ℓ) = (2 * π * M) / ℓ by ring, le_div_iff₀ hℓ0]
      have h1 := mul_le_mul_of_nonneg_left hM_lb (by positivity : (0 : ℝ) ≤ 2 * π)
      have h2 : 2 * π * (T * ℓ / (2 * π)) = T * ℓ := by field_simp [pi_ne_zero]
      linarith only [h1, h2]
    have ha : 300 * T * L ^ 2 ≤ L ^ 2 * (2000 * (M / ℓ)) := by
      have hpi2 : 300 * (2 * π) ≤ 2000 := by linarith only [pi_lt_d2]
      calc 300 * T * L ^ 2 ≤ 300 * (2 * π * (M / ℓ)) * L ^ 2 := by gcongr
        _ = L ^ 2 * ((300 * (2 * π)) * (M / ℓ)) := by ring
        _ ≤ L ^ 2 * (2000 * (M / ℓ)) := by gcongr
    have hb : 100 * L ^ 4 * rexp L ≤ L ^ 2 * (100 * Q₀ * (M / ℓ)) := by
      have hrat : L ^ 2 / ℓ ^ 6 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h1 : L ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hL0.le hL_le 2
        have h2 : (1 : ℝ) ≤ ℓ ^ 4 := one_le_pow₀ (by linarith only [hℓ4])
        nlinarith only [h1, h2, sq_nonneg ℓ]
      calc 100 * L ^ 4 * rexp L ≤ 100 * L ^ 4 * (M * (Q₀ / ℓ ^ 7)) := by gcongr
        _ = L ^ 2 * (100 * Q₀ * (M / ℓ)) * (L ^ 2 / ℓ ^ 6) := by field_simp [hℓ0.ne']
        _ ≤ L ^ 2 * (100 * Q₀ * (M / ℓ)) * 1 := mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = L ^ 2 * (100 * Q₀ * (M / ℓ)) := mul_one _
    have hc : 1200 * rexp L * (2 + 𝒜 (c * L)) ≤ L ^ 2 * (1200 * Q₀ * (M / ℓ)) := by
      have hrat : 2 / (L ^ 2 * ℓ ^ 5) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h1 : (1 : ℝ) ≤ ℓ ^ 5 := one_le_pow₀ (by linarith only [hℓ4])
        have h2 : 2 ≤ L ^ 2 := by nlinarith only [hL8]
        nlinarith only [h1, h2]
      calc 1200 * rexp L * (2 + 𝒜 (c * L)) ≤ 1200 * (M * (Q₀ / ℓ ^ 7)) * (2 * ℓ) := by gcongr
        _ = L ^ 2 * (1200 * Q₀ * (M / ℓ)) * (2 / (L ^ 2 * ℓ ^ 5)) := by field_simp [hL0.ne', hℓ0.ne']
        _ ≤ L ^ 2 * (1200 * Q₀ * (M / ℓ)) * 1 := mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = L ^ 2 * (1200 * Q₀ * (M / ℓ)) := mul_one _
    have hsum_P : 300 * T * L ^ 2 + 100 * L ^ 4 * rexp L + 1200 * rexp L * (2 + 𝒜 (c * L)) ≤
        L ^ 2 * (2000 * (1 + Q₀) * (M / ℓ)) := by
      have hnn : 0 ≤ L ^ 2 * (Q₀ * (M / ℓ)) := by positivity
      linarith only [ha, hb, hc, hnn]
    calc _ ≤ (L ^ 2 * (2000 * (1 + Q₀) * (M / ℓ))) / (L ^ 2 * D₀) :=
          div_le_div₀ (by positivity) (hP_bd.trans hsum_P) (by positivity) (by gcongr)
      _ = (2000 * (1 + Q₀) / D₀) * (M / ℓ) := by field_simp [hL0.ne', hD0_pos.ne']
  have hterm_m : |(2 * π * b * L * (m - m₀)) / (L ^ 2 * a ^ 2)| ≤ (8 * Cm / lam / D₀) * (M / ℓ) := by
    rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_of_nonneg (by positivity)]
    have hm₀_le : m₀ ≤ M * ℓ / π := by
      rw [hm₀_eq]
      calc M * (ℓ + 2 * 𝒜 2 - 1) / (2 * π) ≤ M * (2 * ℓ) / (2 * π) := by gcongr; linarith
        _ = M * ℓ / π := by ring
    calc (2 * π * b * L * |m - m₀|) / (L ^ 2 * a ^ 2)
        ≤ (2 * π * 2 * L * (Cm * (M * ℓ / π / ℓ ^ 2))) / (L ^ 2 * D₀) :=
          div_le_div₀ (by positivity) (mul_le_mul (by gcongr) (hm_bd.trans (by gcongr)) (abs_nonneg _) (by positivity)) (by positivity) (by gcongr)
      _ = (4 * Cm / lam / D₀) * (M / ℓ ^ 2) := by rw [hL_def]; field_simp [pi_ne_zero, hlam0.ne', hℓ0.ne', hD0_pos.ne']; ring
      _ ≤ (8 * Cm / lam / D₀) * (M / ℓ) := by
          have h1 : M / ℓ ^ 2 ≤ M / ℓ := div_le_div_of_nonneg_left hM_nn hℓ0 (by nlinarith only [hℓ4])
          have h2 : 4 * Cm / lam / D₀ ≤ 8 * Cm / lam / D₀ := by
            rw [show 4 * Cm / lam / D₀ = 4 * (Cm / lam / D₀) by ring, show 8 * Cm / lam / D₀ = 8 * (Cm / lam / D₀) by ring]
            have : 0 ≤ Cm / lam / D₀ := by positivity
            linarith only [this]
          exact mul_le_mul h2 h1 (by positivity) (by positivity)
  have hterm_R := lem_h3_t_main_part hlam0 hlam1 hL_def hL8 hℓ4 hT0 hI₁₀ hI₁₀_le hI₂₀_nn hI₂₀_le
    hJ₀_nn hJ₀_le hM_def ha_lb hb_nn ha_err hb_err
  rw [ht_rew]
  have hsplit_all : (L⁻¹ ^ 2 * t) / (L ^ 2 * a ^ 2) - R * M =
      (L⁻¹ ^ 2 * t - 2 * π * b * L * m - P₂) / (L ^ 2 * a ^ 2) +
      (P₂ - (T / (2 * π)) * L ^ 3 * J₀) / (L ^ 2 * a ^ 2) +
      (2 * π * b * L * (m - m₀)) / (L ^ 2 * a ^ 2) +
      ((2 * π * b * L * m₀ + (T / (2 * π)) * L ^ 3 * J₀) / (L ^ 2 * a ^ 2) - R * M) := by ring
  rw [hsplit_all]
  have htri4 : ∀ w x y z : ℝ, |w + x + y + z| ≤ |w| + |x| + |y| + |z| := fun w x y z =>
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have hsum := (htri4 _ _ _ _).trans (add_le_add (add_le_add (add_le_add hterm_t hterm_P) hterm_m) hterm_R)
  have hKt : (Ct * (2 + Q₀) / D₀) * (M / ℓ) + (2000 * (1 + Q₀) / D₀) * (M / ℓ) +
      (8 * Cm / lam / D₀) * (M / ℓ) + (200 / (lam ^ 2 * I₁₀ ^ 2) / D₀) * (M / ℓ) =
      ((Ct * (2 + Q₀) + 2000 * (1 + Q₀) + 8 * Cm / lam + 200 / (lam ^ 2 * I₁₀ ^ 2)) / D₀) * (M / ℓ) := by ring
  linarith only [hsum, hKt]

theorem h3 :
    ∀ lam c : ℝ, 0 < lam → lam < 1 →
      let ℓ : ℝ → ℝ := fun T => 𝒜 (T / (2 * π))
      let L : ℝ → ℝ := fun T => lam * ℓ T
      let V : ℝ → ℝ → ℝ := fun T u => √(max 0 (𝒡 (√2 * (u / L T)))) * 𝒰 (L T / 2 - |u|)
      (∀ T : ℝ, 8 ≤ L T → 8 ≤ L T ∧ 4 ≤ c ∧ (∀ u, V T (-u) = V T u) ∧ (∀ u, 0 ≤ V T u) ∧ (∀ u, V T u ≤ 1) ∧ ContDiff ℝ 2 (V T) ∧ (∀ u, L T / 2 ≤ |u| → V T u = 0) ∧ ∫ u, |deriv (V T) u| ≤ 2 ∧ ∫ u, |deriv (fun u => V T u ^ 2) u| ≤ 2 ∧ ∫ u, |deriv (deriv (V T)) u| ≤ c ∧ ∫ u, |deriv (deriv (fun u => V T u ^ 2)) u| ≤ c) →
      let Φ : ℝ → ℝ → ℝ := fun T r => (∫ u : ℝ, ((V T u ^ 2 : ℝ) : ℂ) * 𝔔 (𝔕 * r * u)).re
      let P : ℝ → ℝ → ℝ := fun X τ => -(1 / π) * ∑ n ∈ 𝒝 0 ⌊X⌋₊, Λ n / √n * 𝒡 (τ * 𝒜 n)
      let M : ℝ → ℝ := fun T => T / (2 * π) * (ℓ T + 2 * 𝒜 2 - 1)
      let B : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun f g => ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |f T| ≤ C * g T
      ∀ s t m : ℝ → ℝ, (∀ T, 0 ≤ t T) →
      B (fun T => (L T)⁻¹ * s T - (L T)⁻¹ * (∫ u : ℝ, V T u ^ 2) * L T * M T) (fun T => L T * √(𝓪 (L T))) →
      B (fun T => (L T)⁻¹ ^ 2 * t T - 2 * π * ((L T)⁻¹ * ∫ u : ℝ, V T u ^ 4) * L T * m T - ∫ q : ℝ × ℝ in Set.Icc T (2 * T) ×ˢ Set.Icc T (2 * T), Φ T (q.1 - q.2) ^ 2 * P (𝓪 (L T)) q.1 * P (𝓪 (L T)) q.2) (fun T => L T * ℓ T * 𝒜 (ℓ T) * (ℓ T ^ 2 + 𝓪 (L T))) →
      B (fun T => m T - T * (ℓ T + 2 * 𝒜 2 - 1) ^ 2 / (4 * π ^ 2)) (fun T => T * (ℓ T + 2 * 𝒜 2 - 1) ^ 2 / (4 * π ^ 2) / ℓ T ^ 2) →
      let ψ : ℝ → ℝ := fun s => 𝒡 (√2 * s)
      let R := ((∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u ^ 2) + lam ^ 2 * ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v) / (lam * (∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u) ^ 2)
      (fun T => s T / (L T * ∫ u : ℝ, V T u ^ 2) - M T) =o[atTop] M ∧ (fun T => t T / (L T * ∫ u : ℝ, V T u ^ 2) ^ 2 - R * M T) =o[atTop] M := by
  intro lam c hlam0 hlam1 ℓ L V hadm Φ P M B s t m _ht0 hBs hBt hBm ψ R
  obtain ⟨Cs, hCs, Ts, hs_bd⟩ := hBs
  obtain ⟨Ct, hCt, Tt, ht_bd⟩ := hBt
  obtain ⟨Cm, hCm, Tm, hm_bd⟩ := hBm
  set I₁₀ := ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u
  set I₂₀ := ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u ^ 2
  set J₀ := ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v
  have hI₁₀ : 0 < I₁₀ := mt_int_psi_pos
  have hI₁₀_le : I₁₀ ≤ 1 := by
    have hψc : Continuous ψ := 𝒢.comp (continuous_const.mul continuous_id)
    calc I₁₀ ≤ ∫ _u in (-(1 / 2 : ℝ))..(1 / 2), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num) (hψc.intervalIntegrable _ _) intervalIntegrable_const
            fun u _ => 𝓊 _
      _ = 1 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hI₂₀_nn : 0 ≤ I₂₀ := intervalIntegral.integral_nonneg (by norm_num) fun u _ => sq_nonneg _
  have hI₂₀_le : I₂₀ ≤ 1 := by
    have hψc : Continuous (fun u => ψ u ^ 2) := (𝒢.comp (continuous_const.mul continuous_id)).pow 2
    calc I₂₀ ≤ ∫ _u in (-(1 / 2 : ℝ))..(1 / 2), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num) (hψc.intervalIntegrable _ _) intervalIntegrable_const
            fun u _ => by have := 𝒿 (√2 * u); rw [← sq_abs]; nlinarith [abs_nonneg (𝒡 (√2 * u))]
      _ = 1 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hJ₀_nn : 0 ≤ J₀ :=
    intervalIntegral.integral_nonneg (by norm_num) fun u hu =>
      intervalIntegral.integral_nonneg (by norm_num) fun v hv =>
        mul_nonneg (mul_nonneg (abs_nonneg _) (mt_psi_pos hu).le) (mt_psi_pos hv).le
  have hJ₀_le : J₀ ≤ 1 := by
    have hψc : Continuous ψ := 𝒢.comp (continuous_const.mul continuous_id)
    have h1 : ∀ u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v ≤ 1 := fun u hu => by
      calc _ ≤ ∫ _v in (-(1 / 2 : ℝ))..(1 / 2), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by norm_num)
              ((((continuous_const.sub continuous_id).abs.mul continuous_const).mul hψc).intervalIntegrable _ _)
              intervalIntegrable_const fun v hv => by
                have h1 : |u - v| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
                have h2 : ψ u ≤ 1 := 𝓊 _
                have h3 : ψ v ≤ 1 := 𝓊 _
                exact mul_le_one₀ (mul_le_one₀ h1 (mt_psi_pos hu).le h2) (mt_psi_pos hv).le h3
        _ = 1 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
    calc J₀ ≤ ∫ _u in (-(1 / 2 : ℝ))..(1 / 2), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num)
            (Continuous.intervalIntegrable (by
              have hF : Continuous (fun p : ℝ × ℝ => |p.1 - p.2| * ψ p.1 * ψ p.2) :=
                (((continuous_fst.sub continuous_snd).abs).mul (hψc.comp continuous_fst)).mul (hψc.comp continuous_snd)
              exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _) _ _)
            intervalIntegrable_const h1
      _ = 1 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hlog2_gt : 1 < 2 * 𝒜 2 := by
    rw [show 2 * 𝒜 2 = 𝒜 (2 ^ 2) by rw [𝓂]; norm_num]
    rw [𝓅 (by norm_num)]; linarith [𝓍]
  have hlog2_le : 2 * 𝒜 2 - 1 ≤ 1 := by
    have : 𝒜 2 ≤ 1 := by rw [𝓆 (by norm_num)]; linarith [𝒸 (1 : ℝ)]
    linarith
  have hgap : 0 < 1 - lam := by linarith
  have hexp_tail : ∀ T : ℝ, 2 * π * rexp 4 ≤ T →
      rexp (L T) ≤ (T / (2 * π)) * (720 / ((1 - lam) ^ 6 * ℓ T ^ 6)) := fun T hT => by
    have hT0 : 0 < T := by nlinarith [pi_gt_three, 𝒸 (4 : ℝ)]
    have hq_pos : 0 < T / (2 * π) := by positivity
    have hℓ_pos : 0 < ℓ T := by
      dsimp [ℓ]; rw [𝓅 hq_pos, 𝔮]
      have : 1 < rexp 4 := by linarith [𝒸 (4 : ℝ)]
      rw [lt_div_iff₀ (by positivity)]; nlinarith [pi_gt_three]
    set u := (1 - lam) * ℓ T
    have hu_pos : 0 < u := mul_pos hgap hℓ_pos
    have hu6 : u ^ 6 / 720 ≤ rexp u := by
      have h := 𝓥 u hu_pos.le 6
      simpa [𝒼] using h
    have hfact : rexp (L T) * rexp u = T / (2 * π) := by
      rw [← 𝔰, show L T + u = ℓ T by dsimp [L, u]; ring, 𝔅 hq_pos]
    have h1 : rexp (L T) = (T / (2 * π)) / rexp u := by
      rw [eq_div_iff (𝔯 _).ne']; exact hfact
    rw [h1]
    calc (T / (2 * π)) / rexp u ≤ (T / (2 * π)) / (u ^ 6 / 720) :=
          div_le_div_of_nonneg_left hq_pos.le (by positivity) hu6
      _ = (T / (2 * π)) * (720 / ((1 - lam) ^ 6 * ℓ T ^ 6)) := by
          dsimp [u]; rw [mul_pow]; field_simp [hgap.ne', hℓ_pos.ne']
  have hlittleO_of_div : ∀ (f : ℝ → ℝ) (K : ℝ), 0 ≤ K →
      (∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T → 4 ≤ ℓ T ∧ |f T| ≤ K * (M T / ℓ T)) → f =o[atTop] M := fun f K hK ⟨T₁, hbd⟩ => by
    rw [Asymptotics.isLittleO_iff]; intro ε hε
    let T₂ : ℝ := max T₁ (max (2 * π * rexp 4) (2 * π * rexp ((K + 1) / ε)))
    refine eventually_atTop.mpr ⟨T₂, fun T hT => ?_⟩
    have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
    have hT4 : 2 * π * rexp 4 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
    have hTε : 2 * π * rexp ((K + 1) / ε) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
    have hT0 : 0 < T := by nlinarith [pi_gt_three, 𝒸 (4 : ℝ)]
    obtain ⟨hℓ4, hf⟩ := hbd T hT1
    have hℓ_ge : (K + 1) / ε ≤ ℓ T := by
      dsimp [ℓ]; rw [𝓓 (by positivity)]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hM_nn : 0 ≤ M T := mul_nonneg (by positivity) (by linarith)
    have hK_le : K / ℓ T ≤ ε := by
      rw [div_le_iff₀ (by linarith)]
      have := (div_le_iff₀ hε).mp hℓ_ge; linarith
    rw [𝒣, 𝒣, abs_of_nonneg hM_nn]
    calc |f T| ≤ K * (M T / ℓ T) := hf
      _ = (K / ℓ T) * M T := by ring
      _ ≤ ε * M T := mul_le_mul_of_nonneg_right hK_le hM_nn
  let T_base : ℝ := max (max Ts (max Tt Tm)) (2 * π * rexp (max (8 / lam) (max (8 / (lam * I₁₀)) (max 30 (max c 1)))))
  have hsetup : ∀ T : ℝ, T_base ≤ T →
      4 ≤ ℓ T ∧ 8 ≤ L T ∧ 8 / I₁₀ ≤ L T ∧ c ≤ ℓ T ∧ 0 < T ∧ 2 * π * rexp 4 ≤ T ∧
      Ts ≤ T ∧ Tt ≤ T ∧ Tm ≤ T ∧ I₁₀ / 2 ≤ (L T)⁻¹ * ∫ u : ℝ, V T u ^ 2 ∧
      M T ≥ T * ℓ T / (2 * π) ∧ M T ≤ 2 * (T * ℓ T / (2 * π)) ∧
      rexp (L T) ≤ (T / (2 * π)) * (720 / ((1 - lam) ^ 6 * ℓ T ^ 6)) ∧
      rexp (L T) ≤ M T * (720 / ((1 - lam) ^ 6 * ℓ T ^ 7)) ∧
      ℓ T ^ 5 ≤ M T := fun T hT => by
    have hTs : Ts ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
    have hTt : Tt ≤ T := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hT
    have hTm : Tm ≤ T := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hT
    have hTe : 2 * π * rexp (max (8 / lam) (max (8 / (lam * I₁₀)) (max 30 (max c 1)))) ≤ T := le_trans (le_max_right _ _) hT
    have hT30 : 2 * π * rexp 30 ≤ T :=
      (mul_le_mul_of_nonneg_left (𝓧.mpr (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (by positivity)).trans hTe
    have hT4 : 2 * π * rexp 4 ≤ T :=
      (mul_le_mul_of_nonneg_left (𝓧.mpr (by norm_num : (4 : ℝ) ≤ 30)) (by positivity)).trans hT30
    have hT0 : 0 < T := by nlinarith [pi_gt_three, 𝒸 (4 : ℝ)]
    have hℓ_ge : max (8 / lam) (max (8 / (lam * I₁₀)) (max 30 (max c 1))) ≤ ℓ T := by
      dsimp [ℓ]; rw [𝓓 (by positivity)]; exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hℓ30 : 30 ≤ ℓ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hℓ_ge))
    have hℓ4 : 4 ≤ ℓ T := by linarith
    have hc_le : c ≤ ℓ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hℓ_ge)))
    have hL8 : 8 ≤ L T := by
      have h1 : 8 / lam ≤ ℓ T := le_trans (le_max_left _ _) hℓ_ge
      dsimp [L]; have := (div_le_iff₀ hlam0).mp h1; linarith
    have hLI : 8 / I₁₀ ≤ L T := by
      have h1 : 8 / (lam * I₁₀) ≤ ℓ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hℓ_ge)
      have h2 := (div_le_iff₀ (mul_pos hlam0 hI₁₀)).mp h1
      dsimp [L]; rw [div_le_iff₀ hI₁₀]; linarith
    have hwm := mt_window_moments hL8
    have ha_lb : I₁₀ / 2 ≤ (L T)⁻¹ * ∫ u : ℝ, V T u ^ 2 := by
      have hL0 : 0 < L T := by linarith
      have h1 := (abs_sub_le_iff.mp hwm.1).2
      have h2 : 4 ≤ L T * (I₁₀ / 2) := by have := (div_le_iff₀ hI₁₀).mp hLI; linarith
      have h3 : (I₁₀ / 2) * L T ≤ ∫ u : ℝ, V T u ^ 2 := by linarith
      calc I₁₀ / 2 = (I₁₀ / 2 * L T) * (L T)⁻¹ := by field_simp [hL0.ne']
        _ ≤ (∫ u : ℝ, V T u ^ 2) * (L T)⁻¹ := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (L T)⁻¹ * ∫ u : ℝ, V T u ^ 2 := mul_comm _ _
    have hM_lb : T * ℓ T / (2 * π) ≤ M T := by
      dsimp [M]; rw [show T * ℓ T / (2 * π) = T / (2 * π) * ℓ T by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hM_ub : M T ≤ 2 * (T * ℓ T / (2 * π)) := by
      dsimp [M]; rw [show 2 * (T * ℓ T / (2 * π)) = T / (2 * π) * (2 * ℓ T) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hX1 := hexp_tail T hT4
    have hX2 : rexp (L T) ≤ M T * (720 / ((1 - lam) ^ 6 * ℓ T ^ 7)) := by
      have hq : T / (2 * π) ≤ M T / ℓ T := by
        rw [le_div_iff₀ (by linarith)]; linarith [show T * ℓ T / (2 * π) = T / (2 * π) * ℓ T by ring]
      calc rexp (L T) ≤ (T / (2 * π)) * (720 / ((1 - lam) ^ 6 * ℓ T ^ 6)) := hX1
        _ ≤ (M T / ℓ T) * (720 / ((1 - lam) ^ 6 * ℓ T ^ 6)) := mul_le_mul_of_nonneg_right hq (by positivity)
        _ = M T * (720 / ((1 - lam) ^ 6 * ℓ T ^ 7)) := by field_simp [hgap.ne', (show ℓ T ≠ 0 by linarith)]
    have hℓ5 : ℓ T ^ 5 ≤ M T := by
      have h6' := 𝓥 (ℓ T) (by linarith) 6
      have h6'' : ℓ T ^ 6 / 720 ≤ T / (2 * π) := by
        have : rexp (ℓ T) = T / (2 * π) := 𝔅 (by positivity)
        rw [this] at h6'; simpa [𝒼] using h6'
      have hpow : 720 ≤ ℓ T ^ 2 := by nlinarith only [hℓ30]
      have h1 : ℓ T ^ 5 ≤ (ℓ T ^ 6 / 720) * ℓ T := by
        rw [show (ℓ T ^ 6 / 720) * ℓ T = ℓ T ^ 5 * (ℓ T ^ 2 / 720) by ring]
        calc ℓ T ^ 5 = ℓ T ^ 5 * 1 := (mul_one _).symm
          _ ≤ ℓ T ^ 5 * (ℓ T ^ 2 / 720) := mul_le_mul_of_nonneg_left ((one_le_div (by norm_num)).mpr hpow) (by positivity)
      have h2 : (ℓ T ^ 6 / 720) * ℓ T ≤ T * ℓ T / (2 * π) := by
        calc (ℓ T ^ 6 / 720) * ℓ T ≤ (T / (2 * π)) * ℓ T := mul_le_mul_of_nonneg_right h6'' (by linarith)
          _ = T * ℓ T / (2 * π) := by ring
      linarith
    exact ⟨hℓ4, hL8, hLI, hc_le, hT0, hT4, hTs, hTt, hTm, ha_lb, hM_lb, hM_ub, hX1, hX2, hℓ5⟩
  constructor
  · let Ks : ℝ := (2 * Cs / I₁₀) * (720 / (1 - lam) ^ 6 + 1)
    refine hlittleO_of_div _ Ks (by positivity) ⟨T_base, fun T hT => ?_⟩
    obtain ⟨hℓ4, hL8, _, _, hT0, _, hTs, _, _, ha_lb, hM_lb, _, _, hX2, _⟩ := hsetup T hT
    have hL0 : 0 < L T := by linarith
    have hint_pos : 0 < ∫ u : ℝ, V T u ^ 2 := by
      have : 0 < (L T)⁻¹ * ∫ u : ℝ, V T u ^ 2 := lt_of_lt_of_le (by positivity) ha_lb
      nlinarith only [this, inv_pos.mpr hL0]
    have hrew : s T / (L T * ∫ u : ℝ, V T u ^ 2) - M T =
        ((L T)⁻¹ * s T - (L T)⁻¹ * (∫ u : ℝ, V T u ^ 2) * L T * M T) / ∫ u : ℝ, V T u ^ 2 := by
      field_simp [hL0.ne', hint_pos.ne']
    have hs1 := hs_bd T hTs
    have hsqX_le : √(rexp (L T)) ≤ rexp (L T) := by
      have h1 : 1 ≤ rexp (L T) := 𝓦 hL0.le
      nlinarith only [h1, 𝒴 (by positivity : (0 : ℝ) ≤ rexp (L T)), 𝒯 (rexp (L T))]
    have hden : L T * (I₁₀ / 2) ≤ ∫ u : ℝ, V T u ^ 2 := by
      calc L T * (I₁₀ / 2) ≤ L T * ((L T)⁻¹ * ∫ u : ℝ, V T u ^ 2) := mul_le_mul_of_nonneg_left ha_lb hL0.le
        _ = ∫ u : ℝ, V T u ^ 2 := by field_simp [hL0.ne']
    have hM_nn : 0 ≤ M T := le_trans (by positivity) hM_lb
    refine ⟨hℓ4, ?_⟩
    rw [hrew, abs_div, abs_of_pos hint_pos]
    calc |(L T)⁻¹ * s T - (L T)⁻¹ * (∫ u : ℝ, V T u ^ 2) * L T * M T| / ∫ u : ℝ, V T u ^ 2
        ≤ (Cs * (L T * √(rexp (L T)))) / (L T * (I₁₀ / 2)) :=
          div_le_div₀ (by positivity) hs1 (by positivity) hden
      _ = (2 * Cs / I₁₀) * √(rexp (L T)) := by field_simp [hL0.ne', hI₁₀.ne']
      _ ≤ (2 * Cs / I₁₀) * (M T * (720 / ((1 - lam) ^ 6 * ℓ T ^ 7))) :=
          mul_le_mul_of_nonneg_left (hsqX_le.trans hX2) (by positivity)
      _ ≤ Ks * (M T / ℓ T) := by
          have hℓ6 : 1 ≤ ℓ T ^ 6 := one_le_pow₀ (by linarith only [hℓ4])
          have h1 : 720 / ((1 - lam) ^ 6 * ℓ T ^ 7) ≤ (720 / (1 - lam) ^ 6 + 1) / ℓ T := by
            have ha : 720 / ((1 - lam) ^ 6 * ℓ T ^ 7) = (720 / (1 - lam) ^ 6 / ℓ T ^ 6) / ℓ T := by
              field_simp [hgap.ne', (show ℓ T ≠ 0 by linarith only [hℓ4])]
            rw [ha]; refine div_le_div_of_nonneg_right ?_ (by linarith only [hℓ4])
            have := div_le_self (by positivity : (0 : ℝ) ≤ 720 / (1 - lam) ^ 6) hℓ6
            linarith only [this]
          calc (2 * Cs / I₁₀) * (M T * (720 / ((1 - lam) ^ 6 * ℓ T ^ 7)))
              ≤ (2 * Cs / I₁₀) * (M T * ((720 / (1 - lam) ^ 6 + 1) / ℓ T)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hM_nn) (by positivity)
            _ = Ks * (M T / ℓ T) := by dsimp [Ks]; ring
  · let D₀ : ℝ := (I₁₀ / 2) ^ 2
    let Q₀ : ℝ := 720 / (1 - lam) ^ 6
    let Kt : ℝ := (Ct * (2 + Q₀) + 2000 * (1 + Q₀) + 8 * Cm / lam + 200 / (lam ^ 2 * I₁₀ ^ 2)) / D₀
    refine hlittleO_of_div _ Kt (by positivity) ⟨T_base, fun T hT => ?_⟩
    obtain ⟨hℓ4, hL8, _, hc_le, hT0, _, _, hTt, hTm, ha_lb, _, _, _, hX2, hℓ5⟩ := hsetup T hT
    have hL0 : 0 < L T := by linarith only [hL8]
    have hv' := hadm T hL8
    have hv : Adm (V T) (L T) c := ⟨hv'.1, hv'.2.1, hv'.2.2.1, hv'.2.2.2.1, hv'.2.2.2.2.1, hv'.2.2.2.2.2.1,
      hv'.2.2.2.2.2.2.1, hv'.2.2.2.2.2.2.2.1, hv'.2.2.2.2.2.2.2.2.1, hv'.2.2.2.2.2.2.2.2.2.1, hv'.2.2.2.2.2.2.2.2.2.2⟩
    have hwm := mt_window_moments hL8
    set a := (L T)⁻¹ * ∫ u : ℝ, V T u ^ 2
    set b := (L T)⁻¹ * ∫ u : ℝ, V T u ^ 4
    have ha_err : |a - I₁₀| ≤ 4 / L T := by
      have : a - I₁₀ = (L T)⁻¹ * ((∫ u : ℝ, V T u ^ 2) - L T * I₁₀) := by dsimp [a]; field_simp [hL0.ne']
      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hL0), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hwm.1 hL0.le
    have hb_err : |b - I₂₀| ≤ 4 / L T := by
      have : b - I₂₀ = (L T)⁻¹ * ((∫ u : ℝ, V T u ^ 4) - L T * I₂₀) := by dsimp [b]; field_simp [hL0.ne']
      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hL0), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hwm.2.1 hL0.le
    have hb_nn : 0 ≤ b := mul_nonneg (by positivity) (integral_nonneg fun u => by positivity)
    have hLa : L T * a = ∫ u : ℝ, V T u ^ 2 := by dsimp [a]; field_simp [hL0.ne']
    have hbd := lem_h3_t_bound (c := c) (T := T) (L := L T) (ℓ := ℓ T) (M := M T) (t := t T) (m := m T)
      (a := a) (b := b)
      (P₂ := ∫ q : ℝ × ℝ in Icc T (2 * T) ×ˢ Icc T (2 * T), Φ T (q.1 - q.2) ^ 2 * P (rexp (L T)) q.1 * P (rexp (L T)) q.2)
      hlam0 hlam1 rfl hL8 hv.hc4 hc_le hℓ4 hT0 hCt hCm hI₁₀ hI₁₀_le hI₂₀_nn hI₂₀_le hJ₀_nn hJ₀_le
      rfl ha_lb hb_nn ha_err hb_err hX2 hℓ5 (ht_bd T hTt) (hm_bd T hTm) (lem_MPP_asymp hL8 hv.hc4 hT0 hv)
    rw [hLa] at hbd
    exact ⟨hℓ4, hbd⟩

end
end OMA_RZMeanSq

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_lt_R2_H2_R1_H3_R1.H3 :=
  OMA_RZMeanSq.h3
