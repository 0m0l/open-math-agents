import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
open Bool renaming false_eq_true → 𝒝,not_false → 𝒱,not_true → 𝒵,true_eq_false → 𝕍
open ENNReal renaming ofReal → 𝒜,ofReal_ne_top → 𝒡,ofReal_le_ofReal → 𝒣,ofReal_mul → 𝒦,measurable_ofReal → 𝒨,tsum_mul_left → 𝒬,ofReal_lt_top → 𝒭,ofReal_zero → 𝒰,mul_lt_top → 𝒲,mul_ne_top → 𝒳,ofReal_one → 𝒴,toReal_nonneg → 𝒷,continuous_ofReal → 𝒸,pow_ne_top → 𝒹,tsum_le_tsum → 𝒽,tsum_eq_iSup_nat → 𝒾,toReal_ofReal → 𝒿,ofReal_toReal → 𝓀,toReal_mul → 𝓌,ofReal_pos → 𝓍,ofReal_add → 𝓑,tsum_mul_right → 𝓒,ofReal_tsum_of_nonneg → 𝓖,ofReal_lt_ofReal_iff → 𝓗,ofReal_inv_of_pos → 𝓠,tendsto_pow_atTop_nhds_zero_of_lt_one → 𝓡,tsum_geometric → 𝓥,tsum_eq_zero → 𝓧,toReal_mono → 𝓩,toReal_pos → 𝓬,ofReal_sub → 𝓭,ofReal_pow → 𝓮,add_lt_top → 𝓯,tsum_add → 𝓵,iSup_add → 𝓶,add_iSup → 𝓷,zero_ne_top → 𝔘,tsum_toReal_eq → 𝔙,top_ne_one → 𝔚,toReal_pow → 𝔛,toReal_ofNat → 𝔜,toReal_add → 𝔝,toReal → 𝔞,tendsto_nat_tsum → 𝔟,summable_toReal → 𝔡,sum_lt_top → 𝔢,rpow_ofNat → 𝔣,one_ne_top → 𝔤,one_lt_top → 𝔥,ofReal_of_nonpos → 𝔦,ofReal_le_ofReal_iff → 𝔧,mul_top → 𝔨,mul_pos → 𝔩,mul_iSup → 𝔪,le_tsum → 𝔫,continuousAt_toReal → 𝔬,add_lt_add_right → 𝔭,add_lt_add_of_le_of_lt → 𝔮,add_left_inj → 𝔯
open ENNReal.Tendsto renaming const_mul → 𝓁,mul_const → 𝓆,mul → 𝓔,sub → 𝔏
open Filter renaming tendsto_atTop_atTop → 𝓽,limsup → 𝔌,liminf → 𝔍,tendsto_of_seq_tendsto → 𝔴,limsup_le_limsup → 𝔵,liminf_le_liminf → 𝔶,EventuallyEq → 𝔷
open Filter.Tendsto renaming atTop_add → 𝓚,pos_mul_atTop → 𝓪,const_mul_atTop → 𝔓
open Finset renaming range → 𝒩,sum_range_succ' → 𝓂,measurable_sum → 𝓊,sum_congr → 𝓣,mul_sum → 𝓨,sum_eq_zero → 𝓲,mem_range → 𝓸,sum_range_add → 𝔃,mem_Icc → 𝔋,sum_range_succ → 𝔰,sum_le_sum_of_subset → 𝔱,range_mono → 𝔲,Icc → 𝔳
open Function renaming iterate_succ_apply' → 𝒠,uncurry → 𝒧,comp_def → 𝓄,iterate_zero → 𝓇,mem_support → 𝔀,onFun → 𝔗
open Int renaming floor_le → 𝔄,lt_floor_add_one → 𝔆
open MeasureTheory renaming tendsto_lintegral_of_dominated_convergence → 𝒺,mem_ae_iff → 𝓛,lintegral_lintegral_swap → 𝓢,lintegral_image_eq_lintegral_abs_deriv_mul → 𝔔,continuous_of_dominated → 𝔕,ae_eq_set → 𝔖
open Real renaming exp → 𝒞,log → 𝒢,eulerMascheroniConstant → 𝒪,volume_Icc → 𝒼,exp_pos → 𝓃,log_nonneg → 𝓅,exp_nat_mul → 𝓉,continuous_exp → 𝓋,volume_singleton → 𝓎,exp_log → 𝓐,enorm_eq_ofReal → 𝓙,exp_lt_exp → 𝓜,log_le_log → 𝓦,norm_of_nonneg → 𝓰,hasDerivAt_log → 𝓱,exp_one_gt_d9 → 𝓴,log_le_sub_one_of_pos → 𝓾,log_lt_iff_lt_exp → 𝔂,log_pos → 𝔑,log_one → 𝔒,volume_Ico → 𝔸,tendsto_log_atTop → 𝔹,rpow_two → 𝔺,range_exp → 𝔾,measurable_log → 𝔿,measurable_exp → 𝕀,log_le_iff_le_exp → 𝕁,log_inv → 𝕂,log_div → 𝕃,hasDerivAt_exp → 𝕄,exp_sub → 𝕅,exp_one_lt_d9 → 𝕆,exp_mul → 𝕇,exp_lt_one_iff → 𝕈,exp_injective → 𝕉,exp_add → 𝕊,eulerMascheroniConstant_lt_two_thirds → 𝕌
open Set renaming indicator_of_notMem → 𝒤,indicator_of_mem → 𝒥,univ → 𝒯,mem_Ici → 𝒶,mem_Ioi → 𝒻,mem_Icc → 𝓈,disjoint_left → 𝓏,indicator → 𝓘,mem_iUnion → 𝓫,mem_union → 𝓳,mem_inter_iff → 𝓹,mem_preimage → 𝓺,Icc_eq_empty → 𝓻,mem_Ico → 𝓼,uIcc_of_le → 𝓿,Ioc_subset_Icc_self → 𝔁,mem_Ioc → 𝔅,preimage_iUnion → 𝔇,countable_range → 𝔈,preimage_univ → 𝔉,mem_compl_iff → 𝔊,mem_sdiff → 𝔐


/-!
# Proof of `Erdos687...H1`: Regenerative renewal limit for the scalar recurrence

-- Credit: @longvvy
-/

open Filter Finset Real MeasureTheory Set
open scoped Classical ENNReal Topology

namespace OMA.Erdos687Renewal

/-! ## Section 1: Core Definitions and Elementary Integrals -/

noncomputable def q (a b : ℝ) (j : Bool) : ℕ → Bool → ℝ → ℝ → ℝ≥0∞
  | 0, i, s, R => if i = j ∧ R ∈ Set.Icc a b ∧ 2 * s < R then 1 else 0
  | n + 1, i, s, R =>
    ∫⁻ t in Set.Ici (if i then max 2 (s - 1) else s - 1), 𝒜 (1 / (t + 1)) * q a b j n (!i) t (R * t / (t + 1))

def lo (i : Bool) (s : ℝ) : ℝ :=
  if i then max 2 (s - 1) else s - 1

def tabDom (i : Bool) (s : ℝ) : Set ℝ :=
  if i then Set.Ici (s - 1) else Set.Ioi (max 3 (s - 1))

noncomputable def step (t : ℝ) : ℝ := 𝒢 (1 + 1 / t)

noncomputable def kerW (t : ℝ) : ℝ≥0∞ := 𝒜 ((t + 1) / t ^ 2)

noncomputable def psiT (s : ℝ) : ℝ≥0∞ := 𝒜 (1 - 1 / s ^ 2)

lemma measurableSet_tabDom (i : Bool) (s : ℝ) : MeasurableSet (tabDom i s) := by
  cases i <;> simp [tabDom]

lemma measurable_step : Measurable step :=
  𝔿.comp (measurable_const.add (measurable_const.div measurable_id))

lemma measurable_kerW : Measurable kerW :=
  𝒨.comp
    ((measurable_id.add measurable_const).div (measurable_id.pow_const 2))

lemma measurable_psiT : Measurable psiT :=
  𝒨.comp
    (measurable_const.sub (measurable_const.div (measurable_id.pow_const 2)))

lemma step_pos {t : ℝ} (ht : 0 < t) : 0 < step t := by
  unfold step
  apply 𝔑
  have : 0 < 1 / t := one_div_pos.mpr ht
  linarith

lemma step_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ step t := (step_pos ht).le

lemma step_le_inv {t : ℝ} (ht : 0 < t) : step t ≤ 1 / t := by
  unfold step
  have h := 𝓾 (show (0 : ℝ) < 1 + 1 / t by positivity)
  linarith

lemma step_le_log_two {t : ℝ} (ht : 1 ≤ t) : step t ≤ 𝒢 2 := by
  unfold step
  apply 𝓦 (by positivity)
  have h1 : 1 / t ≤ 1 := (div_le_one (by linarith)).mpr ht
  linarith

lemma kerW_pos {t : ℝ} (ht : 0 < t) : 0 < kerW t := by
  unfold kerW
  rw [𝓍]
  positivity

lemma kerW_ne_top (t : ℝ) : kerW t ≠ ∞ := 𝒡

lemma psiT_nonneg {s : ℝ} (hs : 1 ≤ s) : 0 ≤ 1 - 1 / s ^ 2 := by
  have h1 : (1 : ℝ) ≤ s ^ 2 := by nlinarith
  have h2 : 1 / s ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr h1
  linarith

/-- Elementary antiderivative: `∫_{a}^{b} (1 - 1 / s^2) ds = (b + 1/b) - (a + 1/a)`. -/
lemma lintegral_psiT_Icc {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫⁻ s in Set.Icc a b, psiT s = 𝒜 ((b + b⁻¹) - (a + a⁻¹)) := by
  rw [← setLIntegral_congr Ioc_ae_eq_Icc]
  have hcont : ContinuousOn (fun s : ℝ => 1 - 1 / s ^ 2) (Set.Icc a b) := by
    refine continuousOn_const.sub (continuousOn_const.div (continuousOn_pow 2) ?_)
    intro s hs
    have : 0 < s := by linarith [hs.1]
    positivity
  have hnonneg : ∀ s ∈ Set.Ioc a b, 0 ≤ 1 - 1 / s ^ 2 := fun s hs =>
    psiT_nonneg (by linarith [hs.1])
  have hderiv : ∀ s ∈ Set.Icc a b, HasDerivAt (fun x : ℝ => x + x⁻¹) (1 - 1 / s ^ 2) s := by
    intro s hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have h1 : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
    have h2 : HasDerivAt (fun x : ℝ => x⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs0
    have hval : 1 + -(s ^ 2)⁻¹ = 1 - 1 / s ^ 2 := by rw [one_div]; ring
    exact hval ▸ h1.add h2
  have hint : IntervalIntegrable (fun s : ℝ => 1 - 1 / s ^ 2) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hval : ∫ s in a..b, (1 - 1 / s ^ 2) = (b + b⁻¹) - (a + a⁻¹) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hderiv s (by rwa [𝓿 hab] at hs)) hint]
  rw [← hval, intervalIntegral.integral_of_le hab]
  unfold psiT
  rw [ofReal_integral_eq_lintegral_ofReal hint.1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hnonneg s hs

lemma lintegral_psiT_Icc_one_three :
    ∫⁻ s in Set.Icc (1 : ℝ) 3, psiT s = 𝒜 (4 / 3) := by
  rw [lintegral_psiT_Icc (by norm_num) (by norm_num)]
  congr 1; norm_num

/-- Elementary antiderivative: `∫_{a}^{b} (t + 1) / t^2 dt = log(b / a) + 1/a - 1/b`. -/
lemma lintegral_kerW_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ t in Set.Icc a b, kerW t = 𝒜 (𝒢 (b / a) + a⁻¹ - b⁻¹) := by
  rw [← setLIntegral_congr Ioc_ae_eq_Icc]
  have hcont : ContinuousOn (fun t : ℝ => (t + 1) / t ^ 2) (Set.Icc a b) := by
    refine (continuousOn_id.add continuousOn_const).div (continuousOn_pow 2) ?_
    intro t ht
    have : 0 < t := by linarith [ht.1]
    positivity
  have hnonneg : ∀ t ∈ Set.Ioc a b, 0 ≤ (t + 1) / t ^ 2 := fun t ht => by
    have : 0 < t := by linarith [ht.1]
    positivity
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun x : ℝ => 𝒢 x - x⁻¹) ((t + 1) / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt 𝒢 t⁻¹ t := 𝓱 ht0
    have h2 : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
    have hval : t⁻¹ - -(t ^ 2)⁻¹ = (t + 1) / t ^ 2 := by field_simp; ring
    exact hval ▸ h1.sub h2
  have hint : IntervalIntegrable (fun t : ℝ => (t + 1) / t ^ 2) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hval : ∫ t in a..b, (t + 1) / t ^ 2 = 𝒢 (b / a) + a⁻¹ - b⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv t (by rwa [𝓿 hab] at ht)) hint]
    have hb : 0 < b := lt_of_lt_of_le ha hab
    rw [𝕃 hb.ne' ha.ne']
    ring
  rw [← hval, intervalIntegral.integral_of_le hab]
  unfold kerW
  rw [ofReal_integral_eq_lintegral_ofReal hint.1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hnonneg t ht

/-- Tail integral: `∫_{a}^{∞} ((t + 1) / t^2) * t^{-3} dt = 1/(3 a^3) + 1/(4 a^4)`. -/
lemma lintegral_kerW_mul_inv_cube {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Set.Ioi a, 𝒜 (((t + 1) / t ^ 2) * (1 / t ^ 3)) = 𝒜 (1 / (3 * a ^ 3) + 1 / (4 * a ^ 4)) := by
  let F : ℝ → ℝ := fun x => -(1 / (3 * x ^ 3) + 1 / (4 * x ^ 4))
  let f : ℝ → ℝ := fun t => ((t + 1) / t ^ 2) * (1 / t ^ 3)
  have hderiv : ∀ t ∈ Set.Ici a, HasDerivAt F (f t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.out]
    have h1 : HasDerivAt (fun x : ℝ => (3 * x ^ 3)⁻¹) (-(3 * (3 * t ^ 2)) / (3 * t ^ 3) ^ 2) t := by
      have hpow : HasDerivAt (fun x : ℝ => 3 * x ^ 3) (3 * (3 * t ^ 2)) t := by
        simpa using (hasDerivAt_pow 3 t).const_mul (3 : ℝ)
      exact hpow.inv (by positivity)
    have h2 : HasDerivAt (fun x : ℝ => (4 * x ^ 4)⁻¹) (-(4 * (4 * t ^ 3)) / (4 * t ^ 4) ^ 2) t := by
      have hpow : HasDerivAt (fun x : ℝ => 4 * x ^ 4) (4 * (4 * t ^ 3)) t := by
        simpa using (hasDerivAt_pow 4 t).const_mul (4 : ℝ)
      exact hpow.inv (by positivity)
    have h3 : HasDerivAt (fun x : ℝ => -((3 * x ^ 3)⁻¹ + (4 * x ^ 4)⁻¹))
        (-(-(3 * (3 * t ^ 2)) / (3 * t ^ 3) ^ 2 + -(4 * (4 * t ^ 3)) / (4 * t ^ 4) ^ 2)) t :=
      (h1.add h2).neg
    convert h3 using 1
    · ext x; simp [F, one_div]
    · simp only [f]; field_simp; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 1 / (3 * x ^ 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 3))
    have h2 : Tendsto (fun x : ℝ => 1 / (4 * x ^ 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 4))
    simpa [F] using (h1.add h2).neg
  have hnonneg : ∀ t ∈ Set.Ioi a, 0 ≤ f t := fun t ht => by
    have : 0 < t := lt_trans ha ht
    simp only [f]; positivity
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun t ht => hnonneg t ht) hlim
  have hf_int := integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t ht => hnonneg t ht) hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int]
  · rw [hint]; simp [F]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hnonneg t ht

/-- Tail integral: `∫_{a}^{∞} c * t^{-3} dt = c / (2 a^2)`. -/
lemma lintegral_const_mul_inv_cube {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    ∫⁻ t in Set.Ioi a, 𝒜 (c / t ^ 3) = 𝒜 (c / (2 * a ^ 2)) := by
  let F : ℝ → ℝ := fun x => -(c / (2 * x ^ 2))
  have hderiv : ∀ t ∈ Set.Ici a, HasDerivAt F (c / t ^ 3) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.out]
    have hpow : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
    have h1 : HasDerivAt (fun x : ℝ => (-c) * (2 * x ^ 2)⁻¹)
        ((-c) * (-(2 * (2 * t)) / (2 * t ^ 2) ^ 2)) t :=
      (hpow.inv (by positivity)).const_mul (-c)
    convert h1 using 1
    · ext x; simp [F, div_eq_mul_inv]
    · field_simp
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => c / (2 * x ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    simpa [F] using h1.neg
  have hnn : ∀ t ∈ Set.Ioi a, 0 ≤ c / t ^ 3 := fun t ht => by
    have : 0 < t := lt_trans ha ht
    positivity
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim
  have hf_int := integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int]
  · rw [hint]; simp [F]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hnn t ht

lemma log_le_sq_sub_one_div_two {x : ℝ} (hx : 1 ≤ x) :
    𝒢 x ≤ (x ^ 2 - 1) / (2 * x) := by
  let g : ℝ → ℝ := fun t => (t ^ 2 - 1) / (2 * t) - 𝒢 t
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt g ((t - 1) ^ 2 / (2 * t ^ 2)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.out]
    have h1 : HasDerivAt (fun u : ℝ => u / 2 - (2 * u)⁻¹) (1 / 2 - -(2 * 1) / (2 * t) ^ 2) t := by
      have ha : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
      have hb : HasDerivAt (fun u : ℝ => (2 * u)⁻¹) (-(2 * 1) / (2 * t) ^ 2) t :=
        ((hasDerivAt_id t).const_mul (2 : ℝ)).inv (by positivity)
      exact ha.sub hb
    have h2 : HasDerivAt 𝒢 t⁻¹ t := 𝓱 ht0
    have h3 : HasDerivAt (fun u : ℝ => u / 2 - (2 * u)⁻¹ - 𝒢 u)
        ((1 / 2 - -(2 * 1) / (2 * t) ^ 2) - t⁻¹) t := h1.sub h2
    have hEq : (fun u : ℝ => u / 2 - (2 * u)⁻¹ - 𝒢 u) =ᶠ[𝓝 t] g := by
      filter_upwards [eventually_ne_nhds ht0] with u hu
      simp only [g]; field_simp
    have h4 := h3.congr_of_eventuallyEq hEq.symm
    have hval : 1 / 2 - -(2 * 1) / (2 * t) ^ 2 - t⁻¹ = (t - 1) ^ 2 / (2 * t ^ 2) := by
      field_simp; ring
    rwa [hval] at h4
  have hmono : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv t (𝒶.mpr (le_of_lt ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t (𝒶.mpr (le_of_lt ht))).deriv]
      positivity
  have h0 : g 1 ≤ g x := hmono (𝒶.mpr le_rfl) hx hx
  simp only [g, one_pow, sub_self, zero_div, 𝔒] at h0
  linarith

/-! ## Section 2: Spatial Operators, Exact Left Invariant Density `ψ`, and Lyapunov Contraction -/

noncomputable def K (f : Bool → ℝ → ℝ≥0∞) (i : Bool) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (lo i s), kerW t * f (!i) t

noncomputable def Ktab (f : Bool → ℝ → ℝ≥0∞) (i : Bool) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in tabDom i s, kerW t * f (!i) t

noncomputable def Khit (f : Bool → ℝ → ℝ≥0∞) (i : Bool) (s : ℝ) : ℝ≥0∞ :=
  if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * f true t

noncomputable def pairPsiOut (f : Bool → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ s in Set.Ici (2 : ℝ), f false s) +
  (∫⁻ s in Set.Ioi (3 : ℝ), psiT s * f true s)

noncomputable def pairPsiIn (f : Bool → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ s in Set.Icc (1 : ℝ) 3, psiT s * f true s

noncomputable def pairPsi (f : Bool → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ s in Set.Ici (2 : ℝ), f false s) +
  (∫⁻ s in Set.Ici (1 : ℝ), psiT s * f true s)

noncomputable def pairNu0 (f : Bool → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (2 : ℝ), kerW t * f false t

lemma Ici_one_eq_union : Set.Ici (1 : ℝ) = Set.Icc 1 3 ∪ Set.Ioi 3 := by
  ext x
  simp only [𝒶, 𝓳, 𝓈, 𝒻]
  constructor
  · intro h
    by_cases h3 : x ≤ 3
    · exact Or.inl ⟨h, h3⟩
    · exact Or.inr (lt_of_not_ge h3)
  · rintro (⟨h, _⟩ | h)
    · exact h
    · linarith

lemma pairPsi_eq_add (f : Bool → ℝ → ℝ≥0∞) :
    pairPsi f = pairPsiOut f + pairPsiIn f := by
  unfold pairPsi pairPsiOut pairPsiIn
  have hdisj : Disjoint (Set.Icc (1 : ℝ) 3) (Set.Ioi 3) :=
    𝓏.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  rw [Ici_one_eq_union, lintegral_union measurableSet_Ioi hdisj]
  abel

lemma Ktab_mono {f g : Bool → ℝ → ℝ≥0∞} (h : ∀ i s, f i s ≤ g i s) (i : Bool) (s : ℝ) :
    Ktab f i s ≤ Ktab g i s :=
  lintegral_mono fun t => by gcongr; exact h (!i) t

lemma Khit_mono {f g : Bool → ℝ → ℝ≥0∞} (h : ∀ i s, f i s ≤ g i s) (i : Bool) (s : ℝ) :
    Khit f i s ≤ Khit g i s := by
  cases i
  · exact lintegral_mono fun t => by gcongr; exact h true t
  · simp [Khit]

lemma Ktab_add (f g : Bool → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (i : Bool) (s : ℝ) :
    Ktab (fun b x => f b x + g b x) i s = Ktab f i s + Ktab g i s := by
  unfold Ktab
  simp_rw [mul_add]
  exact lintegral_add_left (measurable_kerW.mul (hf (!i))) _

lemma Ktab_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (f : Bool → ℝ → ℝ≥0∞) (i : Bool) (s : ℝ) :
    Ktab (fun b x => c * f b x) i s = c * Ktab f i s := by
  unfold Ktab
  have : ∀ t, kerW t * (c * f (!i) t) = c * (kerW t * f (!i) t) := fun t => by ring
  simp_rw [this]
  exact lintegral_const_mul' c _ hc

lemma measurable_Ktab {f : Bool → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (i : Bool) :
    Measurable (Ktab f i) := by
  have hEq : Ktab f i = fun s => ∫⁻ t, (if t ∈ tabDom i s then kerW t * f (!i) t else 0) ∂volume := by
    ext s
    unfold Ktab
    rw [← lintegral_indicator (measurableSet_tabDom i s)]
    rfl
  rw [hEq]
  refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
    (f := fun p : ℝ × ℝ => if p.2 ∈ tabDom i p.1 then kerW p.2 * f (!i) p.2 else 0) ?_
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ tabDom i p.1} := by
    cases i
    · change MeasurableSet {p : ℝ × ℝ | max 3 (p.1 - 1) < p.2}
      exact measurableSet_lt
        (measurable_const.max (measurable_fst.sub measurable_const)) measurable_snd
    · change MeasurableSet {p : ℝ × ℝ | p.1 - 1 ≤ p.2}
      exact measurableSet_le (measurable_fst.sub measurable_const) measurable_snd
  exact Measurable.ite hset
    ((measurable_kerW.comp measurable_snd).mul ((hf (!i)).comp measurable_snd))
    measurable_const

/-- Exact adjoint identity on `i = false` restricted to any measurable set `S ⊆ [1, ∞)`. -/
lemma lintegral_false_swap {g : ℝ → ℝ≥0∞} (hg : Measurable g) {S : Set ℝ}
    (hS : MeasurableSet S) (hS1 : S ⊆ Set.Ici (1 : ℝ)) :
    (∫⁻ s in Set.Ici (2 : ℝ), ∫⁻ t in S ∩ Set.Ici (s - 1), kerW t * g t) =
      ∫⁻ t in S, psiT t * g t := by
  let F : ℝ → ℝ → ℝ≥0∞ := fun s t =>
    if t ∈ S ∧ s - 1 ≤ t then kerW t * g t else 0
  have h1 : ∀ s : ℝ, ∫⁻ t in S ∩ Set.Ici (s - 1), kerW t * g t = ∫⁻ t, F s t := by
    intro s
    rw [← lintegral_indicator (hS.inter measurableSet_Ici)]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ S ∧ s - 1 ≤ t
    · rw [𝒥 (show t ∈ S ∩ Set.Ici (s - 1) from ht)]; simp only [F, if_pos ht]
    · rw [𝒤 (show t ∉ S ∩ Set.Ici (s - 1) from ht)]; simp only [F, if_neg ht]
  simp_rw [h1]
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ S ∧ p.1 - 1 ≤ p.2} :=
    (hS.preimage measurable_snd).inter
      (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd)
  have hmeas : Measurable (𝒧 F) :=
    Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul (hg.comp measurable_snd))
      measurable_const
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ S
  · simp only [𝒥 ht]
    have ht1 : 1 ≤ t := hS1 ht
    have ht0 : 0 < t := by linarith
    have hslice : (fun s => F s t) = 𝓘 (Set.Iic (t + 1)) (fun _ => kerW t * g t) := by
      ext s
      by_cases hs : s ≤ t + 1
      · have hs' : s - 1 ≤ t := by linarith
        rw [𝒥 (show s ∈ Set.Iic (t + 1) from hs)]
        simp only [F, if_pos (And.intro ht hs')]
      · have hs' : ¬ s - 1 ≤ t := by linarith
        rw [𝒤 (show s ∉ Set.Iic (t + 1) from hs)]
        simp only [F, if_neg (show ¬(t ∈ S ∧ s - 1 ≤ t) from fun h => hs' h.2)]
    rw [hslice, lintegral_indicator measurableSet_Iic, setLIntegral_const]
    rw [Measure.restrict_apply measurableSet_Iic]
    have hinter : Set.Iic (t + 1) ∩ Set.Ici (2 : ℝ) = Set.Icc 2 (t + 1) := by
      ext s; simp [and_comm]
    rw [hinter, 𝒼, mul_right_comm]
    congr 1
    unfold kerW psiT
    rw [← 𝒦 (by positivity)]
    congr 1
    field_simp
    ring
  · simp only [𝒤 ht]
    have hzero : ∀ s, F s t = 0 := fun s => by simp [F, ht]
    simp [hzero]

lemma pairPsiOut_Khit {f : Bool → ℝ → ℝ≥0∞} (hf : Measurable (f true)) :
    pairPsiOut (Khit f) = pairPsiIn f := by
  unfold pairPsiOut pairPsiIn Khit
  simp only [↓reduceIte, mul_zero, lintegral_zero, add_zero]
  rw [setLIntegral_congr_fun measurableSet_Ici (fun s hs => by
    have : Set.Icc (s - 1) 3 = Set.Icc (1 : ℝ) 3 ∩ Set.Ici (s - 1) := by
      ext t; simp only [𝓈, 𝓹, 𝒶]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith [hs.out], h2⟩, h1⟩
      · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
    rw [this])]
  exact lintegral_false_swap hf measurableSet_Icc (fun _ ht => ht.1)

lemma pairPsiOut_eq_nu0_add_Ktab {f : Bool → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    pairPsiOut f = 𝒜 (4 / 3) * pairNu0 f + pairPsiOut (Ktab f) := by
  -- Part 1: ∫_{s ≥ 2} Ktab f false s = ∫_{t > 3} psiT t * f true t
  have hPart1 : (∫⁻ s in Set.Ici (2 : ℝ), Ktab f false s) =
      ∫⁻ t in Set.Ioi (3 : ℝ), psiT t * f true t := by
    have hEq : ∀ s ∈ Set.Ici (2 : ℝ), Ktab f false s =
        ∫⁻ t in Set.Ioi (3 : ℝ) ∩ Set.Ici (s - 1), kerW t * f true t := by
      intro s _
      unfold Ktab tabDom
      simp only [𝒝, ↓reduceIte, 𝒱]
      have hdiff : (Set.Ioi (max (3 : ℝ) (s - 1)) : Set ℝ) =ᵐ[volume]
          (Set.Ioi (3 : ℝ) ∩ Set.Ici (s - 1) : Set ℝ) := by
        have hsub1 : Set.Ioi (max (3 : ℝ) (s - 1)) \ (Set.Ioi (3 : ℝ) ∩ Set.Ici (s - 1)) = ∅ := by
          ext t
          simp only [𝔐, 𝒻, 𝓹, 𝒶, max_lt_iff,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨h1, h2⟩, h3⟩
          exact h3 ⟨h1, h2.le⟩
        have hsub2 : (Set.Ioi (3 : ℝ) ∩ Set.Ici (s - 1)) \ Set.Ioi (max (3 : ℝ) (s - 1)) ⊆ {s - 1} := by
          intro t ht
          simp only [𝔐, 𝓹, 𝒻, 𝒶, max_lt_iff,
            not_and, not_lt, Set.mem_singleton_iff] at ht ⊢
          exact le_antisymm (ht.2 ht.1.1) ht.1.2
        exact 𝔖.mpr
          ⟨by rw [hsub1]; simp, measure_mono_null hsub2 (𝓎)⟩
      exact setLIntegral_congr hdiff
    rw [setLIntegral_congr_fun measurableSet_Ici hEq]
    exact lintegral_false_swap (hf true) measurableSet_Ioi (fun _ ht => by
      simp only [𝒻] at ht; simp only [𝒶]; linarith)
  -- Part 2: (4/3) * pairNu0 f + ∫_{s > 3} psiT s * Ktab f true s = ∫_{t ≥ 2} f false t
  have hPart2 : 𝒜 (4 / 3) * pairNu0 f +
      (∫⁻ s in Set.Ioi (3 : ℝ), psiT s * Ktab f true s) =
      ∫⁻ t in Set.Ici (2 : ℝ), f false t := by
    have hIn : 𝒜 (4 / 3) * pairNu0 f =
        ∫⁻ s in Set.Icc (1 : ℝ) 3, psiT s * pairNu0 f := by
      rw [lintegral_mul_const _ measurable_psiT, lintegral_psiT_Icc_one_three]
    rw [hIn]
    have hComb : (∫⁻ s in Set.Icc (1 : ℝ) 3, psiT s * pairNu0 f) +
        (∫⁻ s in Set.Ioi (3 : ℝ), psiT s * Ktab f true s) =
        ∫⁻ s in Set.Ici (1 : ℝ), psiT s * ∫⁻ t in Set.Ici (max 2 (s - 1)), kerW t * f false t := by
      have hdisj : Disjoint (Set.Icc (1 : ℝ) 3) (Set.Ioi 3) :=
        𝓏.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
      rw [Ici_one_eq_union, lintegral_union measurableSet_Ioi hdisj]
      congr 1
      · refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        have hmax : max (2 : ℝ) (s - 1) = 2 := max_eq_left (by linarith [hs.2])
        rw [hmax]; rfl
      · refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have hmax : max (2 : ℝ) (s - 1) = s - 1 := max_eq_right (by linarith [hs.out])
        rw [hmax]; rfl
    rw [hComb]
    let F : ℝ → ℝ → ℝ≥0∞ := fun s t =>
      if 2 ≤ t ∧ s - 1 ≤ t then psiT s * (kerW t * f false t) else 0
    have h1 : ∀ s : ℝ, psiT s * (∫⁻ t in Set.Ici (max 2 (s - 1)), kerW t * f false t) =
        ∫⁻ t, F s t := by
      intro s
      rw [← lintegral_const_mul (psiT s) (f := fun t => kerW t * f false t)
        (measurable_kerW.mul (hf false))]
      rw [← lintegral_indicator measurableSet_Ici]
      refine lintegral_congr fun t => ?_
      by_cases ht : 2 ≤ t ∧ s - 1 ≤ t
      · rw [𝒥 (𝒶.mpr (max_le ht.1 ht.2))]
        simp only [F, if_pos ht]
      · rw [𝒤 (by simp only [𝒶, max_le_iff]; exact ht)]
        simp only [F, if_neg ht]
    simp_rw [h1]
    have hset : MeasurableSet {p : ℝ × ℝ | 2 ≤ p.2 ∧ p.1 - 1 ≤ p.2} :=
      (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd)
    have hmeas : Measurable (𝒧 F) :=
      Measurable.ite hset ((measurable_psiT.comp measurable_fst).mul
        ((measurable_kerW.comp measurable_snd).mul ((hf false).comp measurable_snd)))
        measurable_const
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    rw [← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t => ?_
    by_cases ht : 2 ≤ t
    · simp only [𝒥 (show t ∈ Set.Ici (2 : ℝ) from ht)]
      have hslice : (fun s => F s t) = 𝓘 (Set.Iic (t + 1)) (fun s => psiT s * (kerW t * f false t)) := by
        ext s
        by_cases hs : s ≤ t + 1
        · have hs' : s - 1 ≤ t := by linarith
          rw [𝒥 (show s ∈ Set.Iic (t + 1) from hs)]
          simp only [F, if_pos (And.intro ht hs')]
        · have hs' : ¬ s - 1 ≤ t := by linarith
          rw [𝒤 (show s ∉ Set.Iic (t + 1) from hs)]
          simp only [F, if_neg (show ¬(2 ≤ t ∧ s - 1 ≤ t) from fun h => hs' h.2)]
      rw [hslice, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hinter : Set.Iic (t + 1) ∩ Set.Ici (1 : ℝ) = Set.Icc 1 (t + 1) := by
        ext s; simp [and_comm]
      rw [hinter, lintegral_mul_const _ measurable_psiT]
      rw [lintegral_psiT_Icc (by norm_num) (by linarith)]
      rw [← mul_assoc]
      have hcancel : 𝒜 ((t + 1 + (t + 1)⁻¹) - (1 + (1 : ℝ)⁻¹)) * kerW t = 1 := by
        unfold kerW
        have hpos1 : 0 ≤ (t + 1 + (t + 1)⁻¹) - (1 + (1 : ℝ)⁻¹) := by
          have : 0 < t + 1 := by linarith
          have : 0 ≤ (t + 1)⁻¹ := by positivity
          linarith
        rw [← 𝒦 hpos1]
        have hval : ((t + 1 + (t + 1)⁻¹) - (1 + (1 : ℝ)⁻¹)) * ((t + 1) / t ^ 2) = 1 := by
          field_simp; ring
        rw [hval, 𝒴]
      rw [hcancel, one_mul]
    · simp only [𝒤 (show t ∉ Set.Ici (2 : ℝ) from ht)]
      have hzero : ∀ s, F s t = 0 := fun s => by simp [F, ht]
      simp [hzero]
  unfold pairPsiOut
  rw [← hPart2, ← hPart1]
  abel

/-! ### Elementary Lyapunov Function and Contraction of `Ktab` -/

noncomputable def lyapW (i : Bool) (s : ℝ) : ℝ≥0∞ :=
  if i then
    if 3 < s then 𝒜 ((21 / 10) * (3 / s) ^ 3) else 0
  else
    if s ≤ 4 then 1 else 𝒜 ((4 / s) ^ 3)

lemma measurable_lyapW (i : Bool) : Measurable (lyapW i) := by
  cases i
  · unfold lyapW; simp only [𝒝, ↓reduceIte]
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      (𝒨.comp ((measurable_const.div measurable_id).pow_const 3))
  · unfold lyapW; simp only [↓reduceIte]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (𝒨.comp
        (measurable_const.mul ((measurable_const.div measurable_id).pow_const 3)))
      measurable_const

lemma Ktab_lyapW_le (i : Bool) (s : ℝ) (hs : if i then 3 < s else 2 ≤ s) :
    Ktab lyapW i s ≤ 𝒜 (19 / 20) * lyapW i s := by
  cases i
  · -- Case i = false, s ≥ 2
    simp only [𝒝, ↓reduceIte] at hs ⊢
    unfold Ktab tabDom
    simp only [𝒝, ↓reduceIte, 𝒱]
    set a := max (3 : ℝ) (s - 1)
    have ha3 : 3 ≤ a := le_max_left 3 (s - 1)
    have ha0 : 0 < a := by linarith
    have hfun : ∀ t ∈ Set.Ioi a, kerW t * lyapW true t = 𝒜 ((21 / 10) * 3 ^ 3) * 𝒜 (((t + 1) / t ^ 2) * (1 / t ^ 3)) := by
      intro t ht
      have ht3 : 3 < t := lt_of_le_of_lt ha3 ht
      have ht0 : 0 < t := by linarith
      unfold kerW lyapW
      simp only [ht3, ↓reduceIte]
      rw [← 𝒦 (by positivity), ← 𝒦 (by positivity)]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hfun]
    rw [lintegral_const_mul' _ _ 𝒡]
    rw [lintegral_kerW_mul_inv_cube ha0]
    rw [← 𝒦 (by positivity)]
    by_cases hs4 : s ≤ 4
    · have ha_eq : a = 3 := max_eq_left (by linarith)
      unfold lyapW
      simp only [𝒝, ↓reduceIte, hs4, mul_one]
      rw [ha_eq]
      apply 𝒣
      norm_num
    · replace hs4 : 4 < s := lt_of_not_ge hs4
      have ha_eq : a = s - 1 := max_eq_right (by linarith)
      unfold lyapW
      simp only [𝒝, ↓reduceIte, not_le.mpr hs4]
      rw [← 𝒦 (by norm_num), ha_eq]
      apply 𝒣
      have hs1 : 3 < s - 1 := by linarith
      have hs0 : 0 < s := by linarith
      have hrat : s / (s - 1) ≤ 4 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hpow : (s / (s - 1)) ^ 3 ≤ (4 / 3) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hrat 3
      have hmul : (21 / 10 : ℝ) * 3 ^ 3 * (1 / (3 * (s - 1) ^ 3) + 1 / (4 * (s - 1) ^ 4)) =
          (4 / s) ^ 3 * ((21 / 10) * (3 / 4) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1)))) := by
        field_simp
      rw [hmul]
      have hcoeff : (21 / 10 : ℝ) * (3 / 4) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1))) ≤ 19 / 20 := by
        have h1 : 1 / 3 + 1 / (4 * (s - 1)) ≤ 1 / 3 + 1 / (4 * 3) := by
          have : 1 / (4 * (s - 1)) ≤ 1 / (4 * 3) :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        calc (21 / 10 : ℝ) * (3 / 4) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1)))
            ≤ (21 / 10) * (3 / 4) ^ 3 * (4 / 3) ^ 3 * (1 / 3 + 1 / (4 * 3)) := by gcongr
          _ ≤ 19 / 20 := by norm_num
      have hpos4s : 0 ≤ (4 / s) ^ 3 := by positivity
      nlinarith
  · -- Case i = true, s > 3
    simp only [↓reduceIte] at hs ⊢
    unfold Ktab tabDom
    simp only [↓reduceIte, 𝒵]
    rw [← setLIntegral_congr Ioi_ae_eq_Ici]
    by_cases hs5 : 5 ≤ s
    · -- s ≥ 5: s - 1 ≥ 4
      have hs1 : 4 ≤ s - 1 := by linarith
      have hfun : ∀ t ∈ Set.Ioi (s - 1), kerW t * lyapW false t = 𝒜 (4 ^ 3) * 𝒜 (((t + 1) / t ^ 2) * (1 / t ^ 3)) := by
        intro t ht
        have ht4 : ¬ t ≤ 4 := not_le.mpr (lt_of_le_of_lt hs1 ht)
        have ht0 : 0 < t := by linarith [ht.out]
        unfold kerW lyapW
        simp only [𝒝, ↓reduceIte, ht4]
        rw [← 𝒦 (by positivity), ← 𝒦 (by positivity)]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hfun]
      rw [lintegral_const_mul' _ _ 𝒡]
      rw [lintegral_kerW_mul_inv_cube (by linarith)]
      rw [← 𝒦 (by positivity)]
      unfold lyapW
      simp only [hs, ↓reduceIte]
      rw [← 𝒦 (by norm_num)]
      apply 𝒣
      have hrat : s / (s - 1) ≤ 5 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hpow : (s / (s - 1)) ^ 3 ≤ (5 / 4) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hrat 3
      have hmul : (4 : ℝ) ^ 3 * (1 / (3 * (s - 1) ^ 3) + 1 / (4 * (s - 1) ^ 4)) =
          (3 / s) ^ 3 * ((4 / 3) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1)))) := by
        have hs0 : s ≠ 0 := by linarith
        have hs10 : s - 1 ≠ 0 := by linarith
        field_simp
      rw [hmul]
      have hcoeff : (4 / 3 : ℝ) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1))) ≤
          19 / 20 * (21 / 10) := by
        have h1 : 1 / 3 + 1 / (4 * (s - 1)) ≤ 1 / 3 + 1 / (4 * 4) := by
          have : 1 / (4 * (s - 1)) ≤ 1 / (4 * 4) :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        calc (4 / 3 : ℝ) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1)))
            ≤ (4 / 3) ^ 3 * (5 / 4) ^ 3 * (1 / 3 + 1 / (4 * 4)) := by gcongr
          _ ≤ 19 / 20 * (21 / 10) := by norm_num
      have hpos3s : 0 ≤ (3 / s) ^ 3 := by positivity
      nlinarith
    · -- 3 < s < 5: split Ioi (s - 1) = Ioc (s - 1) 4 ∪ Ioi 4
      replace hs5 : s < 5 := lt_of_not_ge hs5
      have hunion : Set.Ioi (s - 1) = Set.Ioc (s - 1) 4 ∪ Set.Ioi 4 := by
        ext t; simp only [𝒻, 𝓳, 𝔅]
        constructor
        · intro h
          by_cases h4 : t ≤ 4
          · exact Or.inl ⟨h, h4⟩
          · exact Or.inr (lt_of_not_ge h4)
        · rintro (⟨h, _⟩ | h)
          · exact h
          · linarith
      have hdisj : Disjoint (Set.Ioc (s - 1) 4) (Set.Ioi 4) :=
        𝓏.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
      rw [hunion, lintegral_union measurableSet_Ioi hdisj]
      have hpiece1 : (∫⁻ t in Set.Ioc (s - 1) 4, kerW t * lyapW false t) = 𝒜 (𝒢 (4 / (s - 1)) + (s - 1)⁻¹ - (4 : ℝ)⁻¹) := by
        have hEq : ∀ t ∈ Set.Ioc (s - 1) 4, kerW t * lyapW false t = kerW t := fun t ht => by
          unfold lyapW; simp [ht.2]
        rw [setLIntegral_congr_fun measurableSet_Ioc hEq]
        rw [setLIntegral_congr Ioc_ae_eq_Icc]
        exact lintegral_kerW_Icc (by linarith) (by linarith)
      have hpiece2 : (∫⁻ t in Set.Ioi (4 : ℝ), kerW t * lyapW false t) = 𝒜 (19 / 48) := by
        have hfun : ∀ t ∈ Set.Ioi (4 : ℝ), kerW t * lyapW false t = 𝒜 (4 ^ 3) * 𝒜 (((t + 1) / t ^ 2) * (1 / t ^ 3)) := by
          intro t ht
          have ht4 : ¬ t ≤ 4 := not_le.mpr ht
          have ht0 : 0 < t := by linarith [ht.out]
          unfold kerW lyapW
          simp only [𝒝, ↓reduceIte, ht4]
          rw [← 𝒦 (by positivity), ← 𝒦 (by positivity)]
          congr 1; ring
        rw [setLIntegral_congr_fun measurableSet_Ioi hfun]
        rw [lintegral_const_mul' _ _ 𝒡]
        rw [lintegral_kerW_mul_inv_cube (by norm_num)]
        rw [← 𝒦 (by positivity)]
        congr 1; norm_num
      rw [hpiece1, hpiece2]
      have hnn1 : 0 ≤ 𝒢 (4 / (s - 1)) + (s - 1)⁻¹ - (4 : ℝ)⁻¹ := by
        have hlog : 0 ≤ 𝒢 (4 / (s - 1)) := 𝓅 ((one_le_div (by linarith)).mpr (by linarith))
        have hinv : (4 : ℝ)⁻¹ ≤ (s - 1)⁻¹ :=
          inv_anti₀ (by linarith) (by linarith)
        linarith
      rw [← 𝓑 hnn1 (by norm_num)]
      unfold lyapW
      simp only [hs, ↓reduceIte]
      rw [← 𝒦 (by norm_num)]
      apply 𝒣
      have hlog : 𝒢 (4 / (s - 1)) ≤ 2 / (s - 1) - (s - 1) / 8 := by
        have hx : 1 ≤ 4 / (s - 1) := (one_le_div (by linarith)).mpr (by linarith)
        have h := log_le_sq_sub_one_div_two hx
        have hEq : ((4 / (s - 1)) ^ 2 - 1) / (2 * (4 / (s - 1))) = 2 / (s - 1) - (s - 1) / 8 := by
          have : s - 1 ≠ 0 := by linarith
          field_simp; ring
        linarith
      have hpoly : 3 / (s - 1) - (s - 1) / 8 + 7 / 48 ≤ 19 / 20 * (21 / 10 * (3 / s) ^ 3) := by
        have hs0 : 0 < s := by linarith
        have hs10 : 0 < s - 1 := by linarith
        have hden : 0 < 9600 * (s - 1) * s ^ 3 := by positivity
        rw [← sub_nonneg]
        have hEq : 19 / 20 * (21 / 10 * (3 / s) ^ 3) - (3 / (s - 1) - (s - 1) / 8 + 7 / 48) =
            ((19413 / 2 : ℝ) * (5 - s) ^ 5 + 41364 * (s - 3) * (5 - s) ^ 4 +
              53766 * (s - 3) ^ 2 * (5 - s) ^ 3 + 19229 * (s - 3) ^ 3 * (5 - s) ^ 2 +
              (2367 / 2) * (s - 3) ^ 4 * (5 - s) + 5263 * (s - 3) ^ 5) /
              (9600 * (s - 1) * s ^ 3) := by
          field_simp; ring
        rw [hEq]
        have hu : 0 ≤ s - 3 := by linarith
        have hv : 0 ≤ 5 - s := by linarith
        positivity
      have hinv_eq : (s - 1)⁻¹ = 1 / (s - 1) := (one_div _).symm
      have h3 : 2 / (s - 1) + 1 / (s - 1) = 3 / (s - 1) := by ring
      linarith

lemma Ktab_iter_lyapW_le (n : ℕ) (i : Bool) (s : ℝ) (hs : if i then 3 < s else 2 ≤ s) :
    (Ktab^[n] lyapW) i s ≤ (𝒜 (19 / 20)) ^ n * lyapW i s := by
  induction n generalizing i s with
  | zero => simp
  | succ n ih =>
    rw [𝒠]
    have hpow_ne : (𝒜 (19 / 20)) ^ n ≠ ∞ := 𝒹 𝒡
    calc Ktab (Ktab^[n] lyapW) i s
        ≤ Ktab (fun b t => (𝒜 (19 / 20)) ^ n * lyapW b t) i s := by
          unfold Ktab
          refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
          gcongr
          apply ih (!i) t
          cases i
          · simp only [𝒱, ↓reduceIte]
            simp only [tabDom, 𝒝, ↓reduceIte, 𝒻, max_lt_iff] at ht
            exact ht.1
          · simp only [𝒵, 𝒝, ↓reduceIte]
            simp only [tabDom, ↓reduceIte, 𝒶] at ht
            simp only [↓reduceIte] at hs
            linarith
      _ = (𝒜 (19 / 20)) ^ n * Ktab lyapW i s := Ktab_const_mul hpow_ne _ _ _
      _ ≤ (𝒜 (19 / 20)) ^ n * (𝒜 (19 / 20) * lyapW i s) := by
          gcongr; exact Ktab_lyapW_le i s hs
      _ = (𝒜 (19 / 20)) ^ (n + 1) * lyapW i s := by rw [pow_succ]; ring

lemma pairPsiOut_lyapW_lt_top : pairPsiOut lyapW < ∞ := by
  unfold pairPsiOut
  apply 𝓯.mpr
  constructor
  · have hunion : Set.Ici (2 : ℝ) = Set.Icc 2 4 ∪ Set.Ioi 4 := by
      ext x; simp only [𝒶, 𝓳, 𝓈, 𝒻]
      constructor
      · intro h
        by_cases h4 : x ≤ 4
        · exact Or.inl ⟨h, h4⟩
        · exact Or.inr (lt_of_not_ge h4)
      · rintro (⟨h, _⟩ | h)
        · exact h
        · linarith
    have hdisj : Disjoint (Set.Icc (2 : ℝ) 4) (Set.Ioi 4) :=
      𝓏.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    rw [hunion, lintegral_union measurableSet_Ioi hdisj]
    apply 𝓯.mpr
    constructor
    · have h1 : ∀ s ∈ Set.Icc (2 : ℝ) 4, lyapW false s = 1 := fun s hs => by
        unfold lyapW; simp [hs.2]
      rw [setLIntegral_congr_fun measurableSet_Icc h1, setLIntegral_one, 𝒼]
      exact 𝒭
    · have hEq : ∀ t ∈ Set.Ioi (4 : ℝ), lyapW false t = 𝒜 (64 / t ^ 3) := fun t ht => by
        unfold lyapW; simp only [𝒝, ↓reduceIte, not_le.mpr ht.out]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hEq]
      rw [lintegral_const_mul_inv_cube (by norm_num) (by norm_num)]
      exact 𝒭
  · have hle : ∫⁻ s in Set.Ioi (3 : ℝ), psiT s * lyapW true s ≤
        ∫⁻ s in Set.Ioi (3 : ℝ), 𝒜 ((567 / 10 : ℝ) / s ^ 3) := by
      refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
      have hs3 : 3 < s := hs
      unfold lyapW psiT
      simp only [hs3, ↓reduceIte]
      have hpsi : 𝒜 (1 - 1 / s ^ 2) ≤ 1 := by
        rw [← 𝒴]
        apply 𝒣
        have : 0 ≤ 1 / s ^ 2 := by positivity
        linarith
      have hEq : (21 / 10 : ℝ) * (3 / s) ^ 3 = (567 / 10 : ℝ) / s ^ 3 := by ring
      rw [hEq]
      calc 𝒜 (1 - 1 / s ^ 2) * 𝒜 ((567 / 10 : ℝ) / s ^ 3)
          ≤ 1 * 𝒜 ((567 / 10 : ℝ) / s ^ 3) := by gcongr
        _ = 𝒜 ((567 / 10 : ℝ) / s ^ 3) := one_mul _
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_const_mul_inv_cube (by norm_num) (by norm_num)]
    exact 𝒭

lemma pairNu0_lyapW_lt_top : pairNu0 lyapW < ∞ := by
  have hle : pairNu0 lyapW ≤ pairPsiOut lyapW := by
    unfold pairNu0 pairPsiOut
    refine le_trans ?_ le_self_add
    refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
    have ht2 : 2 ≤ t := ht
    have hk : kerW t ≤ 1 := by
      unfold kerW
      rw [← 𝒴]
      apply 𝒣
      rw [div_le_one (by positivity)]
      nlinarith
    calc kerW t * lyapW false t ≤ 1 * lyapW false t := by gcongr
      _ = lyapW false t := one_mul _
  exact lt_of_le_of_lt hle pairPsiOut_lyapW_lt_top

/-- Master Green's sum identity: for any measurable `f` dominated by `C * lyapW` outside `A`,
    `∑' m, pairNu0 (Ktab^[m] f) = (3 / 4) * pairPsiOut f`. -/
lemma tsum_pairNu0_Ktab {f : Bool → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hdom : ∀ i s, (if i then 3 < s else 2 ≤ s) → f i s ≤ C * lyapW i s) :
    (∑' m : ℕ, pairNu0 (Ktab^[m] f)) = 𝒜 (3 / 4) * pairPsiOut f := by
  have hmeas_iter : ∀ n i, Measurable ((Ktab^[n] f) i) := by
    intro n
    induction n with
    | zero => exact hf
    | succ n ih =>
      intro i
      rw [𝒠]
      exact measurable_Ktab ih i
  have hdom_iter : ∀ n i s, (if i then 3 < s else 2 ≤ s) →
      (Ktab^[n] f) i s ≤ C * ((𝒜 (19 / 20)) ^ n * lyapW i s) := by
    intro n
    induction n with
    | zero => intro i s hs; simpa using hdom i s hs
    | succ n ih =>
      intro i s hs
      rw [𝒠]
      have hpow_ne : (𝒜 (19 / 20)) ^ n ≠ ∞ := 𝒹 𝒡
      calc Ktab (Ktab^[n] f) i s
          ≤ Ktab (fun b t => C * ((𝒜 (19 / 20)) ^ n * lyapW b t)) i s := by
            unfold Ktab
            refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
            gcongr
            apply ih (!i) t
            cases i
            · simp only [𝒱, ↓reduceIte]
              simp only [tabDom, 𝒝, ↓reduceIte, 𝒻, max_lt_iff] at ht
              exact ht.1
            · simp only [𝒵, 𝒝, ↓reduceIte]
              simp only [tabDom, ↓reduceIte, 𝒶] at ht
              simp only [↓reduceIte] at hs; linarith
        _ = C * ((𝒜 (19 / 20)) ^ n * Ktab lyapW i s) := by
            rw [Ktab_const_mul hC, Ktab_const_mul hpow_ne]
        _ ≤ C * ((𝒜 (19 / 20)) ^ n * (𝒜 (19 / 20) * lyapW i s)) := by
            gcongr; exact Ktab_lyapW_le i s hs
        _ = C * ((𝒜 (19 / 20)) ^ (n + 1) * lyapW i s) := by rw [pow_succ]; ring
  have htele : ∀ N : ℕ, pairPsiOut f = 𝒜 (4 / 3) * (∑ m ∈ 𝒩 N, pairNu0 (Ktab^[m] f)) +
      pairPsiOut (Ktab^[N] f) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [𝔰, mul_add, add_assoc]
      have hstep := pairPsiOut_eq_nu0_add_Ktab (hmeas_iter N)
      rw [𝒠, ← hstep]
      exact ih
  have hrem_le : ∀ N : ℕ, pairPsiOut (Ktab^[N] f) ≤
      C * (𝒜 (19 / 20)) ^ N * pairPsiOut lyapW := by
    intro N
    unfold pairPsiOut
    have hCN : C * (𝒜 (19 / 20)) ^ N ≠ ∞ := 𝒳 hC (𝒹 𝒡)
    have h1 : (∫⁻ s in Set.Ici (2 : ℝ), (Ktab^[N] f) false s) ≤
        C * (𝒜 (19 / 20)) ^ N * (∫⁻ s in Set.Ici (2 : ℝ), lyapW false s) := by
      rw [← lintegral_const_mul' _ _ hCN]
      refine setLIntegral_mono' measurableSet_Ici fun s hs => ?_
      simpa [mul_assoc] using hdom_iter N false s hs
    have h2 : (∫⁻ s in Set.Ioi (3 : ℝ), psiT s * (Ktab^[N] f) true s) ≤
        C * (𝒜 (19 / 20)) ^ N * (∫⁻ s in Set.Ioi (3 : ℝ), psiT s * lyapW true s) := by
      rw [← lintegral_const_mul' _ _ hCN]
      refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
      have hdom' := hdom_iter N true s hs
      calc psiT s * (Ktab^[N] f) true s
          ≤ psiT s * (C * ((𝒜 (19 / 20)) ^ N * lyapW true s)) := by gcongr
        _ = C * (𝒜 (19 / 20)) ^ N * (psiT s * lyapW true s) := by ring
    rw [mul_add]
    exact add_le_add h1 h2
  have hrem_zero : Tendsto (fun N => pairPsiOut (Ktab^[N] f)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hrem_le
    have hpow : Tendsto (fun N : ℕ => (𝒜 (19 / 20)) ^ N) atTop (𝓝 0) := 𝓡 (by
        rw [← 𝒴]
        exact (𝓗 one_pos).mpr (by norm_num))
    have h1 := 𝓁 hpow (Or.inr hC)
    have h2 := 𝓆 h1 (Or.inr pairPsiOut_lyapW_lt_top.ne)
    simpa using h2
  have hsum_lim : Tendsto (fun N => 𝒜 (4 / 3) * (∑ m ∈ 𝒩 N, pairNu0 (Ktab^[m] f)))
      atTop (𝓝 (𝒜 (4 / 3) * (∑' m : ℕ, pairNu0 (Ktab^[m] f)))) := 𝓁 (𝔟 _) (Or.inr 𝒡)
  have hboth : Tendsto (fun N => 𝒜 (4 / 3) * (∑ m ∈ 𝒩 N, pairNu0 (Ktab^[m] f)) +
      pairPsiOut (Ktab^[N] f)) atTop (𝓝 (𝒜 (4 / 3) * (∑' m : ℕ, pairNu0 (Ktab^[m] f)) + 0)) :=
    hsum_lim.add hrem_zero
  have hconst : Tendsto (fun _ : ℕ => pairPsiOut f) atTop (𝓝 (pairPsiOut f)) := tendsto_const_nhds
  have hEq43 : pairPsiOut f = 𝒜 (4 / 3) * (∑' m : ℕ, pairNu0 (Ktab^[m] f)) := by
    have := tendsto_nhds_unique hconst (hboth.congr fun N => (htele N).symm)
    simpa using this
  rw [hEq43, ← mul_assoc, ← 𝒦 (by norm_num)]
  norm_num

/-! ## Section 3: First-Hit Measures, Renewal Measure `μ`, `hRen` Hypotheses, and `M ≤ 8` -/

lemma ennreal_tsum_eq_zero_add (f : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, f (n + 1) := by
  rw [𝒾, 𝒾, 𝓷]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    cases n with
    | zero => simp
    | succ n =>
      rw [𝓂, add_comm]
      exact le_iSup (fun k => f 0 + ∑ i ∈ 𝒩 k, f (i + 1)) n
  · refine iSup_le fun n => ?_
    have h : f 0 + ∑ i ∈ 𝒩 n, f (i + 1) = ∑ i ∈ 𝒩 (n + 1), f i := by
      rw [𝓂, add_comm]
    rw [h]
    exact le_iSup (fun k => ∑ i ∈ 𝒩 k, f i) (n + 1)

/-- Recursive raw set-function for first-hit log-decrement distribution (before wrapping as Measure). -/
noncomputable def hitFun : ℕ → Bool → ℝ → Set ℝ → ℝ≥0∞
  | 0, true, _, _ => 0
  | 0, false, s, E => ∫⁻ t in Set.Icc (s - 1) 3, kerW t * E.indicator 1 (step t)
  | n + 1, i, s, E =>
    ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' E)

lemma measurable_hitFun_shift (n : ℕ) (i : Bool) {E : Set ℝ} (hE : MeasurableSet E) :
    Measurable (fun p : ℝ × ℝ => hitFun n i p.1 ((fun x => x + p.2) ⁻¹' E)) := by
  induction n generalizing i with
  | zero =>
    cases i
    · have hEq : (fun p : ℝ × ℝ => hitFun 0 false p.1 ((fun x => x + p.2) ⁻¹' E)) =
          fun p => ∫⁻ t, (if p.1 - 1 ≤ t ∧ t ≤ 3 then kerW t * E.indicator 1 (step t + p.2) else 0) ∂volume := by
        ext p
        unfold hitFun
        rw [← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun t => ?_
        by_cases ht : p.1 - 1 ≤ t ∧ t ≤ 3
        · rw [𝒥 (show t ∈ Set.Icc (p.1 - 1) 3 from ht), if_pos ht]
          simp [Set.indicator_apply]
        · rw [𝒤 (show t ∉ Set.Icc (p.1 - 1) 3 from ht), if_neg ht]
      rw [hEq]
      refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
        (f := fun q : (ℝ × ℝ) × ℝ => if q.1.1 - 1 ≤ q.2 ∧ q.2 ≤ 3 then kerW q.2 * E.indicator 1 (step q.2 + q.1.2) else 0) ?_
      have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 - 1 ≤ q.2 ∧ q.2 ≤ 3} :=
        (measurableSet_le ((measurable_fst.comp measurable_fst).sub measurable_const) measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const)
      have hind : Measurable (fun q : (ℝ × ℝ) × ℝ => E.indicator (1 : ℝ → ℝ≥0∞) (step q.2 + q.1.2)) :=
        (measurable_const.indicator hE).comp
          ((measurable_step.comp measurable_snd).add (measurable_snd.comp measurable_fst))
      exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul hind) measurable_const
    · simp [hitFun]
  | succ n ih =>
    have hEq : (fun p : ℝ × ℝ => hitFun (n + 1) i p.1 ((fun x => x + p.2) ⁻¹' E)) =
        fun p => ∫⁻ t, (if t ∈ tabDom i p.1 then
          kerW t * hitFun n (!i) t ((fun x => x + (step t + p.2)) ⁻¹' E) else 0) ∂volume := by
      ext p
      change ∫⁻ t in tabDom i p.1, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' ((fun x => x + p.2) ⁻¹' E)) = _
      rw [← lintegral_indicator (measurableSet_tabDom i p.1)]
      refine lintegral_congr fun t => ?_
      have hpre : (fun x => x + step t) ⁻¹' ((fun x => x + p.2) ⁻¹' E) =
          (fun x => x + (step t + p.2)) ⁻¹' E := by
        ext x; simp [add_assoc]
      by_cases ht : t ∈ tabDom i p.1
      · rw [𝒥 ht, if_pos ht, hpre]
      · rw [𝒤 ht, if_neg ht]
    rw [hEq]
    refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
      (f := fun q : (ℝ × ℝ) × ℝ => if q.2 ∈ tabDom i q.1.1 then
        kerW q.2 * hitFun n (!i) q.2 ((fun x => x + (step q.2 + q.1.2)) ⁻¹' E) else 0) ?_
    have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ∈ tabDom i q.1.1} := by
      cases i
      · change MeasurableSet {q : (ℝ × ℝ) × ℝ | max 3 (q.1.1 - 1) < q.2}
        exact measurableSet_lt
          (measurable_const.max ((measurable_fst.comp measurable_fst).sub measurable_const))
          measurable_snd
      · change MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 - 1 ≤ q.2}
        exact measurableSet_le ((measurable_fst.comp measurable_fst).sub measurable_const) measurable_snd
    have hrec : Measurable (fun q : (ℝ × ℝ) × ℝ =>
        hitFun n (!i) q.2 ((fun x => x + (step q.2 + q.1.2)) ⁻¹' E)) :=
      (ih (!i)).comp (measurable_snd.prodMk
        ((measurable_step.comp measurable_snd).add (measurable_snd.comp measurable_fst)))
    exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul hrec) measurable_const

lemma measurable_hitFun_step (n : ℕ) (i : Bool) {E : Set ℝ} (hE : MeasurableSet E) :
    Measurable (fun t : ℝ => hitFun n i t ((fun x => x + step t) ⁻¹' E)) :=
  (measurable_hitFun_shift n i hE).comp (measurable_id.prodMk measurable_step)

lemma hitFun_empty (n : ℕ) (i : Bool) (s : ℝ) : hitFun n i s ∅ = 0 := by
  induction n generalizing i s with
  | zero => cases i <;> simp [hitFun]
  | succ n ih =>
    unfold hitFun
    simp [Set.preimage_empty, ih]

lemma hitFun_iUnion (n : ℕ) (i : Bool) (s : ℝ) {f : ℕ → Set ℝ}
    (hf : ∀ k, MeasurableSet (f k)) (hd : Pairwise (𝔗 Disjoint f)) :
    hitFun n i s (⋃ k, f k) = ∑' k, hitFun n i s (f k) := by
  induction n generalizing i s f with
  | zero =>
    cases i
    · unfold hitFun
      have h1 : ∀ t, kerW t * (⋃ k, f k).indicator (1 : ℝ → ℝ≥0∞) (step t) =
          ∑' k, kerW t * (f k).indicator 1 (step t) := by
        intro t
        have hind : (⋃ k, f k).indicator (1 : ℝ → ℝ≥0∞) (step t) =
            ∑' k, (f k).indicator (1 : ℝ → ℝ≥0∞) (step t) := by
          by_cases hmem : step t ∈ ⋃ k, f k
          · obtain ⟨k₀, hk₀⟩ := 𝓫.mp hmem
            rw [𝒥 hmem, tsum_eq_single k₀]
            · simp [𝒥 hk₀]
            · intro k hk
              have hnot : step t ∉ f k := fun h =>
                𝓏.mp (hd hk) h hk₀
              exact 𝒤 hnot _
          · rw [𝒤 hmem]
            symm; refine 𝓧.mpr fun k => ?_
            exact 𝒤 (fun hk => hmem (𝓫.mpr ⟨k, hk⟩)) _
        rw [hind, ← 𝒬]
      simp_rw [h1]
      exact lintegral_tsum fun k =>
        (measurable_kerW.mul ((measurable_const.indicator (hf k)).comp measurable_step)).aemeasurable
    · simp [hitFun]
  | succ n ih =>
    change ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (⋃ k, f k)) =
      ∑' k, ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (f k))
    have h1 : ∀ t, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (⋃ k, f k)) =
        ∑' k, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (f k)) := by
      intro t
      rw [𝔇, ih (!i) t
        (fun k => (hf k).preimage (measurable_add_const (step t)))
        (fun k l hkl => (hd hkl).preimage _), ← 𝒬]
    simp_rw [h1]
    exact lintegral_tsum fun k =>
      (measurable_kerW.mul (measurable_hitFun_step n (!i) (hf k))).aemeasurable

noncomputable def hitMeas (n : ℕ) (i : Bool) (s : ℝ) : Measure ℝ :=
  Measure.ofMeasurable (fun E _ => hitFun n i s E) (hitFun_empty n i s)
    (fun _ hf hd => hitFun_iUnion n i s hf hd)

lemma hitMeas_apply (n : ℕ) (i : Bool) (s : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    hitMeas n i s E = hitFun n i s E :=
  Measure.ofMeasurable_apply E hE

/-- General helper: if a measure `ν` satisfies `ν E = ∫⁻ t in S, w t * κ t E` on measurable sets,
    then `∫⁻ x, g x ∂ν = ∫⁻ t in S, w t * ∫⁻ x, g x ∂(κ t)` for all measurable `g`. -/
lemma lintegral_eq_setLIntegral_kernel {ν : Measure ℝ} {S : Set ℝ} {w : ℝ → ℝ≥0∞}
    {κ : ℝ → Measure ℝ} (hw : Measurable w)
    (hmeas : ∀ E, MeasurableSet E → Measurable (fun t => κ t E))
    (happly : ∀ E, MeasurableSet E → ν E = ∫⁻ t in S, w t * κ t E)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂ν = ∫⁻ t in S, w t * ∫⁻ x, g x ∂(κ t) := by
  have hsf : ∀ f : SimpleFunc ℝ ℝ≥0∞,
      ∫⁻ x, f x ∂ν = ∫⁻ t in S, w t * ∫⁻ x, f x ∂(κ t) := by
    intro f
    refine SimpleFunc.induction ?_ ?_ f
    · intro c E hE
      have hcoe : (SimpleFunc.piecewise E hE (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0) : ℝ → ℝ≥0∞) =
          E.indicator (fun _ => c) := by
        ext x; by_cases hx : x ∈ E <;> simp [hx]
      rw [hcoe, lintegral_indicator_const hE, happly E hE]
      have h2 : ∀ t, ∫⁻ x, E.indicator (fun _ => c) x ∂(κ t) = c * κ t E := fun t =>
        lintegral_indicator_const hE c
      simp_rw [h2]
      have h3 : ∀ t, w t * (c * κ t E) = c * (w t * κ t E) := fun t => by ring
      simp_rw [h3]
      rw [lintegral_const_mul c (f := fun t => w t * κ t E) (hw.mul (hmeas E hE))]
    · intro f1 f2 _ ih1 ih2
      simp only [SimpleFunc.coe_add, Pi.add_apply]
      rw [lintegral_add_left f1.measurable, ih1, ih2]
      have h2 : ∀ t, ∫⁻ x, (f1 x + f2 x) ∂(κ t) = (∫⁻ x, f1 x ∂(κ t)) + (∫⁻ x, f2 x ∂(κ t)) :=
        fun t => lintegral_add_left f1.measurable _
      simp_rw [h2, mul_add]
      have hf1_m : Measurable (fun t => ∫⁻ x, f1 x ∂(κ t)) := by
        have hsum : (fun t => ∫⁻ x, f1 x ∂(κ t)) =
            fun t => ∑ c ∈ f1.range, c * κ t (f1 ⁻¹' {c}) := by
          ext t; exact SimpleFunc.lintegral_eq_lintegral f1 (κ t)
        rw [hsum]
        exact 𝓊 _ fun c _ =>
          measurable_const.mul (hmeas _ (f1.measurableSet_fiber c))
      exact (lintegral_add_left (f := fun t => w t * ∫⁻ x, f1 x ∂(κ t)) (hw.mul hf1_m) _).symm
  have hsup := SimpleFunc.iSup_eapprox_apply hg
  have hmono := SimpleFunc.monotone_eapprox g
  calc ∫⁻ x, g x ∂ν
      = ∫⁻ x, ⨆ n, (SimpleFunc.eapprox g n : ℝ → ℝ≥0∞) x ∂ν := by
        refine lintegral_congr fun x => (hsup x).symm
    _ = ⨆ n, ∫⁻ x, SimpleFunc.eapprox g n x ∂ν :=
        lintegral_iSup (fun n => (SimpleFunc.eapprox g n).measurable) hmono
    _ = ⨆ n, ∫⁻ t in S, w t * ∫⁻ x, SimpleFunc.eapprox g n x ∂(κ t) := by
        simp_rw [hsf]
    _ = ∫⁻ t in S, ⨆ n, w t * ∫⁻ x, SimpleFunc.eapprox g n x ∂(κ t) := by
        symm
        refine lintegral_iSup ?_ (fun m n hmn t => by gcongr; exact hmono hmn _)
        intro n
        refine hw.mul ?_
        have hsum : (fun t => ∫⁻ x, SimpleFunc.eapprox g n x ∂(κ t)) =
            fun t => ∑ c ∈ (SimpleFunc.eapprox g n).range,
              c * κ t ((SimpleFunc.eapprox g n) ⁻¹' {c}) := by
          ext t; exact SimpleFunc.lintegral_eq_lintegral _ _
        rw [hsum]
        exact 𝓊 _ fun c _ =>
          measurable_const.mul (hmeas _ ((SimpleFunc.eapprox g n).measurableSet_fiber c))
    _ = ∫⁻ t in S, w t * ∫⁻ x, g x ∂(κ t) := by
        refine lintegral_congr fun t => ?_
        rw [← 𝔪]
        congr 1
        rw [← lintegral_iSup (fun n => (SimpleFunc.eapprox g n).measurable) hmono]
        exact lintegral_congr fun x => hsup x

lemma lintegral_hitMeas_zero_false (s : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(hitMeas 0 false s) = ∫⁻ t in Set.Icc (s - 1) 3, kerW t * g (step t) := by
  have h1 := lintegral_eq_setLIntegral_kernel
    (ν := hitMeas 0 false s) (S := Set.Icc (s - 1) 3) (w := kerW)
    (κ := fun t => Measure.dirac (step t)) measurable_kerW
    (fun E hE => by
      have : (fun t => Measure.dirac (step t) E) = fun t => E.indicator 1 (step t) := by
        ext t; exact Measure.dirac_apply' _ hE
      rw [this]
      exact (measurable_const.indicator hE).comp measurable_step)
    (fun E hE => by
      rw [hitMeas_apply _ _ _ hE]
      unfold hitFun
      refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      rw [Measure.dirac_apply' _ hE])
    hg
  rw [h1]
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  rw [lintegral_dirac' _ hg]

lemma lintegral_hitMeas_zero_true (s : ℝ) {g : ℝ → ℝ≥0∞} :
    ∫⁻ x, g x ∂(hitMeas 0 true s) = 0 := by
  have h0 : hitMeas 0 true s = 0 := by
    ext E hE; rw [hitMeas_apply _ _ _ hE]; simp [hitFun]
  rw [h0, lintegral_zero_measure]

lemma lintegral_hitMeas_succ (n : ℕ) (i : Bool) (s : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(hitMeas (n + 1) i s) =
      ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, g (x + step t) ∂(hitMeas n (!i) t) := by
  have h1 := lintegral_eq_setLIntegral_kernel
    (ν := hitMeas (n + 1) i s) (S := tabDom i s) (w := kerW)
    (κ := fun t => (hitMeas n (!i) t).map (fun x => x + step t)) measurable_kerW
    (fun E hE => by
      have : (fun t => (hitMeas n (!i) t).map (fun x => x + step t) E) =
          fun t => hitFun n (!i) t ((fun x => x + step t) ⁻¹' E) := by
        ext t
        rw [Measure.map_apply (measurable_add_const (step t)) hE,
          hitMeas_apply _ _ _ (hE.preimage (measurable_add_const (step t)))]
      rw [this]
      exact measurable_hitFun_step n (!i) hE)
    (fun E hE => by
      rw [hitMeas_apply _ _ _ hE]
      change ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' E) = _
      refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
      rw [Measure.map_apply (measurable_add_const (step t)) hE,
        hitMeas_apply _ _ _ (hE.preimage (measurable_add_const (step t)))])
    hg
  rw [h1]
  refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
  rw [lintegral_map hg (measurable_add_const (step t))]

/-- The `(n + 2)`-step return measure to `A` starting from `A`. -/
noncomputable def muStep (n : ℕ) : Measure ℝ :=
  Measure.ofMeasurable
    (fun E _ => ∫⁻ t in Set.Ici (2 : ℝ), kerW t * hitFun n false t ((fun x => x + step t) ⁻¹' E))
    (by simp [hitFun_empty])
    (fun f hf hd => by
      have h1 : ∀ t, kerW t * hitFun n false t ((fun x => x + step t) ⁻¹' (⋃ k, f k)) =
          ∑' k, kerW t * hitFun n false t ((fun x => x + step t) ⁻¹' (f k)) := by
        intro t
        rw [𝔇, hitFun_iUnion n false t
          (fun k => (hf k).preimage (measurable_add_const (step t)))
          (fun k l hkl => (hd hkl).preimage _), ← 𝒬]
      simp_rw [h1]
      exact lintegral_tsum fun k =>
        (measurable_kerW.mul (measurable_hitFun_step n false (hf k))).aemeasurable)

lemma muStep_apply (n : ℕ) {E : Set ℝ} (hE : MeasurableSet E) :
    muStep n E = ∫⁻ t in Set.Ici (2 : ℝ), kerW t * hitMeas n false t ((fun x => x + step t) ⁻¹' E) := by
  unfold muStep
  rw [Measure.ofMeasurable_apply E hE]
  refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  rw [hitMeas_apply _ _ _ (hE.preimage (measurable_add_const (step t)))]

lemma lintegral_muStep (n : ℕ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(muStep n) =
      ∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∫⁻ x, g (x + step t) ∂(hitMeas n false t) := by
  have h1 := lintegral_eq_setLIntegral_kernel
    (ν := muStep n) (S := Set.Ici (2 : ℝ)) (w := kerW)
    (κ := fun t => (hitMeas n false t).map (fun x => x + step t)) measurable_kerW
    (fun E hE => by
      have : (fun t => (hitMeas n false t).map (fun x => x + step t) E) =
          fun t => hitFun n false t ((fun x => x + step t) ⁻¹' E) := by
        ext t
        rw [Measure.map_apply (measurable_add_const (step t)) hE,
          hitMeas_apply _ _ _ (hE.preimage (measurable_add_const (step t)))]
      rw [this]
      exact measurable_hitFun_step n false hE)
    (fun E hE => by
      rw [muStep_apply n hE]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      rw [Measure.map_apply (measurable_add_const (step t)) hE])
    hg
  rw [h1]
  refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  rw [lintegral_map hg (measurable_add_const (step t))]

/-- Total first-hit measure from `(i, s)` into `A`. -/
noncomputable def hitTotal (i : Bool) (s : ℝ) : Measure ℝ :=
  Measure.sum (fun n => hitMeas n i s)

/-- The renewal probability measure `μ` of log-decrements between visits to `A`. -/
noncomputable def muRen : Measure ℝ :=
  Measure.sum muStep

lemma hitMeas_univ (n : ℕ) (i : Bool) (s : ℝ) :
    hitMeas n i s 𝒯 = (Ktab^[n] (Khit (fun _ _ => 1))) i s := by
  induction n generalizing i s with
  | zero =>
    rw [hitMeas_apply _ _ _ MeasurableSet.univ]
    cases i <;> simp [hitFun, Khit]
  | succ n ih =>
    rw [hitMeas_apply _ _ _ MeasurableSet.univ, 𝒠]
    change ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' 𝒯) =
      ∫⁻ t in tabDom i s, kerW t * (Ktab^[n] (Khit (fun _ _ => 1))) (!i) t
    refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
    rw [𝔉, ← hitMeas_apply _ _ _ MeasurableSet.univ, ih]

lemma muStep_univ (n : ℕ) :
    muStep n 𝒯 = pairNu0 (Ktab^[n] (Khit (fun _ _ => 1))) := by
  rw [muStep_apply n MeasurableSet.univ]
  unfold pairNu0
  refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  rw [𝔉, hitMeas_univ]

lemma Khit_one_le_lyapW (i : Bool) (s : ℝ) (hs : if i then 3 < s else 2 ≤ s) :
    Khit (fun _ _ => 1) i s ≤ 𝒜 (𝒢 3 + 2 / 3) * lyapW i s := by
  cases i
  · simp only [𝒝, ↓reduceIte] at hs
    unfold Khit
    simp only [𝒝, ↓reduceIte, mul_one]
    by_cases hs4 : s ≤ 4
    · unfold lyapW
      simp only [𝒝, ↓reduceIte, hs4, mul_one]
      have hsub : Set.Icc (s - 1) 3 ⊆ Set.Icc (1 : ℝ) 3 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
      calc ∫⁻ t in Set.Icc (s - 1) 3, kerW t
          ≤ ∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t := lintegral_mono_set hsub
        _ = 𝒜 (𝒢 3 + 2 / 3) := by
            rw [lintegral_kerW_Icc (by norm_num) (by norm_num)]
            congr 1; norm_num; ring
    · have hempty : Set.Icc (s - 1) 3 = ∅ := 𝓻 (by linarith)
      rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
      exact bot_le
  · simp [Khit]

lemma measurable_Khit_one (i : Bool) : Measurable (Khit (fun _ _ => 1) i) := by
  cases i
  · have hEq : Khit (fun _ _ => 1) false =
        fun s => ∫⁻ t, (if s - 1 ≤ t ∧ t ≤ 3 then kerW t else 0) ∂volume := by
      ext s
      unfold Khit
      simp only [𝒝, ↓reduceIte, mul_one]
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun t => ?_
      by_cases ht : s - 1 ≤ t ∧ t ≤ 3
      · rw [𝒥 (show t ∈ Set.Icc (s - 1) 3 from ht), if_pos ht]
      · rw [𝒤 (show t ∉ Set.Icc (s - 1) 3 from ht), if_neg ht]
    rw [hEq]
    refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
      (f := fun p : ℝ × ℝ => if p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3 then kerW p.2 else 0) ?_
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3} :=
      (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    exact Measurable.ite hset (measurable_kerW.comp measurable_snd) measurable_const
  · unfold Khit; simp only [↓reduceIte]; exact measurable_const

/-- `muRen` is a probability measure: `muRen Set.univ = 1`. -/
local instance isProbabilityMeasure_muRen : IsProbabilityMeasure muRen := by
  constructor
  unfold muRen
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [muStep_univ]
  rw [tsum_pairNu0_Ktab measurable_Khit_one 𝒡 Khit_one_le_lyapW]
  rw [pairPsiOut_Khit measurable_const]
  unfold pairPsiIn
  simp only [mul_one]
  rw [lintegral_psiT_Icc_one_three, ← 𝒦 (by norm_num)]
  norm_num

lemma hitMeas_support (n : ℕ) (i : Bool) (s : ℝ) (hs : if i then 3 < s else 2 ≤ s) :
    hitMeas n i s (Set.Ioc 0 ((n + 1 : ℝ) * 𝒢 2))ᶜ = 0 := by
  induction n generalizing i s with
  | zero =>
    cases i
    · simp only [𝒝, ↓reduceIte] at hs
      have hmeas : MeasurableSet (Set.Ioc 0 ((↑(0 : ℕ) + 1 : ℝ) * 𝒢 2))ᶜ :=
        measurableSet_Ioc.compl
      rw [hitMeas_apply _ _ _ hmeas]
      unfold hitFun
      have h0 : ∀ t ∈ Set.Icc (s - 1) 3,
          kerW t * (Set.Ioc 0 ((↑(0 : ℕ) + 1 : ℝ) * 𝒢 2))ᶜ.indicator 1 (step t) = 0 := by
        intro t ht
        have ht1 : 1 ≤ t := by linarith [ht.1]
        have hmem : step t ∈ Set.Ioc 0 ((↑(0 : ℕ) + 1 : ℝ) * 𝒢 2) :=
          ⟨step_pos (t := t) (by linarith), by simpa using step_le_log_two ht1⟩
        rw [𝒤 (Set.notMem_compl_iff.mpr hmem), mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Icc h0, lintegral_zero]
    · rw [hitMeas_apply _ _ _ measurableSet_Ioc.compl]; simp [hitFun]
  | succ n ih =>
    have hmeas : MeasurableSet (Set.Ioc 0 ((↑(n + 1) + 1 : ℝ) * 𝒢 2))ᶜ :=
      measurableSet_Ioc.compl
    rw [hitMeas_apply _ _ _ hmeas]
    change ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (Set.Ioc 0 ((↑(n + 1) + 1 : ℝ) * 𝒢 2))ᶜ) = 0
    have h0 : ∀ t ∈ tabDom i s,
        kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (Set.Ioc 0 ((↑(n + 1) + 1 : ℝ) * 𝒢 2))ᶜ) = 0 := by
      intro t ht
      have hdom' : if !i then 3 < t else 2 ≤ t := by
        cases i
        · simp only [𝒱, ↓reduceIte]
          simp only [tabDom, 𝒝, ↓reduceIte, 𝒻, max_lt_iff] at ht
          exact ht.1
        · simp only [𝒵, 𝒝, ↓reduceIte]
          simp only [tabDom, ↓reduceIte, 𝒶] at ht
          simp only [↓reduceIte] at hs; linarith
      have ht1 : 1 ≤ t := by
        cases i
        · simp only [𝒱, ↓reduceIte] at hdom'; linarith
        · simp only [𝒵, 𝒝, ↓reduceIte] at hdom'; linarith
      have hsub : (fun x => x + step t) ⁻¹' (Set.Ioc 0 ((↑(n + 1) + 1 : ℝ) * 𝒢 2))ᶜ ⊆
          (Set.Ioc 0 ((n + 1 : ℝ) * 𝒢 2))ᶜ := by
        intro x hx
        simp only [𝓺, 𝔊, 𝔅] at hx ⊢
        intro hmem
        apply hx
        have hs1 := step_pos (t := t) (by linarith)
        have hs2 := step_le_log_two ht1
        refine ⟨by linarith [hmem.1], ?_⟩
        have hcast : ((↑(n + 1) + 1 : ℝ) * 𝒢 2) = (↑n + 1 : ℝ) * 𝒢 2 + 𝒢 2 := by
          push_cast; ring
        linarith [hmem.2]
      rw [← hitMeas_apply _ _ _ (hmeas.preimage (measurable_add_const (step t)))]
      have hle : hitMeas n (!i) t ((fun x => x + step t) ⁻¹' (Set.Ioc 0 ((↑(n + 1) + 1 : ℝ) * 𝒢 2))ᶜ) ≤
          hitMeas n (!i) t (Set.Ioc 0 ((n + 1 : ℝ) * 𝒢 2))ᶜ := measure_mono hsub
      rw [ih (!i) t hdom'] at hle
      rw [nonpos_iff_eq_zero.mp hle, mul_zero]
    rw [setLIntegral_congr_fun (measurableSet_tabDom i s) h0, lintegral_zero]

lemma muStep_support (n : ℕ) :
    muStep n (Set.Ioc 0 ((n + 2 : ℝ) * 𝒢 2))ᶜ = 0 := by
  have hmeas : MeasurableSet (Set.Ioc 0 ((n + 2 : ℝ) * 𝒢 2))ᶜ := measurableSet_Ioc.compl
  rw [muStep_apply n hmeas]
  have h0 : ∀ t ∈ Set.Ici (2 : ℝ),
      kerW t * hitMeas n false t ((fun x => x + step t) ⁻¹' (Set.Ioc 0 ((n + 2 : ℝ) * 𝒢 2))ᶜ) = 0 := by
    intro t ht
    have ht2 : 2 ≤ t := ht
    have hsub : (fun x => x + step t) ⁻¹' (Set.Ioc 0 ((n + 2 : ℝ) * 𝒢 2))ᶜ ⊆
        (Set.Ioc 0 ((n + 1 : ℝ) * 𝒢 2))ᶜ := by
      intro x hx
      simp only [𝓺, 𝔊, 𝔅] at hx ⊢
      intro hmem
      apply hx
      have hs1 := step_pos (t := t) (by linarith)
      have hs2 := step_le_log_two (t := t) (by linarith)
      refine ⟨by linarith [hmem.1], ?_⟩
      have hcast : ((↑n + 2 : ℝ) * 𝒢 2) = (↑n + 1 : ℝ) * 𝒢 2 + 𝒢 2 := by ring
      linarith [hmem.2]
    have hle := measure_mono (μ := hitMeas n false t) hsub
    rw [hitMeas_support n false t ht2] at hle
    rw [nonpos_iff_eq_zero.mp hle, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ici h0, lintegral_zero]

lemma muRen_Iic_zero : muRen (Set.Iic (0 : ℝ)) = 0 := by
  unfold muRen
  rw [Measure.sum_apply _ measurableSet_Iic]
  have h0 : ∀ n : ℕ, muStep n (Set.Iic (0 : ℝ)) = 0 := by
    intro n
    have hsub : Set.Iic (0 : ℝ) ⊆ (Set.Ioc 0 ((n + 2 : ℝ) * 𝒢 2))ᶜ := by
      intro x hx hmem; exact not_lt_of_ge hx hmem.1
    exact measure_mono_null hsub (muStep_support n)
  simp [h0]

lemma muRen_ae_pos : ∀ᵐ x ∂muRen, 0 < x := by
  rw [ae_iff]
  have : {x : ℝ | ¬ 0 < x} = Set.Iic (0 : ℝ) := by ext x; simp
  rw [this]
  exact muRen_Iic_zero

lemma muStep_univ_le (n : ℕ) :
    muStep n 𝒯 ≤ 𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n * pairNu0 lyapW := by
  rw [muStep_univ]
  have hdom : ∀ i s, (if i then 3 < s else 2 ≤ s) →
      (Ktab^[n] (Khit (fun _ _ => 1))) i s ≤ 𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n * lyapW i s := by
    induction n with
    | zero => intro i s hs; simpa using Khit_one_le_lyapW i s hs
    | succ n ih =>
      intro i s hs
      rw [𝒠]
      have hc : 𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n ≠ ∞ := 𝒳 𝒡 (𝒹 𝒡)
      calc Ktab (Ktab^[n] (Khit (fun _ _ => 1))) i s
          ≤ Ktab (fun b t => (𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n) * lyapW b t) i s := by
            unfold Ktab
            refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
            gcongr
            apply ih (!i) t
            cases i
            · simp only [𝒱, ↓reduceIte]
              simp only [tabDom, 𝒝, ↓reduceIte, 𝒻, max_lt_iff] at ht
              exact ht.1
            · simp only [𝒵, 𝒝, ↓reduceIte]
              simp only [tabDom, ↓reduceIte, 𝒶] at ht
              simp only [↓reduceIte] at hs; linarith
        _ = (𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n) * Ktab lyapW i s :=
            Ktab_const_mul hc _ _ _
        _ ≤ (𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n) *
              (𝒜 (19 / 20) * lyapW i s) := by gcongr; exact Ktab_lyapW_le i s hs
        _ = 𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ (n + 1) * lyapW i s := by
            rw [pow_succ]; ring
  unfold pairNu0
  have hc : 𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n ≠ ∞ := 𝒳 𝒡 (𝒹 𝒡)
  rw [← lintegral_const_mul' _ _ hc]
  refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
  calc kerW t * (Ktab^[n] (Khit (fun _ _ => 1))) false t
      ≤ kerW t * (𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n * lyapW false t) := by
        gcongr; exact hdom false t ht
    _ = 𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n * (kerW t * lyapW false t) := by
        ring

/-- `id ∈ L²(muRen)` from geometric decay of `muStep n Set.univ` and `X ≤ (n + 2) * log 2`. -/
lemma memLp_id_two_muRen : MemLp (id : ℝ → ℝ) 2 muRen := by
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simp only [𝔜, 𝔣, id_eq]
  unfold muRen
  rw [lintegral_sum_measure]
  have hterm : ∀ n : ℕ, (∫⁻ x, ‖x‖ₑ ^ 2 ∂(muStep n)) ≤ 𝒜 (((n + 2 : ℝ) * 𝒢 2) ^ 2 * (𝒢 3 + 2 / 3)) *
        (𝒜 (19 / 20)) ^ n * pairNu0 lyapW := by
    intro n
    have hae : ∀ᵐ x ∂(muStep n), ‖x‖ₑ ^ 2 ≤ 𝒜 (((n + 2 : ℝ) * 𝒢 2) ^ 2) := by
      have h0 := muStep_support n
      rw [ae_iff]
      refine measure_mono_null ?_ h0
      intro x hx hmem
      apply hx
      have hnn : 0 ≤ x := hmem.1.le
      have hle : x ≤ (n + 2 : ℝ) * 𝒢 2 := hmem.2
      rw [𝓙 hnn, ← 𝓮 hnn]
      exact 𝒣 (pow_le_pow_left₀ hnn hle 2)
    calc ∫⁻ x, ‖x‖ₑ ^ 2 ∂(muStep n)
        ≤ ∫⁻ _, 𝒜 (((n + 2 : ℝ) * 𝒢 2) ^ 2) ∂(muStep n) :=
          lintegral_mono_ae hae
      _ = 𝒜 (((n + 2 : ℝ) * 𝒢 2) ^ 2) * muStep n 𝒯 :=
          lintegral_const _
      _ ≤ 𝒜 (((n + 2 : ℝ) * 𝒢 2) ^ 2) *
            (𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n * pairNu0 lyapW) := by
          gcongr; exact muStep_univ_le n
      _ = 𝒜 (((n + 2 : ℝ) * 𝒢 2) ^ 2 * (𝒢 3 + 2 / 3)) *
            (𝒜 (19 / 20)) ^ n * pairNu0 lyapW := by
          rw [← mul_assoc, ← mul_assoc, ← 𝒦 (by positivity)]
  refine lt_of_le_of_lt (𝒽 hterm) ?_
  rw [𝓒]
  refine 𝒲 ?_ pairNu0_lyapW_lt_top
  -- Show ∑' n, ((n + 2) * log 2)^2 * (log 3 + 2/3) * (19/20)^n < ∞
  have hsum_real : Summable (fun n : ℕ =>
      (((n + 2 : ℝ) * 𝒢 2) ^ 2 * (𝒢 3 + 2 / 3)) * (19 / 20 : ℝ) ^ n) := by
    have h2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * (19 / 20 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
    have h1 : Summable (fun n : ℕ => (n : ℝ) * (19 / 20 : ℝ) ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(19 / 20 : ℝ)‖ < 1)
    have h0 : Summable (fun n : ℕ => (19 / 20 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hcomb : Summable (fun n : ℕ => ((n + 2 : ℝ) ^ 2) * (19 / 20 : ℝ) ^ n) := by
      have := (h2.add (h1.mul_left 4)).add (h0.mul_left 4)
      refine this.congr fun n => ?_
      ring
    have hmul := hcomb.mul_left (𝒢 2 ^ 2 * (𝒢 3 + 2 / 3))
    refine hmul.congr fun n => ?_
    ring
  have htsum_eq : (∑' n : ℕ, 𝒜 (((n + 2 : ℝ) * 𝒢 2) ^ 2 * (𝒢 3 + 2 / 3)) *
        (𝒜 (19 / 20)) ^ n) = 𝒜 (∑' n : ℕ, (((n + 2 : ℝ) * 𝒢 2) ^ 2 * (𝒢 3 + 2 / 3)) * (19 / 20 : ℝ) ^ n) := by
    rw [𝓖 (fun n => by
      have hlog3 : 0 ≤ 𝒢 3 + 2 / 3 := by
        have : 0 ≤ 𝒢 3 := 𝓅 (by norm_num); linarith
      positivity) hsum_real]
    refine tsum_congr fun n => ?_
    rw [← 𝓮 (by norm_num), ← 𝒦 (by
      have hlog3 : 0 ≤ 𝒢 3 + 2 / 3 := by
        have : 0 ≤ 𝒢 3 := 𝓅 (by norm_num); linarith
      positivity)]
  rw [htsum_eq]
  exact 𝒭

lemma integrable_id_muRen : Integrable (fun x : ℝ => x) muRen :=
  memLp_id_two_muRen.integrable (by norm_num)

lemma integral_muRen_pos : 0 < ∫ x, x ∂muRen := by
  have h1 : 0 < ∫⁻ x, 𝒜 x ∂muRen := by
    have hne : ∫⁻ x, 𝒜 x ∂muRen ≠ 0 := by
      intro h0
      rw [lintegral_eq_zero_iff 𝒨] at h0
      have hboth := muRen_ae_pos.and h0
      have hemp : (𝒯 : Set ℝ) =ᵐ[muRen] (∅ : Set ℝ) := by
        filter_upwards [hboth] with x ⟨hpos, hzero⟩
        have : 0 < 𝒜 x := 𝓍.mpr hpos
        simp [hzero] at this
      have h10 : muRen 𝒯 = 0 := by rw [measure_congr hemp]; simp
      simp [measure_univ] at h10
    exact pos_iff_ne_zero.mpr hne
  have hEq : 𝒜 (∫ x, x ∂muRen) = ∫⁻ x, 𝒜 x ∂muRen :=
    ofReal_integral_eq_lintegral_ofReal integrable_id_muRen (muRen_ae_pos.mono fun _ h => h.le)
  rw [← hEq] at h1
  exact 𝓍.mp h1

lemma lintegral_exp_neg_muRen_lt_one :
    (∫⁻ x, 𝒜 (𝒞 (-(1 * x))) ∂muRen) < 1 := by
  -- Use muStep 0 on t₀ ∈ [2, 3], t₁ ∈ [2, 3]: step t₀ + step t₁ ≥ 2 * log (4/3) > 0
  have hmeas : Measurable (fun x : ℝ => 𝒜 (𝒞 (-(1 * x)))) :=
    𝒨.comp (𝕀.comp (measurable_const.mul measurable_id).neg)
  -- Split as ∫_{x ≤ 0} + ∫_{x > 0}; actually just note exp(-x) ≤ 1 a.e. and < 1 on a positive-measure set!
  have hae_lt : ∀ᵐ x ∂muRen, 𝒜 (𝒞 (-(1 * x))) < 1 := by
    filter_upwards [muRen_ae_pos] with x hx
    rw [← 𝒴]
    exact (𝓗 one_pos).mpr (𝕈.mpr (by linarith))
  have hae_le : ∀ᵐ x ∂muRen, 𝒜 (𝒞 (-(1 * x))) ≤ 1 :=
    hae_lt.mono fun _ h => h.le
  -- Check ∫⁻ (1 - exp(-x)) > 0!
  have hdiff_pos : 0 < ∫⁻ x, (1 - 𝒜 (𝒞 (-(1 * x)))) ∂muRen := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [lintegral_eq_zero_iff (f := fun x => 1 - 𝒜 (𝒞 (-(1 * x))))
      (measurable_const.sub hmeas)] at h0
    have hboth := hae_lt.and h0
    have hemp : (𝒯 : Set ℝ) =ᵐ[muRen] (∅ : Set ℝ) := by
      filter_upwards [hboth] with x ⟨hlt, hsub⟩
      have hpos : 0 < 1 - 𝒜 (𝒞 (-(1 * x))) := tsub_pos_of_lt hlt
      have hsub' : 1 - 𝒜 (𝒞 (-(1 * x))) = 0 := hsub
      rw [hsub'] at hpos
      exact absurd hpos (lt_irrefl _)
    have h10 : muRen 𝒯 = 0 := by rw [measure_congr hemp]; simp
    simp [measure_univ] at h10
  have hsum : (∫⁻ x, 𝒜 (𝒞 (-(1 * x))) ∂muRen) +
      (∫⁻ x, (1 - 𝒜 (𝒞 (-(1 * x)))) ∂muRen) = 1 := by
    rw [← lintegral_add_left (f := fun x => 𝒜 (𝒞 (-(1 * x)))) hmeas]
    have hEq : (fun x => 𝒜 (𝒞 (-(1 * x))) +
        (1 - 𝒜 (𝒞 (-(1 * x))))) =ᵐ[muRen] fun _ => (1 : ℝ≥0∞) := by
      filter_upwards [hae_le] with x hx
      exact add_tsub_cancel_of_le hx
    rw [lintegral_congr_ae hEq, lintegral_const, one_mul, measure_univ]
  have hfin : (∫⁻ x, 𝒜 (𝒞 (-(1 * x))) ∂muRen) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ 𝔥)
    calc ∫⁻ x, 𝒜 (𝒞 (-(1 * x))) ∂muRen
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂muRen := lintegral_mono_ae hae_le
      _ = 1 := by simp
  -- a + b = 1, b > 0 => a < 1
  by_contra hge
  push Not at hge
  have h1 : 1 < (∫⁻ x, 𝒜 (𝒞 (-(1 * x))) ∂muRen) +
      (∫⁻ x, (1 - 𝒜 (𝒞 (-(1 * x)))) ∂muRen) := by
    calc (1 : ℝ≥0∞) = 1 + 0 := (add_zero 1).symm
      _ < (∫⁻ x, 𝒜 (𝒞 (-(1 * x))) ∂muRen) +
          (∫⁻ x, (1 - 𝒜 (𝒞 (-(1 * x)))) ∂muRen) := 𝔮 𝔤 hge hdiff_pos
  exact (ne_of_lt h1) hsum.symm

/-- Non-lattice condition: `muRen` puts mass `< 1` on any arithmetic progression `a + ℤ * r`. -/
lemma muRen_non_lattice (a r : ℝ) :
    muRen {x : ℝ | ∃ k : ℤ, x = a + (k : ℝ) * r} ≠ 1 := by
  let S : Set ℝ := {x : ℝ | ∃ k : ℤ, x = a + (k : ℝ) * r}
  have hS_cnt : S.Countable := by
    have : S = Set.range (fun k : ℤ => a + (k : ℝ) * r) := by
      ext x; simp [S, eq_comm]
    rw [this]; exact 𝔈 _
  have hS_meas : MeasurableSet S := hS_cnt.measurableSet
  -- First, muStep 0 S = 0 because for fixed t₀, t₁ ↦ step t₀ + step t₁ is injective on (0, ∞)
  have h0 : muStep 0 S = 0 := by
    rw [muStep_apply 0 hS_meas]
    have hz : ∀ t₀ ∈ Set.Ici (2 : ℝ),
        kerW t₀ * hitMeas 0 false t₀ ((fun x => x + step t₀) ⁻¹' S) = 0 := by
      intro t₀ ht₀
      rw [hitMeas_apply _ _ _ (hS_meas.preimage (measurable_add_const (step t₀)))]
      unfold hitFun
      have hpre_cnt : (Set.Icc (t₀ - 1) 3 ∩ (fun t₁ => step t₁ + step t₀) ⁻¹' S).Countable := by
        refine (𝔈 (fun k : ℤ => 1 / (𝒞 (a + (k : ℝ) * r - step t₀) - 1))).mono ?_
        rintro t₁ ⟨ht₁_icc, k, hk⟩
        refine ⟨k, ?_⟩
        have ht₁_pos : 0 < t₁ := by linarith [ht₁_icc.1, ht₀.out]
        dsimp only at hk
        have hstep : 𝒢 (1 + 1 / t₁) = a + (k : ℝ) * r - step t₀ := by
          change step t₁ = _; linarith
        have hexp : 1 + 1 / t₁ = 𝒞 (a + (k : ℝ) * r - step t₀) := by
          rw [← hstep, 𝓐 (by positivity)]
        have hsub : 𝒞 (a + (k : ℝ) * r - step t₀) - 1 = 1 / t₁ := by linarith
        dsimp only
        rw [hsub, one_div_one_div]
      have hnull : volume (Set.Icc (t₀ - 1) 3 ∩ (fun t₁ => step t₁ + step t₀) ⁻¹' S) = 0 :=
        hpre_cnt.measure_zero volume
      have hae : (fun t₁ => kerW t₁ * ((fun x => x + step t₀) ⁻¹' S).indicator 1 (step t₁))
          =ᵐ[volume.restrict (Set.Icc (t₀ - 1) 3)] fun _ => 0 := by
        rw [𝔷, ae_restrict_iff' measurableSet_Icc]
        have hcompl : ∀ᵐ t₁ ∂volume, t₁ ∉ Set.Icc (t₀ - 1) 3 ∩ (fun t₁ => step t₁ + step t₀) ⁻¹' S := by
          rw [ae_iff]
          convert hnull using 2
          ext x; simp [and_assoc]
        filter_upwards [hcompl] with t₁ ht₁ hmem
        have hnot : step t₁ + step t₀ ∉ S := fun h => ht₁ ⟨hmem, h⟩
        simp [𝒤 (show step t₁ ∉ (fun x => x + step t₀) ⁻¹' S from hnot)]
      rw [lintegral_congr_ae hae, lintegral_zero, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ici hz, lintegral_zero]
  -- Second, muStep 0 Set.univ > 0 (on t₀ ∈ [2, 3], t₁ ∈ [2, 3])
  have hpos : 0 < muStep 0 𝒯 := by
    rw [muStep_univ]
    unfold pairNu0 Khit
    simp only [𝓇, id_eq, 𝒝, ↓reduceIte, mul_one]
    have hlow : ∀ t₀ ∈ Set.Icc (2 : ℝ) 3, 𝒜 (4 / 9) * 𝒜 (4 / 9) ≤
          kerW t₀ * ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ := by
      intro t₀ ht₀
      have hk0 : 𝒜 (4 / 9) ≤ kerW t₀ := by
        unfold kerW; apply 𝒣
        have ht0_pos : 0 < t₀ := by linarith [ht₀.1]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [ht₀.1, ht₀.2]
      have hint : 𝒜 (4 / 9) ≤ ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ := by
        have hsub : Set.Icc (2 : ℝ) 3 ⊆ Set.Icc (t₀ - 1) 3 := fun t ht => ⟨by linarith [ht.1, ht₀.2], ht.2⟩
        calc 𝒜 (4 / 9)
            = ∫⁻ _ in Set.Icc (2 : ℝ) 3, 𝒜 (4 / 9) := by
              rw [setLIntegral_const, 𝒼]; norm_num
          _ ≤ ∫⁻ t₁ in Set.Icc (2 : ℝ) 3, kerW t₁ := by
              refine setLIntegral_mono' measurableSet_Icc fun t₁ ht₁ => ?_
              unfold kerW; apply 𝒣
              have ht1_pos : 0 < t₁ := by linarith [ht₁.1]
              rw [div_le_div_iff₀ (by norm_num) (by positivity)]
              nlinarith [ht₁.1, ht₁.2]
          _ ≤ ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ := lintegral_mono_set hsub
      exact mul_le_mul' hk0 hint
    have hsub23 : Set.Icc (2 : ℝ) 3 ⊆ Set.Ici (2 : ℝ) := fun t ht => ht.1
    have hge : 𝒜 (4 / 9) * 𝒜 (4 / 9) ≤
        ∫⁻ t₀ in Set.Ici (2 : ℝ), kerW t₀ * ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ := by
      calc 𝒜 (4 / 9) * 𝒜 (4 / 9)
          = ∫⁻ _ in Set.Icc (2 : ℝ) 3, 𝒜 (4 / 9) * 𝒜 (4 / 9) := by
            rw [setLIntegral_const, 𝒼]; norm_num
        _ ≤ ∫⁻ t₀ in Set.Icc (2 : ℝ) 3, kerW t₀ * ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ :=
            setLIntegral_mono' measurableSet_Icc hlow
        _ ≤ ∫⁻ t₀ in Set.Ici (2 : ℝ), kerW t₀ * ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ :=
            lintegral_mono_set hsub23
    exact lt_of_lt_of_le (𝔩 (𝓍.mpr (by norm_num)).ne'
      (𝓍.mpr (by norm_num)).ne') hge
  -- Therefore muRen S ≤ 1 - muStep 0 Set.univ < 1
  have hlt : muRen S < 1 := by
    unfold muRen
    rw [Measure.sum_apply _ hS_meas, ennreal_tsum_eq_zero_add, h0, zero_add]
    have hle : (∑' n : ℕ, muStep (n + 1) S) ≤ ∑' n : ℕ, muStep (n + 1) 𝒯 := 𝒽 fun n => measure_mono (Set.subset_univ _)
    have htot : muStep 0 𝒯 + ∑' n : ℕ, muStep (n + 1) 𝒯 = 1 := by
      rw [← ennreal_tsum_eq_zero_add (fun n => muStep n 𝒯), ← Measure.sum_apply _ MeasurableSet.univ]
      exact isProbabilityMeasure_muRen.measure_univ
    refine lt_of_le_of_lt hle ?_
    have hfin : (∑' n : ℕ, muStep (n + 1) 𝒯) ≠ ∞ := by
      intro hinf; rw [hinf, add_top] at htot; exact 𝔚 htot
    calc ∑' n : ℕ, muStep (n + 1) 𝒯
        = 0 + ∑' n : ℕ, muStep (n + 1) 𝒯 := (zero_add _).symm
      _ < muStep 0 𝒯 + ∑' n : ℕ, muStep (n + 1) 𝒯 := 𝔭 hfin hpos
      _ = 1 := htot
  exact ne_of_lt hlt

/-! ### Kac Formula for `∫ x ∂muRen` and Elementary Proof of `0 < M ∧ M ≤ 8` -/

lemma hitTotal_univ_eq (i : Bool) (s : ℝ) :
    hitTotal i s 𝒯 = ∑' n : ℕ, (Ktab^[n] (Khit (fun _ _ => 1))) i s := by
  unfold hitTotal
  rw [Measure.sum_apply _ MeasurableSet.univ]
  exact tsum_congr fun n => hitMeas_univ n i s

lemma hitTotal_univ_le_lyapW (i : Bool) (s : ℝ) (hs : if i then 3 < s else 2 ≤ s) :
    hitTotal i s 𝒯 ≤ 𝒜 (20 * (𝒢 3 + 2 / 3)) * lyapW i s := by
  rw [hitTotal_univ_eq]
  have hterm : ∀ n : ℕ, (Ktab^[n] (Khit (fun _ _ => 1))) i s ≤ 𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n * lyapW i s := by
    intro n
    induction n generalizing i s with
    | zero => simpa using Khit_one_le_lyapW i s hs
    | succ n ih =>
      rw [𝒠]
      have hc : 𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n ≠ ∞ := 𝒳 𝒡 (𝒹 𝒡)
      calc Ktab (Ktab^[n] (Khit (fun _ _ => 1))) i s
          ≤ Ktab (fun b t => (𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n) * lyapW b t) i s := by
            unfold Ktab
            refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
            gcongr; apply ih (!i) t
            cases i
            · simp only [𝒱, ↓reduceIte]
              simp only [tabDom, 𝒝, ↓reduceIte, 𝒻, max_lt_iff] at ht
              exact ht.1
            · simp only [𝒵, 𝒝, ↓reduceIte]
              simp only [tabDom, ↓reduceIte, 𝒶] at ht
              simp only [↓reduceIte] at hs; linarith
        _ = (𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n) * Ktab lyapW i s :=
            Ktab_const_mul hc _ _ _
        _ ≤ (𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n) *
              (𝒜 (19 / 20) * lyapW i s) := by gcongr; exact Ktab_lyapW_le i s hs
        _ = 𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ (n + 1) * lyapW i s := by
            rw [pow_succ]; ring
  calc ∑' n : ℕ, (Ktab^[n] (Khit (fun _ _ => 1))) i s
      ≤ ∑' n : ℕ, (𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n) * lyapW i s := 𝒽 hterm
    _ = (𝒜 (𝒢 3 + 2 / 3) * ∑' n : ℕ, (𝒜 (19 / 20)) ^ n) * lyapW i s := by
        rw [𝓒, 𝒬]
    _ = 𝒜 (20 * (𝒢 3 + 2 / 3)) * lyapW i s := by
        congr 1
        rw [𝓥, ← 𝒴, ← 𝓭 _ (by norm_num)]
        have h1 : (1 : ℝ) - 19 / 20 = 1 / 20 := by norm_num
        rw [h1, ← 𝓠 (by norm_num), ← 𝒦 (by
          have : 0 ≤ 𝒢 3 := 𝓅 (by norm_num); linarith)]
        congr 1; ring

lemma hitTotal_false_two_pos : 0 < hitTotal false 2 𝒯 := by
  rw [hitTotal_univ_eq]
  refine lt_of_lt_of_le ?_ (𝔫 0)
  simp only [𝓇, id_eq, Khit, 𝒝, ↓reduceIte, mul_one]
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h1, lintegral_kerW_Icc (by norm_num) (by norm_num)]
  rw [𝓍]
  have : 0 < 𝒢 (3 / 1) := 𝔑 (by norm_num)
  linarith

lemma hitTotal_false_two_ne_top : hitTotal false 2 𝒯 ≠ ∞ := by
  refine ne_of_lt (lt_of_le_of_lt (hitTotal_univ_le_lyapW false 2 (by norm_num)) ?_)
  unfold lyapW; simp only [𝒝, ↓reduceIte, show (2 : ℝ) ≤ 4 by norm_num, mul_one]
  exact 𝒭

lemma hitTotal_false_two_decomp :
    hitTotal false 2 𝒯 = 𝒜 (𝒢 3 + 2 / 3) +
      ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * hitTotal true t 𝒯 := by
  rw [hitTotal_univ_eq, ennreal_tsum_eq_zero_add]
  congr 1
  · simp only [𝓇, id_eq, Khit, 𝒝, ↓reduceIte, mul_one]
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h1, lintegral_kerW_Icc (by norm_num) (by norm_num)]
    congr 1; norm_num; ring
  · have hstep : ∀ n : ℕ, (Ktab^[n + 1] (Khit (fun _ _ => 1))) false 2 =
        ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * (Ktab^[n] (Khit (fun _ _ => 1))) true t := by
      intro n
      rw [𝒠]
      unfold Ktab tabDom
      simp only [𝒝, ↓reduceIte, 𝒱]
      have : max (3 : ℝ) (2 - 1) = 3 := max_eq_left (by norm_num)
      rw [this]
    simp_rw [hstep]
    have hmeas_iter : ∀ n i, Measurable ((Ktab^[n] (Khit (fun _ _ => 1))) i) := by
      intro n; induction n with
      | zero => exact measurable_Khit_one
      | succ n ih => intro i; rw [𝒠]; exact measurable_Ktab ih i
    rw [← lintegral_tsum (f := fun n t => kerW t * (Ktab^[n] (Khit (fun _ _ => 1))) true t)
      (fun n => (measurable_kerW.mul (hmeas_iter n true)).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [hitTotal_univ_eq, ← 𝒬]

lemma measurable_hitTotal_univ (i : Bool) : Measurable (fun s => hitTotal i s 𝒯) := by
  have hEq : (fun s => hitTotal i s 𝒯) = fun s => ∑' n : ℕ, (Ktab^[n] (Khit (fun _ _ => 1))) i s := by
    ext s; exact hitTotal_univ_eq i s
  rw [hEq]
  clear hEq
  refine Measurable.tsum fun n => ?_
  induction n generalizing i with
  | zero => exact measurable_Khit_one i
  | succ n ih => rw [𝒠]; exact measurable_Ktab ih i

/-- Exact Kac identity for the mean log-decrement `∫⁻ x, ENNReal.ofReal x ∂muRen`. -/
lemma kac_formula_muRen :
    𝒜 (4 / 3) * (∫⁻ x, 𝒜 x ∂muRen) =
      pairPsiIn (fun _ t => 𝒜 (step t)) +
      pairPsiOut (fun i t => 𝒜 (step t) * hitTotal i t 𝒯) := by
  let m : ℕ → Bool → ℝ → ℝ≥0∞ := fun n i s => ∫⁻ x, 𝒜 x ∂(hitMeas n i s)
  let M_hit : Bool → ℝ → ℝ≥0∞ := fun i s => ∑' n : ℕ, m n i s
  let u : ℕ → Bool → ℝ → ℝ≥0∞ := fun n i s => hitMeas n i s 𝒯
  let U : Bool → ℝ → ℝ≥0∞ := fun i s => hitTotal i s 𝒯
  have hm0 : ∀ i s, m 0 i s = Khit (fun _ t => 𝒜 (step t)) i s := by
    intro i s
    cases i
    · exact lintegral_hitMeas_zero_false s 𝒨
    · simp [m, Khit, lintegral_hitMeas_zero_true]
  have hm_succ : ∀ n i s, (if i then 3 < s else 2 ≤ s) →
      m (n + 1) i s = Ktab (fun b t => 𝒜 (step t) * u n b t) i s + Ktab (m n) i s := by
    intro n i s hs
    simp only [m]
    rw [lintegral_hitMeas_succ n i s 𝒨]
    have hsplit : ∀ t ∈ tabDom i s,
        ∫⁻ x, 𝒜 (x + step t) ∂(hitMeas n (!i) t) = 𝒜 (step t) * u n (!i) t + m n (!i) t := by
      intro t ht
      have hdom' : if !i then 3 < t else 2 ≤ t := by
        cases i
        · simp only [𝒱, ↓reduceIte]
          simp only [tabDom, 𝒝, ↓reduceIte, 𝒻, max_lt_iff] at ht
          exact ht.1
        · simp only [𝒵, 𝒝, ↓reduceIte]
          simp only [tabDom, ↓reduceIte, 𝒶] at ht
          simp only [↓reduceIte] at hs; linarith
      have ht0 : 0 < t := by
        cases i
        · simp only [𝒱, ↓reduceIte] at hdom'; linarith
        · simp only [𝒵, 𝒝, ↓reduceIte] at hdom'; linarith
      have hae : ∀ᵐ x ∂(hitMeas n (!i) t), 0 ≤ x := by
        rw [ae_iff]
        have hsub : {x : ℝ | ¬ 0 ≤ x} ⊆ (Set.Ioc 0 ((n + 1 : ℝ) * 𝒢 2))ᶜ := by
          intro x hx hmem; exact hx hmem.1.le
        exact measure_mono_null hsub (hitMeas_support n (!i) t hdom')
      have hEq : (fun x => 𝒜 (x + step t)) =ᵐ[hitMeas n (!i) t]
          fun x => 𝒜 (step t) + 𝒜 x := by
        filter_upwards [hae] with x hx
        rw [𝓑 hx (step_nonneg ht0), add_comm]
      rw [lintegral_congr_ae hEq, lintegral_add_left measurable_const, lintegral_const]
    rw [setLIntegral_congr_fun (measurableSet_tabDom i s) (fun t ht => by rw [hsplit t ht, mul_add])]
    have hmi : ∀ k b, Measurable ((Ktab^[k] (Khit (fun _ _ => 1))) b) := by
      intro k; induction k with
      | zero => exact measurable_Khit_one
      | succ k ih => intro b; rw [𝒠]; exact measurable_Ktab ih b
    have hm_u : Measurable (fun t => kerW t * (𝒜 (step t) * u n (!i) t)) := by
      have hEq : (fun t => kerW t * (𝒜 (step t) * u n (!i) t)) =
          fun t => kerW t * (𝒜 (step t) * (Ktab^[n] (Khit (fun _ _ => 1))) (!i) t) := by
        ext t; rw [show u n (!i) t = (Ktab^[n] (Khit (fun _ _ => 1))) (!i) t from hitMeas_univ n (!i) t]
      rw [hEq]
      exact measurable_kerW.mul ((𝒨.comp measurable_step).mul (hmi n (!i)))
    exact lintegral_add_left (f := fun t => kerW t * (𝒜 (step t) * u n (!i) t)) hm_u _
  -- Measurability of m n
  have hm_meas : ∀ n i, Measurable (m n i) := by
    intro n
    induction n with
    | zero =>
      intro i
      cases i
      · have hEq : m 0 false = fun s => ∫⁻ t, (if s - 1 ≤ t ∧ t ≤ 3 then kerW t * 𝒜 (step t) else 0) ∂volume := by
          ext s; rw [hm0]; unfold Khit; simp only [𝒝, ↓reduceIte]
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun t => ?_
          by_cases ht : s - 1 ≤ t ∧ t ≤ 3
          · rw [𝒥 (show t ∈ Set.Icc (s - 1) 3 from ht), if_pos ht]
          · rw [𝒤 (show t ∉ Set.Icc (s - 1) 3 from ht), if_neg ht]
        rw [hEq]
        refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
          (f := fun p : ℝ × ℝ => if p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3 then kerW p.2 * 𝒜 (step p.2) else 0) ?_
        have hset : MeasurableSet {p : ℝ × ℝ | p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3} :=
          (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd).inter
            (measurableSet_le measurable_snd measurable_const)
        exact Measurable.ite hset
          ((measurable_kerW.comp measurable_snd).mul ((𝒨.comp measurable_step).comp measurable_snd))
          measurable_const
      · have : m 0 true = fun _ => 0 := by ext s; simp [m, lintegral_hitMeas_zero_true]
        rw [this]; exact measurable_const
    | succ n ih =>
      -- On the full ℝ, use measurable_hitMeas directly via SimpleFunc eapprox?
      -- Even easier: m (n+1) i s = ∫⁻ t in tabDom i s, kerW t * (∫⁻ x, ofReal(x + step t) d(hitMeas n (!i) t))
      -- Actually we only need measurability of m (n+1) i on ℝ: express via eapprox of ENNReal.ofReal!
      intro i
      have hEq : m (n + 1) i = fun s => ⨆ k : ℕ,
          ∑ c ∈ (SimpleFunc.eapprox (fun x : ℝ => 𝒜 x) k).range,
            c * hitFun (n + 1) i s ((SimpleFunc.eapprox (fun x : ℝ => 𝒜 x) k) ⁻¹' {c}) := by
        ext s
        simp only [m]
        have hsup := SimpleFunc.iSup_eapprox_apply (𝒨.comp measurable_id)
        have hmono := SimpleFunc.monotone_eapprox (fun x : ℝ => 𝒜 x)
        calc ∫⁻ x, 𝒜 x ∂(hitMeas (n + 1) i s)
            = ∫⁻ x, ⨆ k, SimpleFunc.eapprox (fun x : ℝ => 𝒜 x) k x ∂(hitMeas (n + 1) i s) :=
              lintegral_congr fun x => (hsup x).symm
          _ = ⨆ k, ∫⁻ x, SimpleFunc.eapprox (fun x : ℝ => 𝒜 x) k x ∂(hitMeas (n + 1) i s) :=
              lintegral_iSup (fun k => (SimpleFunc.eapprox _ k).measurable) hmono
          _ = _ := by
              refine iSup_congr fun k => ?_
              rw [SimpleFunc.lintegral_eq_lintegral]
              refine 𝓣 rfl fun c _ => ?_
              rw [hitMeas_apply _ _ _ ((SimpleFunc.eapprox _ k).measurableSet_fiber c)]
      rw [hEq]
      refine Measurable.iSup fun k => 𝓊 _ fun c _ => measurable_const.mul ?_
      have h0 := (measurable_hitFun_shift (n + 1) i
        ((SimpleFunc.eapprox (fun x : ℝ => 𝒜 x) k).measurableSet_fiber c)).comp
        (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
      convert h0 using 1
      ext s; simp
  have hM_meas : ∀ i, Measurable (M_hit i) := fun i => Measurable.tsum fun n => hm_meas n i
  -- Fixed-point equation for M_hit on domain
  have hM_eq : ∀ i s, (if i then 3 < s else 2 ≤ s) →
      M_hit i s = Khit (fun _ t => 𝒜 (step t)) i s +
        Ktab (fun b t => 𝒜 (step t) * U b t) i s + Ktab M_hit i s := by
    intro i s hs
    simp only [M_hit]
    rw [ennreal_tsum_eq_zero_add, hm0]
    have hsum : (∑' n : ℕ, m (n + 1) i s) =
        Ktab (fun b t => 𝒜 (step t) * U b t) i s + Ktab M_hit i s := by
      have h1 : (∑' n : ℕ, m (n + 1) i s) =
          (∑' n : ℕ, Ktab (fun b t => 𝒜 (step t) * u n b t) i s) +
          (∑' n : ℕ, Ktab (m n) i s) := by
        rw [← 𝓵]
        exact tsum_congr fun n => hm_succ n i s hs
      rw [h1]
      congr 1
      · unfold Ktab
        have hmi : ∀ k b, Measurable ((Ktab^[k] (Khit (fun _ _ => 1))) b) := by
          intro k; induction k with
          | zero => exact measurable_Khit_one
          | succ k ih => intro b; rw [𝒠]; exact measurable_Ktab ih b
        have hm_u : ∀ n, Measurable (fun t => kerW t * (𝒜 (step t) * u n (!i) t)) := fun n => by
          have hEq : (fun t => kerW t * (𝒜 (step t) * u n (!i) t)) =
              fun t => kerW t * (𝒜 (step t) * (Ktab^[n] (Khit (fun _ _ => 1))) (!i) t) := by
            ext t; rw [show u n (!i) t = (Ktab^[n] (Khit (fun _ _ => 1))) (!i) t from hitMeas_univ n (!i) t]
          rw [hEq]
          exact measurable_kerW.mul ((𝒨.comp measurable_step).mul (hmi n (!i)))
        rw [← lintegral_tsum (f := fun n t => kerW t * (𝒜 (step t) * u n (!i) t))
          (fun n => (hm_u n).aemeasurable)]
        refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
        have hU : U (!i) t = ∑' n : ℕ, u n (!i) t := by
          simp only [U, u, hitTotal]; exact Measure.sum_apply _ MeasurableSet.univ
        dsimp only
        rw [hU, ← 𝒬, ← 𝒬]
      · unfold Ktab
        rw [← lintegral_tsum (f := fun n t => kerW t * m n (!i) t)
          (fun n => (measurable_kerW.mul (hm_meas n (!i))).aemeasurable)]
        refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
        rw [← 𝒬]
    rw [hsum, add_assoc]
  -- Express ∫⁻ x, ofReal x ∂muRen = pairNu0 (step * U) + pairNu0 M_hit
  have hmu_eq : (∫⁻ x, 𝒜 x ∂muRen) =
      pairNu0 (fun b t => 𝒜 (step t) * U b t) + pairNu0 M_hit := by
    unfold muRen
    rw [lintegral_sum_measure]
    have hmi : ∀ k b, Measurable ((Ktab^[k] (Khit (fun _ _ => 1))) b) := by
      intro k; induction k with
      | zero => exact measurable_Khit_one
      | succ k ih => intro b; rw [𝒠]; exact measurable_Ktab ih b
    have hstep : ∀ n : ℕ, (∫⁻ x, 𝒜 x ∂(muStep n)) =
        pairNu0 (fun b t => 𝒜 (step t) * u n b t) + pairNu0 (m n) := by
      intro n
      rw [lintegral_muStep n 𝒨]
      have hsplit : ∀ t ∈ Set.Ici (2 : ℝ),
          ∫⁻ x, 𝒜 (x + step t) ∂(hitMeas n false t) = 𝒜 (step t) * u n false t + m n false t := by
        intro t ht
        have hae : ∀ᵐ x ∂(hitMeas n false t), 0 ≤ x := by
          rw [ae_iff]
          have hsub : {x : ℝ | ¬ 0 ≤ x} ⊆ (Set.Ioc 0 ((n + 1 : ℝ) * 𝒢 2))ᶜ := by
            intro x hx hmem; exact hx hmem.1.le
          exact measure_mono_null hsub (hitMeas_support n false t ht)
        have hEq : (fun x => 𝒜 (x + step t)) =ᵐ[hitMeas n false t]
            fun x => 𝒜 (step t) + 𝒜 x := by
          filter_upwards [hae] with x hx
          rw [𝓑 hx (step_nonneg (by linarith [ht.out])), add_comm]
        rw [lintegral_congr_ae hEq, lintegral_add_left measurable_const, lintegral_const]
      rw [setLIntegral_congr_fun measurableSet_Ici (fun t ht => by rw [hsplit t ht, mul_add])]
      have hm_u : Measurable (fun t => kerW t * (𝒜 (step t) * u n false t)) := by
        have hEq : (fun t => kerW t * (𝒜 (step t) * u n false t)) =
            fun t => kerW t * (𝒜 (step t) * (Ktab^[n] (Khit (fun _ _ => 1))) false t) := by
          ext t; rw [show u n false t = (Ktab^[n] (Khit (fun _ _ => 1))) false t from hitMeas_univ n false t]
        rw [hEq]
        exact measurable_kerW.mul ((𝒨.comp measurable_step).mul (hmi n false))
      exact lintegral_add_left (f := fun t => kerW t * (𝒜 (step t) * u n false t)) hm_u _
    have h1 : (∑' n : ℕ, ∫⁻ x, 𝒜 x ∂(muStep n)) =
        (∑' n : ℕ, pairNu0 (fun b t => 𝒜 (step t) * u n b t)) +
        (∑' n : ℕ, pairNu0 (m n)) := by
      rw [← 𝓵]
      exact tsum_congr hstep
    rw [h1]
    congr 1
    · unfold pairNu0
      have hm_u : ∀ n, Measurable (fun t => kerW t * (𝒜 (step t) * u n false t)) := fun n => by
        have hEq : (fun t => kerW t * (𝒜 (step t) * u n false t)) =
            fun t => kerW t * (𝒜 (step t) * (Ktab^[n] (Khit (fun _ _ => 1))) false t) := by
          ext t; rw [show u n false t = (Ktab^[n] (Khit (fun _ _ => 1))) false t from hitMeas_univ n false t]
        rw [hEq]; exact measurable_kerW.mul ((𝒨.comp measurable_step).mul (hmi n false))
      rw [← lintegral_tsum (f := fun n t => kerW t * (𝒜 (step t) * u n false t))
        (fun n => (hm_u n).aemeasurable)]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      have hU : U false t = ∑' n : ℕ, u n false t := by
        simp only [U, u, hitTotal]; exact Measure.sum_apply _ MeasurableSet.univ
      dsimp only
      rw [hU, ← 𝒬, ← 𝒬]
    · unfold pairNu0
      rw [← lintegral_tsum (f := fun n t => kerW t * m n false t)
        (fun n => (measurable_kerW.mul (hm_meas n false)).aemeasurable)]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      rw [← 𝒬]
  -- Finiteness of pairPsiOut M_hit (using m n ≤ (n+1) * log 2 * u n)
  have hM_fin : pairPsiOut M_hit < ∞ := by
    have hbound : ∀ i s, (if i then 3 < s else 2 ≤ s) →
        M_hit i s ≤ 𝒜 (400 * 𝒢 2 * (𝒢 3 + 2 / 3)) * lyapW i s := by
      intro i s hs
      have hterm : ∀ n : ℕ, m n i s ≤ 𝒜 ((n + 1 : ℝ) * 𝒢 2) * u n i s := by
        intro n
        have hae : ∀ᵐ x ∂(hitMeas n i s), 𝒜 x ≤ 𝒜 ((n + 1 : ℝ) * 𝒢 2) := by
          rw [ae_iff]
          refine measure_mono_null ?_ (hitMeas_support n i s hs)
          intro x hx hmem; exact hx (𝒣 hmem.2)
        calc m n i s ≤ ∫⁻ _, 𝒜 ((n + 1 : ℝ) * 𝒢 2) ∂(hitMeas n i s) :=
              lintegral_mono_ae hae
          _ = 𝒜 ((n + 1 : ℝ) * 𝒢 2) * u n i s := lintegral_const _
      -- Bound (n+1) * (19/20)^n: ∑ (n+1) * r^n = 1/(1-r)^2 = 400!
      have hterm2 : ∀ n : ℕ, m n i s ≤ 𝒜 (𝒢 2 * (𝒢 3 + 2 / 3)) *
            (𝒜 ((n + 1 : ℝ) * (19 / 20 : ℝ) ^ n)) * lyapW i s := by
        intro n
        have hu_le : u n i s ≤ 𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n * lyapW i s := by
          rw [show u n i s = (Ktab^[n] (Khit (fun _ _ => 1))) i s from hitMeas_univ n i s]
          clear hterm
          induction n generalizing i s with
          | zero => simpa using Khit_one_le_lyapW i s hs
          | succ n ih =>
            rw [𝒠]
            have hc : 𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n ≠ ∞ := 𝒳 𝒡 (𝒹 𝒡)
            calc Ktab (Ktab^[n] (Khit (fun _ _ => 1))) i s
                ≤ Ktab (fun b t => (𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n) * lyapW b t) i s := by
                  unfold Ktab
                  refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
                  gcongr; apply ih (!i) t
                  cases i
                  · simp only [𝒱, ↓reduceIte]
                    simp only [tabDom, 𝒝, ↓reduceIte, 𝒻, max_lt_iff] at ht
                    exact ht.1
                  · simp only [𝒵, 𝒝, ↓reduceIte]
                    simp only [tabDom, ↓reduceIte, 𝒶] at ht
                    simp only [↓reduceIte] at hs; linarith
              _ = (𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n) * Ktab lyapW i s :=
                  Ktab_const_mul hc _ _ _
              _ ≤ (𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n) *
                    (𝒜 (19 / 20) * lyapW i s) := by gcongr; exact Ktab_lyapW_le i s hs
              _ = 𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ (n + 1) * lyapW i s := by
                  rw [pow_succ]; ring
        calc m n i s
            ≤ 𝒜 ((n + 1 : ℝ) * 𝒢 2) *
                (𝒜 (𝒢 3 + 2 / 3) * (𝒜 (19 / 20)) ^ n * lyapW i s) := by
              refine le_trans (hterm n) ?_; gcongr
          _ = 𝒜 (𝒢 2 * (𝒢 3 + 2 / 3)) * 𝒜 ((n + 1 : ℝ) * (19 / 20 : ℝ) ^ n) * lyapW i s := by
              rw [← 𝓮 (by norm_num)]
              have hlog2 : 0 ≤ 𝒢 2 := 𝓅 (by norm_num)
              have hlog3 : 0 ≤ 𝒢 3 + 2 / 3 := by
                have : 0 ≤ 𝒢 3 := 𝓅 (by norm_num); linarith
              rw [← mul_assoc, ← mul_assoc, ← 𝒦 (by positivity),
                ← 𝒦 (by positivity), ← 𝒦 (by positivity)]
              congr 2; ring
      -- Wait: replace mul_le_mul_left' with gcongr, and sum (n+1)*(19/20)^n = 400!
      have hgeom2 : HasSum (fun n : ℕ => (n + 1 : ℝ) * (19 / 20 : ℝ) ^ n) 400 := by
        have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (19 / 20 : ℝ)) (by norm_num)
        have h0 := hasSum_geometric_of_lt_one (r := (19 / 20 : ℝ)) (by norm_num) (by norm_num)
        have hadd : HasSum (fun n : ℕ => (n : ℝ) * (19 / 20 : ℝ) ^ n + (19 / 20 : ℝ) ^ n)
            ((19 / 20 : ℝ) / (1 - 19 / 20) ^ 2 + (1 - 19 / 20)⁻¹) := h.add h0
        have hval : (19 / 20 : ℝ) / (1 - 19 / 20) ^ 2 + (1 - 19 / 20)⁻¹ = 400 := by norm_num
        rw [hval] at hadd
        exact hadd.congr_fun fun n => by ring
      calc M_hit i s
          ≤ ∑' n : ℕ, (𝒜 (𝒢 2 * (𝒢 3 + 2 / 3)) * 𝒜 ((n + 1 : ℝ) * (19 / 20 : ℝ) ^ n)) * lyapW i s := 𝒽 hterm2
        _ = (𝒜 (𝒢 2 * (𝒢 3 + 2 / 3)) *
              ∑' n : ℕ, 𝒜 ((n + 1 : ℝ) * (19 / 20 : ℝ) ^ n)) * lyapW i s := by
            rw [𝓒, 𝒬]
        _ = 𝒜 (400 * 𝒢 2 * (𝒢 3 + 2 / 3)) * lyapW i s := by
            congr 1
            rw [← 𝓖 (fun n => by positivity) hgeom2.summable, hgeom2.tsum_eq]
            have hlog2 : 0 ≤ 𝒢 2 := 𝓅 (by norm_num)
            have hlog3 : 0 ≤ 𝒢 3 + 2 / 3 := by
              have : 0 ≤ 𝒢 3 := 𝓅 (by norm_num); linarith
            rw [← 𝒦 (by positivity)]
            congr 1; ring
    have hle : pairPsiOut M_hit ≤ 𝒜 (400 * 𝒢 2 * (𝒢 3 + 2 / 3)) * pairPsiOut lyapW := by
      unfold pairPsiOut
      rw [mul_add]
      apply add_le_add
      · rw [← lintegral_const_mul' _ _ 𝒡]
        exact setLIntegral_mono' measurableSet_Ici fun s hs => hbound false s hs
      · rw [← lintegral_const_mul' _ _ 𝒡]
        refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
        calc psiT s * M_hit true s
            ≤ psiT s * (𝒜 (400 * 𝒢 2 * (𝒢 3 + 2 / 3)) * lyapW true s) := by
              gcongr; exact hbound true s hs
          _ = 𝒜 (400 * 𝒢 2 * (𝒢 3 + 2 / 3)) * (psiT s * lyapW true s) := by ring
    exact lt_of_le_of_lt hle (𝒲 𝒭 pairPsiOut_lyapW_lt_top)
  -- Now the 4-line Kac cancellation!
  have h1 := pairPsiOut_eq_nu0_add_Ktab hM_meas
  have h2 : pairPsiOut M_hit =
      pairPsiOut (Khit (fun _ t => 𝒜 (step t))) +
      pairPsiOut (Ktab (fun b t => 𝒜 (step t) * U b t)) +
      pairPsiOut (Ktab M_hit) := by
    unfold pairPsiOut
    have hf_eq : ∀ s ∈ Set.Ici (2 : ℝ), M_hit false s =
        Khit (fun _ t => 𝒜 (step t)) false s +
        Ktab (fun b t => 𝒜 (step t) * U b t) false s +
        Ktab M_hit false s := fun s hs => hM_eq false s hs
    have ht_eq : ∀ s ∈ Set.Ioi (3 : ℝ), psiT s * M_hit true s =
        psiT s * Khit (fun _ t => 𝒜 (step t)) true s +
        psiT s * Ktab (fun b t => 𝒜 (step t) * U b t) true s +
        psiT s * Ktab M_hit true s := fun s hs => by rw [hM_eq true s hs, mul_add, mul_add]
    rw [setLIntegral_congr_fun measurableSet_Ici hf_eq,
      setLIntegral_congr_fun measurableSet_Ioi ht_eq]
    have hm1 : Measurable (Khit (fun _ t => 𝒜 (step t)) false) := by
      have : Khit (fun _ t => 𝒜 (step t)) false = m 0 false := by ext s; rw [hm0]
      rw [this]; exact hm_meas 0 false
    have hm2 : Measurable (Ktab (fun b t => 𝒜 (step t) * U b t) false) :=
      measurable_Ktab (fun b => (𝒨.comp measurable_step).mul (measurable_hitTotal_univ b)) false
    have hm3 : Measurable (Khit (fun _ t => 𝒜 (step t)) true) := by
      unfold Khit; simp only [↓reduceIte]; exact measurable_const
    have hm4 : Measurable (Ktab (fun b t => 𝒜 (step t) * U b t) true) :=
      measurable_Ktab (fun b => (𝒨.comp measurable_step).mul (measurable_hitTotal_univ b)) true
    rw [lintegral_add_left (f := fun s => Khit (fun _ t => 𝒜 (step t)) false s +
        Ktab (fun b t => 𝒜 (step t) * U b t) false s) (hm1.add hm2),
      lintegral_add_left (f := fun s => Khit (fun _ t => 𝒜 (step t)) false s) hm1]
    rw [lintegral_add_left (f := fun s => psiT s * Khit (fun _ t => 𝒜 (step t)) true s +
        psiT s * Ktab (fun b t => 𝒜 (step t) * U b t) true s)
        ((measurable_psiT.mul hm3).add (measurable_psiT.mul hm4)),
      lintegral_add_left (f := fun s => psiT s * Khit (fun _ t => 𝒜 (step t)) true s)
        (measurable_psiT.mul hm3)]
    abel
  have hKtab_fin : pairPsiOut (Ktab M_hit) ≠ ∞ := by
    intro hinf; rw [hinf, add_top] at h1; exact hM_fin.ne h1
  have hcancel : 𝒜 (4 / 3) * pairNu0 M_hit =
      pairPsiOut (Khit (fun _ t => 𝒜 (step t))) +
      pairPsiOut (Ktab (fun b t => 𝒜 (step t) * U b t)) :=
    (𝔯 hKtab_fin).mp (h1.symm.trans h2)
  rw [hmu_eq, mul_add, hcancel, pairPsiOut_Khit (𝒨.comp measurable_step)]
  have h3 : pairPsiOut (fun b t => 𝒜 (step t) * U b t) = 𝒜 (4 / 3) * pairNu0 (fun b t => 𝒜 (step t) * U b t) +
      pairPsiOut (Ktab (fun b t => 𝒜 (step t) * U b t)) :=
    pairPsiOut_eq_nu0_add_Ktab
      (fun b => (𝒨.comp measurable_step).mul (measurable_hitTotal_univ b))
  calc 𝒜 (4 / 3) * pairNu0 (fun b t => 𝒜 (step t) * U b t) +
        (pairPsiIn (fun _ t => 𝒜 (step t)) +
         pairPsiOut (Ktab (fun b t => 𝒜 (step t) * U b t)))
      = pairPsiIn (fun _ t => 𝒜 (step t)) +
        (𝒜 (4 / 3) * pairNu0 (fun b t => 𝒜 (step t) * U b t) +
         pairPsiOut (Ktab (fun b t => 𝒜 (step t) * U b t))) := by abel
    _ = pairPsiIn (fun _ t => 𝒜 (step t)) +
        pairPsiOut (fun i t => 𝒜 (step t) * hitTotal i t 𝒯) := by rw [← h3]

/-- Elementary integral `∫_1^3 (1/t - 1/t^3) dt = log 3 - 4/9`. -/
lemma lintegral_inv_sub_inv_cube_one_three :
    ∫⁻ t in Set.Icc (1 : ℝ) 3, 𝒜 (1 / t - 1 / t ^ 3) = 𝒜 (𝒢 3 - 4 / 9) := by
  rw [← setLIntegral_congr Ioc_ae_eq_Icc]
  have hcont : ContinuousOn (fun t : ℝ => 1 / t - 1 / t ^ 3) (Set.Icc (1 : ℝ) 3) := by
    refine (continuousOn_const.div continuousOn_id fun t ht => ?_).sub
      (continuousOn_const.div (continuousOn_pow 3) fun t ht => ?_)
    · change t ≠ 0; linarith [ht.1]
    · have h0 : 0 < t := by linarith [ht.1]
      exact pow_ne_zero 3 h0.ne'
  have hderiv : ∀ t ∈ Set.Icc (1 : ℝ) 3,
      HasDerivAt (fun x : ℝ => 𝒢 x + (2 * x ^ 2)⁻¹) (1 / t - 1 / t ^ 3) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt 𝒢 t⁻¹ t := 𝓱 ht0
    have hpow : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
    have h2 := hpow.inv (by positivity)
    have hval : t⁻¹ + -(2 * (2 * t)) / (2 * t ^ 2) ^ 2 = 1 / t - 1 / t ^ 3 := by
      field_simp; ring
    exact hval ▸ h1.add h2
  have hint : IntervalIntegrable (fun t : ℝ => 1 / t - 1 / t ^ 3) volume 1 3 :=
    hcont.intervalIntegrable_of_Icc (by norm_num : (1 : ℝ) ≤ 3)
  have hval : ∫ t in (1 : ℝ)..3, (1 / t - 1 / t ^ 3) = 𝒢 3 - 4 / 9 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv t (by rwa [𝓿 (by norm_num : (1 : ℝ) ≤ 3)] at ht)) hint]
    rw [𝔒]; norm_num; ring
  rw [← hval, intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3)]
  rw [ofReal_integral_eq_lintegral_ofReal hint.1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht1 : 1 ≤ t := ht.1.le
  have ht_le_cube : t ≤ t ^ 3 := by nlinarith [sq_nonneg (t - 1)]
  have hinv : 1 / t ^ 3 ≤ 1 / t := one_div_le_one_div_of_le (by linarith) ht_le_cube
  show 0 ≤ 1 / t - 1 / t ^ 3
  linarith

/-- Key bound: `(4 / 3) * ∫ x ∂muRen ≤ (hitTotal false 2 Set.univ).toReal`. -/
lemma four_thirds_integral_muRen_le_u2 :
    (4 / 3 : ℝ) * (∫ x, x ∂muRen) ≤ (hitTotal false 2 𝒯).toReal := by
  have hle_enn : 𝒜 (4 / 3) * (∫⁻ x, 𝒜 x ∂muRen) ≤
      hitTotal false 2 𝒯 := by
    rw [kac_formula_muRen]
    unfold pairPsiIn pairPsiOut
    -- Bound 1: ∫_{t ≥ 2} step t * U(false, t) ≤ ∫_{t ≥ 2} kerW t * U(false, t) = muRen Set.univ = 1
    have hB1 : (∫⁻ t in Set.Ici (2 : ℝ), 𝒜 (step t) * hitTotal false t 𝒯) ≤ 1 := by
      have h1 : (∫⁻ t in Set.Ici (2 : ℝ), 𝒜 (step t) * hitTotal false t 𝒯) ≤
          pairNu0 (fun i t => hitTotal i t 𝒯) := by
        unfold pairNu0
        refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
        gcongr
        unfold kerW
        apply 𝒣
        have ht0 : 0 < t := by linarith [ht.out]
        calc step t ≤ 1 / t := step_le_inv ht0
          _ ≤ (t + 1) / t ^ 2 := by rw [div_le_div_iff₀ ht0 (by positivity)]; nlinarith
      have h2 : pairNu0 (fun i t => hitTotal i t 𝒯) = 1 := by
        have hmu := isProbabilityMeasure_muRen.measure_univ
        unfold muRen at hmu
        rw [Measure.sum_apply _ MeasurableSet.univ] at hmu
        simp_rw [muStep_univ] at hmu
        rw [← hmu]
        unfold pairNu0
        have hmi : ∀ n b, Measurable ((Ktab^[n] (Khit (fun _ _ => 1))) b) := by
          intro n; induction n with
          | zero => exact measurable_Khit_one
          | succ n ih => intro b; rw [𝒠]; exact measurable_Ktab ih b
        rw [← lintegral_tsum (f := fun n t => kerW t * (Ktab^[n] (Khit (fun _ _ => 1))) false t)
          (fun n => (measurable_kerW.mul (hmi n false)).aemeasurable)]
        refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
        dsimp only
        rw [hitTotal_univ_eq, ← 𝒬]
      exact h2 ▸ h1
    -- Bound 2: ∫_{1}^{3} psiT t * step t ≤ log 3 - 4/9
    have hB2 : (∫⁻ t in Set.Icc (1 : ℝ) 3, psiT t * 𝒜 (step t)) ≤ 𝒜 (𝒢 3 - 4 / 9) := by
      rw [← lintegral_inv_sub_inv_cube_one_three]
      refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
      have ht1 : 1 ≤ t := ht.1
      have ht0 : 0 < t := by linarith
      unfold psiT
      rw [← 𝒦 (psiT_nonneg ht1)]
      apply 𝒣
      calc (1 - 1 / t ^ 2) * step t
          ≤ (1 - 1 / t ^ 2) * (1 / t) := mul_le_mul_of_nonneg_left (step_le_inv ht0) (psiT_nonneg ht1)
        _ = 1 / t - 1 / t ^ 3 := by field_simp
    -- Bound 3: ∫_{t > 3} psiT t * (step t * U(true, t)) ≤ ∫_{t > 3} kerW t * U(true, t)
    have hB3 : (∫⁻ t in Set.Ioi (3 : ℝ), psiT t * (𝒜 (step t) * hitTotal true t 𝒯)) ≤
        ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * hitTotal true t 𝒯 := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := by linarith [ht.out]
      have ht1 : 1 ≤ t := by linarith [ht.out]
      rw [← mul_assoc]
      gcongr
      unfold psiT kerW
      rw [← 𝒦 (psiT_nonneg ht1)]
      apply 𝒣
      calc (1 - 1 / t ^ 2) * step t
          ≤ (1 - 1 / t ^ 2) * (1 / t) := mul_le_mul_of_nonneg_left (step_le_inv ht0) (psiT_nonneg ht1)
        _ ≤ (t + 1) / t ^ 2 := by
            have h1 : (1 - 1 / t ^ 2) * (1 / t) = ((t - 1) / t) * ((t + 1) / t ^ 2) := by
              field_simp; ring
            rw [h1]
            have h2 : (t - 1) / t ≤ 1 := (div_le_one ht0).mpr (by linarith)
            have h3 : 0 ≤ (t + 1) / t ^ 2 := by positivity
            nlinarith
    -- Combine: (log 3 - 4/9) + 1 + tail ≤ (log 3 + 2/3) + tail = hitTotal false 2 Set.univ!
    have hnum : 𝒜 (𝒢 3 - 4 / 9) + 1 ≤ 𝒜 (𝒢 3 + 2 / 3) := by
      rw [← 𝒴, ← 𝓑 ?_ (by norm_num)]
      · apply 𝒣; linarith
      · -- 4/9 < log 3 since exp(4/9) < 3 (actually (3/2) < 3 and log 3 > log 2 > 0.69 > 4/9)
        have h2 : (1 : ℝ) + 4 / 9 ≤ 3 := by norm_num
        -- Wait: log 3 = -log(1/3) ≥ 1 - 1/3 = 2/3 > 4/9!
        have hlog3 : 2 / 3 ≤ 𝒢 3 := by
          have h := 𝓾 (show (0 : ℝ) < 1 / 3 by norm_num)
          rw [one_div, 𝕂] at h
          linarith
        linarith
    rw [hitTotal_false_two_decomp]
    calc (∫⁻ t in Set.Icc (1 : ℝ) 3, psiT t * 𝒜 (step t)) +
          ((∫⁻ t in Set.Ici (2 : ℝ), 𝒜 (step t) * hitTotal false t 𝒯) +
           ∫⁻ t in Set.Ioi (3 : ℝ), psiT t * (𝒜 (step t) * hitTotal true t 𝒯))
        ≤ 𝒜 (𝒢 3 - 4 / 9) + (1 + ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * hitTotal true t 𝒯) :=
          add_le_add hB2 (add_le_add hB1 hB3)
      _ = (𝒜 (𝒢 3 - 4 / 9) + 1) +
          ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * hitTotal true t 𝒯 := by rw [add_assoc]
      _ ≤ 𝒜 (𝒢 3 + 2 / 3) +
          ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * hitTotal true t 𝒯 := by gcongr
  have hEq : 𝒜 (∫ x, x ∂muRen) = ∫⁻ x, 𝒜 x ∂muRen :=
    ofReal_integral_eq_lintegral_ofReal integrable_id_muRen (muRen_ae_pos.mono fun _ h => h.le)
  rw [← hEq, ← 𝒦 (by norm_num)] at hle_enn
  rw [← 𝓀 hitTotal_false_two_ne_top] at hle_enn
  exact (𝔧 𝒷).mp hle_enn

noncomputable def M_val : ℝ := 𝒞 𝒪 * (16 / 3) * (∫ x, x ∂muRen) /
    (hitTotal false 2 𝒯).toReal

lemma M_val_pos : 0 < M_val := by
  unfold M_val
  have hu2 : 0 < (hitTotal false 2 𝒯).toReal := 𝓬 hitTotal_false_two_pos.ne' hitTotal_false_two_ne_top
  have hmu := integral_muRen_pos
  have hexp := 𝓃 𝒪
  positivity

lemma M_val_le_eight : M_val ≤ 8 := by
  unfold M_val
  have hu2 : 0 < (hitTotal false 2 𝒯).toReal := 𝓬 hitTotal_false_two_pos.ne' hitTotal_false_two_ne_top
  have hbound := four_thirds_integral_muRen_le_u2
  have hexp_lt : 𝒞 𝒪 < 2 := by
    have h1 : 𝒪 < 2 / 3 := 𝕌
    have h2 : 𝒞 𝒪 < 𝒞 (2 / 3) := 𝓜.mpr h1
    have h3 : 𝒞 (2 / 3) ^ 3 < 2 ^ 3 := by
      have h23 : 𝒞 (2 / 3) ^ 3 = 𝒞 1 ^ 2 := by
        rw [← 𝓉, ← 𝓉]
        congr 1; norm_num
      rw [h23]
      have he1 := 𝕆
      have he0 : 0 ≤ 𝒞 1 := (𝓃 1).le
      nlinarith
    have h4 : 𝒞 (2 / 3) < 2 := by
      by_contra hge
      push Not at hge
      have : (2 : ℝ) ^ 3 ≤ 𝒞 (2 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    linarith
  rw [div_le_iff₀ hu2]
  have hexp0 : 0 ≤ 𝒞 𝒪 := (𝓃 _).le
  have hstep : 𝒞 𝒪 * (16 / 3) * (∫ x, x ∂muRen) =
      4 * 𝒞 𝒪 * ((4 / 3) * (∫ x, x ∂muRen)) := by ring
  rw [hstep]
  calc 4 * 𝒞 𝒪 * ((4 / 3) * (∫ x, x ∂muRen))
      ≤ 4 * 𝒞 𝒪 * (hitTotal false 2 𝒯).toReal := by gcongr
    _ ≤ 4 * 2 * (hitTotal false 2 𝒯).toReal := by gcongr
    _ = 8 * (hitTotal false 2 𝒯).toReal := by ring

/-! ## Section 4: Temporal-Spatial Renewal Decomposition and Smooth Limit Theorem -/

noncomputable def Tfull (f : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (lo i s), kerW t * f (!i) t (y - step t)

noncomputable def Ttab (f : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in tabDom i s, kerW t * f (!i) t (y - step t)

noncomputable def Thit (f : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * f true t (y - step t)

lemma Tfull_mono {f g : Bool → ℝ → ℝ → ℝ≥0∞} (h : ∀ i s y, f i s y ≤ g i s y) (i : Bool) (s y : ℝ) :
    Tfull f i s y ≤ Tfull g i s y :=
  lintegral_mono fun t => by gcongr; exact h (!i) t (y - step t)

lemma Ttab_mono {f g : Bool → ℝ → ℝ → ℝ≥0∞} (h : ∀ i s y, f i s y ≤ g i s y) (i : Bool) (s y : ℝ) :
    Ttab f i s y ≤ Ttab g i s y :=
  lintegral_mono fun t => by gcongr; exact h (!i) t (y - step t)

lemma Thit_mono {f g : Bool → ℝ → ℝ → ℝ≥0∞} (h : ∀ i s y, f i s y ≤ g i s y) (i : Bool) (s y : ℝ) :
    Thit f i s y ≤ Thit g i s y := by
  cases i
  · exact lintegral_mono fun t => by gcongr; exact h true t (y - step t)
  · simp [Thit]

lemma Tfull_split_false (f : Bool → ℝ → ℝ → ℝ≥0∞) (s y : ℝ) :
    Tfull f false s y = Thit f false s y + Ttab f false s y := by
  unfold Tfull Thit Ttab lo tabDom
  simp only [𝒝, ↓reduceIte, 𝒱]
  by_cases hs : s - 1 ≤ 3
  · have hmax : max (3 : ℝ) (s - 1) = 3 := max_eq_left hs
    rw [hmax]
    have hunion : Set.Ici (s - 1) = Set.Icc (s - 1) 3 ∪ Set.Ioi 3 := by
      ext t; simp only [𝒶, 𝓳, 𝓈, 𝒻]
      constructor
      · intro h
        by_cases h3 : t ≤ 3
        · exact Or.inl ⟨h, h3⟩
        · exact Or.inr (lt_of_not_ge h3)
      · rintro (⟨h, _⟩ | h)
        · exact h
        · linarith
    have hdisj : Disjoint (Set.Icc (s - 1) 3) (Set.Ioi 3) :=
      𝓏.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    rw [hunion, lintegral_union measurableSet_Ioi hdisj]
  · replace hs : 3 < s - 1 := lt_of_not_ge hs
    have hmax : max (3 : ℝ) (s - 1) = s - 1 := max_eq_right hs.le
    have hemp : Set.Icc (s - 1) 3 = ∅ := 𝓻 (by linarith)
    rw [hmax, hemp, Measure.restrict_empty, lintegral_zero_measure, zero_add]
    exact (setLIntegral_congr Ioi_ae_eq_Ici).symm

lemma Tfull_true_le_three (f : Bool → ℝ → ℝ → ℝ≥0∞) {s : ℝ} (hs : s ≤ 3) (y : ℝ) :
    Tfull f true s y = ∫⁻ t in Set.Ici (2 : ℝ), kerW t * f false t (y - step t) := by
  unfold Tfull lo
  simp only [↓reduceIte, 𝒵]
  rw [max_eq_left (by linarith)]

lemma Tfull_true_gt_three (f : Bool → ℝ → ℝ → ℝ≥0∞) {s : ℝ} (hs : 3 < s) (y : ℝ) :
    Tfull f true s y = Ttab f true s y := by
  unfold Tfull Ttab lo tabDom
  simp only [↓reduceIte, 𝒵]
  rw [max_eq_right (by linarith)]

lemma measurable_Tfull {f : Bool → ℝ → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (𝒧 (f i))) (i : Bool) :
    Measurable (𝒧 (Tfull f i)) := by
  have hEq : 𝒧 (Tfull f i) =
      fun p : ℝ × ℝ => ∫⁻ t, (if lo i p.1 ≤ t then kerW t * f (!i) t (p.2 - step t) else 0) ∂volume := by
    ext ⟨s, y⟩
    change Tfull f i s y = _
    unfold Tfull
    rw [← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t => ?_
    by_cases ht : lo i s ≤ t
    · rw [𝒥 (show t ∈ Set.Ici (lo i s) from ht), if_pos ht]
    · rw [𝒤 (show t ∉ Set.Ici (lo i s) from ht), if_neg ht]
  rw [hEq]
  refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
    (f := fun q : (ℝ × ℝ) × ℝ => if lo i q.1.1 ≤ q.2 then kerW q.2 * f (!i) q.2 (q.1.2 - step q.2) else 0) ?_
  have hlo : Measurable (fun q : (ℝ × ℝ) × ℝ => lo i q.1.1) := by
    cases i
    · exact (measurable_fst.comp measurable_fst).sub measurable_const
    · exact measurable_const.max ((measurable_fst.comp measurable_fst).sub measurable_const)
  have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | lo i q.1.1 ≤ q.2} :=
    measurableSet_le hlo measurable_snd
  have hbody : Measurable (fun q : (ℝ × ℝ) × ℝ => f (!i) q.2 (q.1.2 - step q.2)) :=
    (hf (!i)).comp (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).sub (measurable_step.comp measurable_snd)))
  exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul hbody) measurable_const

lemma measurable_Ttab {f : Bool → ℝ → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (𝒧 (f i))) (i : Bool) :
    Measurable (𝒧 (Ttab f i)) := by
  have hEq : 𝒧 (Ttab f i) =
      fun p : ℝ × ℝ => ∫⁻ t, (if t ∈ tabDom i p.1 then kerW t * f (!i) t (p.2 - step t) else 0) ∂volume := by
    ext ⟨s, y⟩
    change Ttab f i s y = _
    unfold Ttab
    rw [← lintegral_indicator (measurableSet_tabDom i s)]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ tabDom i s
    · rw [𝒥 ht, if_pos ht]
    · rw [𝒤 ht, if_neg ht]
  rw [hEq]
  refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
    (f := fun q : (ℝ × ℝ) × ℝ => if q.2 ∈ tabDom i q.1.1 then kerW q.2 * f (!i) q.2 (q.1.2 - step q.2) else 0) ?_
  have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ∈ tabDom i q.1.1} := by
    cases i
    · change MeasurableSet {q : (ℝ × ℝ) × ℝ | max 3 (q.1.1 - 1) < q.2}
      exact measurableSet_lt
        (measurable_const.max ((measurable_fst.comp measurable_fst).sub measurable_const))
        measurable_snd
    · change MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 - 1 ≤ q.2}
      exact measurableSet_le ((measurable_fst.comp measurable_fst).sub measurable_const) measurable_snd
  have hbody : Measurable (fun q : (ℝ × ℝ) × ℝ => f (!i) q.2 (q.1.2 - step q.2)) :=
    (hf (!i)).comp (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).sub (measurable_step.comp measurable_snd)))
  exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul hbody) measurable_const

lemma measurable_Thit {f : Bool → ℝ → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (𝒧 (f i))) (i : Bool) :
    Measurable (𝒧 (Thit f i)) := by
  cases i
  · have hEq : 𝒧 (Thit f false) =
        fun p : ℝ × ℝ => ∫⁻ t, (if p.1 - 1 ≤ t ∧ t ≤ 3 then kerW t * f true t (p.2 - step t) else 0) ∂volume := by
      ext ⟨s, y⟩
      change Thit f false s y = _
      unfold Thit
      simp only [𝒝, ↓reduceIte]
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun t => ?_
      by_cases ht : s - 1 ≤ t ∧ t ≤ 3
      · rw [𝒥 (show t ∈ Set.Icc (s - 1) 3 from ht), if_pos ht]
      · rw [𝒤 (show t ∉ Set.Icc (s - 1) 3 from ht), if_neg ht]
    rw [hEq]
    refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
      (f := fun q : (ℝ × ℝ) × ℝ => if q.1.1 - 1 ≤ q.2 ∧ q.2 ≤ 3 then kerW q.2 * f true q.2 (q.1.2 - step q.2) else 0) ?_
    have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 - 1 ≤ q.2 ∧ q.2 ≤ 3} :=
      (measurableSet_le ((measurable_fst.comp measurable_fst).sub measurable_const) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have hbody : Measurable (fun q : (ℝ × ℝ) × ℝ => f true q.2 (q.1.2 - step q.2)) :=
      (hf true).comp (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).sub (measurable_step.comp measurable_snd)))
    exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul hbody) measurable_const
  · change Measurable (fun _ : ℝ × ℝ => (0 : ℝ≥0∞))
    exact measurable_const

/-- Link `q` to `Tfull` via `R = exp y` and scaling by `R^2 = exp (2 * y)`. -/
noncomputable def f0_ind (a b : ℝ) (j : Bool) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  if i = j ∧ 𝒞 y ∈ Set.Icc a b ∧ 2 * s < 𝒞 y then 𝒜 (𝒞 (2 * y)) else 0

lemma exp_sub_step {t y : ℝ} (ht : 0 < t) :
    𝒞 (y - step t) = 𝒞 y * t / (t + 1) := by
  unfold step
  rw [𝕅, 𝓐 (by positivity)]
  field_simp

lemma exp_two_sub_step {t y : ℝ} (ht : 0 < t) :
    𝒜 (𝒞 (2 * y)) * 𝒜 (1 / (t + 1)) =
      kerW t * 𝒜 (𝒞 (2 * (y - step t))) := by
  unfold kerW
  rw [← 𝒦 (by positivity), ← 𝒦 (by positivity)]
  congr 1
  have h1 : 𝒞 (2 * (y - step t)) = (𝒞 (y - step t)) ^ 2 := by
    rw [← 𝓉]; push_cast; rfl
  have h2 : 𝒞 (2 * y) = (𝒞 y) ^ 2 := by
    rw [← 𝓉]; push_cast; rfl
  rw [h1, h2, exp_sub_step ht]
  field_simp

lemma q_scaled_eq_Tfull (a b : ℝ) (j : Bool) (n : ℕ) (i : Bool) (s y : ℝ)
    (hs : if i then (1 / 2 : ℝ) ≤ s else (3 / 2 : ℝ) ≤ s) :
    𝒜 (𝒞 (2 * y)) * q a b j n i s (𝒞 y) =
      (Tfull^[n] (f0_ind a b j)) i s y := by
  induction n generalizing i s y with
  | zero =>
    simp only [𝓇, id_eq, q, f0_ind]
    split_ifs <;> simp
  | succ n ih =>
    rw [𝒠]
    change 𝒜 (𝒞 (2 * y)) *
      (∫⁻ t in Set.Ici (lo i s), 𝒜 (1 / (t + 1)) * q a b j n (!i) t (𝒞 y * t / (t + 1))) =
      ∫⁻ t in Set.Ici (lo i s), kerW t * (Tfull^[n] (f0_ind a b j)) (!i) t (y - step t)
    rw [← lintegral_const_mul' _ _ 𝒡]
    refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
    have ht_dom : if !i then (1 / 2 : ℝ) ≤ t else (3 / 2 : ℝ) ≤ t := by
      cases i
      · simp only [𝒱, ↓reduceIte]
        simp only [𝒝, ↓reduceIte] at hs
        simp only [lo, 𝒝, ↓reduceIte, 𝒶] at ht
        linarith
      · simp only [𝒵, 𝒝, ↓reduceIte]
        simp only [lo, ↓reduceIte, 𝒶, max_le_iff] at ht
        linarith
    have ht0 : 0 < t := by
      cases i
      · simp only [𝒱, ↓reduceIte] at ht_dom; linarith
      · simp only [𝒵, 𝒝, ↓reduceIte] at ht_dom; linarith
    rw [← mul_assoc, exp_two_sub_step ht0, mul_assoc, ← exp_sub_step ht0, ih (!i) t (y - step t) ht_dom]

/-! ### Exact Renewal Decomposition for Arbitrary Measurable `f0` -/

noncomputable def F_total (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, (Tfull^[n] f0) i s y

noncomputable def G_tot (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (2 : ℝ), kerW t * F_total f0 false t (y - step t)

noncomputable def R_tab (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, (Ttab^[n] f0) i s y

noncomputable def H_hit (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, (Ttab^[n] (Thit f0)) i s y

noncomputable def H_cyc (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (2 : ℝ), kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))

noncomputable def S_ren (P : ℕ → Measure ℝ) (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ∫⁻ x, H_cyc f0 (y - x) ∂(P k)

lemma measurable_H_cyc {f0 : Bool → ℝ → ℝ → ℝ≥0∞}
    (hf0 : ∀ i, Measurable (𝒧 (f0 i))) :
    Measurable (H_cyc f0) := by
  have hm_tab : ∀ n i, Measurable (𝒧 ((Ttab^[n] f0) i)) := by
    intro n; induction n with
    | zero => exact hf0
    | succ n ih => intro i; rw [𝒠]; exact measurable_Ttab ih i
  have hm_hit : ∀ n i, Measurable (𝒧 ((Ttab^[n] (Thit f0)) i)) := by
    intro n; induction n with
    | zero => exact measurable_Thit hf0
    | succ n ih => intro i; rw [𝒠]; exact measurable_Ttab ih i
  have hm_R : Measurable (𝒧 (R_tab f0 false)) :=
    Measurable.tsum fun n => hm_tab n false
  have hm_H : Measurable (𝒧 (H_hit f0 false)) :=
    Measurable.tsum fun n => hm_hit n false
  have hEq : H_cyc f0 = fun y => ∫⁻ t, (if (2 : ℝ) ≤ t then
      kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t)) else 0) ∂volume := by
    ext y; unfold H_cyc
    rw [← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t => ?_
    by_cases ht : (2 : ℝ) ≤ t
    · rw [𝒥 (show t ∈ Set.Ici (2 : ℝ) from ht), if_pos ht]
    · rw [𝒤 (show t ∉ Set.Ici (2 : ℝ) from ht), if_neg ht]
  rw [hEq]
  refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
    (f := fun q : ℝ × ℝ => if (2 : ℝ) ≤ q.2 then
      kerW q.2 * (R_tab f0 false q.2 (q.1 - step q.2) + H_hit f0 false q.2 (q.1 - step q.2)) else 0) ?_
  have hset : MeasurableSet {q : ℝ × ℝ | (2 : ℝ) ≤ q.2} :=
    measurableSet_le measurable_const measurable_snd
  have harg : Measurable (fun q : ℝ × ℝ => (q.2, q.1 - step q.2)) :=
    measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd))
  exact Measurable.ite hset
    ((measurable_kerW.comp measurable_snd).mul ((hm_R.comp harg).add (hm_H.comp harg)))
    measurable_const

lemma isProbabilityMeasure_P (P : ℕ → Measure ℝ) (hP0 : P 0 = Measure.dirac 0)
    (hPsucc : ∀ k, P (k + 1) = (P k).conv muRen) (k : ℕ) :
    IsProbabilityMeasure (P k) := by
  induction k with
  | zero => rw [hP0]; infer_instance
  | succ k ih => rw [hPsucc k]; infer_instance

lemma measurable_S_ren (P : ℕ → Measure ℝ) (hP0 : P 0 = Measure.dirac 0)
    (hPsucc : ∀ k, P (k + 1) = (P k).conv muRen)
    {f0 : Bool → ℝ → ℝ → ℝ≥0∞} (hf0 : ∀ i, Measurable (𝒧 (f0 i))) :
    Measurable (S_ren P f0) := by
  have hmH := measurable_H_cyc hf0
  refine Measurable.tsum fun k => ?_
  have : IsProbabilityMeasure (P k) := isProbabilityMeasure_P P hP0 hPsucc k
  exact Measurable.lintegral_prod_right' (ν := P k)
    (f := fun p : ℝ × ℝ => H_cyc f0 (p.1 - p.2))
    (hmH.comp (measurable_fst.sub measurable_snd))

lemma S_ren_eq (P : ℕ → Measure ℝ) (hP0 : P 0 = Measure.dirac 0)
    (hPsucc : ∀ k, P (k + 1) = (P k).conv muRen)
    {f0 : Bool → ℝ → ℝ → ℝ≥0∞} (hf0 : ∀ i, Measurable (𝒧 (f0 i))) (y : ℝ) :
    S_ren P f0 y = H_cyc f0 y + ∫⁻ x, S_ren P f0 (y - x) ∂muRen := by
  have hmH := measurable_H_cyc hf0
  unfold S_ren
  rw [ennreal_tsum_eq_zero_add]
  congr 1
  · rw [hP0, lintegral_dirac' (f := fun x => H_cyc f0 (y - x)) _ (hmH.comp (measurable_const_sub y)), sub_zero]
  · have hstep : ∀ k : ℕ, (∫⁻ x, H_cyc f0 (y - x) ∂(P (k + 1))) =
        ∫⁻ z, (∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k)) ∂muRen := by
      intro k
      have : IsProbabilityMeasure (P k) := isProbabilityMeasure_P P hP0 hPsucc k
      rw [hPsucc k, Measure.lintegral_conv (f := fun x => H_cyc f0 (y - x)) (hmH.comp (measurable_const_sub y))]
      have hmeas2 : Measurable (𝒧 fun x z : ℝ => H_cyc f0 (y - (x + z))) :=
        hmH.comp (measurable_const.sub (measurable_fst.add measurable_snd))
      rw [lintegral_lintegral_swap hmeas2.aemeasurable]
      refine lintegral_congr fun z => lintegral_congr fun x => ?_
      congr 1; ring
    simp_rw [hstep]
    rw [← lintegral_tsum (f := fun k z => ∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k))]
    intro k
    have : IsProbabilityMeasure (P k) := isProbabilityMeasure_P P hP0 hPsucc k
    exact (Measurable.lintegral_prod_right' (ν := P k)
      (f := fun p : ℝ × ℝ => H_cyc f0 ((y - p.1) - p.2))
      (hmH.comp ((measurable_const.sub measurable_fst).sub measurable_snd))).aemeasurable

/-- Exact fixed-point identity: `F_total f0 i s y = R_tab + H_hit + ∫ S_ren ∂(hitTotal i s)` outside `A`,
    and `G_tot f0 y = S_ren P f0 y` everywhere! -/
lemma F_total_renewal_eq (P : ℕ → Measure ℝ) (hP0 : P 0 = Measure.dirac 0)
    (hPsucc : ∀ k, P (k + 1) = (P k).conv muRen)
    {f0 : Bool → ℝ → ℝ → ℝ≥0∞} (hf0 : ∀ i, Measurable (𝒧 (f0 i))) :
    (∀ y : ℝ, G_tot f0 y = S_ren P f0 y) ∧
    (∀ i s y, (i = false ∨ 3 < s) →
      F_total f0 i s y = R_tab f0 i s y + H_hit f0 i s y + ∫⁻ x, S_ren P f0 (y - x) ∂(hitTotal i s)) := by
  have hmS := measurable_S_ren P hP0 hPsucc hf0
  have hm_full : ∀ n i, Measurable (𝒧 ((Tfull^[n] f0) i)) := by
    intro n; induction n with
    | zero => exact hf0
    | succ n ih => intro i; rw [𝒠]; exact measurable_Tfull ih i
  have hm_tab : ∀ n i, Measurable (𝒧 ((Ttab^[n] f0) i)) := by
    intro n; induction n with
    | zero => exact hf0
    | succ n ih => intro i; rw [𝒠]; exact measurable_Ttab ih i
  have hm_hit : ∀ n i, Measurable (𝒧 ((Ttab^[n] (Thit f0)) i)) := by
    intro n; induction n with
    | zero => exact measurable_Thit hf0
    | succ n ih => intro i; rw [𝒠]; exact measurable_Ttab ih i
  have hm_F : ∀ i, Measurable (𝒧 (F_total f0 i)) := fun i =>
    Measurable.tsum fun n => hm_full n i
  have hm_R : ∀ i, Measurable (𝒧 (R_tab f0 i)) := fun i =>
    Measurable.tsum fun n => hm_tab n i
  have hm_H : ∀ i, Measurable (𝒧 (H_hit f0 i)) := fun i =>
    Measurable.tsum fun n => hm_hit n i
  have hm_G : Measurable (G_tot f0) := by
    have hEq : G_tot f0 = fun y => ∫⁻ t, (if (2 : ℝ) ≤ t then kerW t * F_total f0 false t (y - step t) else 0) ∂volume := by
      ext y; unfold G_tot
      rw [← lintegral_indicator measurableSet_Ici]
      refine lintegral_congr fun t => ?_
      by_cases ht : (2 : ℝ) ≤ t
      · rw [𝒥 (show t ∈ Set.Ici (2 : ℝ) from ht), if_pos ht]
      · rw [𝒤 (show t ∉ Set.Ici (2 : ℝ) from ht), if_neg ht]
    rw [hEq]
    refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
      (f := fun q : ℝ × ℝ => if (2 : ℝ) ≤ q.2 then kerW q.2 * F_total f0 false q.2 (q.1 - step q.2) else 0) ?_
    have hset : MeasurableSet {q : ℝ × ℝ | (2 : ℝ) ≤ q.2} := measurableSet_le measurable_const measurable_snd
    have harg : Measurable (fun q : ℝ × ℝ => (q.2, q.1 - step q.2)) :=
      measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd))
    exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul ((hm_F false).comp harg)) measurable_const
  -- Helper: measurable (fun t => ∫⁻ x, g (y - step t - x) ∂(hitMeas n i t))
  have hm_int_hit : ∀ (g : ℝ → ℝ≥0∞), Measurable g → ∀ n i y,
      Measurable (fun t : ℝ => ∫⁻ x, g (y - step t - x) ∂(hitMeas n i t)) := by
    intro g hg n i y
    have hEq : (fun t : ℝ => ∫⁻ x, g (y - step t - x) ∂(hitMeas n i t)) = fun t =>
        ⨆ k : ℕ, ∑ c ∈ (SimpleFunc.eapprox g k).range,
          c * hitFun n i t ((fun x => x + step t) ⁻¹' ((fun z => y - z) ⁻¹' ((SimpleFunc.eapprox g k) ⁻¹' {c}))) := by
      ext t
      have hsup := SimpleFunc.iSup_eapprox_apply hg
      have hmono := SimpleFunc.monotone_eapprox g
      calc ∫⁻ x, g (y - step t - x) ∂(hitMeas n i t)
          = ∫⁻ x, ⨆ k, SimpleFunc.eapprox g k (y - step t - x) ∂(hitMeas n i t) :=
            lintegral_congr fun x => (hsup _).symm
        _ = ⨆ k, ∫⁻ x, SimpleFunc.eapprox g k (y - step t - x) ∂(hitMeas n i t) :=
            lintegral_iSup (fun k => (SimpleFunc.eapprox g k).measurable.comp
              (measurable_const.sub measurable_id)) (fun a b hab x => hmono hab _)
        _ = _ := by
            refine iSup_congr fun k => ?_
            have hmap : ∫⁻ x, SimpleFunc.eapprox g k (y - step t - x) ∂(hitMeas n i t) =
                ∫⁻ z, SimpleFunc.eapprox g k z ∂((hitMeas n i t).map (fun x => y - step t - x)) :=
              (lintegral_map (SimpleFunc.eapprox g k).measurable (measurable_const_sub (y - step t))).symm
            rw [hmap, SimpleFunc.lintegral_eq_lintegral]
            refine 𝓣 rfl fun c _ => ?_
            congr 1
            have hfib := (SimpleFunc.eapprox g k).measurableSet_fiber c
            rw [Measure.map_apply (measurable_const_sub (y - step t)) hfib]
            have hpre : (fun x => y - step t - x) ⁻¹' ((SimpleFunc.eapprox g k) ⁻¹' {c}) =
                (fun x => x + step t) ⁻¹' ((fun z => y - z) ⁻¹' ((SimpleFunc.eapprox g k) ⁻¹' {c})) := by
              ext x; simp only [𝓺]; rw [show y - step t - x = y - (x + step t) by ring]
            rw [hpre, hitMeas_apply _ _ _ ((hfib.preimage (measurable_const_sub y)).preimage (measurable_add_const (step t)))]
    rw [hEq]
    refine Measurable.iSup fun k => 𝓊 _ fun c _ => measurable_const.mul ?_
    exact measurable_hitFun_step n i (((SimpleFunc.eapprox g k).measurableSet_fiber c).preimage
      (measurable_const_sub y))
  -- Define candidate fixed point B
  let B : Bool → ℝ → ℝ → ℝ≥0∞ := fun i s y =>
    if i = true ∧ s ≤ 3 then f0 true s y + S_ren P f0 y
    else R_tab f0 i s y + H_hit f0 i s y + ∫⁻ x, S_ren P f0 (y - x) ∂(hitTotal i s)
  -- Helper: ∫⁻ x, S (y - x) ∂(hitTotal i s) satisfies the recurrence
  have hHitRec : ∀ (g : ℝ → ℝ≥0∞), Measurable g → ∀ i s y,
      (i = false ∨ 3 < s) →
      (∫⁻ x, g (y - x) ∂(hitTotal i s)) =
        (if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * g (y - step t)) +
        ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, g (y - step t - x) ∂(hitTotal (!i) t) := by
    intro g hg i s y _
    unfold hitTotal
    rw [lintegral_sum_measure, ennreal_tsum_eq_zero_add]
    congr 1
    · cases i
      · simp only [𝒝, ↓reduceIte]
        exact lintegral_hitMeas_zero_false (g := fun x => g (y - x)) s (hg.comp (measurable_const_sub y))
      · simp only [↓reduceIte, lintegral_hitMeas_zero_true]
    · have hstep : ∀ n : ℕ, (∫⁻ x, g (y - x) ∂(hitMeas (n + 1) i s)) =
          ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, g (y - step t - x) ∂(hitMeas n (!i) t) := by
        intro n
        rw [lintegral_hitMeas_succ (g := fun x => g (y - x)) n i s (hg.comp (measurable_const_sub y))]
        refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
        congr 1; refine lintegral_congr fun x => ?_; congr 1; ring
      simp_rw [hstep]
      rw [← lintegral_tsum (f := fun n t => kerW t * ∫⁻ x, g (y - step t - x) ∂(hitMeas n (!i) t))
        (fun n => (measurable_kerW.mul (hm_int_hit g hg n (!i) y)).aemeasurable)]
      refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
      rw [lintegral_sum_measure, ← 𝒬]
  -- Helper: ∫⁻ t in Ici 2, kerW t * ∫⁻ x, g (y - step t - x) ∂(hitTotal false t) = ∫⁻ x, g (y - x) ∂muRen
  have hMuRec : ∀ (g : ℝ → ℝ≥0∞), Measurable g → ∀ y,
      (∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∫⁻ x, g (y - step t - x) ∂(hitTotal false t)) =
        ∫⁻ x, g (y - x) ∂muRen := by
    intro g hg y
    unfold muRen
    rw [lintegral_sum_measure]
    have hstep : ∀ n : ℕ, (∫⁻ x, g (y - x) ∂(muStep n)) =
        ∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∫⁻ x, g (y - step t - x) ∂(hitMeas n false t) := by
      intro n
      rw [lintegral_muStep (g := fun x => g (y - x)) n (hg.comp (measurable_const_sub y))]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      congr 1; refine lintegral_congr fun x => ?_; congr 1; ring
    simp_rw [hstep]
    rw [← lintegral_tsum (f := fun n t => kerW t * ∫⁻ x, g (y - step t - x) ∂(hitMeas n false t))
      (fun n => (measurable_kerW.mul (hm_int_hit g hg n false y)).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
    unfold hitTotal
    rw [lintegral_sum_measure, ← 𝒬]
  -- Helper: R_tab and H_hit recurrences
  have hR_eq : ∀ i s y, R_tab f0 i s y = f0 i s y + Ttab (R_tab f0) i s y := by
    intro i s y
    unfold R_tab
    rw [ennreal_tsum_eq_zero_add]
    congr 1
    have hstep : ∀ n, (Ttab^[n + 1] f0) i s y =
        ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] f0) (!i) t (y - step t) := fun n => by
      rw [𝒠]; rfl
    simp_rw [hstep]
    change ∑' n : ℕ, ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] f0) (!i) t (y - step t) =
      ∫⁻ t in tabDom i s, kerW t * ∑' n : ℕ, (Ttab^[n] f0) (!i) t (y - step t)
    rw [← lintegral_tsum (f := fun n t => kerW t * (Ttab^[n] f0) (!i) t (y - step t))
      (fun n => (measurable_kerW.mul ((hm_tab n (!i)).comp
        (measurable_id.prodMk (measurable_const.sub measurable_step)))).aemeasurable)]
    refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
    rw [← 𝒬]
  have hH_eq : ∀ i s y, H_hit f0 i s y = Thit f0 i s y + Ttab (H_hit f0) i s y := by
    intro i s y
    unfold H_hit
    rw [ennreal_tsum_eq_zero_add]
    congr 1
    have hstep : ∀ n, (Ttab^[n + 1] (Thit f0)) i s y =
        ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] (Thit f0)) (!i) t (y - step t) := fun n => by
      rw [𝒠]; rfl
    simp_rw [hstep]
    change ∑' n : ℕ, ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] (Thit f0)) (!i) t (y - step t) =
      ∫⁻ t in tabDom i s, kerW t * ∑' n : ℕ, (Ttab^[n] (Thit f0)) (!i) t (y - step t)
    rw [← lintegral_tsum (f := fun n t => kerW t * (Ttab^[n] (Thit f0)) (!i) t (y - step t))
      (fun n => (measurable_kerW.mul ((hm_hit n (!i)).comp
        (measurable_id.prodMk (measurable_const.sub measurable_step)))).aemeasurable)]
    refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
    rw [← 𝒬]
  have hF_eq : ∀ i s y, F_total f0 i s y = f0 i s y + Tfull (F_total f0) i s y := by
    intro i s y
    unfold F_total
    rw [ennreal_tsum_eq_zero_add]
    congr 1
    have hstep : ∀ n, (Tfull^[n + 1] f0) i s y =
        ∫⁻ t in Set.Ici (lo i s), kerW t * (Tfull^[n] f0) (!i) t (y - step t) := fun n => by
      rw [𝒠]; rfl
    simp_rw [hstep]
    change ∑' n : ℕ, ∫⁻ t in Set.Ici (lo i s), kerW t * (Tfull^[n] f0) (!i) t (y - step t) =
      ∫⁻ t in Set.Ici (lo i s), kerW t * ∑' n : ℕ, (Tfull^[n] f0) (!i) t (y - step t)
    rw [← lintegral_tsum (f := fun n t => kerW t * (Tfull^[n] f0) (!i) t (y - step t))
      (fun n => (measurable_kerW.mul ((hm_full n (!i)).comp
        (measurable_id.prodMk (measurable_const.sub measurable_step)))).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
    rw [← 𝒬]
  -- Step A: Show f0 + Tfull B = B everywhere!
  have hB_fp : ∀ i s y, f0 i s y + Tfull B i s y = B i s y := by
    intro i s y
    by_cases hA : i = true ∧ s ≤ 3
    · rcases hA with ⟨rfl, hs3⟩
      simp only [B, hs3, and_self, ↓reduceIte]
      rw [Tfull_true_le_three B hs3]
      congr 1
      have harg : ∀ t ∈ Set.Ici (2 : ℝ), kerW t * B false t (y - step t) =
          kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t)) +
          kerW t * ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal false t) := by
        intro t _; simp only [B, 𝒝, false_and, ↓reduceIte, mul_add]
      rw [setLIntegral_congr_fun measurableSet_Ici harg]
      have hm1 : Measurable (fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) :=
        measurable_kerW.mul (((hm_R false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))).add
          ((hm_H false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))
      rw [lintegral_add_left (f := fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) hm1]
      rw [hMuRec (S_ren P f0) hmS y]
      exact (S_ren_eq P hP0 hPsucc hf0 y).symm
    · have hout : i = false ∨ 3 < s := by
        cases i
        · exact Or.inl rfl
        · exact Or.inr (lt_of_not_ge fun h => hA ⟨rfl, h⟩)
      simp only [B, hA, ↓reduceIte]
      -- Split Tfull B into Thit B + Ttab B
      have hT_eq : Tfull B i s y =
          (if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * (f0 true t (y - step t) + S_ren P f0 (y - step t))) +
          ∫⁻ t in tabDom i s, kerW t * (R_tab f0 (!i) t (y - step t) + H_hit f0 (!i) t (y - step t) +
            ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal (!i) t)) := by
        cases i
        · rw [Tfull_split_false B s y]
          simp only [𝒝, ↓reduceIte, 𝒱]
          congr 1
          · unfold Thit; simp only [𝒝, ↓reduceIte]
            refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
            simp only [B, ht.2, and_self, ↓reduceIte]
          · unfold Ttab
            simp only [𝒱]
            refine setLIntegral_congr_fun (measurableSet_tabDom false s) fun t ht => ?_
            simp only [tabDom, 𝒝, ↓reduceIte, 𝒻] at ht
            have ht3 : ¬ t ≤ 3 := not_le.mpr (lt_of_le_of_lt (le_max_left 3 (s - 1)) ht)
            simp only [B, ht3, and_false, ↓reduceIte]
        · have hs3 : 3 < s := hout.resolve_left (by simp)
          rw [Tfull_true_gt_three B hs3]
          simp only [↓reduceIte, zero_add, 𝒵]
          unfold Ttab
          simp only [𝒵]
          refine setLIntegral_congr_fun (measurableSet_tabDom true s) fun t _ => ?_
          simp only [B, 𝒝, false_and, ↓reduceIte]
      rw [hT_eq]
      -- Split both integrals into their 2 and 3 pieces!
      have h1 : (if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * (f0 true t (y - step t) + S_ren P f0 (y - step t))) =
          Thit f0 i s y + (if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * S_ren P f0 (y - step t)) := by
        cases i
        · simp only [𝒝, ↓reduceIte, Thit]
          simp_rw [mul_add]
          exact lintegral_add_left (f := fun t => kerW t * f0 true t (y - step t))
            (measurable_kerW.mul ((hf0 true).comp (measurable_id.prodMk (measurable_const.sub measurable_step)))) _
        · simp [Thit]
      have h2 : (∫⁻ t in tabDom i s, kerW t * (R_tab f0 (!i) t (y - step t) + H_hit f0 (!i) t (y - step t) +
            ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal (!i) t))) =
          Ttab (R_tab f0) i s y + Ttab (H_hit f0) i s y +
          ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal (!i) t) := by
        simp_rw [mul_add]
        have hmR' : Measurable (fun t => kerW t * R_tab f0 (!i) t (y - step t)) :=
          measurable_kerW.mul ((hm_R (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step)))
        have hmH' : Measurable (fun t => kerW t * H_hit f0 (!i) t (y - step t)) :=
          measurable_kerW.mul ((hm_H (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step)))
        rw [lintegral_add_left (f := fun t => kerW t * R_tab f0 (!i) t (y - step t) + kerW t * H_hit f0 (!i) t (y - step t))
          (hmR'.add hmH'), lintegral_add_left (f := fun t => kerW t * R_tab f0 (!i) t (y - step t)) hmR']
        rfl
      rw [h1, h2]
      calc f0 i s y + ((Thit f0 i s y + (if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * S_ren P f0 (y - step t))) +
            (Ttab (R_tab f0) i s y + Ttab (H_hit f0) i s y +
              ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal (!i) t)))
          = (f0 i s y + Ttab (R_tab f0) i s y) + (Thit f0 i s y + Ttab (H_hit f0) i s y) +
            ((if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * S_ren P f0 (y - step t)) +
              ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal (!i) t)) := by abel
        _ = R_tab f0 i s y + H_hit f0 i s y + ∫⁻ x, S_ren P f0 (y - x) ∂(hitTotal i s) := by
            rw [← hR_eq, ← hH_eq, ← hHitRec (S_ren P f0) hmS i s y hout]
  -- Step B: F_total ≤ B everywhere (by 3-line induction on partial sums!)
  have hF_le_B : ∀ i s y, F_total f0 i s y ≤ B i s y := by
    have hpart : ∀ N i s y, (∑ n ∈ 𝒩 N, (Tfull^[n] f0) i s y) ≤ B i s y := by
      intro N
      induction N with
      | zero => intro i s y; simp
      | succ N ih =>
        intro i s y
        rw [𝓂]
        simp only [𝓇, id_eq]
        rw [add_comm]
        calc f0 i s y + ∑ k ∈ 𝒩 N, (Tfull^[k + 1] f0) i s y
            = f0 i s y + Tfull (fun b t z => ∑ k ∈ 𝒩 N, (Tfull^[k] f0) b t z) i s y := by
              congr 1
              have hstep : ∀ k, (Tfull^[k + 1] f0) i s y =
                  ∫⁻ t in Set.Ici (lo i s), kerW t * (Tfull^[k] f0) (!i) t (y - step t) := fun k => by
                rw [𝒠]; rfl
              simp_rw [hstep]
              change ∑ k ∈ 𝒩 N, ∫⁻ t in Set.Ici (lo i s), kerW t * (Tfull^[k] f0) (!i) t (y - step t) =
                ∫⁻ t in Set.Ici (lo i s), kerW t * ∑ k ∈ 𝒩 N, (Tfull^[k] f0) (!i) t (y - step t)
              rw [← lintegral_finsetSum (f := fun k t => kerW t * (Tfull^[k] f0) (!i) t (y - step t)) _
                (fun k _ => measurable_kerW.mul
                  ((hm_full k (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))]
              refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
              rw [𝓨]
          _ ≤ f0 i s y + Tfull B i s y := by gcongr; exact Tfull_mono ih i s y
          _ = B i s y := hB_fp i s y
    intro i s y
    unfold F_total
    rw [𝒾]
    exact iSup_le fun N => hpart N i s y
  -- Step C: Lower bound: S_ren ≤ G_tot and B ≤ F_total!
  have hG_A : ∀ s y, s ≤ 3 → F_total f0 true s y = f0 true s y + G_tot f0 y := by
    intro s y hs3
    rw [hF_eq, Tfull_true_le_three _ hs3]
    rfl
  have hLower_out : ∀ i s y, (i = false ∨ 3 < s) →
      R_tab f0 i s y + H_hit f0 i s y + ∫⁻ x, G_tot f0 (y - x) ∂(hitTotal i s) ≤ F_total f0 i s y := by
    have hpart : ∀ N i s y, (i = false ∨ 3 < s) →
        (∑ n ∈ 𝒩 N, (Ttab^[n] f0) i s y) +
        (∑ n ∈ 𝒩 N, (Ttab^[n] (Thit f0)) i s y) +
        (∑ n ∈ 𝒩 N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas n i s)) ≤ F_total f0 i s y := by
      intro N
      induction N with
      | zero => intro i s y _; simp
      | succ N ih =>
        intro i s y hout
        rw [𝓂, 𝓂, 𝓂]
        simp only [𝓇, id_eq]
        -- Combine step-0 terms and step-(k+1) terms via Tfull!
        have hstepR : (∑ k ∈ 𝒩 N, (Ttab^[k + 1] f0) i s y) =
            Ttab (fun b t z => ∑ k ∈ 𝒩 N, (Ttab^[k] f0) b t z) i s y := by
          have hs' : ∀ k, (Ttab^[k + 1] f0) i s y =
              ∫⁻ t in tabDom i s, kerW t * (Ttab^[k] f0) (!i) t (y - step t) := fun k => by
            rw [𝒠]; rfl
          simp_rw [hs']
          change ∑ k ∈ 𝒩 N, ∫⁻ t in tabDom i s, kerW t * (Ttab^[k] f0) (!i) t (y - step t) =
            ∫⁻ t in tabDom i s, kerW t * ∑ k ∈ 𝒩 N, (Ttab^[k] f0) (!i) t (y - step t)
          rw [← lintegral_finsetSum (f := fun k t => kerW t * (Ttab^[k] f0) (!i) t (y - step t)) _
            (fun k _ => measurable_kerW.mul
              ((hm_tab k (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))]
          refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => by rw [𝓨]
        have hstepH : (∑ k ∈ 𝒩 N, (Ttab^[k + 1] (Thit f0)) i s y) =
            Ttab (fun b t z => ∑ k ∈ 𝒩 N, (Ttab^[k] (Thit f0)) b t z) i s y := by
          have hs' : ∀ k, (Ttab^[k + 1] (Thit f0)) i s y =
              ∫⁻ t in tabDom i s, kerW t * (Ttab^[k] (Thit f0)) (!i) t (y - step t) := fun k => by
            rw [𝒠]; rfl
          simp_rw [hs']
          change ∑ k ∈ 𝒩 N, ∫⁻ t in tabDom i s, kerW t * (Ttab^[k] (Thit f0)) (!i) t (y - step t) =
            ∫⁻ t in tabDom i s, kerW t * ∑ k ∈ 𝒩 N, (Ttab^[k] (Thit f0)) (!i) t (y - step t)
          rw [← lintegral_finsetSum (f := fun k t => kerW t * (Ttab^[k] (Thit f0)) (!i) t (y - step t)) _
            (fun k _ => measurable_kerW.mul
              ((hm_hit k (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))]
          refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => by rw [𝓨]
        have hstepG : (∑ k ∈ 𝒩 N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas (k + 1) i s)) =
            ∫⁻ t in tabDom i s, kerW t * ∑ k ∈ 𝒩 N, ∫⁻ x, G_tot f0 (y - step t - x) ∂(hitMeas k (!i) t) := by
          have hs' : ∀ k, (∫⁻ x, G_tot f0 (y - x) ∂(hitMeas (k + 1) i s)) =
              ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, G_tot f0 (y - step t - x) ∂(hitMeas k (!i) t) := by
            intro k
            rw [lintegral_hitMeas_succ (g := fun x => G_tot f0 (y - x)) k i s (hm_G.comp (measurable_const_sub y))]
            refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
            congr 1; refine lintegral_congr fun x => ?_; congr 1; ring
          simp_rw [hs']
          rw [← lintegral_finsetSum (f := fun k t => kerW t * ∫⁻ x, G_tot f0 (y - step t - x) ∂(hitMeas k (!i) t))
            _ (fun k _ => measurable_kerW.mul (hm_int_hit (G_tot f0) hm_G k (!i) y))]
          refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => by rw [𝓨]
        have htab_le : (∑ k ∈ 𝒩 N, (Ttab^[k + 1] f0) i s y) +
            (∑ k ∈ 𝒩 N, (Ttab^[k + 1] (Thit f0)) i s y) +
            (∑ k ∈ 𝒩 N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas (k + 1) i s)) ≤
            Ttab (F_total f0) i s y := by
          rw [hstepR, hstepH, hstepG]
          change (∫⁻ t in tabDom i s, kerW t * ∑ k ∈ 𝒩 N, (Ttab^[k] f0) (!i) t (y - step t)) +
            (∫⁻ t in tabDom i s, kerW t * ∑ k ∈ 𝒩 N, (Ttab^[k] (Thit f0)) (!i) t (y - step t)) +
            (∫⁻ t in tabDom i s, kerW t * ∑ k ∈ 𝒩 N, ∫⁻ x, G_tot f0 (y - step t - x) ∂(hitMeas k (!i) t)) ≤
            ∫⁻ t in tabDom i s, kerW t * F_total f0 (!i) t (y - step t)
          have hm1 : Measurable (fun t => kerW t * ∑ k ∈ 𝒩 N, (Ttab^[k] f0) (!i) t (y - step t)) :=
            measurable_kerW.mul (𝓊 _ fun k _ =>
              (hm_tab k (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step)))
          have hm2 : Measurable (fun t => kerW t * ∑ k ∈ 𝒩 N, (Ttab^[k] (Thit f0)) (!i) t (y - step t)) :=
            measurable_kerW.mul (𝓊 _ fun k _ =>
              (hm_hit k (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step)))
          rw [← lintegral_add_left (f := fun t => kerW t * ∑ k ∈ 𝒩 N, (Ttab^[k] f0) (!i) t (y - step t)) hm1,
            ← lintegral_add_left (f := fun t => kerW t * (∑ k ∈ 𝒩 N, (Ttab^[k] f0) (!i) t (y - step t)) +
              kerW t * (∑ k ∈ 𝒩 N, (Ttab^[k] (Thit f0)) (!i) t (y - step t))) (hm1.add hm2)]
          refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
          rw [← mul_add, ← mul_add]
          gcongr
          apply ih (!i) t (y - step t)
          cases i
          · right; simp only [tabDom, 𝒝, ↓reduceIte, 𝒻, max_lt_iff] at ht; exact ht.1
          · left; rfl
        have hhit0 : Thit f0 i s y + (∫⁻ x, G_tot f0 (y - x) ∂(hitMeas 0 i s)) = Thit (F_total f0) i s y := by
          cases i
          · rw [lintegral_hitMeas_zero_false (g := fun x => G_tot f0 (y - x)) s (hm_G.comp (measurable_const_sub y))]
            unfold Thit; simp only [𝒝, ↓reduceIte]
            rw [← lintegral_add_left (f := fun t => kerW t * f0 true t (y - step t))
              (measurable_kerW.mul ((hf0 true).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))]
            refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
            rw [← mul_add, ← hG_A t (y - step t) ht.2]
          · simp [Thit, lintegral_hitMeas_zero_true]
        have hfull : f0 i s y + (Thit (F_total f0) i s y + Ttab (F_total f0) i s y) = F_total f0 i s y := by
          rw [hF_eq i s y]
          congr 1
          cases i
          · exact (Tfull_split_false (F_total f0) s y).symm
          · have hs3 : 3 < s := hout.resolve_left (by simp)
            simp [Thit, Tfull_true_gt_three _ hs3]
        calc (∑ k ∈ 𝒩 N, (Ttab^[k + 1] f0) i s y) + f0 i s y +
              ((∑ k ∈ 𝒩 N, (Ttab^[k + 1] (Thit f0)) i s y) + Thit f0 i s y) +
              ((∑ k ∈ 𝒩 N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas (k + 1) i s)) +
                ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas 0 i s))
            = f0 i s y + ((Thit f0 i s y + ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas 0 i s)) +
                ((∑ k ∈ 𝒩 N, (Ttab^[k + 1] f0) i s y) +
                 (∑ k ∈ 𝒩 N, (Ttab^[k + 1] (Thit f0)) i s y) +
                 (∑ k ∈ 𝒩 N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas (k + 1) i s)))) := by abel
          _ ≤ f0 i s y + (Thit (F_total f0) i s y + Ttab (F_total f0) i s y) := by
              rw [hhit0]; gcongr
          _ = F_total f0 i s y := hfull
    intro i s y hout
    unfold R_tab H_hit hitTotal
    rw [lintegral_sum_measure, 𝒾, 𝒾, 𝒾]
    rw [𝓷]
    refine iSup_le fun N3 => ?_
    rw [𝓶, 𝓶]
    refine iSup_le fun N1 => ?_
    rw [𝓷, 𝓶]
    refine iSup_le fun N2 => ?_
    let N := max N1 (max N2 N3)
    have hmono : ∀ (u : ℕ → ℝ≥0∞) {a b : ℕ}, a ≤ b → ∑ k ∈ 𝒩 a, u k ≤ ∑ k ∈ 𝒩 b, u k :=
      fun u _ _ hab => 𝔱 (𝔲 hab)
    calc (∑ k ∈ 𝒩 N1, (Ttab^[k] f0) i s y) +
          (∑ k ∈ 𝒩 N2, (Ttab^[k] (Thit f0)) i s y) +
          (∑ k ∈ 𝒩 N3, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas k i s))
        ≤ (∑ k ∈ 𝒩 N, (Ttab^[k] f0) i s y) +
          (∑ k ∈ 𝒩 N, (Ttab^[k] (Thit f0)) i s y) +
          (∑ k ∈ 𝒩 N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas k i s)) := by
          gcongr
          · exact le_max_left N1 (max N2 N3)
          · exact le_trans (le_max_left N2 N3) (le_max_right N1 (max N2 N3))
          · exact le_trans (le_max_right N2 N3) (le_max_right N1 (max N2 N3))
      _ ≤ F_total f0 i s y := hpart N i s y hout
  -- Integrate hLower_out over t ∈ Ici 2 to get H_cyc + G_tot * muRen ≤ G_tot
  have hG_super : ∀ y, H_cyc f0 y + ∫⁻ x, G_tot f0 (y - x) ∂muRen ≤ G_tot f0 y := by
    intro y
    rw [← hMuRec (G_tot f0) hm_G y]
    unfold H_cyc G_tot
    have hm1 : Measurable (fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) :=
      measurable_kerW.mul (((hm_R false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))).add
        ((hm_H false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))
    rw [← lintegral_add_left (f := fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) hm1]
    refine setLIntegral_mono' measurableSet_Ici fun t _ => ?_
    rw [← mul_add]
    gcongr
    exact hLower_out false t (y - step t) (Or.inl rfl)
  -- Hence S_ren ≤ G_tot
  have hS_le_G : ∀ y, S_ren P f0 y ≤ G_tot f0 y := by
    have hpart : ∀ N y, (∑ k ∈ 𝒩 N, ∫⁻ x, H_cyc f0 (y - x) ∂(P k)) ≤ G_tot f0 y := by
      intro N
      induction N with
      | zero => intro y; simp
      | succ N ih =>
        intro y
        rw [𝓂, add_comm, hP0,
          lintegral_dirac' (f := fun x => H_cyc f0 (y - x)) _
            ((measurable_H_cyc hf0).comp (measurable_const_sub y)), sub_zero]
        have hstep : (∑ k ∈ 𝒩 N, ∫⁻ x, H_cyc f0 (y - x) ∂(P (k + 1))) =
            ∫⁻ z, (∑ k ∈ 𝒩 N, ∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k)) ∂muRen := by
          have hmH := measurable_H_cyc hf0
          have hs' : ∀ k, (∫⁻ x, H_cyc f0 (y - x) ∂(P (k + 1))) =
              ∫⁻ z, (∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k)) ∂muRen := by
            intro k
            have : IsProbabilityMeasure (P k) := isProbabilityMeasure_P P hP0 hPsucc k
            rw [hPsucc k, Measure.lintegral_conv (f := fun x => H_cyc f0 (y - x)) (hmH.comp (measurable_const_sub y))]
            have hmeas2 : Measurable (𝒧 fun x z : ℝ => H_cyc f0 (y - (x + z))) :=
              hmH.comp (measurable_const.sub (measurable_fst.add measurable_snd))
            rw [lintegral_lintegral_swap hmeas2.aemeasurable]
            refine lintegral_congr fun z => lintegral_congr fun x => ?_; congr 1; ring
          simp_rw [hs']
          rw [← lintegral_finsetSum (f := fun k z => ∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k)) _ (fun k _ => by
            have : IsProbabilityMeasure (P k) := isProbabilityMeasure_P P hP0 hPsucc k
            exact Measurable.lintegral_prod_right' (ν := P k)
              (f := fun p : ℝ × ℝ => H_cyc f0 ((y - p.1) - p.2))
              (hmH.comp ((measurable_const.sub measurable_fst).sub measurable_snd)))]
        rw [hstep]
        calc H_cyc f0 y + ∫⁻ z, (∑ k ∈ 𝒩 N, ∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k)) ∂muRen
            ≤ H_cyc f0 y + ∫⁻ z, G_tot f0 (y - z) ∂muRen := by
              gcongr with z; exact ih (y - z)
          _ ≤ G_tot f0 y := hG_super y
    intro y
    unfold S_ren
    rw [𝒾]
    exact iSup_le fun N => hpart N y
  -- And G_tot ≤ S_ren from hF_le_B!
  have hG_le_S : ∀ y, G_tot f0 y ≤ S_ren P f0 y := by
    intro y
    have hA : F_total f0 true 2 y ≤ B true 2 y := hF_le_B true 2 y
    -- Actually directly integrate hF_le_B false t over Ici 2!
    unfold G_tot
    calc ∫⁻ t in Set.Ici (2 : ℝ), kerW t * F_total f0 false t (y - step t)
        ≤ ∫⁻ t in Set.Ici (2 : ℝ), kerW t * B false t (y - step t) :=
          setLIntegral_mono' measurableSet_Ici fun t _ => by gcongr; exact hF_le_B false t (y - step t)
      _ = H_cyc f0 y + ∫⁻ x, S_ren P f0 (y - x) ∂muRen := by
          have harg : ∀ t ∈ Set.Ici (2 : ℝ), kerW t * B false t (y - step t) =
              kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t)) +
              kerW t * ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal false t) := by
            intro t _; simp only [B, 𝒝, false_and, ↓reduceIte, mul_add]
          rw [setLIntegral_congr_fun measurableSet_Ici harg]
          have hm1 : Measurable (fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) :=
            measurable_kerW.mul (((hm_R false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))).add
              ((hm_H false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))
          rw [lintegral_add_left (f := fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) hm1]
          rw [hMuRec (S_ren P f0) hmS y]
          rfl
      _ = S_ren P f0 y := (S_ren_eq P hP0 hPsucc hf0 y).symm
  have hGS : ∀ y, G_tot f0 y = S_ren P f0 y := fun y => le_antisymm (hG_le_S y) (hS_le_G y)
  refine ⟨hGS, fun i s y hout => ?_⟩
  apply le_antisymm
  · have h := hF_le_B i s y
    have hnotA : ¬ (i = true ∧ s ≤ 3) := by
      rintro ⟨rfl, hs3⟩; rcases hout with h | h <;> [simp at h; linarith]
    simpa [B, hnotA] using h
  · have h := hLower_out i s y hout
    simpa [hGS] using h

/-! ### Section 4B: Smooth Compactly-Supported Test Functions & Limit via `hRen` -/

structure SmoothF0 where
  g : Bool → ℝ → ℝ → ℝ
  hcont : ∀ i, Continuous (fun p : ℝ × ℝ => g i p.1 p.2)
  hnn : ∀ i s y, 0 ≤ g i s y
  y_lo : ℝ
  y_hi : ℝ
  S_hi : ℝ
  B0 : ℝ
  hB0 : 0 ≤ B0
  hylo_le : y_lo ≤ y_hi
  hS_hi : 4 ≤ S_hi
  hbound : ∀ i s y, g i s y ≤ B0
  hsupp_y : ∀ i s y, y ∉ Set.Icc y_lo y_hi → g i s y = 0
  hsupp_s : ∀ i s y, S_hi < s → g i s y = 0

noncomputable def SmoothF0.f (sf : SmoothF0) (i : Bool) (s y : ℝ) : ℝ≥0∞ := 𝒜 (sf.g i s y)

noncomputable def SmoothF0.C0 (sf : SmoothF0) : ℝ≥0∞ := 𝒜 (4 * sf.B0 * (sf.S_hi / 3) ^ 3)

lemma SmoothF0.C0_ne_top (sf : SmoothF0) : sf.C0 ≠ ∞ := 𝒡

lemma SmoothF0.measurable_f (sf : SmoothF0) (i : Bool) :
    Measurable (𝒧 (sf.f i)) :=
  𝒨.comp (sf.hcont i).measurable

lemma SmoothF0.f_le_C0_lyapW (sf : SmoothF0) (i : Bool) (s y : ℝ)
    (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) :
    sf.f i s y ≤ sf.C0 * lyapW i s := by
  by_cases hS : sf.S_hi < s
  · unfold SmoothF0.f; rw [sf.hsupp_s i s y hS, 𝒰]; exact bot_le
  · push Not at hS
    have hB0 := sf.hB0
    have hShi := sf.hS_hi
    have h4 : (1 : ℝ) ≤ sf.S_hi / 3 := by linarith
    cases i
    · simp only [𝒝, ↓reduceIte] at hs
      unfold SmoothF0.f SmoothF0.C0 lyapW
      simp only [𝒝, ↓reduceIte]
      by_cases hs4 : s ≤ 4
      · simp only [hs4, ↓reduceIte, mul_one]
        apply 𝒣
        have h1 : (1 : ℝ) ≤ (sf.S_hi / 3) ^ 3 := one_le_pow₀ h4
        calc sf.g false s y ≤ sf.B0 := sf.hbound _ _ _
          _ ≤ 4 * sf.B0 * (sf.S_hi / 3) ^ 3 := by nlinarith
      · simp only [hs4, ↓reduceIte]
        rw [← 𝒦 (by positivity)]
        apply 𝒣
        have hs0 : 0 < s := by linarith
        have hrat : 1 ≤ (sf.S_hi / 3) * (4 / s) := by
          rw [mul_div_assoc', div_mul_eq_mul_div, one_le_div (by positivity)]
          nlinarith
        have hpow : (1 : ℝ) ≤ (sf.S_hi / 3) ^ 3 * (4 / s) ^ 3 := by
          rw [← mul_pow]; exact one_le_pow₀ hrat
        calc sf.g false s y ≤ sf.B0 := sf.hbound _ _ _
          _ ≤ 4 * sf.B0 * (sf.S_hi / 3) ^ 3 * (4 / s) ^ 3 := by nlinarith
    · simp only [↓reduceIte] at hs
      unfold SmoothF0.f SmoothF0.C0 lyapW
      simp only [hs, ↓reduceIte]
      rw [← 𝒦 (by positivity)]
      apply 𝒣
      have hs0 : 0 < s := by linarith
      have hrat : 1 ≤ (sf.S_hi / 3) * (3 / s) := by
        have : (sf.S_hi / 3) * (3 / s) = sf.S_hi / s := by field_simp
        rw [this, one_le_div hs0]; exact hS
      have hpow : (1 : ℝ) ≤ (sf.S_hi / 3) ^ 3 * (3 / s) ^ 3 := by
        rw [← mul_pow]; exact one_le_pow₀ hrat
      calc sf.g true s y ≤ sf.B0 := sf.hbound _ _ _
        _ ≤ 4 * sf.B0 * (sf.S_hi / 3) ^ 3 * (21 / 10 * (3 / s) ^ 3) := by nlinarith

lemma SmoothF0.Thit_le_C0_lyapW (sf : SmoothF0) (i : Bool) (s y : ℝ)
    (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) :
    Thit sf.f i s y ≤ sf.C0 * lyapW i s := by
  cases i
  · simp only [𝒝, ↓reduceIte] at hs
    unfold Thit
    simp only [𝒝, ↓reduceIte]
    by_cases hs4 : s ≤ 4
    · unfold SmoothF0.C0 lyapW
      simp only [𝒝, ↓reduceIte, hs4, mul_one]
      have hsub : Set.Icc (s - 1) 3 ⊆ Set.Icc (1 / 2 : ℝ) 3 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
      calc ∫⁻ t in Set.Icc (s - 1) 3, kerW t * sf.f true t (y - step t)
          ≤ ∫⁻ t in Set.Icc (s - 1) 3, kerW t * 𝒜 sf.B0 := by
            refine setLIntegral_mono' measurableSet_Icc fun t _ => ?_
            gcongr; exact 𝒣 (sf.hbound _ _ _)
        _ ≤ ∫⁻ t in Set.Icc (1 / 2 : ℝ) 3, kerW t * 𝒜 sf.B0 := lintegral_mono_set hsub
        _ = (∫⁻ t in Set.Icc (1 / 2 : ℝ) 3, kerW t) * 𝒜 sf.B0 :=
            lintegral_mul_const _ measurable_kerW
        _ = 𝒜 ((𝒢 6 + 5 / 3) * sf.B0) := by
            rw [lintegral_kerW_Icc (by norm_num) (by norm_num)]
            have h6 : (3 : ℝ) / (1 / 2) = 6 := by norm_num
            rw [h6, ← 𝒦 (by
              have : 0 ≤ 𝒢 6 := 𝓅 (by norm_num); linarith)]
            congr 1; ring
        _ ≤ 𝒜 (4 * sf.B0 * (sf.S_hi / 3) ^ 3) := by
            apply 𝒣
            have hlog6 : 𝒢 6 ≤ 2 := by
              -- log 6 ≤ (6/e^2)? Simpler: 6 < 2.7^2 = 7.29 < exp(2)!
              rw [𝕁 (by norm_num)]
              have he := 𝓴
              have h2 : 𝒞 2 = 𝒞 1 ^ 2 := by rw [← 𝓉]; norm_num
              rw [h2]; nlinarith
            have hB0 := sf.hB0
            have hShi := sf.hS_hi
            have hpow : (1 : ℝ) ≤ (sf.S_hi / 3) ^ 3 := one_le_pow₀ (by linarith)
            nlinarith
    · have hemp : Set.Icc (s - 1) 3 = ∅ := 𝓻 (by linarith)
      rw [hemp, Measure.restrict_empty, lintegral_zero_measure]; exact bot_le
  · simp [Thit]

lemma SmoothF0.Ttab_iter_le (sf : SmoothF0) {g0 : Bool → ℝ → ℝ → ℝ≥0∞}
    (hg0 : ∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → g0 i s y ≤ sf.C0 * lyapW i s)
    (n : ℕ) (i : Bool) (s y : ℝ) (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) :
    (Ttab^[n] g0) i s y ≤ sf.C0 * (𝒜 (19 / 20)) ^ n * lyapW i s := by
  induction n generalizing i s y with
  | zero => simpa using hg0 i s y hs
  | succ n ih =>
    rw [𝒠]
    have hc : sf.C0 * (𝒜 (19 / 20)) ^ n ≠ ∞ := 𝒳 sf.C0_ne_top (𝒹 𝒡)
    calc Ttab (Ttab^[n] g0) i s y
        ≤ Ktab (fun b t => (sf.C0 * (𝒜 (19 / 20)) ^ n) * lyapW b t) i s := by
          unfold Ttab Ktab
          refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
          gcongr
          apply ih (!i) t (y - step t)
          cases i
          · simp only [𝒱, ↓reduceIte]
            simp only [tabDom, 𝒝, ↓reduceIte, 𝒻, max_lt_iff] at ht
            exact ht.1
          · simp only [𝒵, 𝒝, ↓reduceIte]
            simp only [tabDom, ↓reduceIte, 𝒶] at ht
            simp only [↓reduceIte] at hs; linarith
      _ = sf.C0 * (𝒜 (19 / 20)) ^ n * Ktab lyapW i s := Ktab_const_mul hc _ _ _
      _ ≤ sf.C0 * (𝒜 (19 / 20)) ^ n * (𝒜 (19 / 20) * lyapW i s) := by
          gcongr
          cases i
          · -- Even for 3/2 ≤ s ≤ 2, tabDom false s = Ioi (max 3 (s - 1)) = Ioi 3 = tabDom false 2 and lyapW false s = 1 = lyapW false 2!
            by_cases hs2 : 2 ≤ s
            · exact Ktab_lyapW_le false s hs2
            · simp only [𝒝, ↓reduceIte] at hs
              have hEqK : Ktab lyapW false s = Ktab lyapW false 2 := by
                unfold Ktab tabDom
                simp only [𝒝, ↓reduceIte, 𝒱]
                rw [max_eq_left (by linarith), max_eq_left (by norm_num)]
              have hEqW : lyapW false s = lyapW false 2 := by
                unfold lyapW; simp [show s ≤ 4 by linarith, show (2 : ℝ) ≤ 4 by norm_num]
              rw [hEqK, hEqW]
              exact Ktab_lyapW_le false 2 (by norm_num)
          · exact Ktab_lyapW_le true s hs
      _ = sf.C0 * (𝒜 (19 / 20)) ^ (n + 1) * lyapW i s := by rw [pow_succ]; ring

lemma log_two_lt_one : 𝒢 2 < 1 := by
  rw [𝔂 (by norm_num)]
  have := 𝓴; linarith

lemma log_three_lt_two : 𝒢 3 < 2 := by
  rw [𝔂 (by norm_num)]
  have he := 𝓴
  have h2 : 𝒞 2 = 𝒞 1 ^ 2 := by rw [← 𝓉]; norm_num
  rw [h2]; nlinarith

lemma SmoothF0.Ttab_iter_eq_zero_of_lt (sf : SmoothF0) {g0 : Bool → ℝ → ℝ → ℝ≥0∞}
    (hlo : ∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → y < sf.y_lo → g0 i s y = 0)
    (n : ℕ) (i : Bool) (s y : ℝ) (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) (hy : y < sf.y_lo) :
    (Ttab^[n] g0) i s y = 0 := by
  induction n generalizing i s y with
  | zero => exact hlo i s y hs hy
  | succ n ih =>
    rw [𝒠]
    change ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t) = 0
    have h0 : ∀ t ∈ tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t) = 0 := by
      intro t ht
      have hdom' : if !i then 3 < t else (3 / 2 : ℝ) ≤ t := by
        cases i
        · simp only [𝒱, ↓reduceIte]
          simp only [tabDom, 𝒝, ↓reduceIte, 𝒻, max_lt_iff] at ht; exact ht.1
        · simp only [𝒵, 𝒝, ↓reduceIte]
          simp only [tabDom, ↓reduceIte, 𝒶] at ht
          simp only [↓reduceIte] at hs; linarith
      have ht0 : 0 < t := by
        cases i
        · simp only [𝒱, ↓reduceIte] at hdom'; linarith
        · simp only [𝒵, 𝒝, ↓reduceIte] at hdom'; linarith
      rw [ih (!i) t (y - step t) hdom' (by linarith [step_pos ht0]), mul_zero]
    rw [setLIntegral_congr_fun (measurableSet_tabDom i s) h0, lintegral_zero]

lemma SmoothF0.Ttab_iter_eq_zero_of_gt (sf : SmoothF0) {g0 : Bool → ℝ → ℝ → ℝ≥0∞} {c : ℝ}
    (hhi : ∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → sf.y_hi + c < y → g0 i s y = 0)
    (n : ℕ) (i : Bool) (s y : ℝ) (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s)
    (hy : sf.y_hi + c + (n : ℝ) < y) :
    (Ttab^[n] g0) i s y = 0 := by
  induction n generalizing i s y with
  | zero => exact hhi i s y hs (by simpa using hy)
  | succ n ih =>
    rw [𝒠]
    change ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t) = 0
    have h0 : ∀ t ∈ tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t) = 0 := by
      intro t ht
      have hdom' : if !i then 3 < t else (3 / 2 : ℝ) ≤ t := by
        cases i
        · simp only [𝒱, ↓reduceIte]
          simp only [tabDom, 𝒝, ↓reduceIte, 𝒻, max_lt_iff] at ht; exact ht.1
        · simp only [𝒵, 𝒝, ↓reduceIte]
          simp only [tabDom, ↓reduceIte, 𝒶] at ht
          simp only [↓reduceIte] at hs; linarith
      have ht1 : 1 ≤ t := by
        cases i
        · simp only [𝒱, ↓reduceIte] at hdom'; linarith
        · simp only [𝒵, 𝒝, ↓reduceIte] at hdom'; linarith
      have hst : step t ≤ 1 := (step_le_log_two ht1).trans log_two_lt_one.le
      rw [ih (!i) t (y - step t) hdom' (by push_cast at hy; linarith), mul_zero]
    rw [setLIntegral_congr_fun (measurableSet_tabDom i s) h0, lintegral_zero]

lemma SmoothF0.Thit_eq_zero_of_lt (sf : SmoothF0) (i : Bool) (s y : ℝ)
    (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) (hy : y < sf.y_lo) :
    Thit sf.f i s y = 0 := by
  cases i
  · unfold Thit; simp only [𝒝, ↓reduceIte]
    simp only [𝒝, ↓reduceIte] at hs
    have h0 : ∀ t ∈ Set.Icc (s - 1) 3, kerW t * sf.f true t (y - step t) = 0 := by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hnot : y - step t ∉ Set.Icc sf.y_lo sf.y_hi := fun h => by linarith [h.1, step_pos ht0]
      unfold SmoothF0.f; rw [sf.hsupp_y true t (y - step t) hnot, 𝒰, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Icc h0, lintegral_zero]
  · simp [Thit]

lemma SmoothF0.Thit_eq_zero_of_gt (sf : SmoothF0) (i : Bool) (s y : ℝ)
    (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) (hy : sf.y_hi + 2 < y) :
    Thit sf.f i s y = 0 := by
  cases i
  · unfold Thit; simp only [𝒝, ↓reduceIte]
    simp only [𝒝, ↓reduceIte] at hs
    have h0 : ∀ t ∈ Set.Icc (s - 1) 3, kerW t * sf.f true t (y - step t) = 0 := by
      intro t ht
      have ht12 : (1 / 2 : ℝ) ≤ t := by linarith [ht.1]
      have hst : step t ≤ 2 := by
        have h1 : 1 + 1 / t ≤ 3 := by
          have : 1 / t ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          linarith
        exact (𝓦 (by positivity) h1).trans log_three_lt_two.le
      have hnot : y - step t ∉ Set.Icc sf.y_lo sf.y_hi := fun h => by linarith [h.2]
      unfold SmoothF0.f; rw [sf.hsupp_y true t (y - step t) hnot, 𝒰, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Icc h0, lintegral_zero]
  · simp [Thit]

lemma ennreal_tsum_shift (f : ℕ → ℝ≥0∞) (N : ℕ) (h0 : ∀ n < N, f n = 0) :
    (∑' n : ℕ, f n) = ∑' k : ℕ, f (k + N) := by
  rw [𝒾, 𝒾]
  apply le_antisymm
  · refine iSup_le fun m => ?_
    by_cases hm : m ≤ N
    · rw [𝓲 (fun n hn => h0 n (lt_of_lt_of_le (𝓸.mp hn) hm))]; exact bot_le
    · push Not at hm
      have hsub : ∑ n ∈ 𝒩 m, f n = ∑ k ∈ 𝒩 (m - N), f (k + N) := by
        have hmk : m = N + (m - N) := by omega
        conv_lhs => rw [hmk]
        rw [𝔃, 𝓲 (fun n hn => h0 n (𝓸.mp hn)), zero_add]
        exact 𝓣 rfl fun k _ => by rw [add_comm]
      rw [hsub]
      exact le_iSup (fun r => ∑ k ∈ 𝒩 r, f (k + N)) (m - N)
  · refine iSup_le fun m => ?_
    have hsub : ∑ k ∈ 𝒩 m, f (k + N) = ∑ n ∈ 𝒩 (m + N), f n := by
      rw [show m + N = N + m by omega, 𝔃, 𝓲 (fun n hn => h0 n (𝓸.mp hn)), zero_add]
      exact 𝓣 rfl fun k _ => by rw [add_comm]
    rw [hsub]
    exact le_iSup (fun r => ∑ n ∈ 𝒩 r, f n) (m + N)

/-- Exponential tail bound for `R_tab + H_hit` uniformly in `s`! -/
lemma SmoothF0.R_tab_add_H_hit_le (sf : SmoothF0) (i : Bool) (s y : ℝ)
    (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) :
    R_tab sf.f i s y + H_hit sf.f i s y ≤ 𝒜 40 * sf.C0 * (𝒜 (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 3)⌋₊) * lyapW i s := by
  set N := ⌊max 0 (y - sf.y_hi - 3)⌋₊
  have htail : ∀ (g0 : Bool → ℝ → ℝ → ℝ≥0∞),
      (∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → g0 i s y ≤ sf.C0 * lyapW i s) →
      (∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → sf.y_hi + 2 < y → g0 i s y = 0) →
      (∑' n : ℕ, (Ttab^[n] g0) i s y) ≤ 𝒜 20 * sf.C0 * (𝒜 (19 / 20)) ^ N * lyapW i s := by
    intro g0 hg0 hhi
    have hsplit : (∑' n : ℕ, (Ttab^[n] g0) i s y) =
        ∑' k : ℕ, (Ttab^[k + N] g0) i s y := by
      refine ennreal_tsum_shift (fun n => (Ttab^[n] g0) i s y) N fun n hn => ?_
      apply sf.Ttab_iter_eq_zero_of_gt hhi n i s y hs
      have h1 : (n + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
      have hN : (N : ℝ) ≤ max 0 (y - sf.y_hi - 3) := Nat.floor_le (le_max_left _ _)
      have hpos : 0 < (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hmax : max 0 (y - sf.y_hi - 3) = y - sf.y_hi - 3 := by
        rcases le_total 0 (y - sf.y_hi - 3) with h | h
        · exact max_eq_right h
        · rw [max_eq_left h] at hN; linarith
      linarith
    rw [hsplit]
    calc ∑' k : ℕ, (Ttab^[k + N] g0) i s y
        ≤ ∑' k : ℕ, (sf.C0 * (𝒜 (19 / 20)) ^ N * lyapW i s) * (𝒜 (19 / 20)) ^ k := by
          refine 𝒽 fun k => ?_
          calc (Ttab^[k + N] g0) i s y
              ≤ sf.C0 * (𝒜 (19 / 20)) ^ (k + N) * lyapW i s :=
                sf.Ttab_iter_le hg0 (k + N) i s y hs
            _ = (sf.C0 * (𝒜 (19 / 20)) ^ N * lyapW i s) * (𝒜 (19 / 20)) ^ k := by
                rw [pow_add]; ring
      _ = (sf.C0 * (𝒜 (19 / 20)) ^ N * lyapW i s) * ∑' k : ℕ, (𝒜 (19 / 20)) ^ k := 𝒬
      _ = 𝒜 20 * sf.C0 * (𝒜 (19 / 20)) ^ N * lyapW i s := by
          rw [𝓥, ← 𝒴, ← 𝓭 _ (by norm_num)]
          have h1 : (1 : ℝ) - 19 / 20 = 1 / 20 := by norm_num
          rw [h1, ← 𝓠 (by norm_num)]
          have h20 : ((1 / 20 : ℝ)⁻¹) = 20 := by norm_num
          rw [h20]; ring
  have h1 := htail sf.f sf.f_le_C0_lyapW (fun i s y _ hy => by
    unfold SmoothF0.f; rw [sf.hsupp_y i s y (fun h => by linarith [h.2]), 𝒰])
  have h2 := htail (Thit sf.f) sf.Thit_le_C0_lyapW sf.Thit_eq_zero_of_gt
  calc R_tab sf.f i s y + H_hit sf.f i s y
      ≤ 𝒜 20 * sf.C0 * (𝒜 (19 / 20)) ^ N * lyapW i s + 𝒜 20 * sf.C0 * (𝒜 (19 / 20)) ^ N * lyapW i s := add_le_add h1 h2
    _ = (𝒜 20 + 𝒜 20) * sf.C0 * (𝒜 (19 / 20)) ^ N * lyapW i s := by ring
    _ = 𝒜 40 * sf.C0 * (𝒜 (19 / 20)) ^ N * lyapW i s := by
        rw [← 𝓑 (by norm_num) (by norm_num)]; norm_num

lemma SmoothF0.H_cyc_eq_zero_of_lt (sf : SmoothF0) {y : ℝ} (hy : y < sf.y_lo) :
    H_cyc sf.f y = 0 := by
  unfold H_cyc
  have h0 : ∀ t ∈ Set.Ici (2 : ℝ),
      kerW t * (R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t)) = 0 := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.out]
    have ht32 : (3 / 2 : ℝ) ≤ t := by linarith [ht.out]
    have hy' : y - step t < sf.y_lo := by linarith [step_pos ht0]
    have hR : R_tab sf.f false t (y - step t) = 0 := by
      unfold R_tab; refine 𝓧.mpr fun n =>
        sf.Ttab_iter_eq_zero_of_lt (fun i s z _ hz => by
          unfold SmoothF0.f; rw [sf.hsupp_y i s z (fun h => by linarith [h.1]), 𝒰])
          n false t (y - step t) ht32 hy'
    have hH : H_hit sf.f false t (y - step t) = 0 := by
      unfold H_hit; refine 𝓧.mpr fun n =>
        sf.Ttab_iter_eq_zero_of_lt sf.Thit_eq_zero_of_lt n false t (y - step t) ht32 hy'
    rw [hR, hH, add_zero, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ici h0, lintegral_zero]

lemma SmoothF0.H_cyc_le (sf : SmoothF0) (y : ℝ) :
    H_cyc sf.f y ≤ 𝒜 40 * sf.C0 * (𝒜 (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 4)⌋₊) * pairNu0 lyapW := by
  unfold H_cyc pairNu0
  have hc : 𝒜 40 * sf.C0 * (𝒜 (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 4)⌋₊) ≠ ∞ := 𝒳 (𝒳 𝒡 sf.C0_ne_top)
      (𝒹 𝒡)
  rw [← lintegral_const_mul' _ _ hc]
  refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
  have ht32 : (3 / 2 : ℝ) ≤ t := by linarith [ht.out]
  have hst : step t ≤ 1 := (step_le_log_two (by linarith [ht.out])).trans log_two_lt_one.le
  have hNle : ⌊max 0 (y - sf.y_hi - 4)⌋₊ ≤ ⌊max 0 ((y - step t) - sf.y_hi - 3)⌋₊ :=
    Nat.floor_mono (max_le_max_left 0 (by linarith))
  have hpow : (𝒜 (19 / 20)) ^ (⌊max 0 ((y - step t) - sf.y_hi - 3)⌋₊) ≤
      (𝒜 (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 4)⌋₊) :=
    pow_le_pow_of_le_one (bot_le) (by rw [← 𝒴]; exact 𝒣 (by norm_num)) hNle
  calc kerW t * (R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t))
      ≤ kerW t * (𝒜 40 * sf.C0 *
          (𝒜 (19 / 20)) ^ (⌊max 0 ((y - step t) - sf.y_hi - 3)⌋₊) * lyapW false t) := by
        gcongr; exact sf.R_tab_add_H_hit_le false t (y - step t) ht32
    _ ≤ kerW t * (𝒜 40 * sf.C0 *
          (𝒜 (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 4)⌋₊) * lyapW false t) := by gcongr
    _ = 𝒜 40 * sf.C0 * (𝒜 (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 4)⌋₊) *
          (kerW t * lyapW false t) := by ring

lemma SmoothF0.H_cyc_ne_top (sf : SmoothF0) (y : ℝ) : H_cyc sf.f y ≠ ∞ := by
  refine ne_of_lt (lt_of_le_of_lt (sf.H_cyc_le y) ?_)
  exact 𝒲
    (𝒲 (𝒲 𝒭 sf.C0_ne_top.lt_top)
      (𝒹 𝒡).lt_top)
    pairNu0_lyapW_lt_top

/-- Helper for proving continuity of `y ↦ (∫⁻ t in S, F y t).toReal` via dominated convergence. -/
lemma continuous_toReal_setLIntegral {S : Set ℝ} (hS : MeasurableSet S)
    {F : ℝ → ℝ → ℝ≥0∞} {bound : ℝ → ℝ≥0∞}
    (hb_meas : Measurable bound) (hb_int : ∫⁻ t in S, bound t < ∞)
    (hF_meas : ∀ y, Measurable (F y))
    (hF_le : ∀ y t, t ∈ S → F y t ≤ bound t)
    (hF_cont : ∀ t ∈ S, Continuous (fun y => (F y t).toReal)) :
    Continuous (fun y => (∫⁻ t in S, F y t).toReal) := by
  have hb_ae_ne_top : ∀ᵐ t ∂(volume.restrict S), bound t ≠ ∞ :=
    ae_lt_top hb_meas hb_int.ne |>.mono fun _ h => h.ne
  have hb_int_real : Integrable (fun t => (bound t).toReal) (volume.restrict S) :=
    integrable_toReal_of_lintegral_ne_top hb_meas.aemeasurable hb_int.ne
  have hEq : ∀ y, (∫⁻ t in S, F y t).toReal = ∫ t in S, (F y t).toReal := by
    intro y
    have hF_ae_ne_top : ∀ᵐ t ∂(volume.restrict S), F y t ≠ ∞ := by
      filter_upwards [ae_restrict_mem hS, hb_ae_ne_top] with t ht hbt
      exact ne_top_of_le_ne_top hbt (hF_le y t ht)
    have hF_int_real : Integrable (fun t => (F y t).toReal) (volume.restrict S) := by
      refine hb_int_real.mono' ((hF_meas y).ennreal_toReal.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hS, hb_ae_ne_top] with t ht hbt
      rw [𝓰 𝒷]
      exact 𝓩 hbt (hF_le y t ht)
    have hof : ∫⁻ t in S, F y t = 𝒜 (∫ t in S, (F y t).toReal) := by
      rw [ofReal_integral_eq_lintegral_ofReal hF_int_real (ae_of_all _ fun _ => 𝒷)]
      refine lintegral_congr_ae ?_
      filter_upwards [hF_ae_ne_top] with t ht
      exact (𝓀 ht).symm
    rw [hof, 𝒿 (integral_nonneg fun _ => 𝒷)]
  simp_rw [hEq]
  refine 𝔕 (bound := fun t => (bound t).toReal)
    (fun y => (hF_meas y).ennreal_toReal.aestronglyMeasurable)
    (fun y => ?_) hb_int_real ?_
  · filter_upwards [ae_restrict_mem hS, hb_ae_ne_top] with t ht hbt
    rw [𝓰 𝒷]
    exact 𝓩 hbt (hF_le y t ht)
  · filter_upwards [ae_restrict_mem hS] with t ht using hF_cont t ht

/-- Continuity of `y ↦ (H_cyc sf.f y).toReal`. -/
lemma SmoothF0.continuous_H_cyc_toReal (sf : SmoothF0) :
    Continuous (fun y : ℝ => (H_cyc sf.f y).toReal) := by
  have htab_cont : ∀ (g0 : Bool → ℝ → ℝ → ℝ≥0∞),
      (∀ i, Measurable (𝒧 (g0 i))) →
      (∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → g0 i s y ≤ sf.C0 * lyapW i s) →
      (∀ i s, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → Continuous (fun y => (g0 i s y).toReal)) →
      ∀ n i s, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) →
        Continuous (fun y => ((Ttab^[n] g0) i s y).toReal) := by
    intro g0 hg0_m hg0_le hg0_c n
    induction n with
    | zero => exact hg0_c
    | succ n ih =>
      intro i s hs
      have hEq : (fun y => ((Ttab^[n + 1] g0) i s y).toReal) =
          fun y => (∫⁻ t in tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t)).toReal := by
        ext y; rw [𝒠]; rfl
      rw [hEq]
      have hm_n : ∀ k b, Measurable (𝒧 ((Ttab^[k] g0) b)) := by
        intro k; induction k with
        | zero => exact hg0_m
        | succ k ihk => intro b; rw [𝒠]; exact measurable_Ttab ihk b
      have hc_ne : sf.C0 * (𝒜 (19 / 20)) ^ n ≠ ∞ := 𝒳 sf.C0_ne_top (𝒹 𝒡)
      have hb_int : ∫⁻ t in tabDom i s, kerW t * (sf.C0 * (𝒜 (19 / 20)) ^ n * lyapW (!i) t) < ∞ := by
        have h1 : (∫⁻ t in tabDom i s, kerW t * (sf.C0 * (𝒜 (19 / 20)) ^ n * lyapW (!i) t)) =
            sf.C0 * (𝒜 (19 / 20)) ^ n * Ktab lyapW i s := by
          exact Ktab_const_mul hc_ne lyapW i s
        rw [h1]
        have hW_ne : lyapW i s ≠ ∞ := by
          cases i <;> unfold lyapW <;> split_ifs <;> simp
        refine 𝒲 hc_ne.lt_top ?_
        cases i
        · by_cases hs2 : 2 ≤ s
          · exact lt_of_le_of_lt (Ktab_lyapW_le false s hs2) (𝒲 𝒭 hW_ne.lt_top)
          · simp only [𝒝, ↓reduceIte] at hs
            have hEqK : Ktab lyapW false s = Ktab lyapW false 2 := by
              unfold Ktab tabDom; simp only [𝒝, ↓reduceIte, 𝒱]
              rw [max_eq_left (by linarith), max_eq_left (by norm_num)]
            rw [hEqK]
            exact lt_of_le_of_lt (Ktab_lyapW_le false 2 (by norm_num))
              (𝒲 𝒭 (by unfold lyapW; norm_num))
        · exact lt_of_le_of_lt (Ktab_lyapW_le true s hs) (𝒲 𝒭 hW_ne.lt_top)
      refine continuous_toReal_setLIntegral (measurableSet_tabDom i s)
        (measurable_kerW.mul (measurable_const.mul (measurable_lyapW (!i)))) hb_int
        (fun y => measurable_kerW.mul ((hm_n n (!i)).comp
          (measurable_id.prodMk (measurable_const.sub measurable_step))))
        (fun y t ht => mul_le_mul' le_rfl (by
          apply sf.Ttab_iter_le hg0_le n (!i) t (y - step t)
          cases i
          · simp only [𝒱, ↓reduceIte]
            simp only [tabDom, 𝒝, ↓reduceIte, 𝒻, max_lt_iff] at ht; exact ht.1
          · simp only [𝒵, 𝒝, ↓reduceIte]
            simp only [tabDom, ↓reduceIte, 𝒶] at ht
            simp only [↓reduceIte] at hs; linarith))
        (fun t ht => by
          have hdom' : if !i then 3 < t else (3 / 2 : ℝ) ≤ t := by
            cases i
            · simp only [𝒱, ↓reduceIte]
              simp only [tabDom, 𝒝, ↓reduceIte, 𝒻, max_lt_iff] at ht; exact ht.1
            · simp only [𝒵, 𝒝, ↓reduceIte]
              simp only [tabDom, ↓reduceIte, 𝒶] at ht
              simp only [↓reduceIte] at hs; linarith
          have hmul : (fun y => (kerW t * (Ttab^[n] g0) (!i) t (y - step t)).toReal) =
              fun y => (kerW t).toReal * ((Ttab^[n] g0) (!i) t (y - step t)).toReal := by
            ext y; exact 𝓌
          rw [hmul]
          exact continuous_const.mul ((ih (!i) t hdom').comp (continuous_id.sub continuous_const)))
  -- Continuity of Thit sf.f
  have hThit_cont : ∀ i s, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) →
      Continuous (fun y => (Thit sf.f i s y).toReal) := by
    intro i s hs
    cases i
    · simp only [𝒝, ↓reduceIte] at hs
      have hEq : (fun y => (Thit sf.f false s y).toReal) =
          fun y => (∫⁻ t in Set.Icc (s - 1) 3, kerW t * sf.f true t (y - step t)).toReal := rfl
      rw [hEq]
      have hb_int : ∫⁻ t in Set.Icc (s - 1) 3, kerW t * 𝒜 sf.B0 < ∞ := by
        rw [lintegral_mul_const _ measurable_kerW]
        refine 𝒲 ?_ 𝒭
        have hsub : Set.Icc (s - 1) 3 ⊆ Set.Icc (1 / 2 : ℝ) 3 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
        refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
        rw [lintegral_kerW_Icc (by norm_num) (by norm_num)]; exact 𝒭
      refine continuous_toReal_setLIntegral measurableSet_Icc
        (measurable_kerW.mul measurable_const) hb_int
        (fun y => measurable_kerW.mul ((sf.measurable_f true).comp
          (measurable_id.prodMk (measurable_const.sub measurable_step))))
        (fun y t _ => mul_le_mul' le_rfl (𝒣 (sf.hbound _ _ _)))
        (fun t _ => by
          have hmul : (fun y => (kerW t * sf.f true t (y - step t)).toReal) =
              fun y => (kerW t).toReal * sf.g true t (y - step t) := by
            ext y; rw [𝓌]; unfold SmoothF0.f; rw [𝒿 (sf.hnn _ _ _)]
          rw [hmul]
          exact continuous_const.mul ((sf.hcont true).comp
            (continuous_const.prodMk (continuous_id.sub continuous_const))))
    · simp [Thit]; exact continuous_const
  -- Continuity of R_tab + H_hit via Weierstrass M-test (`continuous_tsum`)!
  have hsum_cont : ∀ (g0 : Bool → ℝ → ℝ → ℝ≥0∞),
      (∀ i, Measurable (𝒧 (g0 i))) →
      (∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → g0 i s y ≤ sf.C0 * lyapW i s) →
      (∀ i s, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → Continuous (fun y => (g0 i s y).toReal)) →
      ∀ s, (2 : ℝ) ≤ s → Continuous (fun y => (∑' n : ℕ, (Ttab^[n] g0) false s y).toReal) := by
    intro g0 hg0_m hg0_le hg0_c s hs
    have hs32 : (3 / 2 : ℝ) ≤ s := by linarith
    have hW_ne : lyapW false s ≠ ∞ := by unfold lyapW; split_ifs <;> simp
    have htoReal : ∀ y, (∑' n : ℕ, (Ttab^[n] g0) false s y).toReal =
        ∑' n : ℕ, ((Ttab^[n] g0) false s y).toReal := by
      intro y
      refine 𝔙 fun n => ?_
      refine ne_of_lt (lt_of_le_of_lt (sf.Ttab_iter_le hg0_le n false s y hs32) ?_)
      exact 𝒲 (𝒲 sf.C0_ne_top.lt_top
        (𝒹 𝒡).lt_top) hW_ne.lt_top
    simp_rw [htoReal]
    refine continuous_tsum (u := fun n => (sf.C0.toReal * (lyapW false s).toReal) * (19 / 20 : ℝ) ^ n)
      (fun n => htab_cont g0 hg0_m hg0_le hg0_c n false s hs32)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      (fun n y => ?_)
    rw [𝓰 𝒷]
    have hfin : sf.C0 * (𝒜 (19 / 20)) ^ n * lyapW false s ≠ ∞ := 𝒳 (𝒳 sf.C0_ne_top (𝒹 𝒡)) hW_ne
    have hle := 𝓩 hfin (sf.Ttab_iter_le hg0_le n false s y hs32)
    rw [𝓌, 𝓌, 𝔛, 𝒿 (by norm_num)] at hle
    linarith
  have hR_cont : ∀ t ∈ Set.Ici (2 : ℝ), Continuous (fun y => (R_tab sf.f false t y).toReal) :=
    fun t ht => hsum_cont sf.f sf.measurable_f sf.f_le_C0_lyapW (fun i s _ => by
      have : (fun y => (sf.f i s y).toReal) = fun y => sf.g i s y := by
        ext y; exact 𝒿 (sf.hnn _ _ _)
      rw [this]
      exact (sf.hcont i).comp (continuous_const.prodMk continuous_id)) t ht
  have hH_cont : ∀ t ∈ Set.Ici (2 : ℝ), Continuous (fun y => (H_hit sf.f false t y).toReal) :=
    fun t ht => hsum_cont (Thit sf.f) (measurable_Thit sf.measurable_f) sf.Thit_le_C0_lyapW hThit_cont t ht
  -- Finally integrate over t ∈ Ici 2!
  unfold H_cyc
  have hb_int : ∫⁻ t in Set.Ici (2 : ℝ), kerW t * (𝒜 40 * sf.C0 * lyapW false t) < ∞ := by
    have hc : 𝒜 40 * sf.C0 ≠ ∞ := 𝒳 𝒡 sf.C0_ne_top
    have h1 : (∫⁻ t in Set.Ici (2 : ℝ), kerW t * (𝒜 40 * sf.C0 * lyapW false t)) = 𝒜 40 * sf.C0 * pairNu0 lyapW := by
      unfold pairNu0
      rw [← lintegral_const_mul' _ _ hc]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => by ring
    rw [h1]
    exact 𝒲 hc.lt_top pairNu0_lyapW_lt_top
  have hm_tab : ∀ n i, Measurable (𝒧 ((Ttab^[n] sf.f) i)) := by
    intro n; induction n with
    | zero => exact sf.measurable_f
    | succ n ih => intro i; rw [𝒠]; exact measurable_Ttab ih i
  have hm_hit : ∀ n i, Measurable (𝒧 ((Ttab^[n] (Thit sf.f)) i)) := by
    intro n; induction n with
    | zero => exact measurable_Thit sf.measurable_f
    | succ n ih => intro i; rw [𝒠]; exact measurable_Ttab ih i
  have hm_R : Measurable (𝒧 (R_tab sf.f false)) := Measurable.tsum fun n => hm_tab n false
  have hm_H : Measurable (𝒧 (H_hit sf.f false)) := Measurable.tsum fun n => hm_hit n false
  refine continuous_toReal_setLIntegral measurableSet_Ici
    (measurable_kerW.mul (measurable_const.mul (measurable_lyapW false))) hb_int
    (fun y => measurable_kerW.mul (((hm_R.comp (measurable_id.prodMk (measurable_const.sub measurable_step))).add
      (hm_H.comp (measurable_id.prodMk (measurable_const.sub measurable_step))))))
    (fun y t ht => mul_le_mul' le_rfl (by
      have ht32 : (3 / 2 : ℝ) ≤ t := by linarith [ht.out]
      have h1 := sf.R_tab_add_H_hit_le false t (y - step t) ht32
      have hpow : (𝒜 (19 / 20)) ^ (⌊max 0 (y - step t - sf.y_hi - 3)⌋₊) ≤ 1 :=
        pow_le_one₀ bot_le (by rw [← 𝒴]; exact 𝒣 (by norm_num))
      calc R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t)
          ≤ 𝒜 40 * sf.C0 * (𝒜 (19 / 20)) ^ (⌊max 0 (y - step t - sf.y_hi - 3)⌋₊) * lyapW false t := h1
        _ ≤ 𝒜 40 * sf.C0 * 1 * lyapW false t := by gcongr
        _ = 𝒜 40 * sf.C0 * lyapW false t := by rw [mul_one]))
    (fun t ht => by
      have ht32 : (3 / 2 : ℝ) ≤ t := by linarith [ht.out]
      have hW_ne : lyapW false t ≠ ∞ := by unfold lyapW; split_ifs <;> simp
      have hfinR : ∀ z, R_tab sf.f false t z ≠ ∞ := fun z => ne_of_lt (lt_of_le_of_lt
        (le_trans le_self_add (sf.R_tab_add_H_hit_le false t z ht32))
        (𝒲 (𝒲 (𝒲 𝒭 sf.C0_ne_top.lt_top)
          (𝒹 𝒡).lt_top) hW_ne.lt_top))
      have hfinH : ∀ z, H_hit sf.f false t z ≠ ∞ := fun z => ne_of_lt (lt_of_le_of_lt
        (le_trans le_add_self (sf.R_tab_add_H_hit_le false t z ht32))
        (𝒲 (𝒲 (𝒲 𝒭 sf.C0_ne_top.lt_top)
          (𝒹 𝒡).lt_top) hW_ne.lt_top))
      have hEq : (fun y => (kerW t * (R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t))).toReal) =
          fun y => (kerW t).toReal * ((R_tab sf.f false t (y - step t)).toReal + (H_hit sf.f false t (y - step t)).toReal) := by
        ext y; rw [𝓌, 𝔝 (hfinR _) (hfinH _)]
      rw [hEq]
      exact continuous_const.mul
        (((hR_cont t ht).comp (continuous_id.sub continuous_const)).add
         ((hH_cont t ht).comp (continuous_id.sub continuous_const))))

/-- Direct Riemann Integrability (`∑' k : ℤ, ⨆ x ∈ [k, k+1], ‖(H_cyc sf.f x).toReal‖ₑ ≠ ∞`). -/
lemma SmoothF0.H_cyc_dri (sf : SmoothF0) :
    (∑' k : ℤ, ⨆ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖(H_cyc sf.f x).toReal‖ₑ) ≠ ∞ := by
  let M_const : ℝ≥0∞ := 𝒜 40 * sf.C0 * pairNu0 lyapW
  have hM_lt : M_const < ∞ := 𝒲 (𝒲 𝒭 sf.C0_ne_top.lt_top) pairNu0_lyapW_lt_top
  let k0 : ℤ := ⌊sf.y_lo⌋ - 2
  let k1 : ℤ := ⌈sf.y_hi + 4⌉
  have hterm : ∀ k : ℤ,
      (⨆ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖(H_cyc sf.f x).toReal‖ₑ) ≤
        if k < k0 then 0
        else if k ≤ k1 then M_const
        else M_const * (𝒜 (19 / 20)) ^ (k - k1).toNat := by
    intro k
    refine iSup_le fun x => iSup_le fun hx => ?_
    rw [𝓙 𝒷, 𝓀 (sf.H_cyc_ne_top x)]
    split_ifs with hlt hle
    · have hx_lt : x < sf.y_lo := by
        have h1 : (k : ℝ) + 1 ≤ (⌊sf.y_lo⌋ : ℝ) - 1 := by
          exact_mod_cast (show k + 1 ≤ ⌊sf.y_lo⌋ - 1 by omega)
        have h2 : (⌊sf.y_lo⌋ : ℝ) ≤ sf.y_lo := 𝔄 sf.y_lo
        linarith [hx.2]
      rw [sf.H_cyc_eq_zero_of_lt hx_lt]
    · calc H_cyc sf.f x
          ≤ 𝒜 40 * sf.C0 * (𝒜 (19 / 20)) ^ (⌊max 0 (x - sf.y_hi - 4)⌋₊) * pairNu0 lyapW :=
            sf.H_cyc_le x
        _ ≤ 𝒜 40 * sf.C0 * 1 * pairNu0 lyapW := by
            gcongr
            exact pow_le_one₀ bot_le (by rw [← 𝒴]; exact 𝒣 (by norm_num))
        _ = M_const := by simp [M_const]
    · push Not at hle
      have hN : (k - k1).toNat ≤ ⌊max 0 (x - sf.y_hi - 4)⌋₊ := by
        rw [Nat.le_floor_iff (le_max_left _ _)]
        refine le_trans ?_ (le_max_right 0 _)
        have hk1 : sf.y_hi + 4 ≤ (k1 : ℝ) := Int.le_ceil _
        have hdiff : ((k - k1).toNat : ℝ) = (k : ℝ) - (k1 : ℝ) := by
          have hnn : (0 : ℤ) ≤ k - k1 := by omega
          have := Int.toNat_of_nonneg hnn
          exact_mod_cast (by omega : ((k - k1).toNat : ℤ) = k - k1)
        linarith [hx.1]
      have h19 : 𝒜 (19 / 20) ≤ 1 := by
        rw [← 𝒴]; exact 𝒣 (by norm_num)
      calc H_cyc sf.f x
          ≤ 𝒜 40 * sf.C0 * (𝒜 (19 / 20)) ^ (⌊max 0 (x - sf.y_hi - 4)⌋₊) * pairNu0 lyapW :=
            sf.H_cyc_le x
        _ ≤ 𝒜 40 * sf.C0 * (𝒜 (19 / 20)) ^ (k - k1).toNat * pairNu0 lyapW :=
            mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_of_le_one bot_le h19 hN)) le_rfl
        _ = M_const * (𝒜 (19 / 20)) ^ (k - k1).toNat := by simp only [M_const]; ring
  refine ne_of_lt (lt_of_le_of_lt (𝒽 hterm) ?_)
  let Fset : Finset ℤ := 𝔳 k0 k1
  have hsplit : (∑' k : ℤ, if k < k0 then (0 : ℝ≥0∞) else if k ≤ k1 then M_const
      else M_const * (𝒜 (19 / 20)) ^ (k - k1).toNat) ≤
      (∑' k : ℤ, if k ∈ Fset then M_const else 0) +
      (∑' k : ℤ, if k1 < k then M_const * (𝒜 (19 / 20)) ^ (k - k1).toNat else 0) := by
    rw [← 𝓵]
    refine 𝒽 fun k => ?_
    by_cases h1 : k < k0
    · simp [h1]
    · by_cases h2 : k ≤ k1
      · have hmem : k ∈ Fset := 𝔋.mpr ⟨not_lt.mp h1, h2⟩
        simp [h1, h2, hmem, not_lt.mpr h2]
      · have hgt : k1 < k := lt_of_not_ge h2
        have hnot : k ∉ Fset := fun hm => h2 (𝔋.mp hm).2
        simp [h1, h2, hgt, hnot]
  refine lt_of_le_of_lt hsplit (𝓯.mpr ⟨?_, ?_⟩)
  · rw [tsum_eq_sum (s := Fset) (fun k hk => by simp [hk])]
    exact 𝔢.mpr fun k hk => by simp [hk, hM_lt]
  · let e : ℕ ↪ ℤ := ⟨fun n => k1 + 1 + (n : ℤ), fun a b hab => by dsimp only at hab; omega⟩
    have hle_nat : (∑' k : ℤ, if k1 < k then M_const * (𝒜 (19 / 20)) ^ (k - k1).toNat else 0) ≤
        ∑' n : ℕ, M_const * (𝒜 (19 / 20)) ^ (n + 1) := by
      have heq : (∑' n : ℕ, M_const * (𝒜 (19 / 20)) ^ (n + 1)) =
          ∑' k : ℤ, if k1 < k then M_const * (𝒜 (19 / 20)) ^ (k - k1).toNat else 0 := by
        symm
        refine tsum_eq_tsum_of_ne_zero_bij (fun ⟨n, _⟩ => e n) ?_ ?_ ?_
        · rintro ⟨a, _⟩ ⟨b, _⟩ hab; ext; exact e.injective hab
        · intro k hk
          simp only [𝔀, ne_eq] at hk
          have hgt : k1 < k := by by_contra h; simp [h] at hk
          refine ⟨⟨(k - k1 - 1).toNat, ?_⟩, ?_⟩
          · simp only [𝔀, ne_eq]
            have hEqk : (k - k1 - 1).toNat + 1 = (k - k1).toNat := by omega
            rw [if_pos hgt] at hk
            rwa [hEqk]
          · change k1 + 1 + ((k - k1 - 1).toNat : ℤ) = k; omega
        · rintro ⟨n, _⟩
          have hgt : k1 < e n := by change k1 < k1 + 1 + (n : ℤ); omega
          have hsub : (e n - k1).toNat = n + 1 := by change (k1 + 1 + (n : ℤ) - k1).toNat = n + 1; omega
          simp [hgt, hsub]
      rw [heq]
    refine lt_of_le_of_lt hle_nat ?_
    rw [𝒬]
    refine 𝒲 hM_lt ?_
    calc ∑' n : ℕ, (𝒜 (19 / 20)) ^ (n + 1)
        ≤ ∑' n : ℕ, (𝒜 (19 / 20)) ^ n := 𝒽 fun n => pow_le_pow_of_le_one bot_le
            (by rw [← 𝒴]; exact 𝒣 (by norm_num)) (Nat.le_succ n)
      _ < ∞ := by
          rw [𝓥, ← 𝒴, ← 𝓭 _ (by norm_num)]
          have h1 : (1 : ℝ) - 19 / 20 = 1 / 20 := by norm_num
          rw [h1, ← 𝓠 (by norm_num)]
          exact 𝒭

/-- Exact `lintegral` of `H_cyc sf.f` over `ℝ`: equals `(3 / 4) * pairPsi (fun i s => ∫⁻ y, sf.f i s y)`. -/
lemma SmoothF0.lintegral_H_cyc (sf : SmoothF0) :
    (∫⁻ y, H_cyc sf.f y) = 𝒜 (3 / 4) * pairPsi (fun i s => ∫⁻ y, sf.f i s y) := by
  have hm_tab : ∀ n i, Measurable (𝒧 ((Ttab^[n] sf.f) i)) := by
    intro n; induction n with
    | zero => exact sf.measurable_f
    | succ n ih => intro i; rw [𝒠]; exact measurable_Ttab ih i
  have hm_hit : ∀ n i, Measurable (𝒧 ((Ttab^[n] (Thit sf.f)) i)) := by
    intro n; induction n with
    | zero => exact measurable_Thit sf.measurable_f
    | succ n ih => intro i; rw [𝒠]; exact measurable_Ttab ih i
  -- Step 1: ∫⁻ y, (Ttab^[n] g0) i s y = (Ktab^[n] (fun b t => ∫⁻ y, g0 b t y)) i s
  have hTtab_int : ∀ (g0 : Bool → ℝ → ℝ → ℝ≥0∞), (∀ i, Measurable (𝒧 (g0 i))) →
      ∀ n i s, (∫⁻ y, (Ttab^[n] g0) i s y) = (Ktab^[n] (fun b t => ∫⁻ y, g0 b t y)) i s := by
    intro g0 hg0 n
    have hm_n : ∀ k b, Measurable (𝒧 ((Ttab^[k] g0) b)) := by
      intro k; induction k with
      | zero => exact hg0
      | succ k ihk => intro b; rw [𝒠]; exact measurable_Ttab ihk b
    induction n with
    | zero => intro i s; rfl
    | succ n ih =>
      intro i s
      rw [𝒠, 𝒠]
      change (∫⁻ y, ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t)) =
        ∫⁻ t in tabDom i s, kerW t * (Ktab^[n] (fun b t => ∫⁻ y, g0 b t y)) (!i) t
      have hmeas2 : Measurable (𝒧 fun y t : ℝ => kerW t * (Ttab^[n] g0) (!i) t (y - step t)) :=
        (measurable_kerW.comp measurable_snd).mul
          ((hm_n n (!i)).comp (measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd))))
      rw [lintegral_lintegral_swap hmeas2.aemeasurable]
      refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
      rw [lintegral_const_mul' _ _ (kerW_ne_top t), lintegral_sub_right_eq_self (f := (Ttab^[n] g0) (!i) t) (step t), ih]
  -- Step 2: ∫⁻ y, Thit sf.f i s y = Khit (fun b t => ∫⁻ y, sf.f b t y) i s
  have hThit_int : ∀ i s, (∫⁻ y, Thit sf.f i s y) = Khit (fun b t => ∫⁻ y, sf.f b t y) i s := by
    intro i s
    cases i
    · unfold Thit Khit; simp only [𝒝, ↓reduceIte]
      have hmeas2 : Measurable (𝒧 fun y t : ℝ => kerW t * sf.f true t (y - step t)) :=
        (measurable_kerW.comp measurable_snd).mul
          ((sf.measurable_f true).comp (measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd))))
      rw [lintegral_lintegral_swap hmeas2.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      rw [lintegral_const_mul' _ _ (kerW_ne_top t), lintegral_sub_right_eq_self (f := sf.f true t) (step t)]
    · simp [Thit, Khit]
  -- Step 3: Swap ∫⁻ y and H_cyc
  have hm_R : Measurable (𝒧 (R_tab sf.f false)) := Measurable.tsum fun n => hm_tab n false
  have hm_H : Measurable (𝒧 (H_hit sf.f false)) := Measurable.tsum fun n => hm_hit n false
  have hmeas_cyc : Measurable (𝒧 fun y t : ℝ =>
      kerW t * (R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t))) :=
    (measurable_kerW.comp measurable_snd).mul
      (((hm_R.comp (measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd)))).add
        (hm_H.comp (measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd))))))
  unfold H_cyc
  rw [lintegral_lintegral_swap hmeas_cyc.aemeasurable]
  have hslice : ∀ t ∈ Set.Ici (2 : ℝ),
      (∫⁻ y, kerW t * (R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t))) =
        kerW t * (∑' n, (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t) +
        kerW t * (∑' n, (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t) := by
    intro t _
    rw [lintegral_const_mul' _ _ (kerW_ne_top t)]
    rw [lintegral_add_left (f := fun y => R_tab sf.f false t (y - step t))
      (hm_R.comp (measurable_const.prodMk (measurable_id.sub measurable_const)))]
    rw [lintegral_sub_right_eq_self (f := R_tab sf.f false t) (step t),
      lintegral_sub_right_eq_self (f := H_hit sf.f false t) (step t), mul_add]
    congr 2
    · unfold R_tab
      rw [lintegral_tsum (f := fun n y => (Ttab^[n] sf.f) false t y)
        (fun n => ((hm_tab n false).comp (measurable_const.prodMk measurable_id)).aemeasurable)]
      exact tsum_congr fun n => hTtab_int sf.f sf.measurable_f n false t
    · unfold H_hit
      rw [lintegral_tsum (f := fun n y => (Ttab^[n] (Thit sf.f)) false t y)
        (fun n => ((hm_hit n false).comp (measurable_const.prodMk measurable_id)).aemeasurable)]
      refine tsum_congr fun n => ?_
      rw [hTtab_int (Thit sf.f) (measurable_Thit sf.measurable_f) n false t]
      have hfn : (fun b s => ∫⁻ y, Thit sf.f b s y) = Khit (fun b s => ∫⁻ y, sf.f b s y) := by
        ext b s; exact hThit_int b s
      rw [hfn]
  rw [setLIntegral_congr_fun measurableSet_Ici hslice]
  have hm_int_f : ∀ i, Measurable (fun s => ∫⁻ y, sf.f i s y) := fun i =>
    Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ)) (sf.measurable_f i)
  have hm_Khit_f : ∀ i, Measurable (Khit (fun b s => ∫⁻ y, sf.f b s y) i) := fun i => by
    have : Khit (fun b s => ∫⁻ y, sf.f b s y) i = fun s => ∫⁻ y, Thit sf.f i s y := by
      ext s; exact (hThit_int i s).symm
    rw [this]
    exact Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ)) (measurable_Thit sf.measurable_f i)
  have hmi1 : ∀ n b, Measurable ((Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) b) := by
    intro n; induction n with
    | zero => exact hm_int_f
    | succ n ih => intro b; rw [𝒠]; exact measurable_Ktab ih b
  have hmi2 : ∀ n b, Measurable ((Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) b) := by
    intro n; induction n with
    | zero => exact hm_Khit_f
    | succ n ih => intro b; rw [𝒠]; exact measurable_Ktab ih b
  rw [lintegral_add_left (f := fun t => kerW t * ∑' n, (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t)
    (measurable_kerW.mul (Measurable.tsum fun n => hmi1 n false))]
  have hdom_f : ∀ i s, (if i then 3 < s else 2 ≤ s) →
      (∫⁻ y, sf.f i s y) ≤ (𝒜 (sf.y_hi - sf.y_lo) * sf.C0) * lyapW i s := by
    intro i s hs
    have hhs : if i then 3 < s else (3 / 2 : ℝ) ≤ s := by
      cases i
      · simp only [𝒝, ↓reduceIte] at hs ⊢; linarith
      · exact hs
    calc ∫⁻ y, sf.f i s y
        = ∫⁻ y in Set.Icc sf.y_lo sf.y_hi, sf.f i s y := by
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ Set.Icc sf.y_lo sf.y_hi
          · rw [𝒥 hy]
          · rw [𝒤 hy]; unfold SmoothF0.f; rw [sf.hsupp_y i s y hy, 𝒰]
      _ ≤ ∫⁻ _ in Set.Icc sf.y_lo sf.y_hi, sf.C0 * lyapW i s :=
          setLIntegral_mono' measurableSet_Icc fun y _ => sf.f_le_C0_lyapW i s y hhs
      _ = (𝒜 (sf.y_hi - sf.y_lo) * sf.C0) * lyapW i s := by
          rw [setLIntegral_const, 𝒼]; ring
  have hdom_hit : ∀ i s, (if i then 3 < s else 2 ≤ s) →
      Khit (fun b s => ∫⁻ y, sf.f b s y) i s ≤
        (𝒜 (sf.y_hi - sf.y_lo + 2) * sf.C0) * lyapW i s := by
    intro i s hs
    have hhs : if i then 3 < s else (3 / 2 : ℝ) ≤ s := by
      cases i
      · simp only [𝒝, ↓reduceIte] at hs ⊢; linarith
      · exact hs
    rw [← hThit_int i s]
    calc ∫⁻ y, Thit sf.f i s y
        = ∫⁻ y in Set.Icc sf.y_lo (sf.y_hi + 2), Thit sf.f i s y := by
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ Set.Icc sf.y_lo (sf.y_hi + 2)
          · rw [𝒥 hy]
          · rw [𝒤 hy]
            simp only [𝓈, not_and_or, not_le] at hy
            rcases hy with h | h
            · exact sf.Thit_eq_zero_of_lt i s y hhs h
            · exact sf.Thit_eq_zero_of_gt i s y hhs h
      _ ≤ ∫⁻ _ in Set.Icc sf.y_lo (sf.y_hi + 2), sf.C0 * lyapW i s :=
          setLIntegral_mono' measurableSet_Icc fun y _ => sf.Thit_le_C0_lyapW i s y hhs
      _ = (𝒜 (sf.y_hi - sf.y_lo + 2) * sf.C0) * lyapW i s := by
          rw [setLIntegral_const, 𝒼]
          have hsub : sf.y_hi + 2 - sf.y_lo = sf.y_hi - sf.y_lo + 2 := by ring
          rw [hsub]; ring
  have h1 : (∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∑' n, (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t) = 𝒜 (3 / 4) * pairPsiOut (fun i s => ∫⁻ y, sf.f i s y) := by
    have hswap : (∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∑' n, (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t) =
        ∑' n, pairNu0 (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) := by
      have hmul : ∀ t, kerW t * ∑' n, (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t =
          ∑' n, kerW t * (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t := fun t =>
        𝒬.symm
      simp_rw [hmul]
      exact lintegral_tsum (f := fun n t => kerW t * (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t)
        (fun n => (measurable_kerW.mul (hmi1 n false)).aemeasurable)
    rw [hswap]
    exact tsum_pairNu0_Ktab hm_int_f (𝒳 𝒡 sf.C0_ne_top) hdom_f
  have h2 : (∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∑' n, (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t) = 𝒜 (3 / 4) * pairPsiIn (fun i s => ∫⁻ y, sf.f i s y) := by
    have hswap : (∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∑' n, (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t) =
        ∑' n, pairNu0 (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) := by
      have hmul : ∀ t, kerW t * ∑' n, (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t =
          ∑' n, kerW t * (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t := fun t =>
        𝒬.symm
      simp_rw [hmul]
      exact lintegral_tsum (f := fun n t => kerW t * (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t)
        (fun n => (measurable_kerW.mul (hmi2 n false)).aemeasurable)
    rw [hswap, tsum_pairNu0_Ktab hm_Khit_f (𝒳 𝒡 sf.C0_ne_top) hdom_hit,
      pairPsiOut_Khit (hm_int_f true)]
  rw [h1, h2, ← mul_add, ← pairPsi_eq_add]

/-- For `s ≤ 4` and `n ≥ 1`, `hitMeas (n + 1) false s = hitMeas (n + 1) false 2` identically! -/
lemma hitMeas_succ_false_eq_two (n : ℕ) {s : ℝ} (hs : s ≤ 4) :
    hitMeas (n + 1) false s = hitMeas (n + 1) false 2 := by
  ext E hE
  rw [hitMeas_apply _ _ _ hE, hitMeas_apply _ _ _ hE]
  change ∫⁻ t in tabDom false s, kerW t * hitFun n true t ((fun x => x + step t) ⁻¹' E) =
    ∫⁻ t in tabDom false 2, kerW t * hitFun n true t ((fun x => x + step t) ⁻¹' E)
  unfold tabDom
  simp only [𝒝, ↓reduceIte]
  rw [max_eq_left (by linarith), max_eq_left (by norm_num)]

/-- The main smooth limit theorem: given the Key Renewal Theorem `hRen`, for any `sf : SmoothF0`,
    `F_total sf.f false (s z) (y z)` converges to `u(false, 2) * (3 / 4) * pairPsi(∫ sf.f) / E_X`! -/
lemma SmoothF0.tendsto_F_total
    (hRen : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℕ → Measure ℝ),
      P 0 = Measure.dirac 0 → (∀ n, P (n + 1) = (P n).conv μ) →
      (∀ a r : ℝ, μ {x : ℝ | ∃ k : ℤ, x = a + k * r} ≠ 1) →
      MemLp id 2 μ → 0 < (∫ x, x ∂μ) →
      (∫⁻ x, 𝒜 (𝒞 (-(1 * x))) ∂μ) < 1 →
      ((∀ H : ℝ → ℝ, Continuous H →
        (∑' k : ℤ, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1), ‖H x‖ₑ) ≠ ∞ →
        Tendsto (fun y : ℝ => ∑' n : ℕ, ∫ s, H (y - s) ∂P n)
          atTop (𝓝 ((∫ x, H x) / (∫ x, x ∂μ)))) ∧
       ∀ ell : ℝ, ∃ C : ℝ, ∀ y, Measure.sum P (Set.Icc y (y + ell)) ≤ 𝒜 C))
    (sf : SmoothF0) (s y : ℝ → ℝ) (hy : Tendsto y atTop atTop) (hs : Tendsto s atTop (𝓝 2)) :
    Tendsto (fun z => F_total sf.f false (s z) (y z)) atTop
      (𝓝 (hitTotal false 2 𝒯 * 𝒜 ((3 / 4) * (pairPsi (fun i t => ∫⁻ u, sf.f i t u)).toReal / (∫ x, x ∂muRen)))) := by
  let P : ℕ → Measure ℝ := Nat.rec (Measure.dirac 0) (fun _ Q => Q.conv muRen)
  have hP0 : P 0 = Measure.dirac 0 := rfl
  have hPsucc : ∀ n, P (n + 1) = (P n).conv muRen := fun _ => rfl
  have hRen_app := hRen muRen P hP0 hPsucc muRen_non_lattice memLp_id_two_muRen
    integral_muRen_pos lintegral_exp_neg_muRen_lt_one
  rcases hRen_app with ⟨hKRT, hUnif⟩
  obtain ⟨hGS, hF_decomp⟩ := F_total_renewal_eq P hP0 hPsucc sf.measurable_f
  let H_real : ℝ → ℝ := fun x => (H_cyc sf.f x).toReal
  -- Step 1: Uniform bound on G_tot sf.f y using hUnif 1 and DRI!
  obtain ⟨C1, hC1⟩ := hUnif 1
  let D_sum : ℝ≥0∞ := ∑' k : ℤ, ⨆ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real x‖ₑ
  have hD_fin : D_sum ≠ ∞ := sf.H_cyc_dri
  let C_G : ℝ≥0∞ := 𝒜 C1 * D_sum
  have hCG_ne : C_G ≠ ∞ := 𝒳 𝒡 hD_fin
  have hG_le_CG : ∀ w : ℝ, G_tot sf.f w ≤ C_G := by
    intro w
    rw [hGS w]
    unfold S_ren
    rw [← lintegral_sum_measure]
    -- Cover ℝ by ⋃ k : ℤ, Icc (w - (k + 1)) (w - k)
    have hcov : (𝒯 : Set ℝ) ⊆ ⋃ k : ℤ, Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)) := by
      intro x _
      refine 𝓫.mpr ⟨⌊w - x⌋, ?_⟩
      have h1 : (⌊w - x⌋ : ℝ) ≤ w - x := 𝔄 (w - x)
      have h2 : w - x < (⌊w - x⌋ : ℝ) + 1 := 𝔆 (w - x)
      exact ⟨by linarith, by linarith⟩
    calc ∫⁻ x, H_cyc sf.f (w - x) ∂(Measure.sum P)
        = ∫⁻ x in 𝒯, H_cyc sf.f (w - x) ∂(Measure.sum P) := by rw [Measure.restrict_univ]
      _ ≤ ∫⁻ x in ⋃ k : ℤ, Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)), H_cyc sf.f (w - x) ∂(Measure.sum P) :=
          lintegral_mono_set hcov
      _ ≤ ∑' k : ℤ, ∫⁻ x in Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)), H_cyc sf.f (w - x) ∂(Measure.sum P) :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℤ, (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) * 𝒜 C1 := by
          refine 𝒽 fun k => ?_
          calc ∫⁻ x in Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)), H_cyc sf.f (w - x) ∂(Measure.sum P)
              ≤ ∫⁻ _ in Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)),
                  (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) ∂(Measure.sum P) := by
                refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
                have hmem : w - x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
                have hEqH : H_cyc sf.f (w - x) = ‖H_real (w - x)‖ₑ := by
                  simp only [H_real, 𝓙 𝒷, 𝓀 (sf.H_cyc_ne_top _)]
                rw [hEqH]
                exact le_iSup₂_of_le (w - x) hmem le_rfl
            _ = (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) *
                  Measure.sum P (Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ))) :=
                setLIntegral_const _ _
            _ ≤ (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) * 𝒜 C1 := by
                gcongr
                have hEqI : Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)) =
                    Set.Icc (w - ((k : ℝ) + 1)) ((w - ((k : ℝ) + 1)) + 1) := by congr 1; ring
                rw [hEqI]
                exact hC1 (w - ((k : ℝ) + 1))
      _ = C_G := by rw [𝓒, mul_comm]
  -- Step 2: Limit of G_tot sf.f w as w → ∞ using hKRT!
  have hG_lim : Tendsto (fun w : ℝ => G_tot sf.f w) atTop
      (𝓝 (𝒜 ((3 / 4) * (pairPsi (fun i t => ∫⁻ u, sf.f i t u)).toReal / (∫ x, x ∂muRen)))) := by
    have hKRT_sf := hKRT H_real sf.continuous_H_cyc_toReal sf.H_cyc_dri
    -- Show G_tot sf.f w = ENNReal.ofReal (∑' n, ∫ x, H_real (w - x) ∂(P n))
    have hEqG : ∀ w : ℝ, G_tot sf.f w = 𝒜 (∑' n : ℕ, ∫ x, H_real (w - x) ∂(P n)) := by
      intro w
      rw [hGS w]
      unfold S_ren
      have hterm : ∀ n : ℕ, ∫⁻ x, H_cyc sf.f (w - x) ∂(P n) = 𝒜 (∫ x, H_real (w - x) ∂(P n)) := by
        intro n
        have : IsProbabilityMeasure (P n) := isProbabilityMeasure_P P hP0 hPsucc n
        have hint : Integrable (fun x => H_real (w - x)) (P n) := by
          refine integrable_toReal_of_lintegral_ne_top
            ((measurable_H_cyc sf.measurable_f).comp (measurable_const_sub w)).aemeasurable ?_
          have hfin : 𝒜 40 * sf.C0 * pairNu0 lyapW ≠ ∞ := 𝒳 (𝒳 𝒡 sf.C0_ne_top) pairNu0_lyapW_lt_top.ne
          refine ne_of_lt (lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hfin))
          calc ∫⁻ x, H_cyc sf.f (w - x) ∂(P n)
              ≤ ∫⁻ _, 𝒜 40 * sf.C0 * pairNu0 lyapW ∂(P n) := by
                refine lintegral_mono fun x => ?_
                calc H_cyc sf.f (w - x)
                    ≤ 𝒜 40 * sf.C0 * (𝒜 (19 / 20)) ^ (⌊max 0 ((w - x) - sf.y_hi - 4)⌋₊) * pairNu0 lyapW :=
                      sf.H_cyc_le (w - x)
                  _ ≤ 𝒜 40 * sf.C0 * 1 * pairNu0 lyapW := by
                      gcongr
                      exact pow_le_one₀ bot_le (by rw [← 𝒴]; exact 𝒣 (by norm_num))
                  _ = 𝒜 40 * sf.C0 * pairNu0 lyapW := by rw [mul_one]
            _ = 𝒜 40 * sf.C0 * pairNu0 lyapW := by rw [lintegral_const, measure_univ, mul_one]
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => 𝒷)]
        refine lintegral_congr fun x => (𝓀 (sf.H_cyc_ne_top _)).symm
      have hsumm : Summable (fun n : ℕ => ∫ x, H_real (w - x) ∂(P n)) := by
        refine 𝔡 (f := fun n => ∫⁻ x, H_cyc sf.f (w - x) ∂(P n)) ?_ |>.congr fun n => ?_
        · change S_ren P sf.f w ≠ ∞
          rw [← hGS w]; exact ne_top_of_le_ne_top hCG_ne (hG_le_CG w)
        · rw [hterm n, 𝒿 (integral_nonneg fun _ => 𝒷)]
      rw [𝓖 (fun n => integral_nonneg fun _ => 𝒷) hsumm]
      exact tsum_congr hterm
    -- Show ∫ x, H_real x = (3 / 4) * (pairPsi (fun i t => ∫⁻ u, sf.f i t u)).toReal
    have hIntH : ∫ x, H_real x = (3 / 4 : ℝ) * (pairPsi (fun i t => ∫⁻ u, sf.f i t u)).toReal := by
      have hfin_int : ∫⁻ x, H_cyc sf.f x < ∞ := by
        -- From sf.H_cyc_dri: ∫⁻ x, H_cyc sf.f x ≤ D_sum < ∞!
        have hcov : (𝒯 : Set ℝ) ⊆ ⋃ k : ℤ, Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
          intro x _; exact 𝓫.mpr ⟨⌊x⌋, 𝔄 x, (𝔆 x).le⟩
        calc ∫⁻ x, H_cyc sf.f x
            = ∫⁻ x in 𝒯, H_cyc sf.f x := by rw [Measure.restrict_univ]
          _ ≤ ∫⁻ x in ⋃ k : ℤ, Set.Icc (k : ℝ) ((k : ℝ) + 1), H_cyc sf.f x := lintegral_mono_set hcov
          _ ≤ ∑' k : ℤ, ∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1), H_cyc sf.f x := lintegral_iUnion_le _ _
          _ ≤ D_sum := by
              refine 𝒽 fun k => ?_
              calc ∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1), H_cyc sf.f x
                  ≤ ∫⁻ _ in Set.Icc (k : ℝ) ((k : ℝ) + 1),
                      (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) := by
                    refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
                    have hEqH : H_cyc sf.f x = ‖H_real x‖ₑ := by
                      simp only [H_real, 𝓙 𝒷, 𝓀 (sf.H_cyc_ne_top _)]
                    rw [hEqH]; exact le_iSup₂_of_le x hx le_rfl
                _ = (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) * volume (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
                    setLIntegral_const _ _
                _ = ⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ := by
                    rw [𝒼]; norm_num
          _ < ∞ := hD_fin.lt_top
      have hH_int : Integrable H_real volume :=
        integrable_toReal_of_lintegral_ne_top (measurable_H_cyc sf.measurable_f).aemeasurable hfin_int.ne
      have hof := ofReal_integral_eq_lintegral_ofReal hH_int (ae_of_all _ fun _ => 𝒷)
      have hEq1 : (∫⁻ x, 𝒜 (H_real x)) = ∫⁻ x, H_cyc sf.f x :=
        lintegral_congr fun x => 𝓀 (sf.H_cyc_ne_top x)
      rw [hEq1, sf.lintegral_H_cyc] at hof
      have hpsi_ne : pairPsi (fun i t => ∫⁻ u, sf.f i t u) ≠ ∞ := by
        intro hinf; rw [hinf, 𝔨 (by norm_num)] at hof
        exact 𝒡 hof
      have hto := congrArg 𝔞 hof
      rw [𝒿 (integral_nonneg fun _ => 𝒷), 𝓌, 𝒿 (by norm_num)] at hto
      exact hto
    simp_rw [hEqG]
    rw [← hIntH]
    exact (𝒸.tendsto _).comp hKRT_sf
  -- Step 3: Dominated convergence on the fixed finite measure `hitTotal false 2`!
  let L_lim : ℝ≥0∞ := 𝒜 ((3 / 4) * (pairPsi (fun i t => ∫⁻ u, sf.f i t u)).toReal / (∫ x, x ∂muRen))
  have hMain_lim : Tendsto (fun z => ∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false 2)) atTop
      (𝓝 (hitTotal false 2 𝒯 * L_lim)) := by
    have hbound_int : (∫⁻ _ : ℝ, C_G ∂(hitTotal false 2)) ≠ ∞ := by
      rw [lintegral_const]
      exact 𝒳 hCG_ne hitTotal_false_two_ne_top
    have hmeas_G : ∀ z, Measurable (fun x => G_tot sf.f (y z - x)) := fun z => by
      have hEq : (fun x => G_tot sf.f (y z - x)) = fun x => S_ren P sf.f (y z - x) := by
        ext x; exact hGS (y z - x)
      rw [hEq]
      exact (measurable_S_ren P hP0 hPsucc sf.measurable_f).comp (measurable_const_sub (y z))
    refine 𝔴 fun u hu => ?_
    have hconv := 𝒺
      (μ := hitTotal false 2) (F := fun n x => G_tot sf.f (y (u n) - x)) (f := fun _ => L_lim)
      (bound := fun _ => C_G)
      (fun n => hmeas_G (u n)) (fun n => ae_of_all _ fun x => hG_le_CG (y (u n) - x)) hbound_int
      (ae_of_all _ fun x => hG_lim.comp (by
        simpa [sub_eq_add_neg] using 𝓚 (hy.comp hu) tendsto_const_nhds))
    simpa [𝓄, lintegral_const, mul_comm] using hconv
  -- Step 4: Bound |F_total sf.f false (s z) (y z) - ∫ G ∂(hitTotal false 2)| by R_tab + H_hit + 10 * C_G * |s z - 2| → 0!
  have hErr_zero : Tendsto (fun z =>
      (R_tab sf.f false (s z) (y z) + H_hit sf.f false (s z) (y z)) + 𝒜 (10 * |s z - 2|) * C_G) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z => R_tab sf.f false (s z) (y z) + H_hit sf.f false (s z) (y z)) atTop (𝓝 0) := by
      have hub : Tendsto (fun z => 𝒜 40 * sf.C0 * (𝒜 (19 / 20)) ^ (⌊max 0 (y z - sf.y_hi - 3)⌋₊)) atTop (𝓝 0) := by
        have hsub_top : Tendsto (fun z => y z - sf.y_hi - 3) atTop atTop := by
          have : (fun z => y z - sf.y_hi - 3) = fun z => y z + (-sf.y_hi - 3) := by ext z; ring
          rw [this]; exact 𝓚 hy tendsto_const_nhds
        have hfloor : Tendsto (fun z => ⌊max 0 (y z - sf.y_hi - 3)⌋₊) atTop atTop := by
          rw [𝓽]
          intro N
          obtain ⟨M, hM⟩ := 𝓽.mp hsub_top (N : ℝ)
          refine ⟨M, fun z hz => Nat.le_floor (le_trans (hM z hz) (le_max_right 0 _))⟩
        have hpow : Tendsto (fun z => (𝒜 (19 / 20)) ^ (⌊max 0 (y z - sf.y_hi - 3)⌋₊)) atTop (𝓝 0) :=
          (𝓡 (by
            rw [← 𝒴]; exact (𝓗 one_pos).mpr (by norm_num))).comp hfloor
        have hmul := 𝓁 (a := 𝒜 40 * sf.C0) hpow
          (Or.inr (𝒳 𝒡 sf.C0_ne_top))
        simpa [mul_zero] using hmul
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
        (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [hs.eventually (eventually_gt_nhds (show (3 / 2 : ℝ) < 2 by norm_num)),
          hs.eventually (eventually_lt_nhds (show (2 : ℝ) < 4 by norm_num))] with z hz1 hz2
      have h := sf.R_tab_add_H_hit_le false (s z) (y z) hz1.le
      have hW : lyapW false (s z) = 1 := by unfold lyapW; simp [hz2.le]
      simpa [hW] using h
    have h2 : Tendsto (fun z => 𝒜 (10 * |s z - 2|) * C_G) atTop (𝓝 0) := by
      have habs : Tendsto (fun z => 10 * |s z - 2|) atTop (𝓝 0) := by
        simpa using (hs.sub_const 2).abs.const_mul (10 : ℝ)
      have hof : Tendsto (fun z => 𝒜 (10 * |s z - 2|)) atTop (𝓝 0) := by
        have := (𝒸.tendsto 0).comp habs
        simpa only [𝒰, 𝓄] using this
      simpa using 𝓆 hof (Or.inr hCG_ne)
    simpa using h1.add h2
  -- Sandwich F_total between (Main - err) and (Main + err)!
  have hDiff : ∀ᶠ z in atTop,
      (∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false 2)) ≤
        F_total sf.f false (s z) (y z) + 𝒜 (10 * |s z - 2|) * C_G ∧
      F_total sf.f false (s z) (y z) ≤
        (∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false 2)) +
        ((R_tab sf.f false (s z) (y z) + H_hit sf.f false (s z) (y z)) + 𝒜 (10 * |s z - 2|) * C_G) := by
    filter_upwards [hs.eventually (eventually_gt_nhds (show (3 / 2 : ℝ) < 2 by norm_num)),
      hs.eventually (eventually_lt_nhds (show (2 : ℝ) < 5 / 2 by norm_num))] with z hz1 hz2
    have hdec := hF_decomp false (s z) (y z) (Or.inl rfl)
    simp_rw [← hGS] at hdec
    -- Split hitTotal = hitMeas 0 + ∑' n, hitMeas (n + 1)
    have htot_eq : ∀ u : ℝ, (∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false u)) =
        (∫⁻ t in Set.Icc (u - 1) 3, kerW t * G_tot sf.f (y z - step t)) +
        ∑' n : ℕ, ∫⁻ x, G_tot sf.f (y z - x) ∂(hitMeas (n + 1) false u) := by
      intro u
      unfold hitTotal
      rw [lintegral_sum_measure, ennreal_tsum_eq_zero_add]
      congr 1
      have hmG : Measurable (G_tot sf.f) := by
        have : G_tot sf.f = S_ren P sf.f := funext hGS
        rw [this]; exact measurable_S_ren P hP0 hPsucc sf.measurable_f
      exact lintegral_hitMeas_zero_false (g := fun x => G_tot sf.f (y z - x)) u
        (hmG.comp (measurable_const_sub (y z)))
    have htail_eq : (∑' n : ℕ, ∫⁻ x, G_tot sf.f (y z - x) ∂(hitMeas (n + 1) false (s z))) =
        ∑' n : ℕ, ∫⁻ x, G_tot sf.f (y z - x) ∂(hitMeas (n + 1) false 2) :=
      tsum_congr fun n => by rw [hitMeas_succ_false_eq_two n (by linarith)]
    -- Compare ∫_{Icc (s z - 1) 3} and ∫_{Icc 1 3}
    have hker_le : ∀ t, (1 / 2 : ℝ) ≤ t → kerW t ≤ 𝒜 10 := by
      intro t ht
      unfold kerW; apply 𝒣
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h0_cmp :
        (∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)) ≤
          (∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)) + 𝒜 (10 * |s z - 2|) * C_G ∧
        (∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)) ≤
          (∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)) + 𝒜 (10 * |s z - 2|) * C_G := by
      by_cases hle2 : s z ≤ 2
      · have hsub : Set.Icc (1 : ℝ) 3 ⊆ Set.Icc (s z - 1) 3 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
        have hunion : Set.Icc (s z - 1) 3 ⊆ Set.Icc (s z - 1) 1 ∪ Set.Icc (1 : ℝ) 3 := by
          intro t ht
          by_cases ht1 : t ≤ 1
          · exact Or.inl ⟨ht.1, ht1⟩
          · exact Or.inr ⟨le_of_not_ge ht1, ht.2⟩
        have hrem : (∫⁻ t in Set.Icc (s z - 1) 1, kerW t * G_tot sf.f (y z - step t)) ≤ 𝒜 (10 * |s z - 2|) * C_G := by
          calc ∫⁻ t in Set.Icc (s z - 1) 1, kerW t * G_tot sf.f (y z - step t)
              ≤ ∫⁻ _ in Set.Icc (s z - 1) 1, 𝒜 10 * C_G :=
                setLIntegral_mono' measurableSet_Icc fun t ht =>
                  mul_le_mul' (hker_le t (by linarith [ht.1])) (hG_le_CG _)
            _ = 𝒜 10 * C_G * 𝒜 (1 - (s z - 1)) := by
                rw [setLIntegral_const, 𝒼]
            _ = 𝒜 (10 * |s z - 2|) * C_G := by
                rw [mul_right_comm, ← 𝒦 (by norm_num)]
                congr 2; rw [abs_of_nonpos (by linarith)]; ring
        refine ⟨le_trans (lintegral_mono_set hsub) le_self_add, ?_⟩
        calc ∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)
            ≤ ∫⁻ t in Set.Icc (s z - 1) 1 ∪ Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t) :=
              lintegral_mono_set hunion
          _ ≤ (∫⁻ t in Set.Icc (s z - 1) 1, kerW t * G_tot sf.f (y z - step t)) +
              (∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)) :=
              lintegral_union_le _ _ _
          _ ≤ (∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)) + 𝒜 (10 * |s z - 2|) * C_G := by rw [add_comm]; gcongr
      · have hge2 : 2 ≤ s z := le_of_not_ge hle2
        have hsub : Set.Icc (s z - 1) 3 ⊆ Set.Icc (1 : ℝ) 3 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
        have hunion : Set.Icc (1 : ℝ) 3 ⊆ Set.Icc 1 (s z - 1) ∪ Set.Icc (s z - 1) 3 := by
          intro t ht
          by_cases ht1 : t ≤ s z - 1
          · exact Or.inl ⟨ht.1, ht1⟩
          · exact Or.inr ⟨le_of_not_ge ht1, ht.2⟩
        have hrem : (∫⁻ t in Set.Icc 1 (s z - 1), kerW t * G_tot sf.f (y z - step t)) ≤ 𝒜 (10 * |s z - 2|) * C_G := by
          calc ∫⁻ t in Set.Icc 1 (s z - 1), kerW t * G_tot sf.f (y z - step t)
              ≤ ∫⁻ _ in Set.Icc 1 (s z - 1), 𝒜 10 * C_G :=
                setLIntegral_mono' measurableSet_Icc fun t ht =>
                  mul_le_mul' (hker_le t (by linarith [ht.1])) (hG_le_CG _)
            _ = 𝒜 10 * C_G * 𝒜 ((s z - 1) - 1) := by
                rw [setLIntegral_const, 𝒼]
            _ = 𝒜 (10 * |s z - 2|) * C_G := by
                rw [mul_right_comm, ← 𝒦 (by norm_num)]
                congr 2; rw [abs_of_nonneg (by linarith)]; ring
        refine ⟨?_, le_trans (lintegral_mono_set hsub) le_self_add⟩
        calc ∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)
            ≤ ∫⁻ t in Set.Icc 1 (s z - 1) ∪ Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t) :=
              lintegral_mono_set hunion
          _ ≤ (∫⁻ t in Set.Icc 1 (s z - 1), kerW t * G_tot sf.f (y z - step t)) +
              (∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)) :=
              lintegral_union_le _ _ _
          _ ≤ (∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)) + 𝒜 (10 * |s z - 2|) * C_G := by rw [add_comm]; gcongr
    rw [hdec, htot_eq (s z), htot_eq 2, htail_eq, show (2 : ℝ) - 1 = 1 by norm_num]
    set I0 := ∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)
    set Is := ∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)
    set It := ∑' n : ℕ, ∫⁻ x, G_tot sf.f (y z - x) ∂(hitMeas (n + 1) false 2)
    set RH := R_tab sf.f false (s z) (y z) + H_hit sf.f false (s z) (y z)
    set E := 𝒜 (10 * |s z - 2|) * C_G
    constructor
    · calc I0 + It
          ≤ (Is + E) + It := add_le_add_left h0_cmp.1 It
        _ = (Is + It) + E := by abel
        _ ≤ (RH + (Is + It)) + E := add_le_add_left le_add_self E
    · calc RH + (Is + It)
          ≤ RH + ((I0 + E) + It) := add_le_add_right (add_le_add_left h0_cmp.2 It) RH
        _ = (I0 + It) + (RH + E) := by abel
  -- Conclude Tendsto using squeeze in ℝ≥0∞!
  have hLower_lim : Tendsto (fun z => (∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false 2)) - 𝒜 (10 * |s z - 2|) * C_G) atTop (𝓝 (hitTotal false 2 𝒯 * L_lim)) := by
    have h2 : Tendsto (fun z => 𝒜 (10 * |s z - 2|) * C_G) atTop (𝓝 0) := by
      have habs : Tendsto (fun z => 10 * |s z - 2|) atTop (𝓝 0) := by
        simpa using (hs.sub_const 2).abs.const_mul (10 : ℝ)
      have hof : Tendsto (fun z => 𝒜 (10 * |s z - 2|)) atTop (𝓝 0) := by
        have := (𝒸.tendsto 0).comp habs
        simpa only [𝒰, 𝓄] using this
      simpa using 𝓆 hof (Or.inr hCG_ne)
    simpa using 𝔏 hMain_lim h2 (Or.inr 𝔘)
  have hUpper_lim : Tendsto (fun z => (∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false 2)) +
      ((R_tab sf.f false (s z) (y z) + H_hit sf.f false (s z) (y z)) + 𝒜 (10 * |s z - 2|) * C_G)) atTop (𝓝 (hitTotal false 2 𝒯 * L_lim)) := by
    simpa using hMain_lim.add hErr_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower_lim hUpper_lim ?_ ?_
  · filter_upwards [hDiff] with z hz
    exact tsub_le_iff_right.mpr hz.1
  · filter_upwards [hDiff] with z hz
    exact hz.2

/-! ## Section 5: Smooth Sandwiching, Boundary Cases, and Final Theorem -/

lemma F_total_mono {f0 g0 : Bool → ℝ → ℝ → ℝ≥0∞} (h : ∀ i s y, f0 i s y ≤ g0 i s y)
    (i : Bool) (s y : ℝ) : F_total f0 i s y ≤ F_total g0 i s y := by
  unfold F_total
  refine 𝒽 fun n => ?_
  induction n generalizing i s y with
  | zero => exact h i s y
  | succ n ih =>
    rw [𝒠, 𝒠]
    exact Tfull_mono ih i s y

/-! ### Section 5.1: Reduction of `b ≤ 2` and `a ≤ 2 ≤ b` -/

lemma q_eq_zero_of_domain {a b : ℝ} (hb : b ≤ 2) (j : Bool) (n : ℕ) (i : Bool) (s R : ℝ)
    (hs : if i then (1 : ℝ) ≤ s else (2 : ℝ) ≤ s) :
    q a b j n i s R = 0 := by
  induction n generalizing i s R with
  | zero =>
    unfold q
    rw [if_neg]
    rintro ⟨_, ⟨_, hRb⟩, h2s⟩
    cases i
    · simp only [𝒝, ↓reduceIte] at hs; linarith
    · simp only [↓reduceIte] at hs; linarith
  | succ n ih =>
    unfold q
    have hzero : ∀ t ∈ Set.Ici (if i then max 2 (s - 1) else s - 1), 𝒜 (1 / (t + 1)) * q a b j n (!i) t (R * t / (t + 1)) = 0 := by
      intro t ht
      rw [𝒶] at ht
      have ht_dom : if !i then (1 : ℝ) ≤ t else (2 : ℝ) ≤ t := by
        cases i
        · simp only [𝒝, ↓reduceIte] at hs ht
          simp only [𝒱, ↓reduceIte]; linarith
        · simp only [↓reduceIte, max_le_iff] at ht
          simp only [𝒵, 𝒝, ↓reduceIte]; linarith
      rw [ih (!i) t (R * t / (t + 1)) ht_dom, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ici hzero, lintegral_zero]

lemma q_eq_zero_of_le_two {a b : ℝ} (hb : b ≤ 2) (j : Bool) (n : ℕ) {s R : ℝ}
    (hs : (3 / 2 : ℝ) ≤ s) (hR : 6 < R) :
    q a b j n false s R = 0 := by
  cases n with
  | zero =>
    unfold q; rw [if_neg]; rintro ⟨_, ⟨_, hRb⟩, _⟩; linarith
  | succ n =>
    cases n with
    | zero =>
      simp only [q, 𝒝, ↓reduceIte, 𝒱]
      have hzero : ∀ t ∈ Set.Ici (s - 1), 𝒜 (1 / (t + 1)) *
            (if true = j ∧ R * t / (t + 1) ∈ Set.Icc a b ∧ 2 * t < R * t / (t + 1) then 1 else 0) = 0 := by
        intro t ht
        rw [𝒶] at ht
        have ht12 : (1 / 2 : ℝ) ≤ t := by linarith
        have hgt2 : 2 < R * t / (t + 1) := by
          rw [lt_div_iff₀ (by linarith)]
          nlinarith
        rw [if_neg (by rintro ⟨_, ⟨_, hRb⟩, _⟩; linarith), mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ici hzero, lintegral_zero]
    | succ n =>
      simp only [q, 𝒝, ↓reduceIte, 𝒱, 𝒵]
      have hzero : ∀ t ∈ Set.Ici (s - 1), 𝒜 (1 / (t + 1)) *
            ∫⁻ u in Set.Ici (max 2 (t - 1)), 𝒜 (1 / (u + 1)) *
              q a b j n false u (R * t / (t + 1) * u / (u + 1)) = 0 := by
        intro t _
        have hinner : ∀ u ∈ Set.Ici (max 2 (t - 1)), 𝒜 (1 / (u + 1)) * q a b j n false u (R * t / (t + 1) * u / (u + 1)) = 0 := by
          intro u hu
          rw [𝒶, max_le_iff] at hu
          rw [q_eq_zero_of_domain hb j n false u _ (by simpa using hu.1), mul_zero]
        rw [setLIntegral_congr_fun measurableSet_Ici hinner, lintegral_zero, mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ici hzero, lintegral_zero]

lemma q_eq_of_domain {a b : ℝ} (ha : a ≤ 2) (j : Bool) (n : ℕ) (i : Bool) (s R : ℝ)
    (hs : if i then (1 : ℝ) ≤ s else (2 : ℝ) ≤ s) :
    q a b j n i s R = q 2 b j n i s R := by
  induction n generalizing i s R with
  | zero =>
    unfold q
    have hiff : (i = j ∧ R ∈ Set.Icc a b ∧ 2 * s < R) ↔ (i = j ∧ R ∈ Set.Icc 2 b ∧ 2 * s < R) := by
      have hs1 : (1 : ℝ) ≤ s := by
        cases i
        · simp only [𝒝, ↓reduceIte] at hs; linarith
        · simp only [↓reduceIte] at hs; exact hs
      constructor
      · rintro ⟨hij, ⟨_, hRb⟩, h2s⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2s⟩
      · rintro ⟨hij, ⟨h2R, hRb⟩, h2s⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2s⟩
    simp only [hiff]
  | succ n ih =>
    unfold q
    refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
    rw [𝒶] at ht
    have ht_dom : if !i then (1 : ℝ) ≤ t else (2 : ℝ) ≤ t := by
      cases i
      · simp only [𝒝, ↓reduceIte] at hs ht
        simp only [𝒱, ↓reduceIte]; linarith
      · simp only [↓reduceIte, max_le_iff] at ht
        simp only [𝒵, 𝒝, ↓reduceIte]; linarith
    rw [ih (!i) t (R * t / (t + 1)) ht_dom]

lemma q_eq_of_le_two {a b : ℝ} (ha : a ≤ 2) (j : Bool) (n : ℕ) {s R : ℝ}
    (hs : (3 / 2 : ℝ) ≤ s) (hR : 6 < R) :
    q a b j n false s R = q 2 b j n false s R := by
  cases n with
  | zero =>
    unfold q
    have hiff : (false = j ∧ R ∈ Set.Icc a b ∧ 2 * s < R) ↔ (false = j ∧ R ∈ Set.Icc 2 b ∧ 2 * s < R) := by
      constructor
      · rintro ⟨hij, ⟨_, hRb⟩, h2s⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2s⟩
      · rintro ⟨hij, ⟨h2R, hRb⟩, h2s⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2s⟩
    simp only [hiff]
  | succ n =>
    cases n with
    | zero =>
      simp only [q, 𝒝, ↓reduceIte, 𝒱]
      refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
      rw [𝒶] at ht
      have ht12 : (1 / 2 : ℝ) ≤ t := by linarith
      have hgt2 : 2 < R * t / (t + 1) := by
        rw [lt_div_iff₀ (by linarith)]
        nlinarith
      have hiff : (true = j ∧ R * t / (t + 1) ∈ Set.Icc a b ∧ 2 * t < R * t / (t + 1)) ↔
          (true = j ∧ R * t / (t + 1) ∈ Set.Icc 2 b ∧ 2 * t < R * t / (t + 1)) := by
        constructor
        · rintro ⟨hij, ⟨_, hRb⟩, h2t⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2t⟩
        · rintro ⟨hij, ⟨_, hRb⟩, h2t⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2t⟩
      simp only [hiff]
    | succ n =>
      simp only [q, 𝒝, ↓reduceIte, 𝒱, 𝒵]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ici fun u hu => ?_
      rw [𝒶, max_le_iff] at hu
      rw [q_eq_of_domain ha j n false u _ (by simpa using hu.1)]

/-! ### Section 5.2: Piecewise-Linear Ramp Functions & Smooth Sandwiches `sfHi` / `sfLo` -/

noncomputable def rampUp (u v x : ℝ) : ℝ :=
  max 0 (min 1 ((x - u) / (v - u)))

noncomputable def rampDown (u v x : ℝ) : ℝ :=
  max 0 (min 1 ((v - x) / (v - u)))

lemma continuous_rampUp (u v : ℝ) : Continuous (rampUp u v) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const (v - u)))

lemma continuous_rampDown (u v : ℝ) : Continuous (rampDown u v) :=
  continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const (v - u)))

lemma rampUp_nonneg (u v x : ℝ) : 0 ≤ rampUp u v x := le_max_left 0 _
lemma rampDown_nonneg (u v x : ℝ) : 0 ≤ rampDown u v x := le_max_left 0 _

lemma rampUp_le_one (u v x : ℝ) : rampUp u v x ≤ 1 :=
  max_le (by norm_num) (min_le_left 1 _)

lemma rampDown_le_one (u v x : ℝ) : rampDown u v x ≤ 1 :=
  max_le (by norm_num) (min_le_left 1 _)

lemma rampUp_eq_zero {u v x : ℝ} (huv : u < v) (hx : x ≤ u) : rampUp u v x = 0 := by
  unfold rampUp
  have h1 : (x - u) / (v - u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (by linarith), max_eq_left h1]

lemma rampUp_eq_one {u v x : ℝ} (huv : u < v) (hx : v ≤ x) : rampUp u v x = 1 := by
  unfold rampUp
  have h1 : 1 ≤ (x - u) / (v - u) := (one_le_div (by linarith)).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right (by norm_num)]

lemma rampDown_eq_one {u v x : ℝ} (huv : u < v) (hx : x ≤ u) : rampDown u v x = 1 := by
  unfold rampDown
  have h1 : 1 ≤ (v - x) / (v - u) := (one_le_div (by linarith)).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right (by norm_num)]

lemma rampDown_eq_zero {u v x : ℝ} (huv : u < v) (hx : v ≤ x) : rampDown u v x = 0 := by
  unfold rampDown
  have h1 : (v - x) / (v - u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (by linarith), max_eq_left h1]

noncomputable def phiHi (a b ε r : ℝ) : ℝ :=
  rampUp (a - ε) a r * rampDown b (b + ε) r

noncomputable def chiHi (ε d : ℝ) : ℝ :=
  rampUp (-ε) 0 d

noncomputable def phiLo (a b ε r : ℝ) : ℝ :=
  if a + 2 * ε < b then rampUp a (a + ε) r * rampDown (b - ε) b r else 0

noncomputable def chiLo (ε d : ℝ) : ℝ :=
  rampUp 0 ε d

noncomputable def sfHi (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) : SmoothF0 where
  g := fun i s y => if i = j then 𝒞 (2 * y) * phiHi a b ε (𝒞 y) * chiHi ε (𝒞 y - 2 * s) else 0
  hcont := fun i => by
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      have h1 : Continuous (fun p : ℝ × ℝ => 𝒞 (2 * p.2)) :=
        𝓋.comp (continuous_const.mul continuous_snd)
      have h2 : Continuous (fun p : ℝ × ℝ => phiHi a b ε (𝒞 p.2)) :=
        ((continuous_rampUp (a - ε) a).mul (continuous_rampDown b (b + ε))).comp
          (𝓋.comp continuous_snd)
      have h3 : Continuous (fun p : ℝ × ℝ => chiHi ε (𝒞 p.2 - 2 * p.1)) :=
        (continuous_rampUp (-ε) 0).comp ((𝓋.comp continuous_snd).sub (continuous_const.mul continuous_fst))
      exact (h1.mul h2).mul h3
    · simp only [hij, ↓reduceIte]; exact continuous_const
  hnn := fun i s y => by
    split_ifs
    · exact mul_nonneg (mul_nonneg (𝓃 _).le (mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _)))
        (rampUp_nonneg _ _ _)
    · exact le_rfl
  y_lo := 𝒢 (3 / 2)
  y_hi := 𝒢 (b + 1)
  S_hi := max 4 (b + 4)
  B0 := (b + 1) ^ 2
  hB0 := by positivity
  hylo_le := 𝓦 (by norm_num) (by linarith)
  hS_hi := le_max_left 4 _
  hbound := fun i s y => by
    split_ifs
    · by_cases hy : 𝒞 y ≤ b + 1
      · have hphi : phiHi a b ε (𝒞 y) ≤ 1 := by
          unfold phiHi; nlinarith [rampUp_nonneg (a - ε) a (𝒞 y), rampUp_le_one (a - ε) a (𝒞 y),
            rampDown_nonneg b (b + ε) (𝒞 y), rampDown_le_one b (b + ε) (𝒞 y)]
        have hchi : chiHi ε (𝒞 y - 2 * s) ≤ 1 := rampUp_le_one _ _ _
        have hexp2 : 𝒞 (2 * y) = (𝒞 y) ^ 2 := by rw [← 𝓉]; push_cast; rfl
        have hsq : 𝒞 (2 * y) ≤ (b + 1) ^ 2 := by
          rw [hexp2]; exact pow_le_pow_left₀ (𝓃 y).le hy 2
        have hnn1 : 0 ≤ 𝒞 (2 * y) * phiHi a b ε (𝒞 y) :=
          mul_nonneg (𝓃 _).le (mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _))
        calc 𝒞 (2 * y) * phiHi a b ε (𝒞 y) * chiHi ε (𝒞 y - 2 * s)
            ≤ 𝒞 (2 * y) * phiHi a b ε (𝒞 y) * 1 := by gcongr
          _ ≤ 𝒞 (2 * y) * 1 * 1 := by gcongr
          _ = 𝒞 (2 * y) := by ring
          _ ≤ (b + 1) ^ 2 := hsq
      · push Not at hy
        have hzero : rampDown b (b + ε) (𝒞 y) = 0 := rampDown_eq_zero (by linarith) (by linarith)
        simp only [phiHi, hzero, mul_zero, zero_mul]
        positivity
    · positivity
  hsupp_y := fun i s y hy => by
    split_ifs
    · rw [𝓈, not_and_or] at hy
      rcases hy with hlt | hgt
      · push Not at hlt
        have hexp : 𝒞 y < 3 / 2 := by
          have := 𝓜.mpr hlt; rwa [𝓐 (by norm_num)] at this
        have hz : rampUp (a - ε) a (𝒞 y) = 0 := rampUp_eq_zero (by linarith) (by linarith)
        simp [phiHi, hz]
      · push Not at hgt
        have hexp : b + 1 < 𝒞 y := by
          have := 𝓜.mpr hgt; rwa [𝓐 (by linarith)] at this
        have hz : rampDown b (b + ε) (𝒞 y) = 0 := rampDown_eq_zero (by linarith) (by linarith)
        simp [phiHi, hz]
    · rfl
  hsupp_s := fun i s y hs => by
    split_ifs
    · by_cases hy : 𝒞 y ≤ b + 1
      · have hs' : b + 4 < s := lt_of_le_of_lt (le_max_right 4 (b + 4)) hs
        have hz : chiHi ε (𝒞 y - 2 * s) = 0 := rampUp_eq_zero (by linarith) (by linarith)
        simp [hz]
      · push Not at hy
        have hz : rampDown b (b + ε) (𝒞 y) = 0 := rampDown_eq_zero (by linarith) (by linarith)
        simp [phiHi, hz]
    · rfl

noncomputable def sfLo (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) : SmoothF0 where
  g := fun i s y => if i = j then 𝒞 (2 * y) * phiLo a b ε (𝒞 y) * chiLo ε (𝒞 y - 2 * s) else 0
  hcont := fun i => by
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      have h1 : Continuous (fun p : ℝ × ℝ => 𝒞 (2 * p.2)) :=
        𝓋.comp (continuous_const.mul continuous_snd)
      have h2 : Continuous (fun p : ℝ × ℝ => phiLo a b ε (𝒞 p.2)) := by
        unfold phiLo
        by_cases hgap : a + 2 * ε < b
        · simp only [hgap, ↓reduceIte]
          exact ((continuous_rampUp a (a + ε)).mul (continuous_rampDown (b - ε) b)).comp
            (𝓋.comp continuous_snd)
        · simp only [hgap, ↓reduceIte]; exact continuous_const
      have h3 : Continuous (fun p : ℝ × ℝ => chiLo ε (𝒞 p.2 - 2 * p.1)) :=
        (continuous_rampUp 0 ε).comp ((𝓋.comp continuous_snd).sub (continuous_const.mul continuous_fst))
      exact (h1.mul h2).mul h3
    · simp only [hij, ↓reduceIte]; exact continuous_const
  hnn := fun i s y => by
    split_ifs
    · have hphi_nn : 0 ≤ phiLo a b ε (𝒞 y) := by
        unfold phiLo; split_ifs
        · exact mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _)
        · exact le_rfl
      exact mul_nonneg (mul_nonneg (𝓃 _).le hphi_nn) (rampUp_nonneg _ _ _)
    · exact le_rfl
  y_lo := 𝒢 (3 / 2)
  y_hi := 𝒢 (b + 1)
  S_hi := max 4 (b + 4)
  B0 := (b + 1) ^ 2
  hB0 := by positivity
  hylo_le := 𝓦 (by norm_num) (by linarith)
  hS_hi := le_max_left 4 _
  hbound := fun i s y => by
    split_ifs
    · by_cases hy : 𝒞 y ≤ b + 1
      · have hphi_nn : 0 ≤ phiLo a b ε (𝒞 y) := by
          unfold phiLo; split_ifs
          · exact mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _)
          · exact le_rfl
        have hphi : phiLo a b ε (𝒞 y) ≤ 1 := by
          unfold phiLo; split_ifs
          · nlinarith [rampUp_nonneg a (a + ε) (𝒞 y), rampUp_le_one a (a + ε) (𝒞 y),
              rampDown_nonneg (b - ε) b (𝒞 y), rampDown_le_one (b - ε) b (𝒞 y)]
          · norm_num
        have hchi : chiLo ε (𝒞 y - 2 * s) ≤ 1 := rampUp_le_one _ _ _
        have hexp2 : 𝒞 (2 * y) = (𝒞 y) ^ 2 := by rw [← 𝓉]; push_cast; rfl
        have hsq : 𝒞 (2 * y) ≤ (b + 1) ^ 2 := by
          rw [hexp2]; exact pow_le_pow_left₀ (𝓃 y).le hy 2
        have hnn1 : 0 ≤ 𝒞 (2 * y) * phiLo a b ε (𝒞 y) := mul_nonneg (𝓃 _).le hphi_nn
        calc 𝒞 (2 * y) * phiLo a b ε (𝒞 y) * chiLo ε (𝒞 y - 2 * s)
            ≤ 𝒞 (2 * y) * phiLo a b ε (𝒞 y) * 1 := by gcongr
          _ ≤ 𝒞 (2 * y) * 1 * 1 := by gcongr
          _ = 𝒞 (2 * y) := by ring
          _ ≤ (b + 1) ^ 2 := hsq
      · push Not at hy
        have hzero : phiLo a b ε (𝒞 y) = 0 := by
          unfold phiLo; split_ifs
          · rw [rampDown_eq_zero (by linarith) (by linarith), mul_zero]
          · rfl
        simp only [hzero, mul_zero, zero_mul]
        positivity
    · positivity
  hsupp_y := fun i s y hy => by
    split_ifs
    · rw [𝓈, not_and_or] at hy
      rcases hy with hlt | hgt
      · push Not at hlt
        have hexp : 𝒞 y < 3 / 2 := by
          have := 𝓜.mpr hlt; rwa [𝓐 (by norm_num)] at this
        have hz : phiLo a b ε (𝒞 y) = 0 := by
          unfold phiLo; split_ifs
          · rw [rampUp_eq_zero (by linarith) (by linarith), zero_mul]
          · rfl
        simp [hz]
      · push Not at hgt
        have hexp : b + 1 < 𝒞 y := by
          have := 𝓜.mpr hgt; rwa [𝓐 (by linarith)] at this
        have hz : phiLo a b ε (𝒞 y) = 0 := by
          unfold phiLo; split_ifs
          · rw [rampDown_eq_zero (by linarith) (by linarith), mul_zero]
          · rfl
        simp [hz]
    · rfl
  hsupp_s := fun i s y hs => by
    split_ifs
    · by_cases hy : 𝒞 y ≤ b + 1
      · have hs' : b + 4 < s := lt_of_le_of_lt (le_max_right 4 (b + 4)) hs
        have hz : chiLo ε (𝒞 y - 2 * s) = 0 := rampUp_eq_zero hε0 (by linarith)
        simp [hz]
      · push Not at hy
        have hz : phiLo a b ε (𝒞 y) = 0 := by
          unfold phiLo; split_ifs
          · rw [rampDown_eq_zero (by linarith) (by linarith), mul_zero]
          · rfl
        simp [hz]
    · rfl

lemma f0_ind_le_sfHi {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (i : Bool) (s y : ℝ) :
    f0_ind a b j i s y ≤ (sfHi a b ha hab j ε hε0 hε).f i s y := by
  unfold f0_ind SmoothF0.f sfHi
  dsimp only
  split_ifs with h1 h2
  · apply 𝒣
    have hp1 : rampUp (a - ε) a (𝒞 y) = 1 := rampUp_eq_one (by linarith) h1.2.1.1
    have hp2 : rampDown b (b + ε) (𝒞 y) = 1 := rampDown_eq_one (by linarith) h1.2.1.2
    have hc : chiHi ε (𝒞 y - 2 * s) = 1 := rampUp_eq_one (by linarith) (by linarith [h1.2.2])
    simp [phiHi, hp1, hp2, hc]
  · exfalso; exact h2 h1.1
  · exact bot_le
  · exact bot_le

lemma sfLo_le_f0_ind {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (i : Bool) (s y : ℝ) :
    (sfLo a b ha hab j ε hε0 hε).f i s y ≤ f0_ind a b j i s y := by
  unfold f0_ind SmoothF0.f sfLo
  dsimp only
  by_cases hcond : i = j ∧ 𝒞 y ∈ Set.Icc a b ∧ 2 * s < 𝒞 y
  · rw [if_pos hcond.1, if_pos hcond]
    apply 𝒣
    have hphi_nn : 0 ≤ phiLo a b ε (𝒞 y) := by
      unfold phiLo; split_ifs
      · exact mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _)
      · exact le_rfl
    have hphi_le : phiLo a b ε (𝒞 y) ≤ 1 := by
      unfold phiLo; split_ifs
      · nlinarith [rampUp_nonneg a (a + ε) (𝒞 y), rampUp_le_one a (a + ε) (𝒞 y),
          rampDown_nonneg (b - ε) b (𝒞 y), rampDown_le_one (b - ε) b (𝒞 y)]
      · norm_num
    have hchi_le : chiLo ε (𝒞 y - 2 * s) ≤ 1 := rampUp_le_one _ _ _
    have hnn1 : 0 ≤ 𝒞 (2 * y) * phiLo a b ε (𝒞 y) := mul_nonneg (𝓃 _).le hphi_nn
    calc 𝒞 (2 * y) * phiLo a b ε (𝒞 y) * chiLo ε (𝒞 y - 2 * s)
        ≤ 𝒞 (2 * y) * phiLo a b ε (𝒞 y) * 1 := by gcongr
      _ ≤ 𝒞 (2 * y) * 1 * 1 := by gcongr
      _ = 𝒞 (2 * y) := by ring
  · rw [if_neg hcond]
    by_cases hij : i = j
    · rw [if_pos hij]
      have hzero : 𝒞 (2 * y) * phiLo a b ε (𝒞 y) * chiLo ε (𝒞 y - 2 * s) = 0 := by
        by_cases hmem : 𝒞 y ∈ Set.Icc a b
        · have h2s : 𝒞 y ≤ 2 * s := by
            by_contra hlt; push Not at hlt; exact hcond ⟨hij, hmem, hlt⟩
          have hc : chiLo ε (𝒞 y - 2 * s) = 0 := rampUp_eq_zero hε0 (by linarith)
          rw [hc, mul_zero]
        · rw [𝓈, not_and_or] at hmem
          have hp : phiLo a b ε (𝒞 y) = 0 := by
            unfold phiLo; split_ifs
            · rcases hmem with hlt | hgt
              · push Not at hlt; rw [rampUp_eq_zero (by linarith) hlt.le, zero_mul]
              · push Not at hgt; rw [rampDown_eq_zero (by linarith) hgt.le, mul_zero]
            · rfl
          rw [hp, mul_zero, zero_mul]
      rw [hzero, 𝒰]
    · rw [if_neg hij, 𝒰]

/-! ### Section 5.3: Change of Variables `r = exp y` and `pairPsi` Limit -/

lemma lintegral_exp_subst (φ χ : ℝ → ℝ) (s : ℝ) :
    ∫⁻ y : ℝ, 𝒜 (𝒞 (2 * y) * φ (𝒞 y) * χ (𝒞 y - 2 * s)) =
      ∫⁻ r in Set.Ioi (0 : ℝ), 𝒜 (r * φ r * χ (r - 2 * s)) := by
  have himg : 𝒞 '' 𝒯 = Set.Ioi (0 : ℝ) := Set.image_univ.trans 𝔾
  rw [← himg, 𝔔 MeasurableSet.univ
    (fun y _ => (𝕄 y).hasDerivWithinAt) 𝕉.injOn]
  rw [Measure.restrict_univ]
  refine lintegral_congr fun y => ?_
  rw [abs_of_pos (𝓃 y), ← 𝒦 (𝓃 y).le]
  congr 1
  have hexp2 : 𝒞 (2 * y) = 𝒞 y * 𝒞 y := by rw [two_mul, 𝕊]
  rw [hexp2]; ring

noncomputable def targetInt (a b : ℝ) (j : Bool) : ℝ :=
  ∫ r in a..b, if j then (max 0 (r - 2)) ^ 2 / 2 else max 0 r * max 0 (r / 2 - 2)

lemma psiT_le_one (s : ℝ) : psiT s ≤ 1 := by
  unfold psiT
  rw [← 𝒴]
  apply 𝒣
  have : 0 ≤ 1 / s ^ 2 := by positivity
  linarith

lemma tendsto_pairPsi_approx {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool)
    (φ χ : ℕ → ℝ → ℝ)
    (hφ_cont : ∀ k, Continuous (φ k)) (hχ_cont : ∀ k, Continuous (χ k))
    (hφ_nn : ∀ k r, 0 ≤ φ k r) (hφ_le : ∀ k r, φ k r ≤ 1)
    (_hχ_nn : ∀ k d, 0 ≤ χ k d) (hχ_le : ∀ k d, χ k d ≤ 1)
    (hφ_supp : ∀ k r, r ∉ Set.Icc (3 / 2 : ℝ) (b + 1) → φ k r = 0)
    (hχ_supp : ∀ k d, d ≤ -1 → χ k d = 0)
    (hφ_lim : ∀ r, r ≠ a → r ≠ b →
      Tendsto (fun k => φ k r) atTop (𝓝 (if r ∈ Set.Icc a b then (1 : ℝ) else 0)))
    (hχ_lim : ∀ d, d ≠ 0 →
      Tendsto (fun k => χ k d) atTop (𝓝 (if 0 < d then (1 : ℝ) else 0))) :
    Tendsto (fun k => pairPsi (fun i s =>
      ∫⁻ y : ℝ, if i = j then 𝒜 (𝒞 (2 * y) * φ k (𝒞 y) * χ k (𝒞 y - 2 * s)) else 0))
      atTop (𝓝 (𝒜 (targetInt a b j))) := by
  have hae_ab : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), r ≠ a ∧ r ≠ b := by
    refine ae_restrict_of_ae ?_
    have hzero : volume ({a, b} : Set ℝ) = 0 := by
      rw [Set.insert_eq]
      exact measure_union_null 𝓎 𝓎
    have hcomp : ({r : ℝ | r ≠ a ∧ r ≠ b}ᶜ : Set ℝ) = {a, b} := by
      ext r; simp [or_iff_not_imp_left]
    exact 𝓛.mpr (by rw [hcomp]; exact hzero)
  have hS_bd : ∀ k r, r ∈ Set.Icc (3 / 2 : ℝ) (b + 1) → ∀ s, b + 2 < s → χ k (r - 2 * s) = 0 := by
    intro k r hr s hs
    exact hχ_supp k (r - 2 * s) (by linarith [hr.2])
  cases j
  · -- Case `j = false`
    have hsimp : ∀ k, pairPsi (fun i s =>
        ∫⁻ y : ℝ, if i = false then 𝒜 (𝒞 (2 * y) * φ k (𝒞 y) * χ k (𝒞 y - 2 * s)) else 0) =
        ∫⁻ r in Set.Ioi (0 : ℝ), 𝒜 (r * φ k r) *
          ∫⁻ s in Set.Ici (2 : ℝ), 𝒜 (χ k (r - 2 * s)) := by
      intro k
      unfold pairPsi
      simp only [↓reduceIte, 𝕍, lintegral_zero, mul_zero, add_zero]
      have h1 : ∀ s : ℝ, (∫⁻ y : ℝ, 𝒜 (𝒞 (2 * y) * φ k (𝒞 y) * χ k (𝒞 y - 2 * s))) =
          ∫⁻ r in Set.Ioi (0 : ℝ), 𝒜 (r * φ k r * χ k (r - 2 * s)) :=
        fun s => lintegral_exp_subst (φ k) (χ k) s
      simp_rw [h1]
      have hmeas2 : Measurable (𝒧 fun s r : ℝ => 𝒜 (r * φ k r * χ k (r - 2 * s))) :=
        𝒨.comp
          (((measurable_snd.mul ((hφ_cont k).measurable.comp measurable_snd)).mul
            ((hχ_cont k).measurable.comp (measurable_snd.sub (measurable_const.mul measurable_fst)))))
      rw [𝓢 hmeas2.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [← lintegral_const_mul' _ _ 𝒡]
      refine setLIntegral_congr_fun measurableSet_Ici fun s _ => ?_
      rw [← 𝒦 (mul_nonneg (le_of_lt hr) (hφ_nn k r))]
    simp_rw [hsimp]
    -- Outer DCT over `Set.Ioi 0`
    let bd : ℝ → ℝ≥0∞ := 𝓘 (Set.Icc (3 / 2 : ℝ) (b + 1)) (fun _ => 𝒜 ((b + 1) * b))
    have hbd_ne : (∫⁻ r in Set.Ioi (0 : ℝ), bd r) ≠ ∞ := ne_of_lt <|
      calc ∫⁻ r in Set.Ioi (0 : ℝ), bd r
          ≤ ∫⁻ r, bd r := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = 𝒜 ((b + 1) * b) * volume (Set.Icc (3 / 2 : ℝ) (b + 1)) :=
            lintegral_indicator_const measurableSet_Icc _
        _ < ∞ := by
            rw [𝒼]
            exact 𝒲 𝒭 𝒭
    have hmeas_out : ∀ k, Measurable (fun r : ℝ => 𝒜 (r * φ k r) * ∫⁻ s in Set.Ici (2 : ℝ), 𝒜 (χ k (r - 2 * s))) := fun k => by
      refine (𝒨.comp (measurable_id.mul (hφ_cont k).measurable)).mul ?_
      exact Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ici (2 : ℝ)))
        (f := fun p : ℝ × ℝ => 𝒜 (χ k (p.1 - 2 * p.2)))
        (𝒨.comp ((hχ_cont k).measurable.comp (measurable_fst.sub (measurable_const.mul measurable_snd))))
    have hle_bd : ∀ k, ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), 𝒜 (r * φ k r) * (∫⁻ s in Set.Ici (2 : ℝ), 𝒜 (χ k (r - 2 * s))) ≤ bd r := by
      intro k
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_
      by_cases hmem : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1)
      · dsimp only [bd]; rw [𝒥 hmem]
        have hinner : (∫⁻ s in Set.Ici (2 : ℝ), 𝒜 (χ k (r - 2 * s))) ≤ 𝒜 b := by
          have hsub : (∫⁻ s in Set.Ici (2 : ℝ), 𝒜 (χ k (r - 2 * s))) ≤
              ∫⁻ s in Set.Icc (2 : ℝ) (b + 2), 1 := by
            rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Icc]
            refine lintegral_mono fun s => ?_
            by_cases hs2 : (2 : ℝ) ≤ s
            · rw [𝒥 (show s ∈ Set.Ici (2 : ℝ) from hs2)]
              by_cases hsb : s ≤ b + 2
              · rw [𝒥 (show s ∈ Set.Icc (2 : ℝ) (b + 2) from ⟨hs2, hsb⟩)]
                rw [← 𝒴]; exact 𝒣 (hχ_le k _)
              · push Not at hsb
                rw [hS_bd k r hmem s hsb, 𝒰]; exact bot_le
            · rw [𝒤 (show s ∉ Set.Ici (2 : ℝ) from hs2)]; exact bot_le
          calc ∫⁻ s in Set.Ici (2 : ℝ), 𝒜 (χ k (r - 2 * s))
              ≤ ∫⁻ _ in Set.Icc (2 : ℝ) (b + 2), (1 : ℝ≥0∞) := hsub
            _ = 𝒜 b := by rw [setLIntegral_const, one_mul, 𝒼]; congr 1; ring
        have h1 : 𝒜 (r * φ k r) ≤ 𝒜 (b + 1) := by
          apply 𝒣
          nlinarith [hmem.1, hmem.2, hφ_nn k r, hφ_le k r]
        calc 𝒜 (r * φ k r) * (∫⁻ s in Set.Ici (2 : ℝ), 𝒜 (χ k (r - 2 * s)))
            ≤ 𝒜 (b + 1) * 𝒜 b := mul_le_mul' h1 hinner
          _ = 𝒜 ((b + 1) * b) := (𝒦 (by linarith)).symm
      · rw [hφ_supp k r hmem, mul_zero, 𝒰, zero_mul]; exact bot_le
    have hpt : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Tendsto (fun k => 𝒜 (r * φ k r) * ∫⁻ s in Set.Ici (2 : ℝ), 𝒜 (χ k (r - 2 * s)))
          atTop (𝓝 (if r ∈ Set.Icc a b then 𝒜 (max 0 r * max 0 (r / 2 - 2)) else 0)) := by
      filter_upwards [hae_ab, ae_restrict_mem measurableSet_Ioi] with r ⟨hra, hrb⟩ hr0
      rw [𝒻] at hr0
      by_cases hmem : r ∈ Set.Icc a b
      · rw [if_pos hmem]
        have hφ1 : Tendsto (fun k => 𝒜 (r * φ k r)) atTop (𝓝 (𝒜 r)) := by
          have h1 := ((hφ_lim r hra hrb).const_mul r)
          simp only [hmem, ↓reduceIte, mul_one] at h1
          exact (𝒸.tendsto r).comp h1
        -- Inner DCT over `Set.Ici 2`
        have hmem_big : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1) := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        have hinner_lim : Tendsto (fun k => ∫⁻ s in Set.Ici (2 : ℝ), 𝒜 (χ k (r - 2 * s)))
            atTop (𝓝 (𝒜 (max 0 (r / 2 - 2)))) := by
          let bdi : ℝ → ℝ≥0∞ := 𝓘 (Set.Icc (2 : ℝ) (b + 2)) (fun _ => 1)
          have hbdi_ne : (∫⁻ s in Set.Ici (2 : ℝ), bdi s) ≠ ∞ := ne_of_lt <|
            calc ∫⁻ s in Set.Ici (2 : ℝ), bdi s
                ≤ ∫⁻ s, bdi s := lintegral_mono' Measure.restrict_le_self le_rfl
              _ = 1 * volume (Set.Icc (2 : ℝ) (b + 2)) := lintegral_indicator_const measurableSet_Icc 1
              _ < ∞ := by rw [one_mul, 𝒼]; exact 𝒭
          have hae_s : ∀ᵐ s ∂(volume.restrict (Set.Ici (2 : ℝ))), s ≠ r / 2 := by
            refine ae_restrict_of_ae ?_
            exact 𝓛.mpr (by simp [𝓎])
          have hconv := 𝒺
            (μ := volume.restrict (Set.Ici (2 : ℝ)))
            (F := fun k s => 𝒜 (χ k (r - 2 * s)))
            (f := fun s => if 2 * s < r then (1 : ℝ≥0∞) else 0)
            (bound := bdi)
            (fun k => 𝒨.comp ((hχ_cont k).measurable.comp (measurable_const.sub (measurable_const.mul measurable_id))))
            (fun k => ae_restrict_of_forall_mem measurableSet_Ici fun s hs => by
              dsimp only [bdi]
              by_cases hsb : s ≤ b + 2
              · rw [𝒥 (show s ∈ Set.Icc (2 : ℝ) (b + 2) from ⟨hs, hsb⟩)]
                rw [← 𝒴]; exact 𝒣 (hχ_le k _)
              · push Not at hsb
                rw [hS_bd k r hmem_big s hsb, 𝒰]; exact bot_le)
            hbdi_ne
            (by
              filter_upwards [hae_s] with s hs
              have hne : r - 2 * s ≠ 0 := by intro heq; apply hs; linarith
              have hlim := (𝒸.tendsto _).comp (hχ_lim (r - 2 * s) hne)
              have hiff : (0 < r - 2 * s) ↔ (2 * s < r) := by constructor <;> intro h <;> linarith
              simpa [𝓄, hiff, apply_ite 𝒜] using hlim)
          have hval : (∫⁻ s in Set.Ici (2 : ℝ), if 2 * s < r then (1 : ℝ≥0∞) else 0) = 𝒜 (max 0 (r / 2 - 2)) := by
            have hEq : (∫⁻ s in Set.Ici (2 : ℝ), if 2 * s < r then (1 : ℝ≥0∞) else 0) =
                volume (Set.Ico (2 : ℝ) (r / 2)) := by
              rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator_one measurableSet_Ico]
              refine lintegral_congr fun s => ?_
              by_cases hs : (2 : ℝ) ≤ s
              · rw [𝒥 (show s ∈ Set.Ici (2 : ℝ) from hs)]
                by_cases hlt : 2 * s < r
                · rw [if_pos hlt, 𝒥 (show s ∈ Set.Ico (2 : ℝ) (r / 2) from ⟨hs, by linarith⟩)]; rfl
                · rw [if_neg hlt, 𝒤 (by simp only [𝓼, not_and_or]; right; linarith)]
              · rw [𝒤 (show s ∉ Set.Ici (2 : ℝ) from hs), 𝒤 (by simp only [𝓼, not_and_or]; left; exact hs)]
            rw [hEq, 𝔸]
            by_cases hr4 : 0 ≤ r / 2 - 2
            · rw [max_eq_right hr4]
            · push Not at hr4; rw [max_eq_left hr4.le, 𝔦 hr4.le, 𝒰]
          rwa [hval] at hconv
        have hmul := 𝓔 hφ1 (Or.inr 𝒡) hinner_lim (Or.inr 𝒡)
        have heq : 𝒜 r * 𝒜 (max 0 (r / 2 - 2)) = 𝒜 (max 0 r * max 0 (r / 2 - 2)) := by
          rw [← 𝒦 (le_of_lt hr0), max_eq_right (le_of_lt hr0)]
        rwa [heq] at hmul
      · rw [if_neg hmem]
        by_cases hmem_big : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1)
        · have hφ0 : Tendsto (fun k => 𝒜 (r * φ k r)) atTop (𝓝 0) := by
            have h1 := ((hφ_lim r hra hrb).const_mul r)
            simp only [hmem, ↓reduceIte, mul_zero] at h1
            simpa [𝓄, 𝒰] using (𝒸.tendsto 0).comp h1
          have hbd_in : ∀ k, (∫⁻ s in Set.Ici (2 : ℝ), 𝒜 (χ k (r - 2 * s))) ≤ 𝒜 b := fun k => by
            have hsub : (∫⁻ s in Set.Ici (2 : ℝ), 𝒜 (χ k (r - 2 * s))) ≤
                ∫⁻ _ in Set.Icc (2 : ℝ) (b + 2), (1 : ℝ≥0∞) := by
              rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Icc]
              refine lintegral_mono fun s => ?_
              by_cases hs2 : (2 : ℝ) ≤ s
              · rw [𝒥 (show s ∈ Set.Ici (2 : ℝ) from hs2)]
                by_cases hsb : s ≤ b + 2
                · rw [𝒥 (show s ∈ Set.Icc (2 : ℝ) (b + 2) from ⟨hs2, hsb⟩)]
                  rw [← 𝒴]; exact 𝒣 (hχ_le k _)
                · push Not at hsb
                  rw [hS_bd k r hmem_big s hsb, 𝒰]; exact bot_le
              · rw [𝒤 (show s ∉ Set.Ici (2 : ℝ) from hs2)]; exact bot_le
            calc ∫⁻ s in Set.Ici (2 : ℝ), 𝒜 (χ k (r - 2 * s))
                ≤ ∫⁻ _ in Set.Icc (2 : ℝ) (b + 2), (1 : ℝ≥0∞) := hsub
              _ = 𝒜 b := by rw [setLIntegral_const, one_mul, 𝒼]; congr 1; ring
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using 𝓆 (b := 𝒜 b) hφ0 (Or.inr 𝒡))
            (fun _ => bot_le) (fun k => mul_le_mul' le_rfl (hbd_in k))
        · have hconst0 : (fun k => 𝒜 (r * φ k r) * ∫⁻ s in Set.Ici (2 : ℝ), 𝒜 (χ k (r - 2 * s))) =
              fun _ => 0 := by ext k; rw [hφ_supp k r hmem_big, mul_zero, 𝒰, zero_mul]
          rw [hconst0]; exact tendsto_const_nhds
    have hlim := 𝒺
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun k r => 𝒜 (r * φ k r) * ∫⁻ s in Set.Ici (2 : ℝ), 𝒜 (χ k (r - 2 * s)))
      (f := fun r => if r ∈ Set.Icc a b then 𝒜 (max 0 r * max 0 (r / 2 - 2)) else 0)
      (bound := bd) hmeas_out hle_bd hbd_ne hpt
    -- Compute the limit integral
    have hval : (∫⁻ r in Set.Ioi (0 : ℝ), if r ∈ Set.Icc a b then 𝒜 (max 0 r * max 0 (r / 2 - 2)) else 0) = 𝒜 (targetInt a b false) := by
      have hEq1 : (∫⁻ r in Set.Ioi (0 : ℝ), if r ∈ Set.Icc a b then 𝒜 (max 0 r * max 0 (r / 2 - 2)) else 0) =
          ∫⁻ r in Set.Icc a b, 𝒜 (max 0 r * max 0 (r / 2 - 2)) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun r => ?_
        by_cases hmem : r ∈ Set.Icc a b
        · have hr0 : r ∈ Set.Ioi (0 : ℝ) := by simp only [𝒻]; linarith [hmem.1]
          rw [𝒥 hr0, if_pos hmem, 𝒥 hmem]
        · rw [𝒤 hmem]
          by_cases hr0 : r ∈ Set.Ioi (0 : ℝ)
          · rw [𝒥 hr0, if_neg hmem]
          · rw [𝒤 hr0]
      rw [hEq1, ← setLIntegral_congr Ioc_ae_eq_Icc]
      unfold targetInt
      simp only [𝒝, ↓reduceIte]
      rw [intervalIntegral.integral_of_le hab]
      have hcont : Continuous (fun r : ℝ => max 0 r * max 0 (r / 2 - 2)) :=
        (continuous_const.max continuous_id).mul (continuous_const.max ((continuous_id.div_const 2).sub continuous_const))
      have hint : IntegrableOn (fun r : ℝ => max 0 r * max 0 (r / 2 - 2)) (Set.Ioc a b) volume :=
        (hcont.integrableOn_Icc (a := a) (b := b)).mono_set 𝔁
      exact (ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun r => mul_nonneg (le_max_left 0 r) (le_max_left 0 _))).symm
    rwa [hval] at hlim
  · -- Case `j = true`
    have hsimp : ∀ k, pairPsi (fun i s =>
        ∫⁻ y : ℝ, if i = true then 𝒜 (𝒞 (2 * y) * φ k (𝒞 y) * χ k (𝒞 y - 2 * s)) else 0) =
        ∫⁻ r in Set.Ioi (0 : ℝ), 𝒜 (r * φ k r) *
          ∫⁻ s in Set.Ici (1 : ℝ), psiT s * 𝒜 (χ k (r - 2 * s)) := by
      intro k
      unfold pairPsi
      simp only [𝒝, ↓reduceIte, lintegral_zero, zero_add]
      have h1 : ∀ s : ℝ, (∫⁻ y : ℝ, 𝒜 (𝒞 (2 * y) * φ k (𝒞 y) * χ k (𝒞 y - 2 * s))) =
          ∫⁻ r in Set.Ioi (0 : ℝ), 𝒜 (r * φ k r * χ k (r - 2 * s)) :=
        fun s => lintegral_exp_subst (φ k) (χ k) s
      simp_rw [h1]
      have h2 : ∀ s : ℝ, psiT s * (∫⁻ r in Set.Ioi (0 : ℝ), 𝒜 (r * φ k r * χ k (r - 2 * s))) =
          ∫⁻ r in Set.Ioi (0 : ℝ), psiT s * 𝒜 (r * φ k r * χ k (r - 2 * s)) :=
        fun s => (lintegral_const_mul' _ _ 𝒡).symm
      simp_rw [h2]
      have hmeas2 : Measurable (𝒧 fun s r : ℝ => psiT s * 𝒜 (r * φ k r * χ k (r - 2 * s))) :=
        (measurable_psiT.comp measurable_fst).mul
          (𝒨.comp
            ((measurable_snd.mul ((hφ_cont k).measurable.comp measurable_snd)).mul
              ((hχ_cont k).measurable.comp (measurable_snd.sub (measurable_const.mul measurable_fst)))))
      rw [𝓢 hmeas2.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [← lintegral_const_mul' _ _ 𝒡]
      refine setLIntegral_congr_fun measurableSet_Ici fun s _ => ?_
      rw [mul_left_comm, ← 𝒦 (mul_nonneg (le_of_lt hr) (hφ_nn k r))]
    simp_rw [hsimp]
    -- Outer DCT over `Set.Ioi 0`
    let bd : ℝ → ℝ≥0∞ := 𝓘 (Set.Icc (3 / 2 : ℝ) (b + 1)) (fun _ => 𝒜 ((b + 1) ^ 2))
    have hbd_ne : (∫⁻ r in Set.Ioi (0 : ℝ), bd r) ≠ ∞ := ne_of_lt <|
      calc ∫⁻ r in Set.Ioi (0 : ℝ), bd r
          ≤ ∫⁻ r, bd r := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = 𝒜 ((b + 1) ^ 2) * volume (Set.Icc (3 / 2 : ℝ) (b + 1)) :=
            lintegral_indicator_const measurableSet_Icc _
        _ < ∞ := by
            rw [𝒼]
            exact 𝒲 𝒭 𝒭
    have hmeas_out : ∀ k, Measurable (fun r : ℝ => 𝒜 (r * φ k r) * ∫⁻ s in Set.Ici (1 : ℝ), psiT s * 𝒜 (χ k (r - 2 * s))) := fun k => by
      refine (𝒨.comp (measurable_id.mul (hφ_cont k).measurable)).mul ?_
      exact Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ici (1 : ℝ)))
        (f := fun p : ℝ × ℝ => psiT p.2 * 𝒜 (χ k (p.1 - 2 * p.2)))
        ((measurable_psiT.comp measurable_snd).mul
          (𝒨.comp ((hχ_cont k).measurable.comp (measurable_fst.sub (measurable_const.mul measurable_snd)))))
    have hinner_bd : ∀ k r, r ∈ Set.Icc (3 / 2 : ℝ) (b + 1) →
        (∫⁻ s in Set.Ici (1 : ℝ), psiT s * 𝒜 (χ k (r - 2 * s))) ≤ 𝒜 (b + 1) := by
      intro k r hmem
      have hsub : (∫⁻ s in Set.Ici (1 : ℝ), psiT s * 𝒜 (χ k (r - 2 * s))) ≤
          ∫⁻ _ in Set.Icc (1 : ℝ) (b + 2), (1 : ℝ≥0∞) := by
        rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_mono fun s => ?_
        by_cases hs1 : (1 : ℝ) ≤ s
        · rw [𝒥 (show s ∈ Set.Ici (1 : ℝ) from hs1)]
          by_cases hsb : s ≤ b + 2
          · rw [𝒥 (show s ∈ Set.Icc (1 : ℝ) (b + 2) from ⟨hs1, hsb⟩)]
            calc psiT s * 𝒜 (χ k (r - 2 * s))
                ≤ 1 * 𝒜 1 := mul_le_mul' (psiT_le_one s) (𝒣 (hχ_le k _))
              _ = 1 := by simp
          · push Not at hsb
            rw [hS_bd k r hmem s hsb, 𝒰, mul_zero]; exact bot_le
        · rw [𝒤 (show s ∉ Set.Ici (1 : ℝ) from hs1)]; exact bot_le
      calc ∫⁻ s in Set.Ici (1 : ℝ), psiT s * 𝒜 (χ k (r - 2 * s))
          ≤ ∫⁻ _ in Set.Icc (1 : ℝ) (b + 2), (1 : ℝ≥0∞) := hsub
        _ = 𝒜 (b + 1) := by rw [setLIntegral_const, one_mul, 𝒼]; congr 1; ring
    have hle_bd : ∀ k, ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), 𝒜 (r * φ k r) * (∫⁻ s in Set.Ici (1 : ℝ), psiT s * 𝒜 (χ k (r - 2 * s))) ≤ bd r := by
      intro k
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_
      by_cases hmem : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1)
      · dsimp only [bd]; rw [𝒥 hmem]
        have h1 : 𝒜 (r * φ k r) ≤ 𝒜 (b + 1) := by
          apply 𝒣
          nlinarith [hmem.1, hmem.2, hφ_nn k r, hφ_le k r]
        calc 𝒜 (r * φ k r) * (∫⁻ s in Set.Ici (1 : ℝ), psiT s * 𝒜 (χ k (r - 2 * s)))
            ≤ 𝒜 (b + 1) * 𝒜 (b + 1) := mul_le_mul' h1 (hinner_bd k r hmem)
          _ = 𝒜 ((b + 1) ^ 2) := by rw [← 𝒦 (by linarith), sq]
      · rw [hφ_supp k r hmem, mul_zero, 𝒰, zero_mul]; exact bot_le
    have hpt : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Tendsto (fun k => 𝒜 (r * φ k r) * ∫⁻ s in Set.Ici (1 : ℝ), psiT s * 𝒜 (χ k (r - 2 * s)))
          atTop (𝓝 (if r ∈ Set.Icc a b then 𝒜 ((max 0 (r - 2)) ^ 2 / 2) else 0)) := by
      filter_upwards [hae_ab, ae_restrict_mem measurableSet_Ioi] with r ⟨hra, hrb⟩ hr0
      rw [𝒻] at hr0
      by_cases hmem : r ∈ Set.Icc a b
      · rw [if_pos hmem]
        have hr2 : (2 : ℝ) ≤ r := le_trans ha hmem.1
        have hφ1 : Tendsto (fun k => 𝒜 (r * φ k r)) atTop (𝓝 (𝒜 r)) := by
          have h1 := ((hφ_lim r hra hrb).const_mul r)
          simp only [hmem, ↓reduceIte, mul_one] at h1
          exact (𝒸.tendsto r).comp h1
        have hmem_big : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1) := ⟨by linarith, by linarith [hmem.2]⟩
        have hinner_lim : Tendsto (fun k => ∫⁻ s in Set.Ici (1 : ℝ), psiT s * 𝒜 (χ k (r - 2 * s)))
            atTop (𝓝 (𝒜 ((r / 2 + (r / 2)⁻¹) - (1 + 1⁻¹)))) := by
          let bdi : ℝ → ℝ≥0∞ := 𝓘 (Set.Icc (1 : ℝ) (b + 2)) (fun _ => 1)
          have hbdi_ne : (∫⁻ s in Set.Ici (1 : ℝ), bdi s) ≠ ∞ := ne_of_lt <|
            calc ∫⁻ s in Set.Ici (1 : ℝ), bdi s
                ≤ ∫⁻ s, bdi s := lintegral_mono' Measure.restrict_le_self le_rfl
              _ = 1 * volume (Set.Icc (1 : ℝ) (b + 2)) := lintegral_indicator_const measurableSet_Icc 1
              _ < ∞ := by rw [one_mul, 𝒼]; exact 𝒭
          have hae_s : ∀ᵐ s ∂(volume.restrict (Set.Ici (1 : ℝ))), s ≠ r / 2 := by
            refine ae_restrict_of_ae ?_
            exact 𝓛.mpr (by simp [𝓎])
          have hconv := 𝒺
            (μ := volume.restrict (Set.Ici (1 : ℝ)))
            (F := fun k s => psiT s * 𝒜 (χ k (r - 2 * s)))
            (f := fun s => psiT s * (if 2 * s < r then (1 : ℝ≥0∞) else 0))
            (bound := bdi)
            (fun k => measurable_psiT.mul
              (𝒨.comp ((hχ_cont k).measurable.comp (measurable_const.sub (measurable_const.mul measurable_id)))))
            (fun k => ae_restrict_of_forall_mem measurableSet_Ici fun s hs => by
              dsimp only [bdi]
              by_cases hsb : s ≤ b + 2
              · rw [𝒥 (show s ∈ Set.Icc (1 : ℝ) (b + 2) from ⟨hs, hsb⟩)]
                calc psiT s * 𝒜 (χ k (r - 2 * s))
                    ≤ 1 * 𝒜 1 := mul_le_mul' (psiT_le_one s) (𝒣 (hχ_le k _))
                  _ = 1 := by simp
              · push Not at hsb
                rw [hS_bd k r hmem_big s hsb, 𝒰, mul_zero]; exact bot_le)
            hbdi_ne
            (by
              filter_upwards [hae_s] with s hs
              have hne : r - 2 * s ≠ 0 := by intro heq; apply hs; linarith
              have hlim := (𝒸.tendsto _).comp (hχ_lim (r - 2 * s) hne)
              have hiff : (0 < r - 2 * s) ↔ (2 * s < r) := by constructor <;> intro h <;> linarith
              have hlim' : Tendsto (fun k => 𝒜 (χ k (r - 2 * s))) atTop (𝓝 (if 2 * s < r then (1 : ℝ≥0∞) else 0)) := by
                simpa [𝓄, hiff, apply_ite 𝒜] using hlim
              exact 𝓁 hlim' (Or.inr 𝒡))
          have hval : (∫⁻ s in Set.Ici (1 : ℝ), psiT s * (if 2 * s < r then (1 : ℝ≥0∞) else 0)) = 𝒜 ((r / 2 + (r / 2)⁻¹) - (1 + 1⁻¹)) := by
            have hEq : (∫⁻ s in Set.Ici (1 : ℝ), psiT s * (if 2 * s < r then (1 : ℝ≥0∞) else 0)) =
                ∫⁻ s in Set.Ico (1 : ℝ) (r / 2), psiT s := by
              rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ico]
              refine lintegral_congr fun s => ?_
              by_cases hs : (1 : ℝ) ≤ s
              · rw [𝒥 (show s ∈ Set.Ici (1 : ℝ) from hs)]
                by_cases hlt : 2 * s < r
                · rw [if_pos hlt, mul_one, 𝒥 (show s ∈ Set.Ico (1 : ℝ) (r / 2) from ⟨hs, by linarith⟩)]
                · rw [if_neg hlt, mul_zero, 𝒤 (by simp only [𝓼, not_and_or]; right; linarith)]
              · rw [𝒤 (show s ∉ Set.Ici (1 : ℝ) from hs), 𝒤 (by simp only [𝓼, not_and_or]; left; exact hs)]
            rw [hEq, setLIntegral_congr Ico_ae_eq_Icc, lintegral_psiT_Icc le_rfl (by linarith)]
          rwa [hval] at hconv
        have hmul := 𝓔 hφ1 (Or.inr 𝒡) hinner_lim (Or.inr 𝒡)
        have heq : 𝒜 r * 𝒜 ((r / 2 + (r / 2)⁻¹) - (1 + 1⁻¹)) = 𝒜 ((max 0 (r - 2)) ^ 2 / 2) := by
          rw [← 𝒦 (le_of_lt hr0), max_eq_right (by linarith)]
          congr 1; field_simp; ring
        rwa [heq] at hmul
      · rw [if_neg hmem]
        by_cases hmem_big : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1)
        · have hφ0 : Tendsto (fun k => 𝒜 (r * φ k r)) atTop (𝓝 0) := by
            have h1 := ((hφ_lim r hra hrb).const_mul r)
            simp only [hmem, ↓reduceIte, mul_zero] at h1
            simpa [𝓄, 𝒰] using (𝒸.tendsto 0).comp h1
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using 𝓆 (b := 𝒜 (b + 1)) hφ0 (Or.inr 𝒡))
            (fun _ => bot_le) (fun k => mul_le_mul' le_rfl (hinner_bd k r hmem_big))
        · have hconst0 : (fun k => 𝒜 (r * φ k r) * ∫⁻ s in Set.Ici (1 : ℝ), psiT s * 𝒜 (χ k (r - 2 * s))) =
              fun _ => 0 := by ext k; rw [hφ_supp k r hmem_big, mul_zero, 𝒰, zero_mul]
          rw [hconst0]; exact tendsto_const_nhds
    have hlim := 𝒺
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun k r => 𝒜 (r * φ k r) * ∫⁻ s in Set.Ici (1 : ℝ), psiT s * 𝒜 (χ k (r - 2 * s)))
      (f := fun r => if r ∈ Set.Icc a b then 𝒜 ((max 0 (r - 2)) ^ 2 / 2) else 0)
      (bound := bd) hmeas_out hle_bd hbd_ne hpt
    have hval : (∫⁻ r in Set.Ioi (0 : ℝ), if r ∈ Set.Icc a b then 𝒜 ((max 0 (r - 2)) ^ 2 / 2) else 0) = 𝒜 (targetInt a b true) := by
      have hEq1 : (∫⁻ r in Set.Ioi (0 : ℝ), if r ∈ Set.Icc a b then 𝒜 ((max 0 (r - 2)) ^ 2 / 2) else 0) =
          ∫⁻ r in Set.Icc a b, 𝒜 ((max 0 (r - 2)) ^ 2 / 2) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun r => ?_
        by_cases hmem : r ∈ Set.Icc a b
        · have hr0 : r ∈ Set.Ioi (0 : ℝ) := by simp only [𝒻]; linarith [hmem.1]
          rw [𝒥 hr0, if_pos hmem, 𝒥 hmem]
        · rw [𝒤 hmem]
          by_cases hr0 : r ∈ Set.Ioi (0 : ℝ)
          · rw [𝒥 hr0, if_neg hmem]
          · rw [𝒤 hr0]
      rw [hEq1, ← setLIntegral_congr Ioc_ae_eq_Icc]
      unfold targetInt
      simp only [↓reduceIte]
      rw [intervalIntegral.integral_of_le hab]
      have hcont : Continuous (fun r : ℝ => (max 0 (r - 2)) ^ 2 / 2) :=
        (((continuous_const.max (continuous_id.sub continuous_const)).pow 2).div_const 2)
      have hint : IntegrableOn (fun r : ℝ => (max 0 (r - 2)) ^ 2 / 2) (Set.Ioc a b) volume :=
        (hcont.integrableOn_Icc (a := a) (b := b)).mono_set 𝔁
      exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun r => by positivity)).symm
    rwa [hval] at hlim

/-! ### Section 5.4: Final Limit Theorem for All `a ≤ b` -/

lemma exp_gamma_div_M_val :
    𝒞 𝒪 / M_val =
      (3 / 16) * (hitTotal false 2 𝒯).toReal / (∫ x, x ∂muRen) := by
  unfold M_val
  have hu2 : (hitTotal false 2 𝒯).toReal ≠ 0 :=
    (𝓬 hitTotal_false_two_pos.ne' hitTotal_false_two_ne_top).ne'
  have hmu : (∫ x, x ∂muRen) ≠ 0 := integral_muRen_pos.ne'
  have hexp : 𝒞 𝒪 ≠ 0 := (𝓃 _).ne'
  field_simp

lemma tendsto_main_ge_two
    (hRen : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℕ → Measure ℝ),
      P 0 = Measure.dirac 0 → (∀ n, P (n + 1) = (P n).conv μ) →
      (∀ a r : ℝ, μ {x : ℝ | ∃ k : ℤ, x = a + k * r} ≠ 1) →
      MemLp id 2 μ → 0 < (∫ x, x ∂μ) →
      (∫⁻ x, 𝒜 (𝒞 (-(1 * x))) ∂μ) < 1 →
      ((∀ H : ℝ → ℝ, Continuous H →
        (∑' k : ℤ, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1), ‖H x‖ₑ) ≠ ∞ →
        Tendsto (fun y : ℝ => ∑' n : ℕ, ∫ s, H (y - s) ∂P n)
          atTop (𝓝 ((∫ x, H x) / (∫ x, x ∂μ)))) ∧
       ∀ ell : ℝ, ∃ C : ℝ, ∀ y, Measure.sum P (Set.Icc y (y + ell)) ≤ 𝒜 C))
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool) (U R : ℝ → ℝ)
    (hU : Tendsto U atTop atTop) (hRU : Tendsto (fun z => R z / U z) atTop (𝓝 2)) :
    Tendsto (fun z => 𝒜 ((U z) ^ 2) * (∑' n : ℕ, q a b j n false (R z / U z) (R z))) atTop
      (𝓝 (𝒜 (𝒞 𝒪 / M_val * targetInt a b j))) := by
  have hR_top : Tendsto R atTop atTop := by
    have hmul : Tendsto (fun z => (R z / U z) * U z) atTop atTop := 𝓪 (by norm_num) hRU hU
    refine hmul.congr' ?_
    filter_upwards [hU.eventually_gt_atTop 0] with z hz
    exact div_mul_cancel₀ (R z) hz.ne'
  have hlogR_top : Tendsto (fun z => 𝒢 (R z)) atTop atTop :=
    𝔹.comp hR_top
  have hUR_sq : Tendsto (fun z => 𝒜 ((U z / R z) ^ 2)) atTop (𝓝 (𝒜 (1 / 4))) := by
    have hinv : Tendsto (fun z => (R z / U z)⁻¹) atTop (𝓝 (2 : ℝ)⁻¹) := hRU.inv₀ (by norm_num)
    have hsq : Tendsto (fun z => (U z / R z) ^ 2) atTop (𝓝 (1 / 4 : ℝ)) := by
      have h1 := hinv.pow 2
      have hEq : (fun z => ((R z / U z)⁻¹) ^ 2) = fun z => (U z / R z) ^ 2 := by
        ext z; rw [inv_div]
      rw [hEq] at h1
      simpa [show ((2 : ℝ)⁻¹) ^ 2 = 1 / 4 by norm_num] using h1
    exact (𝒸.tendsto (1 / 4)).comp hsq
  -- Rewrite LHS eventually as `ENNReal.ofReal ((U z / R z) ^ 2) * F_total (f0_ind a b j) false (R z / U z) (log (R z))`
  let g : ℝ → ℝ≥0∞ := fun z => 𝒜 ((U z) ^ 2) * (∑' n : ℕ, q a b j n false (R z / U z) (R z))
  have hg_ev : ∀ᶠ z in atTop,
      g z = 𝒜 ((U z / R z) ^ 2) * F_total (f0_ind a b j) false (R z / U z) (𝒢 (R z)) := by
    filter_upwards [hR_top.eventually_gt_atTop 0,
      hRU.eventually (eventually_gt_nhds (show (3 / 2 : ℝ) < 2 by norm_num))] with z hRz hs
    dsimp only [g, F_total]
    have hR2 : (R z) ^ 2 = 𝒞 (2 * 𝒢 (R z)) := by
      rw [mul_comm, 𝕇, 𝓐 hRz, 𝔺]
    have hfactor : 𝒜 ((U z) ^ 2) = 𝒜 ((U z / R z) ^ 2) * 𝒜 (𝒞 (2 * 𝒢 (R z))) := by
      rw [← hR2, ← 𝒦 (by positivity)]
      congr 1; field_simp
    rw [hfactor, mul_assoc, ← 𝒬]
    congr 1
    refine tsum_congr fun n => ?_
    have hq := q_scaled_eq_Tfull a b j n false (R z / U z) (𝒢 (R z)) (by simpa using hs.le)
    rwa [𝓐 hRz] at hq
  -- Sequence ε_k = 1 / (4 * (k + 1)) → 0
  let ε : ℕ → ℝ := fun k => 1 / (4 * ((k : ℝ) + 1))
  have hε0 : ∀ k, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have hε_le : ∀ k, ε k ≤ 1 / 4 := fun k => by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := 𝓚 tendsto_natCast_atTop_atTop tendsto_const_nhds
    have h2 : Tendsto (fun k : ℕ => 4 * ((k : ℝ) + 1)) atTop atTop := 𝔓 (by norm_num) h1
    exact tendsto_const_nhds.div_atTop h2
  -- Define L_lo k, L_hi k and the target limit L
  let L_hi : ℕ → ℝ≥0∞ := fun k => 𝒜 (1 / 4) * (hitTotal false 2 𝒯 * 𝒜 ((3 / 4) * (pairPsi (fun i t => ∫⁻ u, (sfHi a b ha hab j (ε k) (hε0 k) (hε_le k)).f i t u)).toReal /
        (∫ x, x ∂muRen)))
  let L_lo : ℕ → ℝ≥0∞ := fun k => 𝒜 (1 / 4) * (hitTotal false 2 𝒯 * 𝒜 ((3 / 4) * (pairPsi (fun i t => ∫⁻ u, (sfLo a b ha hab j (ε k) (hε0 k) (hε_le k)).f i t u)).toReal /
        (∫ x, x ∂muRen)))
  let L : ℝ≥0∞ := 𝒜 (𝒞 𝒪 / M_val * targetInt a b j)
  -- For each k, L_lo k ≤ liminf g and limsup g ≤ L_hi k
  have hlo_le : ∀ k, L_lo k ≤ 𝔍 g atTop := fun k => by
    have hlim_lo := 𝓔 hUR_sq (Or.inr (𝒳 hitTotal_false_two_ne_top 𝒡))
      ((sfLo a b ha hab j (ε k) (hε0 k) (hε_le k)).tendsto_F_total hRen (fun z => R z / U z) (fun z => 𝒢 (R z))
        hlogR_top hRU) (Or.inr 𝒡)
    dsimp only [L_lo]
    rw [← hlim_lo.liminf_eq]
    refine 𝔶 ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hg_ev] with z hz
    rw [hz]
    exact mul_le_mul' le_rfl (F_total_mono (sfLo_le_f0_ind ha hab j (hε0 k) (hε_le k)) false _ _)
  have hle_hi : ∀ k, 𝔌 g atTop ≤ L_hi k := fun k => by
    have hlim_hi := 𝓔 hUR_sq (Or.inr (𝒳 hitTotal_false_two_ne_top 𝒡))
      ((sfHi a b ha hab j (ε k) (hε0 k) (hε_le k)).tendsto_F_total hRen (fun z => R z / U z) (fun z => 𝒢 (R z))
        hlogR_top hRU) (Or.inr 𝒡)
    dsimp only [L_hi]
    rw [← hlim_hi.limsup_eq]
    refine 𝔵 ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hg_ev] with z hz
    rw [hz]
    exact mul_le_mul' le_rfl (F_total_mono (f0_ind_le_sfHi ha hab j (hε0 k) (hε_le k)) false _ _)
  -- Check L_lo k → L and L_hi k → L
  have hTarget_nn : 0 ≤ targetInt a b j := by
    unfold targetInt
    refine intervalIntegral.integral_nonneg hab fun r _ => ?_
    cases j <;> simp only [𝒝, ↓reduceIte]
    · exact mul_nonneg (le_max_left 0 r) (le_max_left 0 _)
    · positivity
  have hL_eq : L = 𝒜 (1 / 4) * (hitTotal false 2 𝒯 * 𝒜 ((3 / 4) * targetInt a b j / (∫ x, x ∂muRen))) := by
    dsimp only [L]
    rw [← 𝓀 hitTotal_false_two_ne_top,
      ← 𝒦 𝒷,
      ← 𝒦 (by norm_num)]
    congr 1
    rw [exp_gamma_div_M_val]
    ring
  have hconv_scale : ∀ (Pseq : ℕ → ℝ≥0∞), Tendsto Pseq atTop (𝓝 (𝒜 (targetInt a b j))) →
      Tendsto (fun k => 𝒜 (1 / 4) * (hitTotal false 2 𝒯 * 𝒜 ((3 / 4) * (Pseq k).toReal / (∫ x, x ∂muRen)))) atTop (𝓝 L) := by
    intro Pseq hPseq
    rw [hL_eq]
    have htoReal : Tendsto (fun k => (Pseq k).toReal) atTop (𝓝 (targetInt a b j)) := by
      have h1 := (𝔬 𝒡).tendsto.comp hPseq
      simpa [𝓄, 𝒿 hTarget_nn] using h1
    have hsc : Tendsto (fun k => (3 / 4 : ℝ) * (Pseq k).toReal / (∫ x, x ∂muRen)) atTop
        (𝓝 ((3 / 4 : ℝ) * targetInt a b j / (∫ x, x ∂muRen))) :=
      (htoReal.const_mul (3 / 4)).div_const (∫ x, x ∂muRen)
    have hof : Tendsto (fun k => 𝒜 ((3 / 4) * (Pseq k).toReal / (∫ x, x ∂muRen))) atTop
        (𝓝 (𝒜 ((3 / 4) * targetInt a b j / (∫ x, x ∂muRen)))) :=
      (𝒸.tendsto _).comp hsc
    exact 𝓁
      (𝓁 hof (Or.inr hitTotal_false_two_ne_top))
      (Or.inr 𝒡)
  have hL_hi_lim : Tendsto L_hi atTop (𝓝 L) := by
    refine hconv_scale _ ?_
    have hpair := tendsto_pairPsi_approx ha hab j
      (fun k => phiHi a b (ε k)) (fun k => chiHi (ε k))
      (fun k => (continuous_rampUp (a - ε k) a).mul (continuous_rampDown b (b + ε k)))
      (fun k => continuous_rampUp (-ε k) 0)
      (fun k r => mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _))
      (fun k r => by
        unfold phiHi
        nlinarith [rampUp_nonneg (a - ε k) a r, rampUp_le_one (a - ε k) a r,
          rampDown_nonneg b (b + ε k) r, rampDown_le_one b (b + ε k) r])
      (fun k d => rampUp_nonneg _ _ _)
      (fun k d => rampUp_le_one _ _ _)
      (fun k r hr => by
        rw [𝓈, not_and_or] at hr
        unfold phiHi
        rcases hr with hlt | hgt
        · push Not at hlt; rw [rampUp_eq_zero (by linarith [hε0 k]) (by linarith [hε_le k]), zero_mul]
        · push Not at hgt; rw [rampDown_eq_zero (by linarith [hε0 k]) (by linarith [hε_le k]), mul_zero])
      (fun k d hd => rampUp_eq_zero (by linarith [hε0 k]) (by linarith [hε_le k]))
      (fun r hra hrb => by
        by_cases hmem : r ∈ Set.Icc a b
        · rw [if_pos hmem]
          have h1 : (fun k => phiHi a b (ε k) r) = fun _ => 1 := by
            ext k; unfold phiHi
            rw [rampUp_eq_one (by linarith [hε0 k]) hmem.1, rampDown_eq_one (by linarith [hε0 k]) hmem.2, mul_one]
          rw [h1]; exact tendsto_const_nhds
        · rw [if_neg hmem]
          rw [𝓈, not_and_or] at hmem
          refine tendsto_const_nhds.congr' ?_
          rcases hmem with hlt | hgt
          · push Not at hlt
            filter_upwards [hε_lim.eventually (eventually_lt_nhds (show (0 : ℝ) < a - r by linarith))] with k hk
            unfold phiHi; rw [rampUp_eq_zero (by linarith [hε0 k]) (by linarith), zero_mul]
          · push Not at hgt
            filter_upwards [hε_lim.eventually (eventually_lt_nhds (show (0 : ℝ) < r - b by linarith))] with k hk
            unfold phiHi; rw [rampDown_eq_zero (by linarith [hε0 k]) (by linarith), mul_zero])
      (fun d hd => by
        by_cases hpos : 0 < d
        · rw [if_pos hpos]
          have h1 : (fun k => chiHi (ε k) d) = fun _ => 1 := by
            ext k; exact rampUp_eq_one (by linarith [hε0 k]) hpos.le
          rw [h1]; exact tendsto_const_nhds
        · rw [if_neg hpos]
          have hneg : d < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hε_lim.eventually (eventually_lt_nhds (show (0 : ℝ) < -d by linarith))] with k hk
          exact (rampUp_eq_zero (by linarith [hε0 k]) (by linarith)).symm)
    refine hpair.congr fun k => ?_
    congr 1; ext i s; refine lintegral_congr fun y => ?_
    unfold SmoothF0.f sfHi; dsimp only; split_ifs <;> simp
  have hL_lo_lim : Tendsto L_lo atTop (𝓝 L) := by
    refine hconv_scale _ ?_
    have hpair := tendsto_pairPsi_approx ha hab j
      (fun k => phiLo a b (ε k)) (fun k => chiLo (ε k))
      (fun k => by
        unfold phiLo; by_cases hgap : a + 2 * ε k < b
        · simp only [hgap, ↓reduceIte]; exact (continuous_rampUp a (a + ε k)).mul (continuous_rampDown (b - ε k) b)
        · simp only [hgap, ↓reduceIte]; exact continuous_const)
      (fun k => continuous_rampUp 0 (ε k))
      (fun k r => by unfold phiLo; split_ifs; exact mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _); exact le_rfl)
      (fun k r => by
        unfold phiLo; split_ifs
        · nlinarith [rampUp_nonneg a (a + ε k) r, rampUp_le_one a (a + ε k) r,
            rampDown_nonneg (b - ε k) b r, rampDown_le_one (b - ε k) b r]
        · norm_num)
      (fun k d => rampUp_nonneg _ _ _)
      (fun k d => rampUp_le_one _ _ _)
      (fun k r hr => by
        rw [𝓈, not_and_or] at hr
        unfold phiLo; split_ifs
        · rcases hr with hlt | hgt
          · push Not at hlt; rw [rampUp_eq_zero (by linarith [hε0 k]) (by linarith), zero_mul]
          · push Not at hgt; rw [rampDown_eq_zero (by linarith [hε0 k]) (by linarith), mul_zero]
        · rfl)
      (fun k d hd => rampUp_eq_zero (hε0 k) (by linarith))
      (fun r hra hrb => by
        by_cases hmem : r ∈ Set.Icc a b
        · rw [if_pos hmem]
          have ha_lt : a < r := lt_of_le_of_ne hmem.1 hra.symm
          have hr_lt : r < b := lt_of_le_of_ne hmem.2 hrb
          have hmin_pos : 0 < min (r - a) (b - r) := lt_min (by linarith) (by linarith)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hε_lim.eventually (eventually_lt_nhds hmin_pos)] with k hk
          have h1 : ε k < r - a := lt_of_lt_of_le hk (min_le_left _ _)
          have h2 : ε k < b - r := lt_of_lt_of_le hk (min_le_right _ _)
          unfold phiLo
          rw [if_pos (by linarith), rampUp_eq_one (by linarith [hε0 k]) (by linarith),
            rampDown_eq_one (by linarith [hε0 k]) (by linarith), mul_one]
        · rw [if_neg hmem]
          rw [𝓈, not_and_or] at hmem
          have h0 : (fun k => phiLo a b (ε k) r) = fun _ => 0 := by
            ext k; unfold phiLo; split_ifs
            · rcases hmem with hlt | hgt
              · push Not at hlt; rw [rampUp_eq_zero (by linarith [hε0 k]) hlt.le, zero_mul]
              · push Not at hgt; rw [rampDown_eq_zero (by linarith [hε0 k]) hgt.le, mul_zero]
            · rfl
          rw [h0]; exact tendsto_const_nhds)
      (fun d hd => by
        by_cases hpos : 0 < d
        · rw [if_pos hpos]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hε_lim.eventually (eventually_lt_nhds hpos)] with k hk
          exact (rampUp_eq_one (hε0 k) hk.le).symm
        · rw [if_neg hpos]
          have h0 : (fun k => chiLo (ε k) d) = fun _ => 0 := by
            ext k; exact rampUp_eq_zero (hε0 k) (not_lt.mp hpos)
          rw [h0]; exact tendsto_const_nhds)
    refine hpair.congr fun k => ?_
    congr 1; ext i s; refine lintegral_congr fun y => ?_
    unfold SmoothF0.f sfLo; dsimp only; split_ifs <;> simp
  -- Conclude via liminf / limsup squeeze in ℝ≥0∞!
  have hL_le_liminf : L ≤ 𝔍 g atTop :=
    le_of_tendsto hL_lo_lim (Eventually.of_forall hlo_le)
  have hlimsup_le_L : 𝔌 g atTop ≤ L :=
    ge_of_tendsto hL_hi_lim (Eventually.of_forall hle_hi)
  exact tendsto_of_le_liminf_of_limsup_le hL_le_liminf hlimsup_le_L

lemma targetInt_eq_zero_of_le_two {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 2) (j : Bool) :
    targetInt a b j = 0 := by
  unfold targetInt
  rw [intervalIntegral.integral_of_le hab]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
  have hr2 : r ≤ 2 := le_trans hr.2 hb
  cases j <;> simp only [𝒝, ↓reduceIte]
  · rw [max_eq_left (by linarith : r / 2 - 2 ≤ 0), mul_zero]
  · rw [max_eq_left (by linarith : r - 2 ≤ 0)]; ring

lemma targetInt_eq_of_le_two {a b : ℝ} (ha : a ≤ 2) (j : Bool) :
    targetInt a b j = targetInt 2 b j := by
  have hcont : Continuous (fun r : ℝ =>
      if j then (max 0 (r - 2)) ^ 2 / 2 else max 0 r * max 0 (r / 2 - 2)) := by
    cases j <;> simp only [𝒝, ↓reduceIte]
    · exact (continuous_const.max continuous_id).mul (continuous_const.max ((continuous_id.div_const 2).sub continuous_const))
    · exact ((continuous_const.max (continuous_id.sub continuous_const)).pow 2).div_const 2
  unfold targetInt
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a 2) (hcont.intervalIntegrable 2 b)]
  have h0 : (∫ r in a..2, if j then (max 0 (r - 2)) ^ 2 / 2 else max 0 r * max 0 (r / 2 - 2)) = 0 :=
    targetInt_eq_zero_of_le_two ha le_rfl j
  rw [h0, zero_add]

lemma tendsto_main_all
    (hRen : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℕ → Measure ℝ),
      P 0 = Measure.dirac 0 → (∀ n, P (n + 1) = (P n).conv μ) →
      (∀ a r : ℝ, μ {x : ℝ | ∃ k : ℤ, x = a + k * r} ≠ 1) →
      MemLp id 2 μ → 0 < (∫ x, x ∂μ) →
      (∫⁻ x, 𝒜 (𝒞 (-(1 * x))) ∂μ) < 1 →
      ((∀ H : ℝ → ℝ, Continuous H →
        (∑' k : ℤ, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1), ‖H x‖ₑ) ≠ ∞ →
        Tendsto (fun y : ℝ => ∑' n : ℕ, ∫ s, H (y - s) ∂P n)
          atTop (𝓝 ((∫ x, H x) / (∫ x, x ∂μ)))) ∧
       ∀ ell : ℝ, ∃ C : ℝ, ∀ y, Measure.sum P (Set.Icc y (y + ell)) ≤ 𝒜 C))
    (a b : ℝ) (hab : a ≤ b) (j : Bool) (U R : ℝ → ℝ)
    (hU : Tendsto U atTop atTop) (hRU : Tendsto (fun z => R z / U z) atTop (𝓝 2)) :
    Tendsto (fun z => 𝒜 ((U z) ^ 2) * (∑' n : ℕ, q a b j n false (R z / U z) (R z))) atTop
      (𝓝 (𝒜 (∫ r in a..b, if j then 𝒞 𝒪 / M_val * (max 0 (r - 2)) ^ 2 / 2
        else 𝒞 𝒪 / M_val * max 0 r * max 0 (r / 2 - 2)))) := by
  have hInt_eq : (∫ r in a..b, if j then 𝒞 𝒪 / M_val * (max 0 (r - 2)) ^ 2 / 2
        else 𝒞 𝒪 / M_val * max 0 r * max 0 (r / 2 - 2)) = 𝒞 𝒪 / M_val * targetInt a b j := by
    unfold targetInt
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext r; cases j <;> simp only [𝒝, ↓reduceIte] <;> ring
  rw [hInt_eq]
  have hR_top : Tendsto R atTop atTop := by
    have hmul : Tendsto (fun z => (R z / U z) * U z) atTop atTop := 𝓪 (by norm_num) hRU hU
    refine hmul.congr' ?_
    filter_upwards [hU.eventually_gt_atTop 0] with z hz
    exact div_mul_cancel₀ (R z) hz.ne'
  by_cases hb2 : b ≤ 2
  · rw [targetInt_eq_zero_of_le_two hab hb2 j, mul_zero, 𝒰]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hR_top.eventually_gt_atTop 6,
      hRU.eventually (eventually_gt_nhds (show (3 / 2 : ℝ) < 2 by norm_num))] with z hRz hs
    have h0 : ∀ n, q a b j n false (R z / U z) (R z) = 0 := fun n => q_eq_zero_of_le_two hb2 j n hs.le hRz
    simp [h0]
  · push Not at hb2
    by_cases ha2 : 2 ≤ a
    · exact tendsto_main_ge_two hRen ha2 hab j U R hU hRU
    · push Not at ha2
      rw [targetInt_eq_of_le_two ha2.le j]
      refine (tendsto_main_ge_two hRen le_rfl hb2.le j U R hU hRU).congr' ?_
      filter_upwards [hR_top.eventually_gt_atTop 6,
        hRU.eventually (eventually_gt_nhds (show (3 / 2 : ℝ) < 2 by norm_num))] with z hRz hs
      congr 1
      refine tsum_congr fun n => (q_eq_of_le_two ha2.le j n hs.le hRz).symm

end OMA.Erdos687Renewal

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro _ hRen
  refine ⟨OMA.Erdos687Renewal.q, OMA.Erdos687Renewal.M_val,
    OMA.Erdos687Renewal.M_val_pos, OMA.Erdos687Renewal.M_val_le_eight, ?_, ?_⟩
  · intro a b j n i s R _ _
    exact ⟨rfl, rfl⟩
  · intro a b hab j U R hU hRU
    exact OMA.Erdos687Renewal.tendsto_main_all hRen a b hab j U R hU hRU
