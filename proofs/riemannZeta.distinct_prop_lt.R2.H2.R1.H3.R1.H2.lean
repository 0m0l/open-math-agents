import OMAReductions.R_riemannZeta_distinct_prop_lt_R2_H2_R1_H3_R1
open ArithmeticFunction renaming vonMangoldt_nonneg → 𝒦,vonMangoldt_apply_one → 𝓓,vonMangoldt_le_log → 𝓘,vonMangoldt_sum → 𝔌
open Complex renaming norm_real → 𝒨,Gamma → 𝓂,norm_exp → 𝓅,differentiableAt_Gamma → 𝓑,reCLM → 𝓙,I → 𝓧,reCLM_apply → 𝓫,norm_exp_ofReal_mul_I → 𝓶,re_tsum → 𝓷,exp_add → 𝓸,exp → 𝓻,real_smul → 𝔃,conjCLE → 𝔉,re → 𝔓,ofReal_re → 𝔛,norm_cpow_eq_rpow_re_of_pos → 𝔜,ext → 𝔝,digamma → 𝔞,continuous_ofReal → 𝔟
open ENNReal renaming ofReal → 𝓍,ofReal_tsum_of_nonneg → 𝓵,toReal_ofReal → 𝔙,ofReal_lt_top → 𝔚
open Finset renaming range → 𝒝,Icc → 𝒠,Ioc → 𝒡,mem_Icc → 𝒣,sum_le_sum_of_subset_of_nonneg → 𝒤,sum_le_sum → 𝒩,sum_congr → 𝒪,mem_Ioc → 𝒬,mem_range → 𝒯,mul_sum → 𝒰,disjoint_left → 𝒳,abs_sum_le_sum_abs → 𝒴,sum_range_succ → 𝒶,sum_union → 𝒺,mem_union → 𝒻,mem_filter → 𝒽,sum_add_distrib → 𝒾,sum_image → 𝒿,sum_insert → 𝓁,mem_insert → 𝓃,mem_image → 𝓆,Ico → 𝓋,sum_sub_distrib → 𝓎,sum_filter → 𝓚,ne_of_mem_erase → 𝓠,sum_mul → 𝓨,mem_Ico → 𝓩,sum_const → 𝓴,mem_singleton → 𝓽,card_range → 𝔈,sum_comm → 𝔊,le_sup → 𝔑,sum_subset → 𝔡,sum_range_sub → 𝔢,sum_pair → 𝔣,sum_div → 𝔤,sum_Ico_succ_top → 𝔥,range_mono → 𝔦,erase_eq_of_notMem → 𝔧,coe_range → 𝔨,card_image_of_injective → 𝔩,add_sum_erase → 𝔪,Ioc_subset_Ioc_right → 𝔫,Icc_subset_Icc_right → 𝔬
open Function renaming mem_support → 𝓺,comp_apply → 𝔘
open Nat renaming cast_nonneg → 𝒢,floor_le → 𝒵,centralBinom → 𝒷,factorial → 𝒼,cast_ne_zero → 𝓒,succ_ne_zero → 𝓡,cast_one → 𝓥,le_div_iff_mul_le → 𝓪,lt_floor_add_one → 𝓬,cast_succ → 𝓮,succ_injective → 𝓯,pos_of_ne_zero → 𝓰,lt_of_floor_lt → 𝓱,eq_zero_or_pos → 𝓲,strong_induction_on → 𝓼,cast_sub → 𝓾,cast_pos → 𝓿,cast_add → 𝔀,one_le_iff_ne_zero → 𝔁,factorial_ne_zero → 𝔂,centralBinom_pos → 𝔇,succ_le_of_lt → 𝔋,succ_le_succ → 𝔏,div_eq_of_lt → 𝔐,zero_le → 𝔔,two_mul → 𝔕,le_succ → 𝔖
open Real renaming log → 𝒜,norm_eq_abs → 𝒞,log_nonneg → 𝒥,cos → 𝒧,log_le_log → 𝒭,log_le_sub_one_of_pos → 𝒱,sin → 𝒸,add_one_le_exp → 𝒹,volume_real_Icc_of_le → 𝓀,log_pow → 𝓇,log_mul → 𝓈,log_div → 𝓉,sum_le_exp_of_nonneg → 𝓊,Gamma → 𝓌,rpow_natCast → 𝓏,continuous_cos → 𝓔,abs_sin_le_one → 𝓖,differentiableAt_Gamma → 𝓗,rpow_neg → 𝓛,exp → 𝓜,log_le_iff_le_exp → 𝓢,le_log_iff_exp_le → 𝓣,one_le_exp → 𝓦,hasDerivAt_log → 𝓭,log_pos → 𝓳,fourier_eq' → 𝓹,fourierInv_eq' → 𝔄,continuous_sin → 𝔅,abs_cos_le_one → 𝔆,mul_le_sin → 𝔍,exp_le_exp → 𝔎,volume_Ioo → 𝔯,volume_Ioc → 𝔰,tsum_eq_tsum_fourier_of_rpow_decay_of_summable → 𝔱,tendsto_pow_log_div_mul_add_atTop → 𝔲,summable_one_div_int_pow → 𝔳,sqrt_one → 𝔴,sqrt_le_sqrt → 𝔵,sin_sub → 𝔶,sin_pi_sub → 𝔷,sin_neg → 𝔸,sin_add → 𝔹,rpow_neg_one → 𝔺,log_sqrt → 𝔾,log_one → 𝔿,log_inv → 𝕀,exp_one_lt_d9 → 𝕁,exp_half → 𝕂,div_sqrt → 𝕃,deriv_log → 𝕄,cos_neg → 𝕅,cos_add → 𝕆,continuousOn_log → 𝕇,continuousAt_log → 𝕈,Gamma_one → 𝕉
open Set renaming indicator → 𝒲,mem_ofPred_eq → 𝓄,disjoint_left → 𝓐,add_mem_add → 𝔒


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

lemma digamma_weierstrass {w : ℂ} (hw : 0 < w.re) :
    digamma w = -(eulerMascheroniConstant : ℂ) + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let W : ℂ → ℂ := fun z => -(eulerMascheroniConstant : ℂ) + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n))
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hGne : ∀ z ∈ U, 𝓂 z ≠ 0 := fun z hz => Gamma_ne_zero fun m h => by
    have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [𝒢 (α := ℝ) m]
  have hGa : AnalyticOnNhd ℂ 𝓂 U := DifferentiableOn.analyticOnNhd (fun z hz =>
    (𝓑 z fun m h => by
      have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [𝒢 (α := ℝ) m]).differentiableWithinAt) hUo
  have hWa : AnalyticOnNhd ℂ W U := DifferentiableOn.analyticOnNhd (fun z₀ hz₀ => by
    have hz₀' : 0 < z₀.re := hz₀
    let B : Set ℂ := ball z₀ (z₀.re / 2)
    have hBre : ∀ z ∈ B, z₀.re / 2 < z.re := fun z hz => by
      have h1 : |z.re - z₀.re| < z₀.re / 2 := (by simpa [sub_re] using abs_re_le_norm (z - z₀) : |z.re - z₀.re| ≤ ‖z - z₀‖).trans_lt (by simpa [B, mem_ball, dist_eq_norm] using hz)
      linarith [(abs_lt.mp h1).1]
    have hsum_inv : Summable (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (z₀.re / 2 + n)⁻¹) := by
      have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) :=
        ((summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective 𝓯).congr fun n => by simp [𝔀, 𝓥]
      refine (h2.mul_left (max 1 (2 / z₀.re))).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (by positivity), rpow_natCast, sq, mul_inv,
        ← mul_assoc, mul_comm (max 1 (2 / z₀.re)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h1 : 1 ≤ max 1 (2 / z₀.re) * (z₀.re / 2) := by
        have := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (2 / z₀.re)) (by positivity : (0 : ℝ) ≤ z₀.re / 2)
        rwa [show 2 / z₀.re * (z₀.re / 2) = 1 by field_simp [hz₀'.ne']] at this
      have hlow : (n : ℝ) + 1 ≤ max 1 (2 / z₀.re) * (z₀.re / 2 + n) := by nlinarith [le_max_left (1 : ℝ) (2 / z₀.re), 𝒢 (α := ℝ) n]
      have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hp.le)
      rw [inv_mul_cancel₀ hp.ne'] at this; rw [mul_assoc, mul_left_comm]; exact this
    have hdt : DifferentiableOn ℂ (fun z => ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n))) B :=
      differentiableOn_tsum_of_summable_norm (hu := hsum_inv.mul_left (‖z₀‖ + z₀.re / 2 + 1))
        (fun n => (differentiableOn_const _).sub ((differentiableOn_const _).div (by fun_prop) fun z hz h0 => by
          have := hBre z hz; have := congrArg re h0; simp at this; linarith [𝒢 (α := ℝ) n]))
        isOpen_ball fun n z hz => by
          have hlt : ‖z - z₀‖ < z₀.re / 2 := by simpa [B, mem_ball, dist_eq_norm] using hz
          have hz_re := hBre z hz
          have hzn : z + (n : ℂ) ≠ 0 := fun h0 => by have := congrArg re h0; simp at this; linarith [𝒢 (α := ℝ) n]
          have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast 𝓡 n
          rw [show 1 / ((n : ℂ) + 1) - 1 / (z + n) = (z - 1) / (((n : ℂ) + 1) * (z + n)) by field_simp [hn1, hzn]; ring, norm_div, norm_mul,
            show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, 𝒨, 𝒞, abs_of_pos (by positivity)],
            div_eq_mul_inv, mul_inv]
          have hnum : ‖z - 1‖ ≤ ‖z₀‖ + z₀.re / 2 + 1 := by have := norm_sub_norm_le z z₀; have := norm_sub_le z 1; simp at this; linarith
          have hd2 : z₀.re / 2 + n ≤ ‖z + (n : ℂ)‖ := by have := re_le_norm (z + (n : ℂ)); simp at this; linarith
          exact mul_le_mul hnum (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hd2) (by positivity)) (by positivity) (by positivity)
    exact ((differentiableAt_const _).add (hdt.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith))))).differentiableWithinAt) hUo
  have hreal : ∀ x : ℝ, 0 < x → x ≤ 1 → digamma (x : ℂ) = W (x : ℂ) := fun x hx0 hx1 => by
    let f : ℝ → ℝ := 𝒜 ∘ 𝓌
    have hfd : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ f y := fun y hy =>
      (𝓗 fun m => by linarith [𝒢 (α := ℝ) m]).log (Gamma_pos_of_pos hy).ne'
    have hfm : MonotoneOn (deriv f) (Ioi 0) := convexOn_log_Gamma.monotoneOn_deriv fun y hy => hfd y hy
    have hfr : ∀ y : ℝ, 0 < y → deriv f (y + 1) = deriv f y + 1 / y := fun y hy => by
      have hev : (fun t => f (t + 1)) =ᶠ[𝓝 y] fun t => f t + 𝒜 t := by
        filter_upwards [eventually_gt_nhds hy] with t ht
        simp only [f, 𝔘, Gamma_add_one ht.ne', 𝓈 ht.ne' (Gamma_pos_of_pos ht).ne', add_comm]
      rw [← deriv_comp_add_const, hev.deriv_eq, deriv_fun_add (hfd y hy) (differentiableAt_log hy.ne'), 𝕄, one_div]
    have hft : ∀ (y : ℝ) (_ : 0 < y) (N : ℕ), deriv f (y + N) = deriv f y + ∑ n ∈ 𝒝 N, 1 / (y + n) := fun y hy N => by
      induction N with
      | zero => simp
      | succ N ih => rw [𝓮, show y + ((N : ℝ) + 1) = (y + N) + 1 by ring, hfr (y + N) (by positivity), ih, 𝒶]; ring
    have hf1 : deriv f 1 = -eulerMascheroniConstant := by
      have hG1 : DifferentiableAt ℝ 𝓌 1 := 𝓗 fun m => by linarith [𝒢 (α := ℝ) m]
      have hd : deriv f 1 = deriv 𝓌 1 / 𝓌 1 := by
        simpa [f, div_eq_mul_inv, mul_comm] using ((𝓭 (Gamma_pos_of_pos zero_lt_one).ne').comp 1 hG1.hasDerivAt).deriv
      rw [hd, 𝕉, div_one]; linarith [eulerMascheroniConstant_eq_neg_deriv]
    have hpart : ∀ N : ℕ, ∑ n ∈ 𝒝 N, (1 / (x + n) - 1 / ((n : ℝ) + 1)) =
        (-deriv f x - eulerMascheroniConstant) + (deriv f (x + N) - deriv f (1 + N)) := fun N => by
      rw [𝓎, show ∑ n ∈ 𝒝 N, (1 / ((n : ℝ) + 1)) =
        ∑ n ∈ 𝒝 N, (1 / (1 + (n : ℝ))) from 𝒪 rfl fun _ _ => by ring_nf]
      linarith [hft x hx0 N, hft 1 zero_lt_one N]
    have herr : Tendsto (fun N : ℕ => deriv f (x + N) - deriv f (1 + N)) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := fun N : ℕ => (N : ℝ)⁻¹) (by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNp : (0 : ℝ) < N := 𝓿.mpr (by omega)
        have hle1 := hfm (show 0 < x + N by positivity) (show 0 < 1 + (N : ℝ) by positivity) (by linarith)
        have hle2 := hfm hNp (show 0 < x + N by positivity) (by linarith)
        have hgap : deriv f (1 + N) - deriv f N = (N : ℝ)⁻¹ := by rw [add_comm (1 : ℝ) N, hfr N hNp, one_div]; ring
        rw [𝒞, abs_of_nonpos (by linarith)]; linarith)
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hhas : HasSum (fun n : ℕ => 1 / (x + n) - 1 / ((n : ℝ) + 1)) (-deriv f x - eulerMascheroniConstant) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun n => by linarith [one_div_le_one_div_of_le (show 0 < x + n by positivity) (by linarith : x + n ≤ (n : ℝ) + 1)]]
      have hlim := (tendsto_const_nhds (x := -deriv f x - eulerMascheroniConstant)).add herr
      rw [add_zero] at hlim; exact hlim.congr fun N => (hpart N).symm
    have htr : deriv f x = -eulerMascheroniConstant + ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (x + n)) := by
      have hn := hhas.neg.tsum_eq
      rw [show (fun n : ℕ => -(1 / (x + n) - 1 / ((n : ℝ) + 1))) = fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / (x + n) from funext fun _ => by ring] at hn
      linarith
    have hdr : digamma (x : ℂ) = ((deriv f x : ℝ) : ℂ) := by
      have hcG : DifferentiableAt ℂ 𝓂 (x : ℂ) := 𝓑 (x : ℂ) fun m h => by
        have := congrArg re h; simp at this; linarith [𝒢 (α := ℝ) m]
      have hrG : DifferentiableAt ℝ 𝓌 x := 𝓗 fun m => by linarith [𝒢 (α := ℝ) m]
      have hde : deriv 𝓂 (x : ℂ) = ((deriv 𝓌 x : ℝ) : ℂ) := by
        have h1 := hcG.hasDerivAt.comp_ofReal; rw [show (fun t : ℝ => 𝓂 (t : ℂ)) = fun t : ℝ => (𝓌 t : ℂ) from funext Gamma_ofReal] at h1
        exact h1.unique hrG.hasDerivAt.ofReal_comp
      have hdf : deriv f x = deriv 𝓌 x / 𝓌 x := by
        simpa [f, div_eq_mul_inv, mul_comm] using ((𝓭 (Gamma_pos_of_pos hx0).ne').comp x hrG.hasDerivAt).deriv
      rw [digamma_def, logDeriv_apply, hde, Gamma_ofReal, hdf, ofReal_div]
    rw [hdr, htr]; simp only [W, ofReal_add, ofReal_neg, ofReal_tsum]; congr 2; ext n; push_cast; ring
  exact ((hGa.deriv.div hGa hGne).eqOn_of_preconnected_of_frequently_eq hWa (convex_halfSpace_re_gt 0).isPreconnected (z₀ := (1 / 2 : ℂ)) (by simp [U]) (by
    rw [frequently_iff]; intro S hS; obtain ⟨V, hVo, hVm, hVs⟩ := mem_nhdsWithin.mp hS
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hVo (1 / 2 : ℂ) hVm
    let δ : ℝ := min (1 / 4) (ε / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
    refine ⟨((1 / 2 + δ : ℝ) : ℂ), hVs ⟨hb (by
      rw [mem_ball, dist_eq_norm, show ((1 / 2 + δ : ℝ) : ℂ) - (1 / 2 : ℂ) = (δ : ℂ) by push_cast; ring, 𝒨, 𝒞, abs_of_pos hδ]; linarith [min_le_right (1 / 4 : ℝ) (ε / 2)]),
      fun h0 => by have := congrArg re h0; simp at this; linarith⟩,
      hreal (1 / 2 + δ) (by linarith) (by linarith [min_le_left (1 / 4 : ℝ) (ε / 2)])⟩)) hw


lemma re_digamma_sub_log_le {y : ℝ} (hy : 1 ≤ y) :
    |(digamma (1 / 4 + I * y)).re - 𝒜 y| ≤ 3 / y := by
  have hw : 0 < (1 / 4 + I * (y : ℂ)).re := by simp
  have hdw := digamma_weierstrass hw
  have hre : ∀ n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (1 / 4 + I * y + n)).re =
      1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + y ^ 2) := fun n => by
    have h1 : (1 / ((n : ℂ) + 1)).re = 1 / ((n : ℝ) + 1) := by
      rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, one_div, ← ofReal_inv, ofReal_re, one_div]
    have h2 : (1 / (1 / 4 + I * (y : ℂ) + n)).re = ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + y ^ 2) := by
      rw [one_div, inv_re, normSq_apply]
      have hre' : (1 / 4 + I * (y : ℂ) + n).re = (n : ℝ) + 1 / 4 := by simp; ring
      have him' : (1 / 4 + I * (y : ℂ) + n).im = y := by simp
      rw [hre', him']; ring
    rw [sub_re, h1, h2]
  have hsum_c : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (1 / 4 + I * y + n)) := by
    have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) :=
      ((summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective 𝓯).congr fun n => by
        simp [𝔀, 𝓥]
    refine Summable.of_norm ((h2.mul_left (4 * (1 + y))).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast 𝓡 n
    have hwn : 1 / 4 + I * (y : ℂ) + n ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith [𝒢 (α := ℝ) n]
    rw [show 1 / ((n : ℂ) + 1) - 1 / (1 / 4 + I * y + n) =
        (1 / 4 + I * y - 1) / (((n : ℂ) + 1) * (1 / 4 + I * y + n)) by rw [div_sub_div _ _ hn1 hwn]; ring,
      norm_div, norm_mul]
    have hnum : ‖(1 / 4 : ℂ) + I * y - 1‖ ≤ 1 + y := by
      have := norm_le_abs_re_add_abs_im ((1 / 4 : ℂ) + I * y - 1)
      have hr : |((1 / 4 : ℂ) + I * y - 1).re| = 3 / 4 := by simp; norm_num
      have hi : |((1 / 4 : ℂ) + I * y - 1).im| = y := by simp [abs_of_pos (by linarith : 0 < y)]
      linarith
    have hd1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, 𝒨, 𝒞,
        abs_of_pos (by positivity)]
    have hd2 : ((n : ℝ) + 1) / 4 ≤ ‖1 / 4 + I * (y : ℂ) + n‖ := by
      have := re_le_norm (1 / 4 + I * (y : ℂ) + n); simp at this; linarith [𝒢 (α := ℝ) n]
    rw [hd1, rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq,
      div_le_iff₀ (by positivity)]
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : ((n : ℝ) + 1) * (((n : ℝ) + 1) / 4) ≤ ((n : ℝ) + 1) * ‖1 / 4 + I * (y : ℂ) + n‖ :=
      mul_le_mul_of_nonneg_left hd2 hp.le
    calc ‖(1 / 4 : ℂ) + I * y - 1‖ ≤ 1 + y := hnum
      _ = 4 * (1 + y) * (((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹ * (((n : ℝ) + 1) * (((n : ℝ) + 1) / 4)) := by
          field_simp [hp.ne']
      _ ≤ 4 * (1 + y) * (((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹ * (((n : ℝ) + 1) * ‖1 / 4 + I * (y : ℂ) + n‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hre_eq : (digamma (1 / 4 + I * y)).re = -eulerMascheroniConstant +
      ∑' n : ℕ, (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + y ^ 2)) := by
    rw [hdw, add_re, neg_re, ofReal_re, 𝓷 hsum_c]
    congr 1; exact tsum_congr hre
  let f : ℝ → ℝ := fun t => (t + 1 / 4) / ((t + 1 / 4) ^ 2 + y ^ 2)
  have hf_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := fun t ht => div_nonneg (by linarith) (by positivity)
  have hf_le : ∀ t : ℝ, 0 ≤ t → f t ≤ 1 / (2 * y) := fun t ht => by
    dsimp only [f]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((t + 1 / 4) - y)]
  have hf_inc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ y - 1 / 4 → f a ≤ f b := fun a b ha hab hb => by
    dsimp only [f]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (b + 1 / 4) * ((a + 1 / 4) ^ 2 + y ^ 2) - (a + 1 / 4) * ((b + 1 / 4) ^ 2 + y ^ 2) =
        (b - a) * (y ^ 2 - (a + 1 / 4) * (b + 1 / 4)) := by ring
    have hprod : (a + 1 / 4) * (b + 1 / 4) ≤ y ^ 2 := by nlinarith
    nlinarith
  have hf_dec : ∀ a b : ℝ, y - 1 / 4 ≤ a → a ≤ b → f b ≤ f a := fun a b ha hab => by
    dsimp only [f]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (a + 1 / 4) * ((b + 1 / 4) ^ 2 + y ^ 2) - (b + 1 / 4) * ((a + 1 / 4) ^ 2 + y ^ 2) =
        (b - a) * ((a + 1 / 4) * (b + 1 / 4) - y ^ 2) := by ring
    have hprod : y ^ 2 ≤ (a + 1 / 4) * (b + 1 / 4) := by nlinarith
    nlinarith
  have hf_cont : Continuous f :=
    (continuous_id.add continuous_const).div (((continuous_id.add continuous_const).pow 2).add continuous_const)
      fun t => by positivity
  have hint_f : ∀ a b : ℝ, ∫ t in a..b, f t =
      (1 / 2) * (𝒜 ((b + 1 / 4) ^ 2 + y ^ 2) - 𝒜 ((a + 1 / 4) ^ 2 + y ^ 2)) := fun a b => by
    let F : ℝ → ℝ := fun t => (1 / 2) * 𝒜 ((t + 1 / 4) ^ 2 + y ^ 2)
    have hF : ∀ t ∈ uIcc a b, HasDerivAt F (f t) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => (x + 1 / 4) ^ 2 + y ^ 2) (2 * (t + 1 / 4)) t :=
        ((((hasDerivAt_id t).add_const (1 / 4 : ℝ)).pow 2).add_const (y ^ 2)).congr_deriv (by simp)
      exact ((h1.log (by positivity)).const_mul (1 / 2 : ℝ)).congr_deriv (by dsimp [f]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hf_cont.intervalIntegrable _ _)]
    dsimp only [F]; ring
  have hy2 : 1 / (2 * y) = (1 / 2) * (1 / y) := by ring
  have h32 : 3 / (2 * y) = (3 / 2) * (1 / y) := by ring
  have h2y : 2 / y = 2 * (1 / y) := by ring
  have hstep_inc : ∀ n : ℕ, (n : ℝ) + 1 ≤ y - 1 / 4 →
      |f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t| ≤ f ((n : ℝ) + 1) - f n := fun n hn1 => by
    have hlo : f n ≤ ∫ t in (n : ℝ)..((n : ℝ) + 1), f t := by
      have := intervalIntegral.integral_mono_on (μ := volume) (a := (n : ℝ)) (b := (n : ℝ) + 1) (by linarith)
        intervalIntegrable_const (hf_cont.intervalIntegrable _ _)
        fun t ht => hf_inc n t (𝒢 _) ht.1 (ht.2.trans hn1)
      simpa using this
    have hhi : ∫ t in (n : ℝ)..((n : ℝ) + 1), f t ≤ f ((n : ℝ) + 1) := by
      have := intervalIntegral.integral_mono_on (μ := volume) (a := (n : ℝ)) (b := (n : ℝ) + 1) (by linarith)
        (hf_cont.intervalIntegrable _ _) intervalIntegrable_const
        fun t ht => hf_inc t ((n : ℝ) + 1) (by linarith [ht.1, 𝒢 (α := ℝ) n]) ht.2 hn1
      simpa using this
    rw [abs_le]; constructor <;> linarith
  have hstep_dec : ∀ n : ℕ, y - 1 / 4 ≤ (n : ℝ) →
      |f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t| ≤ f n - f ((n : ℝ) + 1) := fun n hn => by
    have hlo : f ((n : ℝ) + 1) ≤ ∫ t in (n : ℝ)..((n : ℝ) + 1), f t := by
      have := intervalIntegral.integral_mono_on (μ := volume) (a := (n : ℝ)) (b := (n : ℝ) + 1) (by linarith)
        intervalIntegrable_const (hf_cont.intervalIntegrable _ _)
        fun t ht => hf_dec t ((n : ℝ) + 1) (hn.trans ht.1) ht.2
      simpa using this
    have hhi : ∫ t in (n : ℝ)..((n : ℝ) + 1), f t ≤ f n := by
      have := intervalIntegral.integral_mono_on (μ := volume) (a := (n : ℝ)) (b := (n : ℝ) + 1) (by linarith)
        (hf_cont.intervalIntegrable _ _) intervalIntegrable_const
        fun t ht => hf_dec n t hn ht.1
      simpa using this
    rw [abs_le]; constructor <;> linarith
  have htel_inc : ∀ M : ℕ, ∑ n ∈ 𝒝 M, (f ((n : ℝ) + 1) - f n) = f M - f 0 := fun M => by
    induction M with
    | zero => simp
    | succ m ih => rw [𝒶, ih, 𝓮]; ring
  have htel_dec : ∀ a b : ℕ, a ≤ b → ∑ n ∈ 𝓋 a b, (f n - f ((n : ℝ) + 1)) = f a - f b := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ m hm ih => rw [𝔥 hm, ih, 𝓮]; ring
  have hsum_cmp : ∀ N : ℕ, |∑ n ∈ 𝒝 N, f n - ∫ t in (0 : ℝ)..(N : ℝ), f t| ≤ 2 / y := fun N => by
    let k₀ : ℕ := ⌊y - 1 / 4⌋₊
    have hk₀_le : (k₀ : ℝ) ≤ y - 1 / 4 := 𝒵 (by linarith)
    have hk₀_gt : y - 1 / 4 < (k₀ : ℝ) + 1 := 𝓬 _
    have hsplit_int : ∫ t in (0 : ℝ)..(N : ℝ), f t = ∑ n ∈ 𝒝 N, ∫ t in (n : ℝ)..((n : ℝ) + 1), f t := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [𝒶, ← ih, 𝓮,
          intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)]
    rw [hsplit_int, ← 𝓎]
    have htv_inc : ∀ M : ℕ, M ≤ k₀ → ∑ n ∈ 𝒝 M, |f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t| ≤ 1 / (2 * y) := fun M hM => by
      have hle : ∑ n ∈ 𝒝 M, |f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t| ≤
          ∑ n ∈ 𝒝 M, (f ((n : ℝ) + 1) - f n) := 𝒩 fun n hn => hstep_inc n (by
          have : (n : ℝ) + 1 ≤ k₀ := by exact_mod_cast 𝔋 (lt_of_lt_of_le (𝒯.mp hn) hM)
          linarith)
      rw [htel_inc M] at hle
      linarith [hf_le M (𝒢 _), hf_nn 0 le_rfl]
    have htv_dec : ∀ a b : ℕ, k₀ + 1 ≤ a → a ≤ b →
        ∑ n ∈ 𝓋 a b, |f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t| ≤ 1 / (2 * y) := fun a b ha hab => by
      have hle : ∑ n ∈ 𝓋 a b, |f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t| ≤
          ∑ n ∈ 𝓋 a b, (f n - f ((n : ℝ) + 1)) := 𝒩 fun n hn => hstep_dec n (by
          have : (k₀ : ℝ) + 1 ≤ n := by exact_mod_cast ha.trans (𝓩.mp hn).1
          linarith)
      rw [htel_dec a b hab] at hle
      linarith [hf_le a (𝒢 _), hf_nn b (𝒢 _)]
    calc |∑ n ∈ 𝒝 N, (f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t)|
        ≤ ∑ n ∈ 𝒝 N, |f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t| := 𝒴 _ _
      _ ≤ 2 / y := by
          have hy_pos : (0 : ℝ) < 1 / y := by positivity
          rcases le_or_gt N k₀ with hNk | hNk
          · linarith [htv_inc N hNk, hy2, h2y]
          · have hsp1 : 𝒝 N = 𝒝 k₀ ∪ 𝓋 k₀ N := by
              ext n; simp only [𝒯, 𝒻, 𝓩]; omega
            have hdisj1 : Disjoint (𝒝 k₀) (𝓋 k₀ N) := by
              rw [𝒳]; intro n h1 h2; simp only [𝒯, 𝓩] at h1 h2; omega
            rw [hsp1, 𝒺 hdisj1]
            have h1 := htv_inc k₀ le_rfl
            have h2 : ∑ n ∈ 𝓋 k₀ N, |f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t| ≤ 3 / (2 * y) := by
              have hsp2 : 𝓋 k₀ N = insert k₀ (𝓋 (k₀ + 1) N) := by
                ext n; simp only [𝓩, 𝓃]; omega
              rw [hsp2, 𝓁 (by simp)]
              have hk0_bd : |f k₀ - ∫ t in (k₀ : ℝ)..((k₀ : ℝ) + 1), f t| ≤ 1 / y := by
                have hlo : (0 : ℝ) ≤ ∫ t in (k₀ : ℝ)..((k₀ : ℝ) + 1), f t :=
                  intervalIntegral.integral_nonneg (by linarith) fun t ht => hf_nn t (by linarith [ht.1, 𝒢 (α := ℝ) k₀])
                have hhi : ∫ t in (k₀ : ℝ)..((k₀ : ℝ) + 1), f t ≤ 1 / (2 * y) := by
                  have h := intervalIntegral.integral_mono_on (μ := volume) (a := (k₀ : ℝ)) (b := (k₀ : ℝ) + 1) (by linarith)
                    (hf_cont.intervalIntegrable _ _) intervalIntegrable_const fun t ht =>
                      hf_le t (by linarith [ht.1, 𝒢 (α := ℝ) k₀])
                  simpa only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] using h
                rw [abs_le]; constructor <;> linarith [hf_nn k₀ (𝒢 _), hf_le k₀ (𝒢 _), hy2]
              have htail := htv_dec (k₀ + 1) N le_rfl (𝔋 hNk)
              linarith [hy2, h32]
            linarith [hy2, h32, h2y]
  have hharm_eq : ∀ N : ℕ, ∑ n ∈ 𝒝 N, (1 : ℝ) / ((n : ℝ) + 1) = (harmonic N : ℝ) := fun N => by
    induction N with
    | zero => simp
    | succ m ih => rw [𝒶, ih, harmonic_succ]; push_cast; ring
  have hlog_tail : Tendsto (fun N : ℕ => 𝒜 (N : ℝ) - (1 / 2) * 𝒜 (((N : ℝ) + 1 / 4) ^ 2 + y ^ 2)) atTop (𝓝 0) := by
    have hq : Tendsto (fun N : ℕ => (((N : ℝ) + 1 / 4) ^ 2 + y ^ 2) / (N : ℝ) ^ 2) atTop (𝓝 1) := by
      have h1 : Tendsto (fun N : ℕ => 1 + (1 / 2) * (N : ℝ)⁻¹ + (1 / 16 + y ^ 2) * ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 (1 + 0 + 0)) := by
        refine (tendsto_const_nhds.add ?_).add ?_
        · simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
        · have hsq : Tendsto (fun N : ℕ => (N : ℝ) ^ 2) atTop atTop :=
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
          simpa using (tendsto_inv_atTop_zero.comp hsq).const_mul (1 / 16 + y ^ 2)
      rw [add_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNp : (N : ℝ) ≠ 0 := 𝓒.mpr (by omega)
      field_simp [hNp]; ring
    have hlogq : Tendsto (fun N : ℕ => -(1 / 2 : ℝ) * 𝒜 ((((N : ℝ) + 1 / 4) ^ 2 + y ^ 2) / (N : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa [𝔿] using ((𝕈 one_ne_zero).tendsto.comp hq).const_mul (-(1 / 2 : ℝ))
    refine hlogq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (0 : ℝ) < N := 𝓿.mpr (by omega)
    rw [𝓉 (by positivity) (by positivity), 𝓇]; push_cast; ring
  have hsum_r : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) - f n) :=
    (𝓙.hasSum hsum_c.hasSum).summable.congr fun n => hre n
  have hlim_sum : Tendsto (fun N : ℕ => -eulerMascheroniConstant + ∑ n ∈ 𝒝 N, (1 / ((n : ℝ) + 1) - f n))
      atTop (𝓝 (digamma (1 / 4 + I * y)).re) := by
    rw [hre_eq]
    exact tendsto_const_nhds.add hsum_r.hasSum.tendsto_sum_nat
  have hlim_part : ∀ N : ℕ, 1 ≤ N →
      |(-eulerMascheroniConstant + ∑ n ∈ 𝒝 N, (1 / ((n : ℝ) + 1) - f n)) -
        ((harmonic N - 𝒜 N - eulerMascheroniConstant) +
          (𝒜 N - (1 / 2) * 𝒜 (((N : ℝ) + 1 / 4) ^ 2 + y ^ 2)) +
          (1 / 2) * 𝒜 ((1 / 4 : ℝ) ^ 2 + y ^ 2))| ≤ 2 / y := fun N _ => by
    rw [𝓎, hharm_eq N]
    have hi := hint_f 0 N
    simp only [zero_add] at hi
    have hdiff : (-eulerMascheroniConstant + ((harmonic N : ℝ) - ∑ n ∈ 𝒝 N, f n)) -
        ((harmonic N - 𝒜 N - eulerMascheroniConstant) +
          (𝒜 N - (1 / 2) * 𝒜 (((N : ℝ) + 1 / 4) ^ 2 + y ^ 2)) +
          (1 / 2) * 𝒜 ((1 / 4 : ℝ) ^ 2 + y ^ 2)) =
        -(∑ n ∈ 𝒝 N, f n - ∫ t in (0 : ℝ)..(N : ℝ), f t) := by rw [hi]; ring
    rw [hdiff, abs_neg]
    exact hsum_cmp N
  have hlim_rhs : Tendsto (fun N : ℕ =>
      (harmonic N - 𝒜 N - eulerMascheroniConstant) +
        (𝒜 N - (1 / 2) * 𝒜 (((N : ℝ) + 1 / 4) ^ 2 + y ^ 2)) +
        (1 / 2) * 𝒜 ((1 / 4 : ℝ) ^ 2 + y ^ 2))
      atTop (𝓝 ((1 / 2) * 𝒜 ((1 / 4 : ℝ) ^ 2 + y ^ 2))) := by
    have h1 : Tendsto (fun N : ℕ => (harmonic N : ℝ) - 𝒜 N - eulerMascheroniConstant) atTop (𝓝 0) := by
      simpa using tendsto_harmonic_sub_log.sub_const eulerMascheroniConstant
    simpa using (h1.add hlog_tail).add tendsto_const_nhds
  have hbd_half : |(digamma (1 / 4 + I * y)).re - (1 / 2) * 𝒜 ((1 / 4 : ℝ) ^ 2 + y ^ 2)| ≤ 2 / y := by
    have ht := (hlim_sum.sub hlim_rhs).abs
    exact le_of_tendsto ht (by filter_upwards [eventually_ge_atTop 1] with N hN; exact hlim_part N hN)
  have hlog_y : |(1 / 2) * 𝒜 ((1 / 4 : ℝ) ^ 2 + y ^ 2) - 𝒜 y| ≤ 1 / y := by
    have heq : (1 / 2) * 𝒜 ((1 / 4 : ℝ) ^ 2 + y ^ 2) - 𝒜 y =
        (1 / 2) * 𝒜 (1 + 1 / (16 * y ^ 2)) := by
      rw [show 1 + 1 / (16 * y ^ 2) = ((1 / 4 : ℝ) ^ 2 + y ^ 2) / y ^ 2 by field_simp [show y ≠ 0 by linarith]; ring, 𝓉 (by positivity) (by positivity), 𝓇]; push_cast; ring
    rw [heq, abs_of_nonneg (mul_nonneg (by norm_num) (𝒥 (by linarith [show (0 : ℝ) ≤ 1 / (16 * y ^ 2) by positivity])))]
    have h1 := 𝒱 (show (0 : ℝ) < 1 + 1 / (16 * y ^ 2) by positivity)
    have h2 : 1 / (32 * y ^ 2) ≤ 1 / y := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h3 : (1 / 2 : ℝ) * (1 / (16 * y ^ 2)) = 1 / (32 * y ^ 2) := by ring
    linarith
  calc |(digamma (1 / 4 + I * y)).re - 𝒜 y|
      = |((digamma (1 / 4 + I * y)).re - (1 / 2) * 𝒜 ((1 / 4 : ℝ) ^ 2 + y ^ 2)) +
          ((1 / 2) * 𝒜 ((1 / 4 : ℝ) ^ 2 + y ^ 2) - 𝒜 y)| := by ring_nf
    _ ≤ |(digamma (1 / 4 + I * y)).re - (1 / 2) * 𝒜 ((1 / 4 : ℝ) ^ 2 + y ^ 2)| +
        |(1 / 2) * 𝒜 ((1 / 4 : ℝ) ^ 2 + y ^ 2) - 𝒜 y| := abs_add_le _ _
    _ ≤ 2 / y + 1 / y := add_le_add hbd_half hlog_y
    _ = 3 / y := by ring

def mu (τ : ℝ) : ℝ :=
  1 / (2 * π) * (digamma (1 / 4 + I * τ / 2)).re - 𝒜 π / (2 * π)

lemma digamma_conj_re {w : ℂ} (hw : 0 < w.re) : (digamma (conj w)).re = (digamma w).re := by
  have h1 := digamma_weierstrass hw
  have h2 := digamma_weierstrass (w := conj w) (by simpa using hw)
  have hs1 : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (w + n)) := by
    have h2' : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) :=
      ((summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective 𝓯).congr fun n => by
        simp [𝔀, 𝓥]
    refine Summable.of_norm ((h2'.mul_left (max 1 (1 / w.re) * ‖w - 1‖)).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast 𝓡 n
    have hwn : w + (n : ℂ) ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith [𝒢 (α := ℝ) n]
    rw [show 1 / ((n : ℂ) + 1) - 1 / (w + n) = (w - 1) / (((n : ℂ) + 1) * (w + n)) by rw [div_sub_div _ _ hn1 hwn]; ring,
      norm_div, norm_mul, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
        rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, 𝒨, 𝒞, abs_of_pos (by positivity)],
      rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq, div_le_iff₀ (by positivity)]
    have hd2 : w.re + n ≤ ‖w + (n : ℂ)‖ := by have := re_le_norm (w + (n : ℂ)); simp at this; linarith
    have hm1 : (1 : ℝ) ≤ max 1 (1 / w.re) * w.re := by
      have := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (1 / w.re)) hw.le
      rwa [one_div_mul_cancel hw.ne'] at this
    have hlow : (n : ℝ) + 1 ≤ max 1 (1 / w.re) * (w.re + n) := by nlinarith [le_max_left (1 : ℝ) (1 / w.re), 𝒢 (α := ℝ) n]
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc ‖w - 1‖ = ‖w - 1‖ * (((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹ * (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by field_simp [hp.ne']
      _ ≤ ‖w - 1‖ * (((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹ * (((n : ℝ) + 1) * (max 1 (1 / w.re) * (w.re + n))) := by gcongr
      _ ≤ ‖w - 1‖ * (((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹ * (((n : ℝ) + 1) * (max 1 (1 / w.re) * ‖w + (n : ℂ)‖)) := by gcongr
      _ = max 1 (1 / w.re) * ‖w - 1‖ * (((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹ * (((n : ℝ) + 1) * ‖w + (n : ℂ)‖) := by ring
  have hs2 : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (conj w + n)) :=
    (hs1.hasSum.map 𝔉 𝔉.continuous).summable.congr fun n => by simp [map_sub, map_add]
  rw [h1, h2, add_re, add_re, neg_re, ofReal_re, 𝓷 hs1, 𝓷 hs2]
  congr 1; refine tsum_congr fun n => ?_
  have hc : (1 / ((n : ℂ) + 1) - 1 / (conj w + n)) = conj (1 / ((n : ℂ) + 1) - 1 / (w + n)) := by
    simp [map_sub, map_add]
  rw [hc, conj_re]

lemma mu_even (τ : ℝ) : mu (-τ) = mu τ := by
  unfold mu
  have hc : (1 / 4 : ℂ) + I * ((-τ : ℝ) : ℂ) / 2 = conj ((1 / 4 : ℂ) + I * (τ : ℂ) / 2) := by
    simp [map_ofNat]
  rw [hc, digamma_conj_re (by simp)]

lemma abs_mu_sub_log_le {τ : ℝ} (hτ : 2 ≤ |τ|) :
    |mu τ - 𝒜 (|τ| / (2 * π)) / (2 * π)| ≤ 3 / (π * |τ|) := by
  have habs : mu τ = mu |τ| := by
    rcases le_total 0 τ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mu_even]
  rw [habs]
  have h1 := re_digamma_sub_log_le (y := |τ| / 2) (by linarith)
  have heq : (1 / 4 : ℂ) + I * ((|τ| : ℝ) : ℂ) / 2 = 1 / 4 + I * ((|τ| / 2 : ℝ) : ℂ) := by push_cast; ring
  have hlog : 𝒜 (|τ| / (2 * π)) = 𝒜 (|τ| / 2) - 𝒜 π := by
    rw [show |τ| / (2 * π) = (|τ| / 2) / π by ring, 𝓉 (by positivity) pi_ne_zero]
  have hdiff : mu |τ| - 𝒜 (|τ| / (2 * π)) / (2 * π) =
      (1 / (2 * π)) * ((digamma (1 / 4 + I * ((|τ| / 2 : ℝ) : ℂ))).re - 𝒜 (|τ| / 2)) := by
    unfold mu; rw [heq, hlog]; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
  calc 1 / (2 * π) * |(digamma (1 / 4 + I * ((|τ| / 2 : ℝ) : ℂ))).re - 𝒜 (|τ| / 2)|
      ≤ 1 / (2 * π) * (3 / (|τ| / 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 3 / (π * |τ|) := by field_simp [pi_ne_zero, show |τ| ≠ 0 by linarith]

lemma continuous_mu : Continuous mu := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hGa : AnalyticOnNhd ℂ 𝓂 {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (𝓑 z fun m h => by
        have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [𝒢 (α := ℝ) m]).differentiableWithinAt) hopen
  have hcd : ContinuousOn digamma {z : ℂ | 0 < z.re} := by
    rw [show digamma = fun z => deriv 𝓂 z / 𝓂 z from rfl]
    exact hGa.deriv.continuousOn.div hGa.continuousOn fun z hz => Gamma_ne_zero fun m h => by
      have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [𝒢 (α := ℝ) m]
  have hc : Continuous (fun τ : ℝ => (digamma (1 / 4 + I * (τ : ℂ) / 2)).re) :=
    continuous_re.comp (hcd.comp_continuous (by fun_prop) fun τ => by simp)
  exact (continuous_const.mul hc).sub continuous_const

lemma exists_abs_mu_le : ∃ C > 0, ∀ τ : ℝ, |mu τ| ≤ C * (1 + 𝒜 (1 + |τ|)) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn continuous_mu.continuousOn
  refine ⟨max M₀ 0 + 3, by positivity, fun τ => ?_⟩
  by_cases hτ : |τ| ≤ 2
  · have hm : |mu τ| ≤ M₀ := by simpa [𝒞] using hM₀ τ (abs_le.mp hτ)
    have hln : 0 ≤ 𝒜 (1 + |τ|) := 𝒥 (by linarith [abs_nonneg τ])
    nlinarith [le_max_left M₀ 0, le_max_right M₀ 0]
  · push Not at hτ
    have h1 := abs_mu_sub_log_le hτ.le
    have hlog_le : |𝒜 (|τ| / (2 * π))| / (2 * π) ≤ 1 + 𝒜 (1 + |τ|) := by
      have hlo : -𝒜 (2 * π) ≤ 𝒜 (|τ| / (2 * π)) := by
        rw [𝓉 (by linarith) (by positivity)]
        linarith [𝒥 (by linarith : (1 : ℝ) ≤ |τ|)]
      have hhi : 𝒜 (|τ| / (2 * π)) ≤ 𝒜 (1 + |τ|) := 𝒭 (by positivity) (by rw [div_le_iff₀ (by positivity)]; nlinarith [pi_gt_three])
      have h2pi : 𝒜 (2 * π) ≤ 2 * π := by
        have := 𝒱 (show (0 : ℝ) < 2 * π by positivity); linarith
      have hab : |𝒜 (|τ| / (2 * π))| ≤ 2 * π + 𝒜 (1 + |τ|) := by
        rw [abs_le]; constructor <;> linarith [pi_pos, 𝒥 (by linarith [abs_nonneg τ] : (1 : ℝ) ≤ 1 + |τ|)]
      calc |𝒜 (|τ| / (2 * π))| / (2 * π) ≤ (2 * π + 𝒜 (1 + |τ|)) / (2 * π) :=
            div_le_div_of_nonneg_right hab (by positivity)
        _ = 1 + 𝒜 (1 + |τ|) / (2 * π) := by field_simp [pi_ne_zero]
        _ ≤ 1 + 𝒜 (1 + |τ|) := by
            have : 𝒜 (1 + |τ|) / (2 * π) ≤ 𝒜 (1 + |τ|) :=
              div_le_self (𝒥 (by linarith [abs_nonneg τ])) (by linarith [pi_gt_three])
            linarith
    have h3 : 3 / (π * |τ|) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [pi_gt_three]
    have htri : |mu τ| ≤ |𝒜 (|τ| / (2 * π)) / (2 * π)| + |mu τ - 𝒜 (|τ| / (2 * π)) / (2 * π)| := by
      simpa [sub_add_cancel] using abs_add_le (𝒜 (|τ| / (2 * π)) / (2 * π)) (mu τ - 𝒜 (|τ| / (2 * π)) / (2 * π))
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at htri
    have hln : 0 ≤ 𝒜 (1 + |τ|) := 𝒥 (by linarith [abs_nonneg τ])
    nlinarith [le_max_right M₀ 0]

lemma abs_mu_sub_mu_le {T τ₁ τ₂ : ℝ} (hT : 4 ≤ T) (h1 : T / 2 ≤ τ₁) (h2 : T / 2 ≤ τ₂) :
    |mu τ₁ - mu τ₂| ≤ (|τ₁ - τ₂| + 12) / (π * T) := by
  have hTp : 0 < T := by linarith
  have hτ1p : 0 < τ₁ := by linarith
  have hτ2p : 0 < τ₂ := by linarith
  have hτ1 : 2 ≤ |τ₁| := by rw [abs_of_pos hτ1p]; linarith
  have hτ2 : 2 ≤ |τ₂| := by rw [abs_of_pos hτ2p]; linarith
  have e1 := abs_mu_sub_log_le hτ1
  have e2 := abs_mu_sub_log_le hτ2
  rw [abs_of_pos hτ1p] at e1
  rw [abs_of_pos hτ2p] at e2
  have hlog_diff : |𝒜 (τ₁ / (2 * π)) - 𝒜 (τ₂ / (2 * π))| ≤ 2 * |τ₁ - τ₂| / T := by
    rw [← 𝓉 (by positivity) (by positivity),
      show (τ₁ / (2 * π)) / (τ₂ / (2 * π)) = τ₁ / τ₂ by field_simp [pi_ne_zero, hτ2p.ne']]
    rcases le_total τ₂ τ₁ with h | h
    · rw [abs_of_nonneg (𝒥 (by rwa [one_le_div hτ2p])), abs_of_nonneg (by linarith)]
      calc 𝒜 (τ₁ / τ₂) ≤ τ₁ / τ₂ - 1 := 𝒱 (by positivity)
        _ = (τ₁ - τ₂) / τ₂ := by field_simp [hτ2p.ne']
        _ ≤ (τ₁ - τ₂) / (T / 2) := div_le_div_of_nonneg_left (by linarith) (by positivity) h2
        _ = 2 * (τ₁ - τ₂) / T := by ring
    · rw [show 𝒜 (τ₁ / τ₂) = -𝒜 (τ₂ / τ₁) by rw [← 𝕀, inv_div],
        abs_neg, abs_of_nonneg (𝒥 (by rwa [one_le_div hτ1p])),
        abs_of_nonpos (by linarith)]
      calc 𝒜 (τ₂ / τ₁) ≤ τ₂ / τ₁ - 1 := 𝒱 (by positivity)
        _ = (τ₂ - τ₁) / τ₁ := by field_simp [hτ1p.ne']
        _ ≤ (τ₂ - τ₁) / (T / 2) := div_le_div_of_nonneg_left (by linarith) (by positivity) h1
        _ = 2 * -(τ₁ - τ₂) / T := by ring
  have h3a : 3 / (π * τ₁) ≤ 6 / (π * T) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pi_pos]
  have h3b : 3 / (π * τ₂) ≤ 6 / (π * T) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pi_pos]
  have htri : |mu τ₁ - mu τ₂| ≤ |mu τ₁ - 𝒜 (τ₁ / (2 * π)) / (2 * π)| +
      |mu τ₂ - 𝒜 (τ₂ / (2 * π)) / (2 * π)| + |𝒜 (τ₁ / (2 * π)) - 𝒜 (τ₂ / (2 * π))| / (2 * π) := by
    have hs : mu τ₁ - mu τ₂ = ((mu τ₁ - 𝒜 (τ₁ / (2 * π)) / (2 * π)) -
        (mu τ₂ - 𝒜 (τ₂ / (2 * π)) / (2 * π))) + (𝒜 (τ₁ / (2 * π)) - 𝒜 (τ₂ / (2 * π))) / (2 * π) := by ring
    rw [hs]
    have ha := abs_add_le ((mu τ₁ - 𝒜 (τ₁ / (2 * π)) / (2 * π)) -
        (mu τ₂ - 𝒜 (τ₂ / (2 * π)) / (2 * π))) ((𝒜 (τ₁ / (2 * π)) - 𝒜 (τ₂ / (2 * π))) / (2 * π))
    have hb := abs_sub (mu τ₁ - 𝒜 (τ₁ / (2 * π)) / (2 * π)) (mu τ₂ - 𝒜 (τ₂ / (2 * π)) / (2 * π))
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at ha
    linarith
  have hdiv : |𝒜 (τ₁ / (2 * π)) - 𝒜 (τ₂ / (2 * π))| / (2 * π) ≤ |τ₁ - τ₂| / (π * T) := by
    calc |𝒜 (τ₁ / (2 * π)) - 𝒜 (τ₂ / (2 * π))| / (2 * π)
        ≤ (2 * |τ₁ - τ₂| / T) / (2 * π) := div_le_div_of_nonneg_right hlog_diff (by positivity)
      _ = |τ₁ - τ₂| / (π * T) := by field_simp [pi_ne_zero, hTp.ne']
  linarith [show (|τ₁ - τ₂| + 12) / (π * T) = 6 / (π * T) + 6 / (π * T) + |τ₁ - τ₂| / (π * T) by ring]

lemma int_log_div_2pi {T : ℝ} (hT : 0 < T) :
    ∫ τ in T..(2 * T), 𝒜 (τ / (2 * π)) = T * (𝒜 (T / (2 * π)) + 2 * 𝒜 2 - 1) := by
  let F : ℝ → ℝ := fun τ => τ * (𝒜 (τ / (2 * π)) - 1)
  have hF : ∀ τ ∈ uIcc T (2 * T), HasDerivAt F (𝒜 (τ / (2 * π))) τ := fun τ hτ => by
    rw [uIcc_of_le (by linarith)] at hτ
    have hτp : 0 < τ := by linarith [hτ.1]
    have h1 : HasDerivAt (fun x : ℝ => 𝒜 (x / (2 * π)) - 1) (1 / τ) τ := by
      have ha : HasDerivAt (fun x : ℝ => x / (2 * π)) (1 / (2 * π)) τ := by
        simpa using (hasDerivAt_id τ).div_const (2 * π)
      exact ((ha.log (by positivity)).sub_const 1).congr_deriv (by field_simp [pi_ne_zero, hτp.ne'])
    exact ((hasDerivAt_id τ).mul h1).congr_deriv (by simp only [id, one_mul]; rw [mul_one_div_cancel hτp.ne']; ring)
  have hc : ContinuousOn (fun τ : ℝ => 𝒜 (τ / (2 * π))) (uIcc T (2 * T)) :=
    (continuousOn_id.div_const _).log fun τ hτ => by
      rw [uIcc_of_le (by linarith)] at hτ; exact div_ne_zero (show 0 < τ by linarith [hτ.1]).ne' (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]
  dsimp only [F]
  rw [show 2 * T / (2 * π) = 2 * (T / (2 * π)) by ring, 𝓈 (by norm_num) (by positivity)]
  ring

lemma int_mu_asymp {T : ℝ} (hT : 2 ≤ T) :
    |(∫ τ in T..(2 * T), mu τ) - T / (2 * π) * (𝒜 (T / (2 * π)) + 2 * 𝒜 2 - 1)| ≤ 3 / π := by
  have h1 : T / (2 * π) * (𝒜 (T / (2 * π)) + 2 * 𝒜 2 - 1) =
      ∫ τ in T..(2 * T), 𝒜 (τ / (2 * π)) / (2 * π) := by
    rw [intervalIntegral.integral_div, int_log_div_2pi (by linarith)]; ring
  have hcg : ContinuousOn (fun τ : ℝ => 𝒜 (τ / (2 * π)) / (2 * π)) (uIcc T (2 * T)) :=
    ((continuousOn_id.div_const _).log fun τ hτ => by
      rw [uIcc_of_le (by linarith)] at hτ; exact div_ne_zero (show 0 < τ by linarith [hτ.1]).ne' (by positivity)).div_const _
  rw [h1, ← intervalIntegral.integral_sub (continuous_mu.intervalIntegrable _ _) hcg.intervalIntegrable]
  calc |∫ τ in T..(2 * T), (mu τ - 𝒜 (τ / (2 * π)) / (2 * π))|
      ≤ ∫ τ in T..(2 * T), |mu τ - 𝒜 (τ / (2 * π)) / (2 * π)| :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith)
    _ ≤ ∫ τ in T..(2 * T), (3 / (π * T) : ℝ) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((continuous_mu.continuousOn.sub hcg).abs.intervalIntegrable)
          intervalIntegrable_const fun τ hτ => ?_
        have hτp : 0 < τ := by linarith [hτ.1]
        have hτ2 : 2 ≤ |τ| := by rw [abs_of_pos hτp]; linarith [hτ.1]
        have hbd := abs_mu_sub_log_le hτ2
        rw [abs_of_pos hτp] at hbd
        exact hbd.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hτ.1 pi_pos.le))
    _ = 3 / π := by
        rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * T - T = T by ring]
        field_simp [pi_ne_zero, show T ≠ 0 by linarith]

lemma sum_vonMangoldt_floor (n : ℕ) :
    ∑ k ∈ 𝒠 1 n, 𝒜 k = ∑ d ∈ 𝒠 1 n, Λ d * ((n / d : ℕ) : ℝ) := by
  have h1 : ∑ k ∈ 𝒠 1 n, 𝒜 k = ∑ k ∈ 𝒠 1 n, ∑ d ∈ k.divisors, Λ d := 𝒪 rfl fun k _ => (𝔌).symm
  rw [h1]
  have h2 : ∀ k ∈ 𝒠 1 n, ∑ d ∈ k.divisors, Λ d =
      ∑ d ∈ 𝒠 1 n, if d ∣ k then Λ d else 0 := fun k hk => by
    have hk0 : k ≠ 0 := by have := (𝒣.mp hk).1; omega
    have hkn : k ≤ n := (𝒣.mp hk).2
    rw [← 𝓚]
    refine 𝒪 ?_ fun _ _ => rfl
    ext d; simp only [Nat.mem_divisors, 𝒽, 𝒣]
    exact ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd (𝓰 hk0), (Nat.le_of_dvd (𝓰 hk0) hd).trans hkn⟩, hd⟩,
      fun ⟨_, hd⟩ => ⟨hd, hk0⟩⟩
  rw [𝒪 rfl h2, 𝔊]
  refine 𝒪 rfl fun d hd => ?_
  have hd_pos : 0 < d := (𝒣.mp hd).1
  rw [← 𝓚, 𝓴, nsmul_eq_mul, mul_comm]
  congr 2
  have hcard : (𝒠 1 n).filter (fun k => d ∣ k) = (𝒠 1 (n / d)).image (fun q => d * q) := by
    ext k; simp only [𝒽, 𝒣, 𝓆]
    constructor
    · rintro ⟨⟨hk1, hkn⟩, q, rfl⟩
      exact ⟨q, ⟨by nlinarith, (𝓪 hd_pos).mpr (by linarith)⟩, rfl⟩
    · rintro ⟨q, ⟨hq1, hqn⟩, rfl⟩
      exact ⟨⟨by nlinarith, by have := (𝓪 hd_pos).mp hqn; linarith⟩, dvd_mul_right d q⟩
  rw [hcard, 𝔩 _ (fun a b h => mul_left_cancel₀ hd_pos.ne' h), Nat.card_Icc]
  simp

lemma chebyshev_psi_le (n : ℕ) : ∑ d ∈ 𝒠 1 n, Λ d ≤ 4 * 𝒜 2 * n := by
  have hl2p : 0 < 𝒜 2 := 𝓳 (by norm_num)
  have hstep : ∀ m : ℕ, ∑ d ∈ 𝒡 m (2 * m), Λ d ≤ 2 * 𝒜 2 * m := fun m => by
    have hlog_cb : 𝒜 (𝒷 m : ℝ) ≤ 2 * 𝒜 2 * m := by
      have hcb_pos : (0 : ℝ) < 𝒷 m := 𝓿.mpr (𝔇 m)
      have hcb_le : (𝒷 m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast Nat.centralBinom_le_four_pow m
      calc 𝒜 (𝒷 m : ℝ) ≤ 𝒜 ((4 : ℝ) ^ m) := 𝒭 hcb_pos hcb_le
        _ = m * 𝒜 ((2 : ℝ) ^ 2) := by rw [𝓇]; norm_num
        _ = 2 * 𝒜 2 * m := by rw [𝓇]; push_cast; ring
    have hfac : ∀ k : ℕ, 𝒜 (𝒼 k : ℝ) = ∑ j ∈ 𝒠 1 k, 𝒜 j := fun k => by
      induction k with
      | zero => simp
      | succ r ih =>
        rw [Nat.factorial_succ, Nat.cast_mul, 𝓈 (𝓒.mpr (𝓡 r))
          (𝓒.mpr (𝔂 r)), ih,
          show 𝒠 1 (r + 1) = insert (r + 1) (𝒠 1 r) by ext x; simp; omega, 𝓁 (by simp)]
    have hcb_id : 𝒜 (𝒷 m : ℝ) =
        ∑ k ∈ 𝒠 1 (2 * m), 𝒜 k - 2 * ∑ k ∈ 𝒠 1 m, 𝒜 k := by
      have hmul_nat : 𝒷 m * (𝒼 m) ^ 2 = 𝒼 (2 * m) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        rw [𝔕, Nat.add_sub_cancel, ← 𝔕] at h
        rw [Nat.centralBinom_eq_two_mul_choose, sq, ← mul_assoc]; exact h
      have hmul : (𝒷 m : ℝ) * (𝒼 m : ℝ) ^ 2 = 𝒼 (2 * m) := by
        exact_mod_cast hmul_nat
      have h1 : 𝒜 (𝒼 (2 * m) : ℝ) = 𝒜 (𝒷 m : ℝ) + 2 * 𝒜 (𝒼 m : ℝ) := by
        rw [← hmul, 𝓈 (𝓒.mpr (𝔇 m).ne')
          (pow_ne_zero 2 (𝓒.mpr (𝔂 m))), 𝓇]; push_cast; ring
      rw [hfac (2 * m), hfac m] at h1; linarith
    have hdiff_eq : 𝒜 (𝒷 m : ℝ) =
        ∑ d ∈ 𝒠 1 (2 * m), Λ d * (((2 * m / d : ℕ) : ℝ) - 2 * ((m / d : ℕ) : ℝ)) := by
      rw [hcb_id, sum_vonMangoldt_floor (2 * m), sum_vonMangoldt_floor m]
      have hsub : ∑ d ∈ 𝒠 1 m, Λ d * ((m / d : ℕ) : ℝ) =
          ∑ d ∈ 𝒠 1 (2 * m), Λ d * ((m / d : ℕ) : ℝ) := by
        refine 𝔡 (𝔬 (by omega)) fun d hd hnd => ?_
        have hdm : m < d := by simp only [𝒣] at hd hnd; omega
        rw [𝔐 hdm]; simp
      rw [hsub, 𝒰, ← 𝓎]
      refine 𝒪 rfl fun d _ => by ring
    have hge : ∑ d ∈ 𝒡 m (2 * m), Λ d ≤ 𝒜 (𝒷 m : ℝ) := by
      rw [hdiff_eq]
      have hsub : 𝒡 m (2 * m) ⊆ 𝒠 1 (2 * m) := fun d hd => by
        simp only [𝒬, 𝒣] at hd ⊢; omega
      calc ∑ d ∈ 𝒡 m (2 * m), Λ d
          = ∑ d ∈ 𝒡 m (2 * m), Λ d * (((2 * m / d : ℕ) : ℝ) - 2 * ((m / d : ℕ) : ℝ)) := by
            refine 𝒪 rfl fun d hd => ?_
            simp only [𝒬] at hd
            have h1 : m / d = 0 := 𝔐 hd.1
            have h2 : 2 * m / d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
            rw [h1, h2]; simp
        _ ≤ ∑ d ∈ 𝒠 1 (2 * m), Λ d * (((2 * m / d : ℕ) : ℝ) - 2 * ((m / d : ℕ) : ℝ)) := by
            refine 𝒤 hsub fun d _ _ => ?_
            refine mul_nonneg 𝒦 ?_
            have hnat : 2 * (m / d) ≤ 2 * m / d := by
              rcases 𝓲 d with rfl | hd0
              · simp
              · rw [𝓪 hd0]; linarith [Nat.div_mul_le_self m d]
            have hreal : (2 : ℝ) * ((m / d : ℕ) : ℝ) ≤ ((2 * m / d : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
    exact hge.trans hlog_cb
  induction n using 𝓼 with
  | h n ih =>
    rcases 𝓲 n with rfl | hn
    · simp
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have ihk := ih k (by omega)
        have hsp : 𝒠 1 (2 * k) = 𝒠 1 k ∪ 𝒡 k (2 * k) := by
          ext d; simp only [𝒣, 𝒻, 𝒬]; omega
        have hdj : Disjoint (𝒠 1 k) (𝒡 k (2 * k)) := by
          rw [𝒳]; intro d h1 h2; simp only [𝒣, 𝒬] at h1 h2; omega
        rw [hsp, 𝒺 hdj]
        have h2 := hstep k; push_cast; nlinarith [𝒢 (α := ℝ) k]
      · rcases eq_or_ne k 0 with rfl | hk0
        · simp; linarith
        · have ihk1 := ih (k + 1) (by omega)
          have hsp : 𝒠 1 (2 * k + 1) = 𝒠 1 (k + 1) ∪ 𝒡 (k + 1) (2 * k + 1) := by
            ext d; simp only [𝒣, 𝒻, 𝒬]; omega
          have hdj : Disjoint (𝒠 1 (k + 1)) (𝒡 (k + 1) (2 * k + 1)) := by
            rw [𝒳]; intro d h1 h2; simp only [𝒣, 𝒬] at h1 h2; omega
          have hsub : 𝒡 (k + 1) (2 * k + 1) ⊆ 𝒡 (k + 1) (2 * (k + 1)) := 𝔫 (by omega)
          have h2 := (𝒤 hsub fun _ _ _ => 𝒦).trans (hstep (k + 1))
          rw [hsp, 𝒺 hdj]
          have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [hk1] at ihk1 h2
          have hk1' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (𝓰 hk0)
          have : 6 * 𝒜 2 * ((k : ℝ) + 1) ≤ 4 * 𝒜 2 * (2 * (k : ℝ) + 1) := by nlinarith
          push_cast; linarith

def PX (X τ : ℝ) : ℝ :=
  -(1 / π) * ∑ n ∈ 𝒡 0 ⌊X⌋₊, Λ n / √n * 𝒧 (τ * 𝒜 n)

def PiX (X τ : ℝ) : ℝ :=
  1 / (2 * π * (1 / 4 + τ ^ 2)) +
    1 / π * (((X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)).re

def nuX (X τ : ℝ) : ℝ := mu τ + PiX X τ + PX X τ

lemma sum_vonMangoldt_div_sqrt_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ 𝒡 0 ⌊X⌋₊, Λ n / √n ≤ 16 * √X := by
  set N := ⌊X⌋₊
  have hN_le : (N : ℝ) ≤ X := 𝒵 (by linarith)
  have hstep : ∀ M : ℕ, ∑ n ∈ 𝒠 1 M, Λ n / √n ≤ 16 * √M := fun M => by
    induction M using 𝓼 with
    | h M ih =>
      rcases 𝓲 M with rfl | hM
      · simp
      · let k := M / 2
        have hsp : 𝒠 1 M = 𝒠 1 k ∪ 𝒡 k M := by
          ext d; simp only [𝒣, 𝒻, 𝒬]; omega
        have hdj : Disjoint (𝒠 1 k) (𝒡 k M) := by
          rw [𝒳]; intro d h1 h2; simp only [𝒣, 𝒬] at h1 h2; omega
        rw [hsp, 𝒺 hdj]
        have hih := ih k (Nat.div_lt_self hM (by norm_num))
        have hk_le : (k : ℝ) ≤ (M : ℝ) / 2 := by
          have : 2 * k ≤ M := Nat.mul_div_le M 2
          have : (2 * k : ℝ) ≤ M := by exact_mod_cast this
          linarith
        have hsqrt_k : √(k : ℝ) ≤ √(M : ℝ) / √2 := by
          rw [← sqrt_div (𝒢 M)]; exact sqrt_le_sqrt hk_le
        have htop : ∑ n ∈ 𝒡 k M, Λ n / √n ≤ 4 * √2 * 𝒜 2 * √M := by
          have hden : ∀ n ∈ 𝒡 k M, √(M : ℝ) / √2 ≤ √(n : ℝ) := fun n hn => by
            rw [← sqrt_div (𝒢 M)]
            refine sqrt_le_sqrt ?_
            have : M < 2 * n := by have := (𝒬.mp hn).1; omega
            have : (M : ℝ) ≤ 2 * n := by exact_mod_cast this.le
            linarith
          calc ∑ n ∈ 𝒡 k M, Λ n / √n
              ≤ ∑ n ∈ 𝒡 k M, Λ n / (√(M : ℝ) / √2) := 𝒩 fun n hn => div_le_div_of_nonneg_left 𝒦
                  (by positivity) (hden n hn)
            _ = (∑ n ∈ 𝒡 k M, Λ n) / (√(M : ℝ) / √2) := (𝔤 _ _ _).symm
            _ ≤ (∑ n ∈ 𝒠 1 M, Λ n) / (√(M : ℝ) / √2) :=
                div_le_div_of_nonneg_right (𝒤
                  (fun d hd => by simp only [𝒬, 𝒣] at hd ⊢; omega)
                  fun _ _ _ => 𝒦) (by positivity)
            _ ≤ (4 * 𝒜 2 * M) / (√(M : ℝ) / √2) :=
                div_le_div_of_nonneg_right (chebyshev_psi_le M) (by positivity)
            _ = 4 * √2 * 𝒜 2 * ((M : ℝ) / √(M : ℝ)) := by rw [div_div_eq_mul_div]; ring
            _ = 4 * √2 * 𝒜 2 * √M := by rw [𝕃]
        have hs2_gt : (1.4 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
        have hs2_lt : √2 < 1.5 := by rw [sqrt_lt' (by norm_num)]; norm_num
        have hl2 : 𝒜 2 ≤ 0.7 := by
          have h2 : (2 : ℝ) ≤ 𝓜 0.7 := by
            have := 𝓊 (by norm_num : (0 : ℝ) ≤ 0.7) 4
            norm_num [𝒶, 𝒼] at this; linarith
          exact (𝓢 (by norm_num)).mpr h2
        have hcoef : 16 / √2 + 4 * √2 * 𝒜 2 ≤ 16 := by
          have h1 : 16 / √2 ≤ 16 / 1.4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs2_gt.le
          nlinarith [𝓳 (by norm_num : (1 : ℝ) < 2)]
        have h16k : 16 * √(k : ℝ) ≤ (16 / √2) * √M := by
          calc 16 * √(k : ℝ) ≤ 16 * (√(M : ℝ) / √2) := mul_le_mul_of_nonneg_left hsqrt_k (by norm_num)
            _ = (16 / √2) * √M := by ring
        have hcomb : 16 * √(k : ℝ) + 4 * √2 * 𝒜 2 * √M ≤ (16 / √2 + 4 * √2 * 𝒜 2) * √M := by
          linarith
        nlinarith [sqrt_nonneg (M : ℝ)]
  have heq : 𝒡 0 N = 𝒠 1 N := by ext n; simp; omega
  rw [heq]
  exact (hstep N).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hN_le) (by norm_num))

lemma abs_PX_le {X : ℝ} (hX : 1 ≤ X) (τ : ℝ) : |PX X τ| ≤ 6 * √X := by
  unfold PX
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
  calc 1 / π * |∑ n ∈ 𝒡 0 ⌊X⌋₊, Λ n / √n * 𝒧 (τ * 𝒜 n)|
      ≤ 1 / π * ∑ n ∈ 𝒡 0 ⌊X⌋₊, |Λ n / √n * 𝒧 (τ * 𝒜 n)| :=
        mul_le_mul_of_nonneg_left (𝒴 _ _) (by positivity)
    _ ≤ 1 / π * ∑ n ∈ 𝒡 0 ⌊X⌋₊, Λ n / √n := by
        refine mul_le_mul_of_nonneg_left (𝒩 fun n _ => ?_) (by positivity)
        rw [abs_mul, abs_of_nonneg (div_nonneg 𝒦 (sqrt_nonneg _))]
        exact mul_le_of_le_one_right (div_nonneg 𝒦 (sqrt_nonneg _)) (abs_cos_le_one _)
    _ ≤ 1 / π * (16 * √X) := mul_le_mul_of_nonneg_left (sum_vonMangoldt_div_sqrt_le hX) (by positivity)
    _ ≤ 6 * √X := by
        rw [one_div_mul_eq_div, div_le_iff₀ pi_pos]; nlinarith [pi_gt_three, sqrt_nonneg X]

lemma abs_PiX_le {X : ℝ} (hX : 1 ≤ X) (τ : ℝ) : |PiX X τ| ≤ 4 * √X / max 1 |τ| := by
  unfold PiX
  have h1X : (1 : ℝ) ≤ √X := by rw [← 𝔴]; exact sqrt_le_sqrt hX
  have h1 : |1 / (2 * π * (1 / 4 + τ ^ 2))| ≤ 1 / max 1 |τ| := by
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    rcases le_total 1 |τ| with h | h
    · rw [max_eq_right h]; nlinarith [pi_gt_three, sq_abs τ, sq_nonneg (|τ| - 1)]
    · rw [max_eq_left h]; nlinarith [pi_gt_three, sq_nonneg τ]
  have h2 : |1 / π * (((X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)).re| ≤ 3 * √X / max 1 |τ| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
    have hre : |(((X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)).re| ≤
        ‖((X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)‖ := abs_re_le_norm _
    have hnum : ‖(X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1‖ ≤ 2 * √X := by
      have hc : ‖(X : ℂ) ^ ((1 / 2 : ℂ) + I * τ)‖ = √X := by
        rw [𝔜 (by linarith)]; simp [sqrt_eq_rpow]
      calc ‖(X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1‖ ≤ ‖(X : ℂ) ^ ((1 / 2 : ℂ) + I * τ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = √X + 1 := by rw [hc, norm_one]
        _ ≤ 2 * √X := by linarith
    have hden : max 1 |τ| / 2 ≤ ‖(1 / 2 : ℂ) + I * τ‖ := by
      rcases le_total 1 |τ| with h | h
      · rw [max_eq_right h]
        have := abs_im_le_norm ((1 / 2 : ℂ) + I * τ); simp at this; linarith
      · rw [max_eq_left h]
        have := re_le_norm ((1 / 2 : ℂ) + I * τ); simp at this; linarith
    have hdiv : ‖((X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)‖ ≤ 4 * √X / max 1 |τ| := by
      rw [norm_div]
      calc ‖(X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1‖ / ‖(1 / 2 : ℂ) + I * τ‖
          ≤ (2 * √X) / (max 1 |τ| / 2) := div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 4 * √X / max 1 |τ| := by ring
    calc 1 / π * |(((X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)).re|
        ≤ 1 / π * (4 * √X / max 1 |τ|) := mul_le_mul_of_nonneg_left (hre.trans hdiv) (by positivity)
      _ ≤ 3 * √X / max 1 |τ| := by
          rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hnn : 0 ≤ √X * max 1 |τ| := by positivity
          nlinarith [pi_gt_three]
  have h1' : 1 / max 1 |τ| ≤ √X / max 1 |τ| := div_le_div_of_nonneg_right h1X (by positivity)
  calc |PiX X τ| ≤ |1 / (2 * π * (1 / 4 + τ ^ 2))| +
        |1 / π * (((X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)).re| := abs_add_le _ _
    _ ≤ √X / max 1 |τ| + 3 * √X / max 1 |τ| := add_le_add (h1.trans h1') h2
    _ = 4 * √X / max 1 |τ| := by ring

lemma continuous_PX (X : ℝ) : Continuous (PX X) := by
  unfold PX; fun_prop

lemma continuous_PiX {X : ℝ} (hX : 0 < X) : Continuous (PiX X) := by
  unfold PiX
  have h1 : Continuous (fun τ : ℝ => 1 / (2 * π * (1 / 4 + τ ^ 2))) :=
    continuous_const.div (by fun_prop) fun τ => by positivity
  have h2 : Continuous (fun τ : ℝ => ((X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)) :=
    ((continuous_const.cpow (by fun_prop) fun _ => Or.inl (by simp [hX])).sub continuous_const).div
      (by fun_prop) fun τ h => by have := congrArg re h; simp at this
  exact h1.add (continuous_const.mul (continuous_re.comp h2))

lemma continuous_nuX {X : ℝ} (hX : 0 < X) : Continuous (nuX X) :=
  (continuous_mu.add (continuous_PiX hX)).add (continuous_PX X)

lemma exists_abs_nuX_le : ∃ C > 0, ∀ {X : ℝ}, 1 ≤ X → ∀ τ : ℝ,
    |nuX X τ| ≤ C * (1 + 𝒜 (1 + |τ|) + √X) := by
  obtain ⟨Cμ, hCμ, hμ⟩ := exists_abs_mu_le
  refine ⟨Cμ + 10, by positivity, fun {X} hX τ => ?_⟩
  have h1 := hμ τ
  have h2 := (abs_PiX_le hX τ).trans (div_le_self (by positivity) (le_max_left 1 |τ|))
  have h3 := abs_PX_le hX τ
  unfold nuX
  have htri : |mu τ + PiX X τ + PX X τ| ≤ |mu τ| + |PiX X τ| + |PX X τ| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  nlinarith [𝒥 (by linarith [abs_nonneg τ] : (1 : ℝ) ≤ 1 + |τ|), sqrt_nonneg X]


/- Section 3: Admissible Windows, Envelope `psiEnv`, Fourier/Plancherel Identities, and Poisson Summation -/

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

def phi (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  (∫ u : ℝ, (v u : ℂ) * cexp (I * r * u)).re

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

lemma psiEnv_antitone {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    psiEnv L c b ≤ psiEnv L c a := by
  have hb : 0 ≤ b := ha.trans hab
  by_cases ha1 : a ≤ 2 / L
  · have ha_eq : psiEnv L c a = L := by simp [psiEnv, abs_of_nonneg ha, ha1]
    rw [ha_eq]; exact psiEnv_le_L hL hc b
  · have hap : 0 < a := lt_trans (by positivity) (not_le.mp ha1)
    have hbp : 0 < b := lt_of_lt_of_le hap hab
    by_cases ha2 : a ≤ c / 2
    · have ha_eq : psiEnv L c a = 2 / a := by simp [psiEnv, abs_of_nonneg ha, ha1, ha2]
      rw [ha_eq]
      calc psiEnv L c b ≤ 2 / |b| := psiEnv_le_two_div hL hc hbp.ne'
        _ = 2 / b := by rw [abs_of_pos hbp]
        _ ≤ 2 / a := div_le_div_of_nonneg_left (by norm_num) hap hab
    · have ha_eq : psiEnv L c a = c / a ^ 2 := by simp [psiEnv, abs_of_nonneg ha, ha1, ha2]
      rw [ha_eq]
      calc psiEnv L c b ≤ c / b ^ 2 := psiEnv_le_c_div hL hc hbp.ne'
        _ ≤ c / a ^ 2 := div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_left₀ ha hab 2)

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
  rw [𝒞, abs_of_nonneg (psiEnv_nonneg (by linarith) (by linarith) r)]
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
  have hlog : 𝒜 (c * L / 4) ≤ 𝒜 (c * L) := 𝒭 (by positivity) (by linarith [show (0 : ℝ) < c * L by positivity])
  linarith

lemma int_psiEnv_sq_Ioi {L c a : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) (ha : 0 ≤ a) :
    ∫ r in Ioi a, psiEnv L c r ^ 2 ≤
      if a ≤ 2 / L then 4 * L else if a ≤ c / 2 then 4 / a else c ^ 2 / (3 * a ^ 3) := by
  have hbr : 2 / L ≤ c / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hint_sq : Integrable (fun r => psiEnv L c r ^ 2) := by
    refine ((integrable_psiEnv hL hc).const_mul L).mono' ((continuous_psiEnv hL hc).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun r => ?_)
    rw [𝒞, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (psiEnv_le_L hL hc r) (psiEnv_nonneg (by linarith) (by linarith) r)
  have hi_tail : ∀ b : ℝ, c / 2 ≤ b → ∫ r in Ioi b, psiEnv L c r ^ 2 = c ^ 2 / (3 * b ^ 3) := fun b hb => by
    have hbp : 0 < b := by linarith
    have heq : EqOn (fun r => psiEnv L c r ^ 2) (fun r : ℝ => c ^ 2 * r ^ (-4 : ℝ)) (Ioi b) := fun r hr => by
      dsimp only
      have hrb : b < r := hr
      have hrp : 0 < r := lt_trans hbp hrb
      have hr1 : ¬ |r| ≤ 2 / L := by rw [abs_of_pos hrp]; linarith
      have hr2 : ¬ |r| ≤ c / 2 := by rw [abs_of_pos hrp]; linarith
      rw [psiEnv, if_neg hr1, if_neg hr2, rpow_neg hrp.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        rpow_natCast, div_pow, div_eq_mul_inv]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hbp]
    rw [show (-4 : ℝ) + 1 = -3 by norm_num, rpow_neg hbp.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
    field_simp [hbp.ne']
  have hi_ge : ∀ b : ℝ, 0 < b → ∫ r in Ioi b, psiEnv L c r ^ 2 ≤ 4 / b := fun b hb => by
    have hdom : IntegrableOn (fun r : ℝ => 4 * r ^ (-2 : ℝ)) (Ioi b) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hb).const_mul 4
    have hle : ∫ r in Ioi b, psiEnv L c r ^ 2 ≤ ∫ r in Ioi b, 4 * r ^ (-2 : ℝ) := by
      refine setIntegral_mono_on hint_sq.integrableOn hdom measurableSet_Ioi fun r hr => ?_
      have hrp : 0 < r := lt_trans hb hr
      have h1 := psiEnv_le_two_div hL hc hrp.ne'
      rw [abs_of_pos hrp] at h1
      have h2 := pow_le_pow_left₀ (psiEnv_nonneg (by linarith) (by linarith) r) h1 2
      rw [div_pow] at h2
      rw [rpow_neg hrp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, ← div_eq_mul_inv]
      linarith
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hb,
      show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one] at hle
    linarith [show 4 * (-(b⁻¹ / -1)) = 4 / b by ring]
  split_ifs with h1 h2
  · have hsp : Ioi a = Ioc a (2 / L) ∪ Ioi (2 / L) := (Ioc_union_Ioi_eq_Ioi h1).symm
    rw [hsp, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_sq.integrableOn hint_sq.integrableOn]
    have hlo : ∫ r in Ioc a (2 / L), psiEnv L c r ^ 2 ≤ 2 * L := by
      have heq : EqOn (fun r => psiEnv L c r ^ 2) (fun _ : ℝ => L ^ 2) (Ioc a (2 / L)) := fun r hr => by
        dsimp only
        have hrp : 0 < r := lt_of_le_of_lt ha hr.1
        have hr1 : |r| ≤ 2 / L := by rw [abs_of_pos hrp]; exact hr.2
        rw [psiEnv, if_pos hr1]
      rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le h1,
        intervalIntegral.integral_const, smul_eq_mul]
      have : (2 / L - a) * L ^ 2 = 2 * L - a * L ^ 2 := by field_simp [show L ≠ 0 by linarith]
      nlinarith
    have hhi := hi_ge (2 / L) (by positivity)
    rw [show 4 / (2 / L) = 2 * L by field_simp [show L ≠ 0 by linarith]; ring] at hhi
    linarith
  · push Not at h1
    exact hi_ge a (lt_trans (by positivity) h1)
  · push Not at h2
    rw [hi_tail a h2.le]

lemma int_psiEnv_sq_le {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) :
    ∫ r : ℝ, psiEnv L c r ^ 2 ≤ 8 * L := by
  have hint_sq : Integrable (fun r => psiEnv L c r ^ 2) := by
    refine ((integrable_psiEnv hL hc).const_mul L).mono' ((continuous_psiEnv hL hc).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun r => ?_)
    rw [𝒞, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (psiEnv_le_L hL hc r) (psiEnv_nonneg (by linarith) (by linarith) r)
  have heven : ∫ r in Iic (0 : ℝ), psiEnv L c r ^ 2 = ∫ r in Ioi (0 : ℝ), psiEnv L c r ^ 2 := by
    have h1 := integral_comp_neg_Ioi (f := fun r => psiEnv L c r ^ 2) (0 : ℝ)
    simp only [neg_zero, psiEnv_even] at h1
    exact h1.symm
  have hsp : ∫ r : ℝ, psiEnv L c r ^ 2 = (∫ r in Iic (0 : ℝ), psiEnv L c r ^ 2) + ∫ r in Ioi (0 : ℝ), psiEnv L c r ^ 2 := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_sq.integrableOn hint_sq.integrableOn]
  rw [hsp, heven]
  have h0 := int_psiEnv_sq_Ioi hL hc le_rfl
  rw [if_pos (by positivity)] at h0; linarith

lemma int_abs_mul_psiEnv_sq_le {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) :
    Integrable (fun r : ℝ => |r| * psiEnv L c r ^ 2) ∧
    ∫ r : ℝ, |r| * psiEnv L c r ^ 2 ≤ 16 + 8 * 𝒜 (c * L) := by
  have hint : Integrable (fun r : ℝ => |r| * psiEnv L c r ^ 2) := by
    refine ((integrable_psiEnv hL hc).const_mul 2).mono'
      (continuous_abs.mul ((continuous_psiEnv hL hc).pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun r => ?_)
    rw [𝒞, abs_of_nonneg (mul_nonneg (abs_nonneg r) (sq_nonneg _))]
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

lemma sum_psiEnv_sq_grid_le {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) (T q : ℝ) :
    Summable (fun k : ℤ => psiEnv L c (q - (T + (k : ℝ) * (2 * π / L))) ^ 2) ∧
    L⁻¹ * ∑' k : ℤ, psiEnv L c (q - (T + (k : ℝ) * (2 * π / L))) ^ 2 ≤ 5 * L := by
  let h : ℝ := 2 * π / L
  have hh_pos : 0 < h := by positivity
  let k₀ : ℤ := ⌊(q - T) / h⌋
  have hk0_le : (k₀ : ℝ) * h ≤ q - T := by
    have := Int.floor_le ((q - T) / h); rwa [le_div_iff₀ hh_pos] at this
  have hk0_gt : q - T < ((k₀ : ℝ) + 1) * h := by
    have := Int.lt_floor_add_one ((q - T) / h); rwa [div_lt_iff₀ hh_pos] at this
  have hterm_le_int : ∀ m : ℕ, 1 ≤ m →
      psiEnv L c (q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)) ^ 2 ≤
        h⁻¹ * ∫ r in (((m : ℝ) - 1) * h)..((m : ℝ) * h), psiEnv L c r ^ 2 := fun m hm => by
    have hdist : (m : ℝ) * h ≤ |q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)| := by
      have hneg : q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h) ≤ -((m : ℝ) * h) := by push_cast; nlinarith
      rw [abs_of_nonpos (by linarith [show (0 : ℝ) ≤ (m : ℝ) * h by positivity])]; linarith
    have hmon : ∀ r ∈ Icc (((m : ℝ) - 1) * h) ((m : ℝ) * h),
        psiEnv L c (q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)) ^ 2 ≤ psiEnv L c r ^ 2 := fun r hr => by
      have hr0 : 0 ≤ r := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith [hr.1]
      have h1 : psiEnv L c |q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)| ≤ psiEnv L c r :=
        psiEnv_antitone hL hc hr0 (hr.2.trans hdist)
      have h2 : psiEnv L c (q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)) =
          psiEnv L c |q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)| := by
        rcases le_total 0 (q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)) with h' | h'
        · rw [abs_of_nonneg h']
        · rw [abs_of_nonpos h', psiEnv_even]
      rw [h2]; exact pow_le_pow_left₀ (psiEnv_nonneg (by linarith) (by linarith) _) h1 2
    have hcont2 : Continuous (fun r => psiEnv L c r ^ 2) := (continuous_psiEnv hL hc).pow 2
    have hi := intervalIntegral.integral_mono_on (μ := volume) (by nlinarith) intervalIntegrable_const
      (hcont2.intervalIntegrable _ _) hmon
    simp only [intervalIntegral.integral_const, smul_eq_mul,
      show (m : ℝ) * h - ((m : ℝ) - 1) * h = h by ring] at hi
    rw [← div_eq_inv_mul, le_div_iff₀ hh_pos]; linarith
  have hterm_le_int_neg : ∀ m : ℕ, 1 ≤ m →
      psiEnv L c (q - (T + ((k₀ - m : ℤ) : ℝ) * h)) ^ 2 ≤
        h⁻¹ * ∫ r in (((m : ℝ) - 1) * h)..((m : ℝ) * h), psiEnv L c r ^ 2 := fun m hm => by
    have hdist : (m : ℝ) * h ≤ |q - (T + ((k₀ - m : ℤ) : ℝ) * h)| := by
      have hpos' : (m : ℝ) * h ≤ q - (T + ((k₀ - m : ℤ) : ℝ) * h) := by push_cast; nlinarith
      rw [abs_of_nonneg (by linarith [show (0 : ℝ) ≤ (m : ℝ) * h by positivity])]; linarith
    have hmon : ∀ r ∈ Icc (((m : ℝ) - 1) * h) ((m : ℝ) * h),
        psiEnv L c (q - (T + ((k₀ - m : ℤ) : ℝ) * h)) ^ 2 ≤ psiEnv L c r ^ 2 := fun r hr => by
      have hr0 : 0 ≤ r := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith [hr.1]
      have h1 : psiEnv L c |q - (T + ((k₀ - m : ℤ) : ℝ) * h)| ≤ psiEnv L c r :=
        psiEnv_antitone hL hc hr0 (hr.2.trans hdist)
      have h2 : psiEnv L c (q - (T + ((k₀ - m : ℤ) : ℝ) * h)) =
          psiEnv L c |q - (T + ((k₀ - m : ℤ) : ℝ) * h)| := by
        rcases le_total 0 (q - (T + ((k₀ - m : ℤ) : ℝ) * h)) with h' | h'
        · rw [abs_of_nonneg h']
        · rw [abs_of_nonpos h', psiEnv_even]
      rw [h2]; exact pow_le_pow_left₀ (psiEnv_nonneg (by linarith) (by linarith) _) h1 2
    have hcont2 : Continuous (fun r => psiEnv L c r ^ 2) := (continuous_psiEnv hL hc).pow 2
    have hi := intervalIntegral.integral_mono_on (μ := volume) (by nlinarith) intervalIntegrable_const
      (hcont2.intervalIntegrable _ _) hmon
    simp only [intervalIntegral.integral_const, smul_eq_mul,
      show (m : ℝ) * h - ((m : ℝ) - 1) * h = h by ring] at hi
    rw [← div_eq_inv_mul, le_div_iff₀ hh_pos]; linarith
  have hsum_int : ∀ M : ℕ, ∑ m ∈ 𝒠 1 M, ∫ r in (((m : ℝ) - 1) * h)..((m : ℝ) * h), psiEnv L c r ^ 2 ≤ 4 * L := fun M => by
    have hcont2 : Continuous (fun r => psiEnv L c r ^ 2) := (continuous_psiEnv hL hc).pow 2
    have htel : ∑ m ∈ 𝒠 1 M, ∫ r in (((m : ℝ) - 1) * h)..((m : ℝ) * h), psiEnv L c r ^ 2 =
        ∫ r in (0 : ℝ)..((M : ℝ) * h), psiEnv L c r ^ 2 := by
      induction M with
      | zero => simp
      | succ r ih =>
        rw [show 𝒠 1 (r + 1) = insert (r + 1) (𝒠 1 r) by ext x; simp; omega, 𝓁 (by simp), ih, add_comm]
        have hsub : (((r + 1 : ℕ) : ℝ) - 1) * h = (r : ℝ) * h := by push_cast; ring
        rw [hsub, intervalIntegral.integral_add_adjacent_intervals
          (hcont2.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
    rw [htel, intervalIntegral.integral_of_le (by positivity)]
    have hint_sq : Integrable (fun r => psiEnv L c r ^ 2) := by
      refine ((integrable_psiEnv hL hc).const_mul L).mono' hcont2.aestronglyMeasurable
        (Eventually.of_forall fun r => ?_)
      rw [𝒞, abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (psiEnv_le_L hL hc r) (psiEnv_nonneg (by linarith) (by linarith) r)
    have hle := setIntegral_mono_set hint_sq.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun x hx => hx.1 : Ioc (0 : ℝ) ((M : ℝ) * h) ≤ᵐ[volume] Ioi 0)
    have h0 := int_psiEnv_sq_Ioi hL hc le_rfl
    rw [if_pos (by positivity)] at h0
    exact hle.trans h0
  have hfin_bd : ∀ F : Finset ℤ, ∑ k ∈ F, psiEnv L c (q - (T + (k : ℝ) * h)) ^ 2 ≤ 2 * L ^ 2 + 2 * h⁻¹ * (4 * L) := fun F => by
    let M : ℕ := F.sup (fun k => (k - k₀).natAbs) + 1
    let B : Finset ℤ := 𝒠 (k₀ - (M : ℤ)) (k₀ + 1 + (M : ℤ))
    have hFB : F ⊆ B := fun k hk => by
      have hle : (k - k₀).natAbs ≤ F.sup (fun k => (k - k₀).natAbs) := 𝔑 (f := fun k => (k - k₀).natAbs) hk
      simp only [B, 𝒣]; omega
    calc ∑ k ∈ F, psiEnv L c (q - (T + (k : ℝ) * h)) ^ 2
        ≤ ∑ k ∈ B, psiEnv L c (q - (T + (k : ℝ) * h)) ^ 2 := 𝒤 hFB fun _ _ _ => sq_nonneg _
      _ = psiEnv L c (q - (T + (k₀ : ℝ) * h)) ^ 2 + psiEnv L c (q - (T + ((k₀ + 1 : ℤ) : ℝ) * h)) ^ 2 +
          (∑ m ∈ 𝒠 1 M, psiEnv L c (q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)) ^ 2) +
          (∑ m ∈ 𝒠 1 M, psiEnv L c (q - (T + ((k₀ - m : ℤ) : ℝ) * h)) ^ 2) := by
          let B1 : Finset ℤ := (𝒠 1 M).image (fun m : ℕ => k₀ + 1 + (m : ℤ))
          let B2 : Finset ℤ := (𝒠 1 M).image (fun m : ℕ => k₀ - (m : ℤ))
          have hB_eq : B = {k₀, k₀ + 1} ∪ (B1 ∪ B2) := by
            ext k; simp only [B, B1, B2, 𝒣, 𝒻, 𝓃, 𝓽, 𝓆]
            constructor
            · intro ⟨hlo, hhi⟩
              by_cases h1 : k = k₀
              · exact Or.inl (Or.inl h1)
              · by_cases h2 : k = k₀ + 1
                · exact Or.inl (Or.inr h2)
                · right
                  by_cases h3 : k₀ + 1 < k
                  · left; exact ⟨(k - (k₀ + 1)).toNat, ⟨by omega, by omega⟩, by omega⟩
                  · right; exact ⟨(k₀ - k).toNat, ⟨by omega, by omega⟩, by omega⟩
            · rintro ((rfl | rfl) | (⟨m, ⟨hm1, hm2⟩, rfl⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩)) <;> omega
          have hd12 : Disjoint B1 B2 := by
            rw [𝒳]; intro k h1 h2
            simp only [B1, B2, 𝓆, 𝒣] at h1 h2
            rcases h1 with ⟨m1, ⟨_, _⟩, rfl⟩; rcases h2 with ⟨m2, ⟨_, _⟩, h⟩; omega
          have hd0 : Disjoint ({k₀, k₀ + 1} : Finset ℤ) (B1 ∪ B2) := by
            rw [𝒳]; intro k h1 h2
            simp only [B1, B2, 𝓃, 𝓽, 𝒻, 𝓆, 𝒣] at h1 h2
            rcases h2 with ⟨m, ⟨_, _⟩, rfl⟩ | ⟨m, ⟨_, _⟩, rfl⟩ <;> omega
          rw [hB_eq, 𝒺 hd0, 𝒺 hd12, 𝔣 (by omega : k₀ ≠ k₀ + 1), 𝒿 (fun a _ b _ h => by omega), 𝒿 (fun a _ b _ h => by omega)]
          ring
      _ ≤ L ^ 2 + L ^ 2 + h⁻¹ * (4 * L) + h⁻¹ * (4 * L) := by
          have ha : psiEnv L c (q - (T + (k₀ : ℝ) * h)) ^ 2 ≤ L ^ 2 :=
            pow_le_pow_left₀ (psiEnv_nonneg (by linarith) (by linarith) _) (psiEnv_le_L hL hc _) 2
          have hb : psiEnv L c (q - (T + ((k₀ + 1 : ℤ) : ℝ) * h)) ^ 2 ≤ L ^ 2 :=
            pow_le_pow_left₀ (psiEnv_nonneg (by linarith) (by linarith) _) (psiEnv_le_L hL hc _) 2
          have hc1 : ∑ m ∈ 𝒠 1 M, psiEnv L c (q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)) ^ 2 ≤ h⁻¹ * (4 * L) := by
            calc _ ≤ ∑ m ∈ 𝒠 1 M, h⁻¹ * ∫ r in (((m : ℝ) - 1) * h)..((m : ℝ) * h), psiEnv L c r ^ 2 := 𝒩 fun m hm => hterm_le_int m (𝒣.mp hm).1
              _ = h⁻¹ * ∑ m ∈ 𝒠 1 M, ∫ r in (((m : ℝ) - 1) * h)..((m : ℝ) * h), psiEnv L c r ^ 2 :=
                  (𝒰 _ _ _).symm
              _ ≤ h⁻¹ * (4 * L) := mul_le_mul_of_nonneg_left (hsum_int M) (by positivity)
          have hc2 : ∑ m ∈ 𝒠 1 M, psiEnv L c (q - (T + ((k₀ - m : ℤ) : ℝ) * h)) ^ 2 ≤ h⁻¹ * (4 * L) := by
            calc _ ≤ ∑ m ∈ 𝒠 1 M, h⁻¹ * ∫ r in (((m : ℝ) - 1) * h)..((m : ℝ) * h), psiEnv L c r ^ 2 := 𝒩 fun m hm => hterm_le_int_neg m (𝒣.mp hm).1
              _ = h⁻¹ * ∑ m ∈ 𝒠 1 M, ∫ r in (((m : ℝ) - 1) * h)..((m : ℝ) * h), psiEnv L c r ^ 2 :=
                  (𝒰 _ _ _).symm
              _ ≤ h⁻¹ * (4 * L) := mul_le_mul_of_nonneg_left (hsum_int M) (by positivity)
          linarith
      _ = 2 * L ^ 2 + 2 * h⁻¹ * (4 * L) := by ring
  have hsum : Summable (fun k : ℤ => psiEnv L c (q - (T + (k : ℝ) * h)) ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfin_bd
  refine ⟨hsum, ?_⟩
  have htsum_le : ∑' k : ℤ, psiEnv L c (q - (T + (k : ℝ) * h)) ^ 2 ≤ 2 * L ^ 2 + 2 * h⁻¹ * (4 * L) :=
    hsum.tsum_le_of_sum_le hfin_bd
  have hinv_h : h⁻¹ = L / (2 * π) := by dsimp [h]; rw [inv_div]
  calc L⁻¹ * ∑' k : ℤ, psiEnv L c (q - (T + (k : ℝ) * h)) ^ 2
      ≤ L⁻¹ * (2 * L ^ 2 + 2 * (L / (2 * π)) * (4 * L)) := by
        rw [← hinv_h]; exact mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = (2 + 4 / π) * L := by field_simp [show L ≠ 0 by linarith, pi_ne_zero]
    _ ≤ 5 * L := by
        have h4pi : 4 / π ≤ 3 := by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_three]
        nlinarith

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
  apply 𝔝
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
        = ‖(((∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)).re : ℝ) : ℂ)‖ := by rw [𝒨, 𝒞]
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
            by_contra hne; have hm := hR (subset_tsupport g (𝓺.mpr hne))
            rw [mem_closedBall, dist_zero_right, 𝒞] at hm; linarith [le_abs_self x]
          simp [hgx])
      have hbot : Tendsto (fun x : ℝ => (g x : ℂ) * cexp (I * r * x)) atBot (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_lt_atBot (-R)] with x hx
          have hgx : g x = 0 := by
            by_contra hne; have hm := hR (subset_tsupport g (𝓺.mpr hne))
            rw [mem_closedBall, dist_zero_right, 𝒞] at hm; linarith [neg_le_abs x]
          simp [hgx])
      simpa using integral_of_hasDerivAt_of_tendsto hF (hi1.add hi2) hbot htop
    rw [integral_add hi1 hi2, integral_const_mul] at hzero
    linear_combination hzero
  have hbd0 : ‖∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)‖ ≤ L := by
    have hind : (fun u : ℝ => ‖(w u : ℂ) * cexp (I * r * u)‖) = fun u => w u := by
      ext u; rw [norm_mul, 𝒨, 𝒞, abs_of_nonneg (hnn u), 𝓅]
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
    simp only [norm_mul, norm_I, one_mul, 𝒨, 𝒞, norm_neg] at h1
    rw [h1]
    calc ‖∫ u : ℝ, ((deriv w u : ℝ) : ℂ) * cexp (I * r * u)‖
        ≤ ∫ u : ℝ, ‖((deriv w u : ℝ) : ℂ) * cexp (I * r * u)‖ := norm_integral_le_integral_norm _
      _ = ∫ u : ℝ, |deriv w u| := by
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          dsimp only; rw [norm_mul, 𝒨, 𝒞, 𝓅]; simp
      _ ≤ 2 := hd1
  have hbd2 : r ^ 2 * ‖∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)‖ ≤ c := by
    have hdw1 : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ∞) + 1) w by exact_mod_cast hsm)).2.2
    have h1 := hibp w (hsm.of_le (by norm_num)) hcs
    have h2 := hibp (deriv w) hdw1 hcs.deriv
    have hcomb : (I * (r : ℂ)) ^ 2 * ∫ u : ℝ, (w u : ℂ) * cexp (I * r * u) =
        ∫ u : ℝ, ((deriv (deriv w) u : ℝ) : ℂ) * cexp (I * r * u) := by
      rw [sq, mul_assoc, h1, mul_neg, h2, neg_neg]
    have hn := congrArg norm hcomb
    simp only [norm_mul, norm_pow, norm_I, one_mul, 𝒨, 𝒞, sq_abs] at hn
    rw [hn]
    calc ‖∫ u : ℝ, ((deriv (deriv w) u : ℝ) : ℂ) * cexp (I * r * u)‖
        ≤ ∫ u : ℝ, ‖((deriv (deriv w) u : ℝ) : ℂ) * cexp (I * r * u)‖ := norm_integral_le_integral_norm _
      _ = ∫ u : ℝ, |deriv (deriv w) u| := by
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          dsimp only; rw [norm_mul, 𝒨, 𝒞, 𝓅]; simp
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

lemma Adm.phi_le {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) (r : ℝ) : |phi v r| ≤ psiEnv L c r :=
  wHat_decay_le hv.hL8 hv.hc4 hv.even hv.nonneg hv.le_one hv.smooth hv.supp hv.dv1 hv.ddv1 r

lemma Adm.Phi_le {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) (r : ℝ) : |Phi v r| ≤ psiEnv L c r :=
  wHat_decay_le hv.hL8 hv.hc4 (fun u => by simp [hv.even u]) (fun u => sq_nonneg _)
    (fun u => by nlinarith [hv.nonneg u, hv.le_one u]) (hv.smooth.pow 2)
    (fun u hu => by simp [hv.supp u hu]) hv.dv2 hv.ddv2 r

lemma Adm.phi_even {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) (r : ℝ) : phi v (-r) = phi v r := by
  unfold phi; rw [← integral_neg_eq_self]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [hv.even, ofReal_neg]; congr 2; ring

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

lemma Adm.continuous_phi {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) : Continuous (phi v) := by
  have h1 : Continuous (fun r : ℝ => ∫ u : ℝ, (v u : ℂ) * cexp (I * r * u)) := by
    refine continuous_of_dominated (bound := fun u => |v u|) ?_ ?_ ?_ ?_
    · intro r; exact ((continuous_ofReal.comp hv.smooth.continuous).mul (by fun_prop)).aestronglyMeasurable
    · intro r; refine Eventually.of_forall fun u => ?_
      rw [norm_mul, 𝒨, 𝒞, 𝓅]; simp
    · exact hv.smooth.continuous.abs.integrable_of_hasCompactSupport hv.hasCompactSupport.abs
    · exact Eventually.of_forall fun u => by fun_prop
  exact continuous_re.comp h1

lemma Adm.continuous_Phi {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) : Continuous (Phi v) := by
  have hcs2 : HasCompactSupport (fun u => v u ^ 2) :=
    HasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) hv.hasCompactSupport (by norm_num)
  have h1 : Continuous (fun r : ℝ => ∫ u : ℝ, ((v u ^ 2 : ℝ) : ℂ) * cexp (I * r * u)) := by
    refine continuous_of_dominated (bound := fun u => v u ^ 2) ?_ ?_ ?_ ?_
    · intro r; exact ((continuous_ofReal.comp (hv.smooth.continuous.pow 2)).mul (by fun_prop)).aestronglyMeasurable
    · intro r; refine Eventually.of_forall fun u => ?_
      rw [norm_mul, 𝒨, 𝒞, abs_of_nonneg (sq_nonneg _), 𝓅]; simp
    · exact (hv.smooth.continuous.pow 2).integrable_of_hasCompactSupport hcs2
    · exact Eventually.of_forall fun u => by fun_prop
  exact continuous_re.comp h1

lemma fourier_inv_real_conv {w : ℝ → ℝ} {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c)
    (heven : ∀ u, w (-u) = w u) (hnn : ∀ u, 0 ≤ w u) (hle : ∀ u, w u ≤ 1)
    (hsm : ContDiff ℝ 2 w) (hsupp : ∀ u, L / 2 ≤ |u| → w u = 0)
    (hd1 : ∫ u, |deriv w u| ≤ 2) (hd2 : ∫ u, |deriv (deriv w) u| ≤ c) (y : ℝ) :
    ∫ r : ℝ, ((∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)).re) ^ 2 * 𝒧 (r * y) =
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
    rw [𝓹]
    let F : ℝ × ℝ → ℂ := fun p => (w p.2 : ℂ) * (w (p.1 - p.2) : ℂ) * cexp (-2 * π * I * ξ * p.1)
    have hFc : Continuous F := by
      change Continuous fun p : ℝ × ℝ => (w p.2 : ℂ) * (w (p.1 - p.2) : ℂ) * cexp (-2 * π * I * ξ * p.1)
      fun_prop
    have hFs : HasCompactSupport F := by
      refine HasCompactSupport.intro ((hcs.isCompact.add hcs.isCompact).prod hcs.isCompact) ?_
      rintro ⟨x, t⟩ hxt
      by_cases ht : t ∈ tsupport w
      · have hxt' : x - t ∉ tsupport w := fun h => hxt ⟨by simpa using 𝔒 h ht, ht⟩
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
          ← 𝓸]
        congr 2; push_cast; ring
      rw [hfac, integral_const_mul]; dsimp only [W]; congr 1
      refine integral_congr_ae (Eventually.of_forall fun s => ?_); push_cast; rfl
    simp_rw [hinner, integral_mul_const, sq]; dsimp only [W]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun a => ?_); push_cast; rfl
  have hcW : Continuous W := by
    refine continuous_of_dominated (bound := fun u => |w u|)
      (fun r => ((continuous_ofReal.comp hsm.continuous).mul (by fun_prop)).aestronglyMeasurable)
      (fun r => Eventually.of_forall fun u => by rw [norm_mul, 𝒨, 𝒞, 𝓅]; simp)
      (hsm.continuous.abs.integrable_of_hasCompactSupport hcs.abs) (Eventually.of_forall fun u => by fun_prop)
  have hFg_int : Integrable (𝓕 g) := by
    have hW_bd : ∀ r : ℝ, ‖W r‖ ≤ psiEnv L c r := fun r => by
      dsimp only [W]
      rw [← wHat_eq_complex heven r, 𝒨, 𝒞]
      exact wHat_decay_le hL hc heven hnn hle hsm hsupp hd1 hd2 r
    have hsq_int : Integrable (fun r : ℝ => psiEnv L c r ^ 2) := by
      refine ((integrable_psiEnv hL hc).const_mul L).mono' ((continuous_psiEnv hL hc).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun r => ?_)
      rw [𝒞, abs_of_nonneg (sq_nonneg _), sq]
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
  rw [𝔄] at hinv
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
  have hre_ch := congrArg 𝔓 hch
  have hW_int : Integrable (fun r : ℝ => W r ^ 2 * cexp (I * r * (-y))) := by
    have h1 : Integrable (fun r : ℝ => 𝓕 g ((-2 * π)⁻¹ * r)) :=
      hFg_int.comp_mul_left' (show (-2 * π : ℝ)⁻¹ ≠ 0 by positivity)
    refine h1.norm.mono' ((hcW.pow 2).mul (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun r => by
        rw [norm_mul, show I * (r : ℂ) * (-(y : ℂ)) = ((-(r * y) : ℝ) : ℂ) * I by push_cast; ring, 𝓶, mul_one, hFg,
          show -2 * π * ((-2 * π)⁻¹ * r) = r by field_simp [pi_ne_zero]])
  rw [𝔃, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    show (∫ r : ℝ, W r ^ 2 * cexp (I * r * (-y))).re = ∫ r : ℝ, 𝓙 (W r ^ 2 * cexp (I * r * (-y))) from
      (ContinuousLinearMap.integral_comp_comm 𝓙 hW_int).symm] at hre_ch
  have hpt : ∀ r : ℝ, 𝓙 (W r ^ 2 * cexp (I * r * (-y))) = (W r).re ^ 2 * 𝒧 (r * y) := fun r => by
    rw [𝓫]
    have h1 : W r ^ 2 = (((W r).re ^ 2 : ℝ) : ℂ) := by
      dsimp only [W]; rw [← wHat_eq_complex heven r]; push_cast; rfl
    rw [h1, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      show I * (r : ℂ) * (-(y : ℂ)) = ((-(r * y) : ℝ) : ℂ) * I by push_cast; ring,
      exp_ofReal_mul_I_re, 𝕅]
  simp_rw [hpt] at hre_ch
  have hgy : ∫ u : ℝ, w u * w (y - u) = ∫ u : ℝ, w u * w (u + y) := by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only; rw [heven, show y - -u = u + y by ring]
  rw [hgy, ofReal_re] at hre_ch
  have hmul := congrArg ((2 * π : ℝ) * ·) hre_ch
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0), one_mul] at hmul
  exact hmul.symm

lemma Adm.int_phi_sq_cos {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) (y : ℝ) :
    ∫ r : ℝ, phi v r ^ 2 * 𝒧 (r * y) = 2 * π * ∫ u : ℝ, v u * v (u + y) :=
  fourier_inv_real_conv hv.hL8 hv.hc4 hv.even hv.nonneg hv.le_one hv.smooth hv.supp hv.dv1 hv.ddv1 y

lemma Adm.int_Phi_sq_cos {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) (y : ℝ) :
    ∫ r : ℝ, Phi v r ^ 2 * 𝒧 (r * y) = 2 * π * ∫ u : ℝ, v u ^ 2 * v (u + y) ^ 2 :=
  fourier_inv_real_conv hv.hL8 hv.hc4 (fun u => by simp [hv.even u]) (fun u => sq_nonneg _)
    (fun u => by nlinarith [hv.nonneg u, hv.le_one u]) (hv.smooth.pow 2)
    (fun u hu => by simp [hv.supp u hu]) hv.dv2 hv.ddv2 y

lemma Adm.int_Phi_sq {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) :
    ∫ r : ℝ, Phi v r ^ 2 = 2 * π * ∫ u : ℝ, v u ^ 4 := by
  simpa [show ∀ u : ℝ, v u ^ 2 * v u ^ 2 = v u ^ 4 from fun u => by ring] using hv.int_Phi_sq_cos 0

lemma Adm.poisson_phi {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) (T q₁ q₂ : ℝ) :
    L⁻¹ * ∑' k : ℤ, phi v (q₁ - (T + (k : ℝ) * (2 * π / L))) * phi v (q₂ - (T + (k : ℝ) * (2 * π / L))) =
      Phi v (q₁ - q₂) := by
  have hL : 0 < L := by linarith [hv.hL8]
  have hc0 : 0 < c := by linarith [hv.hc4]
  have hvc : Continuous v := hv.smooth.continuous
  let h : ℝ := 2 * π / L
  have hh : 0 < h := by positivity
  let f : ℝ → ℂ := fun y => ((phi v (q₁ - h * y) * phi v (q₂ - h * y) : ℝ) : ℂ)
  have hfc : Continuous f :=
    continuous_ofReal.comp ((hv.continuous_phi.comp (by fun_prop)).mul (hv.continuous_phi.comp (by fun_prop)))
  have hf_dec : f =O[cocompact ℝ] fun y : ℝ => |y| ^ (-2 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(4 * c / h ^ 2) ^ 2, ?_⟩
    let R : ℝ := max 1 (2 * (|q₁| + |q₂|) / h + 1)
    have hmem : (closedBall (0 : ℝ) R)ᶜ ∈ cocompact ℝ :=
      Filter.mem_cocompact.mpr ⟨closedBall 0 R, isCompact_closedBall 0 R, Subset.rfl⟩
    filter_upwards [hmem] with y hy
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, 𝒞, not_le] at hy
    have hyR : R < |y| := hy
    have hy1 : 1 < |y| := lt_of_le_of_lt (le_max_left _ _) hyR
    have hyq : 2 * (|q₁| + |q₂|) < h * |y| := by
      have h1 := lt_of_le_of_lt (le_max_right _ _) hyR
      have h2 : 2 * (|q₁| + |q₂|) / h < |y| := by linarith
      have h3 := (div_lt_iff₀ hh).mp h2
      linarith
    have hq1 : h * |y| / 2 ≤ |q₁ - h * y| := by
      have := abs_sub_abs_le_abs_sub (h * y) q₁
      rw [abs_sub_comm, abs_mul, abs_of_pos hh] at this; linarith [abs_nonneg q₂]
    have hq2 : h * |y| / 2 ≤ |q₂ - h * y| := by
      have := abs_sub_abs_le_abs_sub (h * y) q₂
      rw [abs_sub_comm, abs_mul, abs_of_pos hh] at this; linarith [abs_nonneg q₁]
    have h1 : |phi v (q₁ - h * y)| ≤ 4 * c / (h ^ 2 * |y| ^ 2) := by
      calc |phi v (q₁ - h * y)| ≤ psiEnv L c (q₁ - h * y) := hv.phi_le _
        _ ≤ c / (q₁ - h * y) ^ 2 := psiEnv_le_c_div hv.hL8 hv.hc4 (abs_pos.mp (by linarith [hq1, show (0 : ℝ) < h * |y| / 2 by positivity]))
        _ ≤ c / (h * |y| / 2) ^ 2 := by rw [← sq_abs (q₁ - h * y)]; exact div_le_div_of_nonneg_left hc0.le (by positivity) (pow_le_pow_left₀ (by positivity) hq1 2)
        _ = 4 * c / (h ^ 2 * |y| ^ 2) := by ring
    have h2 : |phi v (q₂ - h * y)| ≤ 4 * c / (h ^ 2 * |y| ^ 2) := by
      calc |phi v (q₂ - h * y)| ≤ psiEnv L c (q₂ - h * y) := hv.phi_le _
        _ ≤ c / (q₂ - h * y) ^ 2 := psiEnv_le_c_div hv.hL8 hv.hc4 (abs_pos.mp (by linarith [hq2, show (0 : ℝ) < h * |y| / 2 by positivity]))
        _ ≤ c / (h * |y| / 2) ^ 2 := by rw [← sq_abs (q₂ - h * y)]; exact div_le_div_of_nonneg_left hc0.le (by positivity) (pow_le_pow_left₀ (by positivity) hq2 2)
        _ = 4 * c / (h ^ 2 * |y| ^ 2) := by ring
    dsimp only [f]
    rw [𝒨, 𝒞, abs_mul, 𝒞, abs_of_nonneg (rpow_nonneg (abs_nonneg y) _),
      rpow_neg (abs_nonneg y), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
    have hy4 : 1 ≤ |y| ^ 2 := by nlinarith
    calc |phi v (q₁ - h * y)| * |phi v (q₂ - h * y)|
        ≤ (4 * c / (h ^ 2 * |y| ^ 2)) * (4 * c / (h ^ 2 * |y| ^ 2)) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (4 * c / h ^ 2) ^ 2 * (|y| ^ 2)⁻¹ * (|y| ^ 2)⁻¹ := by ring
      _ ≤ (4 * c / h ^ 2) ^ 2 * (|y| ^ 2)⁻¹ * 1 := by
          gcongr; exact inv_le_one_of_one_le₀ hy4
      _ = (4 * c / h ^ 2) ^ 2 * (|y| ^ 2)⁻¹ := mul_one _
  let g : ℝ → ℂ := fun s => L * ∫ t : ℝ, (v t : ℂ) * (v (L * s - t) : ℂ) * cexp (I * (q₁ * t + q₂ * (L * s - t)))
  have hgs : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun s hs => ?_
    have hs1 : 1 < |s| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with h' | h' <;> linarith [neg_le_abs s, le_abs_self s]
    dsimp only [g]
    rw [show ∫ t : ℝ, (v t : ℂ) * (v (L * s - t) : ℂ) * cexp (I * (q₁ * t + q₂ * (L * s - t))) = 0 from
      integral_eq_zero_of_ae (Eventually.of_forall fun t => by
        by_cases ht : |t| < L / 2
        · have h2 : L / 2 ≤ |L * s - t| := by
            have := abs_sub_abs_le_abs_sub (L * s) t
            rw [abs_mul, abs_of_pos hL] at this; nlinarith
          simp [hv.supp _ h2]
        · simp [hv.supp _ (not_lt.mp ht)]), mul_zero]
  have hgc : Continuous g := by
    have h1 : Continuous (fun s : ℝ => ∫ t : ℝ, (v t : ℂ) * (v (L * s - t) : ℂ) * cexp (I * (q₁ * t + q₂ * (L * s - t)))) := by
      refine continuous_of_dominated (bound := fun t => |v t|)
        (fun s => (((continuous_ofReal.comp hvc).mul
          (continuous_ofReal.comp (hvc.comp (by fun_prop)))).mul (by fun_prop)).aestronglyMeasurable)
        (fun s => Eventually.of_forall fun t => by
          rw [norm_mul, norm_mul, 𝒨, 𝒨, 𝒞, 𝒞,
            show I * (q₁ * t + q₂ * (L * s - t)) = ((q₁ * t + q₂ * (L * s - t) : ℝ) : ℂ) * I by push_cast; ring, 𝓶, mul_one]
          exact mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_of_nonneg (hv.nonneg _)]; exact hv.le_one _))
        (hvc.abs.integrable_of_hasCompactSupport hv.hasCompactSupport.abs)
        (Eventually.of_forall fun t => by fun_prop)
    exact continuous_const.mul h1
  have hFg_eq : 𝓕 g = f := by
    ext y
    rw [𝓹]
    have hsub : ∫ s : ℝ, cexp ((-2 * π * inner ℝ s y : ℝ) * I) • g s =
        ∫ u : ℝ, (∫ t : ℝ, (v t : ℂ) * (v (u - t) : ℂ) * cexp (I * (q₁ * t + q₂ * (u - t)))) * cexp (-I * h * y * u) := by
      have hch := Measure.integral_comp_mul_left (fun u : ℝ =>
        (∫ t : ℝ, (v t : ℂ) * (v (u - t) : ℂ) * cexp (I * (q₁ * t + q₂ * (u - t)))) * cexp (-I * h * y * u)) L
      rw [abs_inv, abs_of_pos hL] at hch
      have hch' := congrArg ((L : ℂ) * ·) hch
      rw [𝔃, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hL.ne', ofReal_one, one_mul] at hch'
      rw [← hch', ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only [g]
      rw [smul_eq_mul, RCLike.inner_apply]; simp only [conj_trivial]
      have hexp : cexp ((-2 * π * (y * s) : ℝ) * I) = cexp (-I * h * y * (L * s)) := by
        congr 1; dsimp [h]; push_cast; field_simp [ofReal_ne_zero.mpr hL.ne']
      rw [hexp]; push_cast; ring
    rw [hsub]
    let K : ℝ × ℝ → ℂ := fun p => (v p.2 : ℂ) * (v (p.1 - p.2) : ℂ) * cexp (I * (q₁ * p.2 + q₂ * (p.1 - p.2))) * cexp (-I * h * y * p.1)
    have hKc : Continuous K := by
      change Continuous fun p : ℝ × ℝ => (v p.2 : ℂ) * (v (p.1 - p.2) : ℂ) * cexp (I * (q₁ * p.2 + q₂ * (p.1 - p.2))) * cexp (-I * h * y * p.1)
      fun_prop
    have hKs : HasCompactSupport K := by
      refine HasCompactSupport.intro ((hv.hasCompactSupport.isCompact.add hv.hasCompactSupport.isCompact).prod hv.hasCompactSupport.isCompact) ?_
      rintro ⟨u, t⟩ hut
      by_cases ht : t ∈ tsupport v
      · have hut' : u - t ∉ tsupport v := fun h' => hut ⟨by simpa using 𝔒 h' ht, ht⟩
        simp [K, image_eq_zero_of_notMem_tsupport hut']
      · simp [K, image_eq_zero_of_notMem_tsupport ht]
    have hKint : Integrable K (volume.prod volume) := hKc.integrable_of_hasCompactSupport hKs
    have hstep1 : ∫ u : ℝ, (∫ t : ℝ, (v t : ℂ) * (v (u - t) : ℂ) * cexp (I * (q₁ * t + q₂ * (u - t)))) * cexp (-I * h * y * u) =
        ∫ u : ℝ, ∫ t : ℝ, K (u, t) := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_); dsimp only; rw [← integral_mul_const]
    rw [hstep1, integral_integral_swap hKint]
    have hinner : ∀ t : ℝ, ∫ u : ℝ, K (u, t) =
        ((v t : ℂ) * cexp (I * (q₁ - h * y) * t)) * (∫ s : ℝ, (v s : ℂ) * cexp (I * (q₂ - h * y) * s)) := fun t => by
      rw [← integral_add_right_eq_self (fun u => K (u, t)) t, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [K, add_sub_cancel_right]
      rw [show (v t : ℂ) * cexp (I * (q₁ - h * y) * t) * ((v s : ℂ) * cexp (I * (q₂ - h * y) * s)) =
        (v t : ℂ) * (v s : ℂ) * (cexp (I * (q₁ - h * y) * t) * cexp (I * (q₂ - h * y) * s)) by ring,
        ← 𝓸, mul_assoc ((v t : ℂ) * (v s : ℂ)), ← 𝓸]
      congr 2; push_cast; ring
    simp_rw [hinner, integral_mul_const]
    dsimp only [f, phi]
    rw [ofReal_mul, wHat_eq_complex hv.even, wHat_eq_complex hv.even]
    push_cast; rfl
  have hf_int : Integrable f := by
    have h1 : Integrable (fun y : ℝ => psiEnv L c (q₁ - h * y)) := by
      have ha := (integrable_psiEnv hv.hL8 hv.hc4).comp_sub_left q₁
      exact (ha.comp_mul_left' hh.ne')
    refine (h1.mul_const L).mono' hfc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    dsimp only [f]
    rw [𝒨, 𝒞, abs_mul]
    exact mul_le_mul (hv.phi_le _) ((hv.phi_le _).trans (psiEnv_le_L hv.hL8 hv.hc4 _)) (abs_nonneg _)
      (psiEnv_nonneg hL (by linarith [hv.hc4]) _)
  have hFf_eq : ∀ ξ : ℝ, 𝓕 f ξ = g (-ξ) := fun ξ => by
    rw [← hFg_eq]
    have hinv := congrFun (hgc.fourierInv_fourier_eq (hgc.integrable_of_hasCompactSupport hgs) (hFg_eq.symm ▸ hf_int)) (-ξ)
    rw [← hinv, 𝓹, 𝔄]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; congr 2; rw [RCLike.inner_apply, RCLike.inner_apply]; simp only [conj_trivial]; push_cast; ring
  have hFf_van : ∀ n : ℤ, n ≠ 0 → 𝓕 f (n : ℝ) = 0 := fun n hn => by
    rw [hFf_eq]
    have h1 : 1 ≤ |(-(n : ℝ))| := by
      rw [abs_neg]; exact_mod_cast Int.one_le_abs hn
    dsimp only [g]
    have hint0 : ∫ t : ℝ, (v t : ℂ) * (v (L * -(n : ℝ) - t) : ℂ) * cexp (I * (q₁ * t + q₂ * ((L : ℂ) * ((-(n : ℝ) : ℝ) : ℂ) - t))) = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun t => by
        dsimp only
        by_cases ht : |t| < L / 2
        · have h2 : L / 2 ≤ |L * -(n : ℝ) - t| := by
            have := abs_sub_abs_le_abs_sub (L * -(n : ℝ)) t
            rw [abs_mul, abs_of_pos hL] at this; nlinarith
          rw [hv.supp _ h2]; simp
        · rw [hv.supp _ (not_lt.mp ht)]; simp)
    rw [hint0, mul_zero]
  have hFf_sum : Summable (fun n : ℤ => 𝓕 f (n : ℝ)) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => hFf_van n (by simpa using hn)
  have hpois := 𝔱 hfc one_lt_two hf_dec hFf_sum (T / h)
  have hrhs : ∑' n : ℤ, 𝓕 f (n : ℝ) * fourier n ((T / h : ℝ) : UnitAddCircle) = g 0 := by
    rw [tsum_eq_single (0 : ℤ) (fun n hn => by rw [hFf_van n hn, zero_mul])]
    simp [hFf_eq]
  rw [hrhs] at hpois
  have hg0 : g 0 = (L : ℂ) * (Phi v (q₁ - q₂) : ℂ) := by
    dsimp only [g, Phi]
    rw [wHat_eq_complex (fun u => by simp [hv.even u])]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [mul_zero, zero_sub, hv.even]
    push_cast; ring_nf
  have hlhs : (∑' k : ℤ, f (T / h + k)) =
      ((∑' k : ℤ, phi v (q₁ - (T + (k : ℝ) * h)) * phi v (q₂ - (T + (k : ℝ) * h)) : ℝ) : ℂ) := by
    rw [ofReal_tsum]
    refine tsum_congr fun k => ?_
    dsimp only [f]
    congr 1
    rw [show h * (T / h + (k : ℝ)) = T + (k : ℝ) * h by field_simp [hh.ne']]
  rw [hlhs, hg0] at hpois
  have hre := congrArg 𝔓 hpois
  simp only [ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero] at hre
  rw [hre, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]


-- =========================================================================
-- Section 4: Ends Estimate and Target 1 (H1)
-- =========================================================================

lemma sum_inv_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ 𝒠 1 N, (1 : ℝ) / m ≤ 1 + 𝒜 N := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    have hk1 : 1 ≤ k := 𝔁.mpr hk
    rw [show 𝒠 1 (k + 1) = insert (k + 1) (𝒠 1 k) by ext x; simp; omega, 𝓁 (by simp)]
    have hstep : (1 : ℝ) / (k + 1 : ℕ) ≤ 𝒜 ((k + 1 : ℕ) : ℝ) - 𝒜 (k : ℝ) := by
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
      rw [← 𝓉 (by positivity) hkpos.ne']
      have hsub : (1 : ℝ) - ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
      have hlog := 𝒱 (show (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
      rw [𝓉 hkpos.ne' (by positivity)] at hlog
      rw [𝓉 (by positivity) hkpos.ne']
      linarith
    linarith [ih hk1]

lemma int_Ioi_log_div_sq {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun r : ℝ => 𝒜 r / r ^ 2) (Ioi a) ∧
    ∫ r in Ioi a, 𝒜 r / r ^ 2 = (𝒜 a + 1) / a := by
  have ha0 : 0 < a := by linarith
  have hint : IntegrableOn (fun r : ℝ => 𝒜 r / r ^ 2) (Ioi a) := by
    have hdom : IntegrableOn (fun r : ℝ => 2 * r ^ (-(3 / 2 : ℝ))) (Ioi a) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2 : ℝ)) < -1) ha0).const_mul 2
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
    · exact ((𝕇.mono fun r hr => (lt_trans ha0 hr).ne').div (continuous_pow 2).continuousOn
        fun r hr => pow_ne_zero 2 (lt_trans ha0 hr).ne').aestronglyMeasurable measurableSet_Ioi
    · have hrp : 0 < r := lt_trans ha0 hr
      have hr1 : 1 ≤ r := ha.trans (le_of_lt hr)
      rw [𝒞, abs_of_nonneg (div_nonneg (𝒥 hr1) (sq_nonneg r))]
      have hlog : 𝒜 r ≤ 2 * r ^ (1 / 2 : ℝ) := by
        have h1 := 𝒱 (show (0 : ℝ) < √r by positivity)
        have h2 : 𝒜 (√r) = 𝒜 r / 2 := by rw [𝔾 hrp.le]
        rw [sqrt_eq_rpow] at h1 h2; linarith
      have hsq : r ^ (-(3 / 2 : ℝ)) = r ^ (1 / 2 : ℝ) / r ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 hrp.ne'), ← show (r : ℝ) ^ (2 : ℝ) = r ^ 2 from rpow_two r,
          ← rpow_add hrp]; norm_num
      rw [hsq, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hlog (sq_nonneg r)
  refine ⟨hint, ?_⟩
  have hderiv : ∀ x ∈ Ici a, HasDerivAt (fun r : ℝ => -(𝒜 r + 1) / r) (𝒜 x / x ^ 2) x := fun x hx => by
    have hxp : 0 < x := lt_of_lt_of_le ha0 hx
    exact ((((𝓭 hxp.ne').add_const 1).neg).div (hasDerivAt_id x) hxp.ne').congr_deriv (by
      dsimp only [id, Pi.neg_apply]; field_simp [hxp.ne']; ring)
  have htend : Tendsto (fun r : ℝ => -(𝒜 r + 1) / r) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => 𝒜 r / r) atTop (𝓝 0) := by
      simpa using 𝔲 1 0 1 one_ne_zero
    have h2 : Tendsto (fun r : ℝ => (1 : ℝ) / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto (fun r : ℝ => -(𝒜 r / r) - 1 / r) atTop (𝓝 (-(0 : ℝ) - 0)) := h1.neg.sub h2
    simp only [neg_zero, sub_zero] at h3
    refine h3.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; ring)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  ring

lemma int_Ioc_psiEnv_le {L c a W : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) (ha : 0 ≤ a) (hW : 0 < W) :
    ∫ r in Ioc a (a + W), psiEnv L c r ≤
      if a ≤ c / 2 then 4 + 2 * 𝒜 (c * L) else c * W / (a * (a + W)) := by
  split_ifs with h1
  · have hle := setIntegral_mono_set (integrable_psiEnv hL hc).integrableOn
      (Eventually.of_forall fun _ => psiEnv_nonneg (by linarith) (by linarith) _)
      (Eventually.of_forall fun r hr => lt_of_le_of_lt ha hr.1 : Ioc a (a + W) ≤ᵐ[volume] Ioi 0)
    have h0 := int_psiEnv_Ioi hL hc le_rfl
    rw [if_pos (by positivity)] at h0
    have hlog : 𝒜 (c * L / 4) ≤ 𝒜 (c * L) := 𝒭 (by positivity) (by linarith [show (0 : ℝ) < c * L by positivity])
    linarith
  · push Not at h1
    have hap : 0 < a := by linarith
    have heq : EqOn (psiEnv L c) (fun r : ℝ => c * (r ^ 2)⁻¹) (Ioc a (a + W)) := fun r hr => by
      dsimp only
      have hrp : 0 < r := lt_trans hap hr.1
      have hbr : 2 / L ≤ c / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      have hr1 : ¬ |r| ≤ 2 / L := by rw [abs_of_pos hrp]; linarith [hr.1]
      have hr2 : ¬ |r| ≤ c / 2 := by rw [abs_of_pos hrp]; linarith [hr.1]
      rw [psiEnv, if_neg hr1, if_neg hr2, div_eq_mul_inv]
    rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul]
    have hderiv : ∀ x ∈ uIcc a (a + W), HasDerivAt (fun r : ℝ => -r⁻¹) ((x ^ 2)⁻¹) x := fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      have hxp : 0 < x := lt_of_lt_of_le hap hx.1
      exact (hasDerivAt_inv hxp.ne').neg.congr_deriv (by ring)
    have hint_inv : IntervalIntegrable (fun r : ℝ => (r ^ 2)⁻¹) volume a (a + W) :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le (by linarith)]
        exact (continuousOn_pow 2).inv₀ fun x hx => pow_ne_zero 2 (lt_of_lt_of_le hap hx.1).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]
    have heq2 : c * (-(a + W)⁻¹ - -a⁻¹) = c * W / (a * (a + W)) := by
      field_simp [hap.ne', (show a + W ≠ 0 by linarith)]; ring
    linarith

lemma sum_psiEnv_Ioc_grid_le {L c W : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) (hW : 1 ≤ W) :
    let h := 2 * π / L
    Summable (fun m : ℕ => ∫ r in Ioc ((m : ℝ) * h) ((m : ℝ) * h + W), psiEnv L c r) ∧
    L⁻¹ * ∑' m : ℕ, ∫ r in Ioc ((m : ℝ) * h) ((m : ℝ) * h + W), psiEnv L c r ≤
      8 * c * (1 + 𝒜 (c * L) + 𝒜 (L * W)) := by
  intro h
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hW0 : 0 < W := by linarith
  have hh : 0 < h := by positivity
  let f : ℕ → ℝ := fun m => ∫ r in Ioc ((m : ℝ) * h) ((m : ℝ) * h + W), psiEnv L c r
  have hf_nn : ∀ m : ℕ, 0 ≤ f m := fun m =>
    setIntegral_nonneg measurableSet_Ioc fun _ _ => psiEnv_nonneg hL0 hc0 _
  let M₁ : ℕ := ⌊c / (2 * h)⌋₊
  let M₂ : ℕ := max (M₁ + 1) (⌊W / h⌋₊ + 1)
  have hM2_pos : 1 ≤ M₂ := le_trans (𝔏 (𝔔 _)) (le_max_left _ _)
  have hM2_c : ∀ m : ℕ, M₂ < m → c / 2 < (m : ℝ) * h := fun m hm => by
    have h1 : M₁ < m := lt_of_le_of_lt (le_trans (𝔖 _) (le_max_left _ _)) hm
    have h2 : c / (2 * h) < m := (𝓱 h1)
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * h)).mp h2
    linarith
  have hM2_W : W < (M₂ : ℝ) * h := by
    have h1 : (⌊W / h⌋₊ + 1 : ℕ) ≤ M₂ := le_max_right _ _
    have h2 : W / h < (M₂ : ℝ) := lt_of_lt_of_le (𝓬 _) (by exact_mod_cast h1)
    rwa [div_lt_iff₀ hh] at h2
  have htail_le : ∀ m : ℕ, M₂ < m → f m ≤ (c * W / h ^ 2) * ((1 : ℝ) / (m - 1 : ℕ) - 1 / m) := fun m hm => by
    have hmc : c / 2 < (m : ℝ) * h := hM2_c m hm
    have hm1_nat : 1 ≤ m := by omega
    have h1 := int_Ioc_psiEnv_le hL hc (by positivity : (0 : ℝ) ≤ (m : ℝ) * h) hW0
    rw [if_neg (not_le.mpr hmc)] at h1
    have h2 : c * W / ((m : ℝ) * h * ((m : ℝ) * h + W)) ≤ c * W / ((m : ℝ) * h) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have h3 : (1 : ℝ) / (m : ℝ) ^ 2 ≤ (1 : ℝ) / (m - 1 : ℕ) - 1 / m := by
      have hm1 : (1 : ℝ) ≤ (m - 1 : ℕ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [𝓾 hm1_nat, 𝓥]
      have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      rw [hcast, div_sub_div _ _ hm_sub_pos.ne' hm_pos.ne', div_le_div_iff₀ (by positivity) (mul_pos hm_sub_pos hm_pos)]
      nlinarith
    calc f m ≤ c * W / ((m : ℝ) * h) ^ 2 := h1.trans h2
      _ = (c * W / h ^ 2) * ((1 : ℝ) / (m : ℝ) ^ 2) := by ring
      _ ≤ (c * W / h ^ 2) * ((1 : ℝ) / (m - 1 : ℕ) - 1 / m) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have htail_sum : ∀ N : ℕ, ∑ m ∈ 𝒡 M₂ (M₂ + N), ((1 : ℝ) / (m - 1 : ℕ) - 1 / m) ≤ 1 / M₂ := fun N => by
    induction N with
    | zero => simp
    | succ k _ =>
      rw [show 𝒡 M₂ (M₂ + (k + 1)) = insert (M₂ + k + 1) (𝒡 M₂ (M₂ + k)) by
        ext x; simp only [𝒬, 𝓃]; omega, 𝓁 (by simp only [𝒬]; omega)]
      have htel : ∀ n : ℕ, ∑ m ∈ 𝒡 M₂ (M₂ + n), ((1 : ℝ) / (m - 1 : ℕ) - 1 / m) =
          (1 : ℝ) / M₂ - 1 / (M₂ + n : ℕ) := fun n => by
        induction n with
        | zero => simp
        | succ r ihr =>
          rw [show 𝒡 M₂ (M₂ + (r + 1)) = insert (M₂ + r + 1) (𝒡 M₂ (M₂ + r)) by
            ext x; simp only [𝒬, 𝓃]; omega, 𝓁 (by simp only [𝒬]; omega), ihr]
          have hsub : M₂ + r + 1 - 1 = M₂ + r := by omega
          rw [hsub]; ring
      rw [htel k]
      have hsub : M₂ + k + 1 - 1 = M₂ + k := by omega
      rw [hsub]; linarith [show (0 : ℝ) ≤ 1 / ((M₂ + k + 1 : ℕ) : ℝ) by positivity]
  have hhead_bd : ∑ m ∈ 𝒝 (M₂ + 1), f m ≤
      (M₁ + 1 : ℝ) * (4 + 2 * 𝒜 (c * L)) + (c / h) * (1 + 𝒜 M₂) := by
    have hsp : 𝒝 (M₂ + 1) = 𝒝 (M₁ + 1) ∪ 𝒠 (M₁ + 1) M₂ := by
      ext m; simp only [𝒯, 𝒻, 𝒣]
      have : M₁ + 1 ≤ M₂ := le_max_left _ _
      omega
    have hdisj : Disjoint (𝒝 (M₁ + 1)) (𝒠 (M₁ + 1) M₂) := by
      rw [𝒳]; intro m h1 h2
      simp only [𝒯, 𝒣] at h1 h2; omega
    rw [hsp, 𝒺 hdisj]
    have hA : ∑ m ∈ 𝒝 (M₁ + 1), f m ≤ (M₁ + 1 : ℝ) * (4 + 2 * 𝒜 (c * L)) := by
      calc ∑ m ∈ 𝒝 (M₁ + 1), f m
          ≤ ∑ _m ∈ 𝒝 (M₁ + 1), (4 + 2 * 𝒜 (c * L)) := by
            refine 𝒩 fun m _ => ?_
            have hle := setIntegral_mono_set (integrable_psiEnv hL hc).integrableOn
              (Eventually.of_forall fun _ => psiEnv_nonneg hL0 hc0 _)
              (Eventually.of_forall fun r hr => lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (m : ℝ) * h) hr.1 :
                Ioc ((m : ℝ) * h) ((m : ℝ) * h + W) ≤ᵐ[volume] Ioi 0)
            have h0 := int_psiEnv_Ioi hL hc le_rfl
            rw [if_pos (by positivity)] at h0
            have hlog : 𝒜 (c * L / 4) ≤ 𝒜 (c * L) := 𝒭 (by positivity) (by linarith [show (0 : ℝ) < c * L by positivity])
            linarith
        _ = (M₁ + 1 : ℝ) * (4 + 2 * 𝒜 (c * L)) := by simp; ring
    have hB : ∑ m ∈ 𝒠 (M₁ + 1) M₂, f m ≤ (c / h) * (1 + 𝒜 M₂) := by
      calc ∑ m ∈ 𝒠 (M₁ + 1) M₂, f m
          ≤ ∑ m ∈ 𝒠 (M₁ + 1) M₂, (c / h) * ((1 : ℝ) / m) := by
            refine 𝒩 fun m hm => ?_
            have hm1 : M₁ < m := by have := (𝒣.mp hm).1; omega
            have hmc : c / 2 < (m : ℝ) * h := by
              have h2 : c / (2 * h) < m := 𝓱 hm1
              linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * h)).mp h2]
            have hmh : 0 < (m : ℝ) * h := by linarith
            have h1 := int_Ioc_psiEnv_le hL hc hmh.le hW0
            rw [if_neg (not_le.mpr hmc)] at h1
            have h2 : c * W / ((m : ℝ) * h * ((m : ℝ) * h + W)) ≤ c / ((m : ℝ) * h) := by
              rw [div_le_div_iff₀ (by positivity) hmh]
              nlinarith [mul_pos hc0 (mul_pos hmh hmh)]
            calc f m ≤ c / ((m : ℝ) * h) := h1.trans h2
              _ = (c / h) * ((1 : ℝ) / m) := by ring
        _ = (c / h) * ∑ m ∈ 𝒠 (M₁ + 1) M₂, (1 : ℝ) / m := (𝒰 _ _ _).symm
        _ ≤ (c / h) * ∑ m ∈ 𝒠 1 M₂, (1 : ℝ) / m :=
            mul_le_mul_of_nonneg_left (𝒤
              (fun m hm => by simp only [𝒣] at hm ⊢; omega) fun _ _ _ => by positivity) (by positivity)
        _ ≤ (c / h) * (1 + 𝒜 M₂) := mul_le_mul_of_nonneg_left (sum_inv_Icc_le M₂ hM2_pos) (by positivity)
    linarith
  have hfin_bd : ∀ F : Finset ℕ, ∑ m ∈ F, f m ≤
      (M₁ + 1 : ℝ) * (4 + 2 * 𝒜 (c * L)) + (c / h) * (1 + 𝒜 M₂) + c * W / (h ^ 2 * M₂) := fun F => by
    let N : ℕ := F.sup id
    let B : Finset ℕ := 𝒝 (M₂ + 1) ∪ 𝒡 M₂ (M₂ + N)
    have hFB : F ⊆ B := fun m hm => by
      have hle : m ≤ N := 𝔑 (f := id) hm
      simp only [B, 𝒻, 𝒯, 𝒬]; omega
    have hdisj : Disjoint (𝒝 (M₂ + 1)) (𝒡 M₂ (M₂ + N)) := by
      rw [𝒳]; intro m h1 h2
      simp only [𝒯, 𝒬] at h1 h2; omega
    calc ∑ m ∈ F, f m ≤ ∑ m ∈ B, f m := 𝒤 hFB fun _ _ _ => hf_nn _
      _ = (∑ m ∈ 𝒝 (M₂ + 1), f m) + ∑ m ∈ 𝒡 M₂ (M₂ + N), f m := 𝒺 hdisj
      _ ≤ (M₁ + 1 : ℝ) * (4 + 2 * 𝒜 (c * L)) + (c / h) * (1 + 𝒜 M₂) +
          (c * W / h ^ 2) * (1 / M₂) := by
            have ht : ∑ m ∈ 𝒡 M₂ (M₂ + N), f m ≤ (c * W / h ^ 2) * (1 / M₂) := by
              calc ∑ m ∈ 𝒡 M₂ (M₂ + N), f m
                  ≤ ∑ m ∈ 𝒡 M₂ (M₂ + N), (c * W / h ^ 2) * ((1 : ℝ) / (m - 1 : ℕ) - 1 / m) := 𝒩 fun m hm => htail_le m (𝒬.mp hm).1
                _ = (c * W / h ^ 2) * ∑ m ∈ 𝒡 M₂ (M₂ + N), ((1 : ℝ) / (m - 1 : ℕ) - 1 / m) :=
                    (𝒰 _ _ _).symm
                _ ≤ (c * W / h ^ 2) * (1 / M₂) := mul_le_mul_of_nonneg_left (htail_sum N) (by positivity)
            linarith [hhead_bd]
      _ = (M₁ + 1 : ℝ) * (4 + 2 * 𝒜 (c * L)) + (c / h) * (1 + 𝒜 M₂) + c * W / (h ^ 2 * M₂) := by ring
  have hsum : Summable f := summable_of_sum_le hf_nn hfin_bd
  refine ⟨hsum, ?_⟩
  have hts := hsum.tsum_le_of_sum_le hfin_bd
  have hM1_le : (M₁ : ℝ) ≤ c * L / (4 * π) := by
    have h1 : (M₁ : ℝ) ≤ c / (2 * h) := 𝒵 (by positivity)
    have h2 : c / (2 * h) = c * L / (4 * π) := by dsimp [h]; field_simp [hL0.ne', pi_ne_zero]; ring
    linarith
  have hM1_1 : (M₁ + 1 : ℝ) ≤ c * L / 2 := by
    have : c * L / (4 * π) ≤ c * L / 12 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [pi_gt_three])
    nlinarith
  have hM2_le : (M₂ : ℝ) ≤ (c * L) * (L * W) := by
    have h1 : (M₁ + 1 : ℝ) ≤ c * L := by nlinarith
    have h2 : ((⌊W / h⌋₊ + 1 : ℕ) : ℝ) ≤ L * W := by
      have ha : (⌊W / h⌋₊ : ℝ) ≤ W / h := 𝒵 (by positivity)
      have hb : W / h = L * W / (2 * π) := by dsimp [h]; field_simp [hL0.ne', pi_ne_zero]
      have hc' : L * W / (2 * π) ≤ L * W / 6 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [pi_gt_three])
      push_cast; nlinarith
    have hmax : (M₂ : ℝ) = max (M₁ + 1 : ℝ) ((⌊W / h⌋₊ + 1 : ℕ) : ℝ) := by dsimp [M₂]; push_cast; rfl
    rw [hmax, max_le_iff]
    exact ⟨by nlinarith [show (1 : ℝ) ≤ L * W by nlinarith], by nlinarith [show (1 : ℝ) ≤ c * L by nlinarith]⟩
  have hlogM2 : 𝒜 M₂ ≤ 𝒜 (c * L) + 𝒜 (L * W) := by
    calc 𝒜 M₂ ≤ 𝒜 ((c * L) * (L * W)) := 𝒭 (by exact_mod_cast hM2_pos) hM2_le
      _ = 𝒜 (c * L) + 𝒜 (L * W) := 𝓈 (by positivity) (by positivity)
  have hch : L⁻¹ * (c / h) ≤ c / 2 := by
    have : L⁻¹ * (c / h) = c / (2 * π) := by dsimp [h]; field_simp [hL0.ne', pi_ne_zero]
    rw [this]; exact div_le_div_of_nonneg_left hc0.le (by norm_num) (by linarith [pi_gt_three])
  have htail_bd : L⁻¹ * (c * W / (h ^ 2 * M₂)) ≤ c / 2 := by
    have h1 : c * W / (h ^ 2 * M₂) ≤ c / h := by
      rw [div_le_div_iff₀ (by positivity) hh]
      nlinarith [mul_lt_mul_of_pos_left hM2_W (show 0 < c * h by positivity)]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hch
  have hlogcL_nn : 0 ≤ 𝒜 (c * L) := 𝒥 (by nlinarith)
  have hlogLW_nn : 0 ≤ 𝒜 (L * W) := 𝒥 (by nlinarith)
  calc L⁻¹ * ∑' m : ℕ, f m
      ≤ L⁻¹ * ((M₁ + 1 : ℝ) * (4 + 2 * 𝒜 (c * L))) +
        L⁻¹ * (c / h) * (1 + 𝒜 M₂) + L⁻¹ * (c * W / (h ^ 2 * M₂)) := by
          have := mul_le_mul_of_nonneg_left hts (by positivity : (0 : ℝ) ≤ L⁻¹)
          linarith
    _ ≤ (c / 2) * (4 + 2 * 𝒜 (c * L)) +
        (c / 2) * (1 + 𝒜 (c * L) + 𝒜 (L * W)) + c / 2 := by
          have ha : L⁻¹ * ((M₁ + 1 : ℝ) * (4 + 2 * 𝒜 (c * L))) ≤ (c / 2) * (4 + 2 * 𝒜 (c * L)) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            rw [← div_eq_inv_mul, div_le_iff₀ hL0]; linarith
          have hb : L⁻¹ * (c / h) * (1 + 𝒜 M₂) ≤ (c / 2) * (1 + 𝒜 (c * L) + 𝒜 (L * W)) := by
            exact mul_le_mul hch (by linarith) (by linarith [𝒥 (by exact_mod_cast hM2_pos : (1 : ℝ) ≤ M₂)]) (by positivity)
          linarith
    _ ≤ 8 * c * (1 + 𝒜 (c * L) + 𝒜 (L * W)) := by nlinarith

lemma sum_psiEnv_Ioi_fin_le {L c T : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) (hT : 1 ≤ T) :
    let h := 2 * π / L
    let d := ⌊L * T / (2 * π)⌋₊
    L⁻¹ * ∑ m ∈ 𝒝 (d + 1), ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r ≤
      8 * c * (1 + 𝒜 (c * L) + 𝒜 (L * T)) := by
  intro h d
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hh : 0 < h := by positivity
  let M₁ : ℕ := ⌊c / (2 * h)⌋₊
  let M₂ : ℕ := max (M₁ + 1) (d + 1)
  have hM2_pos : 1 ≤ M₂ := le_trans (𝔏 (𝔔 _)) (le_max_left _ _)
  have hsub : 𝒝 (d + 1) ⊆ 𝒝 (M₁ + 1) ∪ 𝒠 (M₁ + 1) M₂ := fun m hm => by
    simp only [𝒯, 𝒻, 𝒣] at hm ⊢
    have : d + 1 ≤ M₂ := le_max_right _ _
    omega
  have hdisj : Disjoint (𝒝 (M₁ + 1)) (𝒠 (M₁ + 1) M₂) := by
    rw [𝒳]; intro m h1 h2
    simp only [𝒯, 𝒣] at h1 h2; omega
  have h1 : ∑ m ∈ 𝒝 (d + 1), ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r ≤
      (∑ m ∈ 𝒝 (M₁ + 1), ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r) +
      ∑ m ∈ 𝒠 (M₁ + 1) M₂, ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r := by
    rw [← 𝒺 hdisj]
    exact 𝒤 hsub fun _ _ _ =>
      setIntegral_nonneg measurableSet_Ioi fun _ _ => psiEnv_nonneg hL0 hc0 _
  have hA : ∑ m ∈ 𝒝 (M₁ + 1), ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r ≤
      (M₁ + 1 : ℝ) * (4 + 2 * 𝒜 (c * L)) := by
    calc _ ≤ ∑ _m ∈ 𝒝 (M₁ + 1), (4 + 2 * 𝒜 (c * L)) := by
          refine 𝒩 fun m _ => ?_
          have hle := setIntegral_mono_set (integrable_psiEnv hL hc).integrableOn
            (Eventually.of_forall fun _ => psiEnv_nonneg hL0 hc0 _)
            (Eventually.of_forall (Ioi_subset_Ioi (by positivity : (0 : ℝ) ≤ (m : ℝ) * h)) :
              Ioi ((m : ℝ) * h) ≤ᵐ[volume] Ioi 0)
          have h0 := int_psiEnv_Ioi hL hc le_rfl
          rw [if_pos (by positivity)] at h0
          have hlog : 𝒜 (c * L / 4) ≤ 𝒜 (c * L) := 𝒭 (by positivity) (by linarith [show (0 : ℝ) < c * L by positivity])
          linarith
      _ = (M₁ + 1 : ℝ) * (4 + 2 * 𝒜 (c * L)) := by simp; ring
  have hB : ∑ m ∈ 𝒠 (M₁ + 1) M₂, ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r ≤
      (c / h) * (1 + 𝒜 M₂) := by
    calc _ ≤ ∑ m ∈ 𝒠 (M₁ + 1) M₂, (c / h) * ((1 : ℝ) / m) := by
          refine 𝒩 fun m hm => ?_
          have hm1 : M₁ < m := by have := (𝒣.mp hm).1; omega
          have hmc : c / 2 < (m : ℝ) * h := by
            have h2 : c / (2 * h) < m := 𝓱 hm1
            linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * h)).mp h2]
          have hbr : 2 / L ≤ c / 2 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; nlinarith
          have hi := int_psiEnv_Ioi hL hc (by positivity : (0 : ℝ) ≤ (m : ℝ) * h)
          rw [if_neg (by linarith), if_neg (not_le.mpr hmc)] at hi
          exact hi.trans_eq (by ring)
      _ = (c / h) * ∑ m ∈ 𝒠 (M₁ + 1) M₂, (1 : ℝ) / m := (𝒰 _ _ _).symm
      _ ≤ (c / h) * ∑ m ∈ 𝒠 1 M₂, (1 : ℝ) / m :=
          mul_le_mul_of_nonneg_left (𝒤
            (fun m hm => by simp only [𝒣] at hm ⊢; omega) fun _ _ _ => by positivity) (by positivity)
      _ ≤ (c / h) * (1 + 𝒜 M₂) := mul_le_mul_of_nonneg_left (sum_inv_Icc_le M₂ hM2_pos) (by positivity)
  have hM1_le : (M₁ : ℝ) ≤ c * L / (4 * π) := by
    have h1' : (M₁ : ℝ) ≤ c / (2 * h) := 𝒵 (by positivity)
    have h2 : c / (2 * h) = c * L / (4 * π) := by dsimp [h]; field_simp [hL0.ne', pi_ne_zero]; ring
    linarith
  have hM1_1 : (M₁ + 1 : ℝ) ≤ c * L / 2 := by
    have : c * L / (4 * π) ≤ c * L / 12 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [pi_gt_three])
    nlinarith
  have hd_le : ((d + 1 : ℕ) : ℝ) ≤ L * T := by
    have ha : (d : ℝ) ≤ L * T / (2 * π) := 𝒵 (by positivity)
    have hb : L * T / (2 * π) ≤ L * T / 6 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [pi_gt_three])
    push_cast; nlinarith
  have hM2_le : (M₂ : ℝ) ≤ (c * L) * (L * T) := by
    have hmax : (M₂ : ℝ) = max (M₁ + 1 : ℝ) ((d + 1 : ℕ) : ℝ) := by dsimp [M₂]; push_cast; rfl
    rw [hmax, max_le_iff]
    exact ⟨by nlinarith [show (1 : ℝ) ≤ L * T by nlinarith], by nlinarith [show (1 : ℝ) ≤ c * L by nlinarith]⟩
  have hlogM2 : 𝒜 M₂ ≤ 𝒜 (c * L) + 𝒜 (L * T) := by
    calc 𝒜 M₂ ≤ 𝒜 ((c * L) * (L * T)) := 𝒭 (by exact_mod_cast hM2_pos) hM2_le
      _ = 𝒜 (c * L) + 𝒜 (L * T) := 𝓈 (by positivity) (by positivity)
  have hch : L⁻¹ * (c / h) ≤ c / 2 := by
    have : L⁻¹ * (c / h) = c / (2 * π) := by dsimp [h]; field_simp [hL0.ne', pi_ne_zero]
    rw [this]; exact div_le_div_of_nonneg_left hc0.le (by norm_num) (by linarith [pi_gt_three])
  have hlogcL_nn : 0 ≤ 𝒜 (c * L) := 𝒥 (by nlinarith)
  have hlogLT_nn : 0 ≤ 𝒜 (L * T) := 𝒥 (by nlinarith)
  calc L⁻¹ * ∑ m ∈ 𝒝 (d + 1), ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r
      ≤ L⁻¹ * ((M₁ + 1 : ℝ) * (4 + 2 * 𝒜 (c * L))) + L⁻¹ * (c / h) * (1 + 𝒜 M₂) := by
          have := mul_le_mul_of_nonneg_left (h1.trans (add_le_add hA hB)) (by positivity : (0 : ℝ) ≤ L⁻¹)
          linarith
    _ ≤ (c / 2) * (4 + 2 * 𝒜 (c * L)) + (c / 2) * (1 + 𝒜 (c * L) + 𝒜 (L * T)) := by
          have ha : L⁻¹ * ((M₁ + 1 : ℝ) * (4 + 2 * 𝒜 (c * L))) ≤ (c / 2) * (4 + 2 * 𝒜 (c * L)) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            rw [← div_eq_inv_mul, div_le_iff₀ hL0]; linarith
          have hb : L⁻¹ * (c / h) * (1 + 𝒜 M₂) ≤ (c / 2) * (1 + 𝒜 (c * L) + 𝒜 (L * T)) :=
            mul_le_mul hch (by linarith) (by linarith [𝒥 (by exact_mod_cast hM2_pos : (1 : ℝ) ≤ M₂)]) (by positivity)
          linarith
    _ ≤ 8 * c * (1 + 𝒜 (c * L) + 𝒜 (L * T)) := by nlinarith

lemma lem_ends_u1D_bd {L c T : ℝ} (hL8 : 8 ≤ L) (hc4 : 4 ≤ c) (hT1 : 1 ≤ T) :
    let h := 2 * π / L
    let d := ⌊L * T / (2 * π)⌋₊
    let u1D : ℤ → ℝ := fun k =>
      if 0 ≤ k ∧ k < (d : ℤ) then 0 else ∫ q₁ in Icc T (2 * T), psiEnv L c (q₁ - (T + (k : ℝ) * h))
    Summable u1D ∧ L⁻¹ * ∑' k : ℤ, u1D k ≤ 18 * c * (1 + 𝒜 (c * L) + 𝒜 (L * T)) := by
  intro h d u1D
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hh : 0 < h := by positivity
  let τ : ℤ → ℝ := fun k => T + (k : ℝ) * h
  let g_neg : ℕ → ℝ := fun m => ∫ r in Ioc ((m : ℝ) * h) ((m : ℝ) * h + T), psiEnv L c r
  have hgn := sum_psiEnv_Ioc_grid_le hL8 hc4 hT1
  have hq1_neg : ∀ m : ℕ, ∫ q₁ in Icc T (2 * T), psiEnv L c (q₁ - τ (-(m + 1 : ℕ) : ℤ)) ≤ g_neg m := fun m => by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_right (psiEnv L c)]
    have heq1 : T - τ (-(m + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℝ) * h := by dsimp [τ]; push_cast; ring
    have heq2 : 2 * T - τ (-(m + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℝ) * h + T := by dsimp [τ]; push_cast; ring
    rw [heq1, heq2, show ((m + 1 : ℕ) : ℝ) * h = (m : ℝ) * h + h by push_cast; ring,
      show (m : ℝ) * h + h + T = ((m : ℝ) * h + T) + h by ring,
      ← intervalIntegral.integral_comp_add_right (psiEnv L c) h,
      intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_mono_on (((integrable_psiEnv hL8 hc4).comp_add_right h).integrableOn)
      (integrable_psiEnv hL8 hc4).integrableOn measurableSet_Ioc fun r hr => ?_
    exact psiEnv_antitone hL8 hc4 (by linarith [hr.1, show (0 : ℝ) ≤ (m : ℝ) * h by positivity]) (by linarith)
  have hq1_pos : ∀ m : ℕ, ∫ q₁ in Icc T (2 * T), psiEnv L c (q₁ - τ ((d + m : ℕ) : ℤ)) ≤
      if m = 0 then 8 + 4 * 𝒜 (c * L) else g_neg (m - 1) := fun m => by
    split_ifs with hm
    · have h1 := (setIntegral_le_integral (s := Icc T (2 * T)) ((integrable_psiEnv hL8 hc4).comp_sub_right (τ ((d + m : ℕ) : ℤ)))
        (Eventually.of_forall fun _ => psiEnv_nonneg hL0 hc0 _)).trans_eq (integral_sub_right_eq_self (psiEnv L c) _)
      exact h1.trans (int_psiEnv_le hL8 hc4)
    · have hm1 : 1 ≤ m := 𝔁.mpr hm
      rw [integral_Icc_eq_integral_Ioc,
        setIntegral_congr_fun measurableSet_Ioc (fun q₁ _ => by rw [← psiEnv_even, neg_sub]),
        ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_comp_sub_left (psiEnv L c)]
      have hd_gt : T < ((d + 1 : ℕ) : ℝ) * h := by
        have := 𝓬 (L * T / (2 * π))
        calc T = (L * T / (2 * π)) * h := by dsimp [h]; field_simp [hL0.ne', pi_ne_zero]
          _ < ((d : ℝ) + 1) * h := mul_lt_mul_of_pos_right this hh
          _ = ((d + 1 : ℕ) : ℝ) * h := by push_cast; ring
      have hlo : ((m - 1 : ℕ) : ℝ) * h ≤ τ ((d + m : ℕ) : ℤ) - 2 * T := by
        dsimp [τ]; push_cast
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [𝓾 hm1, 𝓥]
        rw [hcast]; nlinarith [show ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 by push_cast; ring]
      let δ : ℝ := τ ((d + m : ℕ) : ℤ) - 2 * T - ((m - 1 : ℕ) : ℝ) * h
      have hδ0 : 0 ≤ δ := sub_nonneg.mpr hlo
      rw [show τ ((d + m : ℕ) : ℤ) - 2 * T = ((m - 1 : ℕ) : ℝ) * h + δ by dsimp [δ]; ring,
        show τ ((d + m : ℕ) : ℤ) - T = (((m - 1 : ℕ) : ℝ) * h + T) + δ by dsimp [δ]; ring,
        ← intervalIntegral.integral_comp_add_right (psiEnv L c) δ,
        intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_mono_on (((integrable_psiEnv hL8 hc4).comp_add_right δ).integrableOn)
        (integrable_psiEnv hL8 hc4).integrableOn measurableSet_Ioc fun r hr => ?_
      exact psiEnv_antitone hL8 hc4 (by linarith [hr.1, show (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * h by positivity]) (by linarith)
  have hu1D_nn : ∀ k : ℤ, 0 ≤ u1D k := fun k => by
    dsimp [u1D]; split_ifs; exact le_rfl; exact setIntegral_nonneg measurableSet_Icc fun _ _ => psiEnv_nonneg hL0 hc0 _
  have hu1D_fin : ∀ F : Finset ℤ, ∑ k ∈ F, u1D k ≤
      (8 + 4 * 𝒜 (c * L)) + 2 * ∑' m : ℕ, g_neg m := fun F => by
    let Fneg : Finset ℕ := (F.filter (fun k : ℤ => k < 0)).image (fun k : ℤ => (-k - 1).toNat)
    let Fpos : Finset ℕ := (F.filter (fun k : ℤ => (d : ℤ) ≤ k)).image (fun k : ℤ => (k - d).toNat)
    have hsp : ∑ k ∈ F, u1D k =
        (∑ k ∈ F.filter (fun k : ℤ => k < 0), u1D k) +
        ∑ k ∈ F.filter (fun k : ℤ => (d : ℤ) ≤ k), u1D k := by
      have h1 : ∀ k ∈ F, u1D k = (if k < 0 then u1D k else 0) + (if (d : ℤ) ≤ k then u1D k else 0) := fun k _ => by
        dsimp only [u1D]; split_ifs <;> first | (exfalso; omega) | ring
      rw [𝒪 rfl h1, 𝒾, ← 𝓚, ← 𝓚]
    rw [hsp]
    have hneg_bd : ∑ k ∈ F.filter (fun k : ℤ => k < 0), u1D k ≤ ∑' m : ℕ, g_neg m := by
      calc _ ≤ ∑ k ∈ F.filter (fun k : ℤ => k < 0), g_neg (-k - 1).toNat := by
            refine 𝒩 fun k hk => ?_
            have hkl : k < 0 := (𝒽.mp hk).2
            dsimp only [u1D]; rw [if_neg (by omega)]
            have hk_eq : k = -(((-k - 1).toNat + 1 : ℕ) : ℤ) := by omega
            conv_lhs => rw [hk_eq]
            exact hq1_neg _
        _ = ∑ m ∈ Fneg, g_neg m := by
            rw [𝒿 (fun a ha b hb h' => by
              have ha' := (𝒽.mp ha).2; have hb' := (𝒽.mp hb).2; omega)]
        _ ≤ ∑' m : ℕ, g_neg m := hgn.1.sum_le_tsum Fneg fun _ _ =>
            setIntegral_nonneg measurableSet_Ioc fun _ _ => psiEnv_nonneg hL0 hc0 _
    have hpos_bd : ∑ k ∈ F.filter (fun k : ℤ => (d : ℤ) ≤ k), u1D k ≤
        (8 + 4 * 𝒜 (c * L)) + ∑' m : ℕ, g_neg m := by
      calc _ ≤ ∑ k ∈ F.filter (fun k : ℤ => (d : ℤ) ≤ k),
              (if (k - d).toNat = 0 then 8 + 4 * 𝒜 (c * L) else g_neg ((k - d).toNat - 1)) := by
            refine 𝒩 fun k hk => ?_
            have hkg : (d : ℤ) ≤ k := (𝒽.mp hk).2
            dsimp only [u1D]; rw [if_neg (by omega)]
            have hk_eq : k = ((d + (k - d).toNat : ℕ) : ℤ) := by omega
            conv_lhs => rw [hk_eq]
            exact hq1_pos _
        _ = ∑ m ∈ Fpos, (if m = 0 then 8 + 4 * 𝒜 (c * L) else g_neg (m - 1)) := by
            rw [𝒿 (fun a ha b hb h' => by
              have ha' := (𝒽.mp ha).2; have hb' := (𝒽.mp hb).2; omega)]
        _ ≤ (8 + 4 * 𝒜 (c * L)) + ∑ m ∈ Fpos.erase 0, g_neg (m - 1) := by
            by_cases h0 : 0 ∈ Fpos
            · rw [← 𝔪 _ _ h0, if_pos rfl]
              have heq : ∑ m ∈ Fpos.erase 0, (if m = 0 then 8 + 4 * 𝒜 (c * L) else g_neg (m - 1)) =
                  ∑ m ∈ Fpos.erase 0, g_neg (m - 1) := 𝒪 rfl fun m hm => if_neg (𝓠 hm)
              rw [heq]
            · have heq : ∑ m ∈ Fpos, (if m = 0 then 8 + 4 * 𝒜 (c * L) else g_neg (m - 1)) =
                  ∑ m ∈ Fpos.erase 0, g_neg (m - 1) := by
                rw [𝔧 h0]
                exact 𝒪 rfl fun m hm => if_neg (fun (h' : m = 0) => h0 (h' ▸ hm))
              rw [heq]; linarith [𝒥 (by nlinarith : (1 : ℝ) ≤ c * L)]
        _ ≤ (8 + 4 * 𝒜 (c * L)) + ∑' m : ℕ, g_neg m := by
            gcongr
            rw [← 𝒿 (f := g_neg) (g := fun m : ℕ => m - 1) (fun a ha b hb h' => by
              dsimp only at h'
              have ha' := 𝓠 ha; have hb' := 𝓠 hb; omega)]
            exact hgn.1.sum_le_tsum _ fun _ _ => setIntegral_nonneg measurableSet_Ioc fun _ _ => psiEnv_nonneg hL0 hc0 _
    linarith
  have hu1D_sum : Summable u1D := summable_of_sum_le hu1D_nn hu1D_fin
  refine ⟨hu1D_sum, ?_⟩
  have hts := hu1D_sum.tsum_le_of_sum_le hu1D_fin
  have hlg1 : 0 ≤ 𝒜 (c * L) := 𝒥 (by nlinarith)
  have hlg2 : 0 ≤ 𝒜 (L * T) := 𝒥 (by nlinarith)
  have h1 : L⁻¹ * (8 + 4 * 𝒜 (c * L)) ≤ 2 * c * (1 + 𝒜 (c * L) + 𝒜 (L * T)) := by
    rw [← div_eq_inv_mul, div_le_iff₀ hL0]
    have hcL : 32 ≤ c * L := by nlinarith
    have hprod : 32 * (1 + 𝒜 (c * L) + 𝒜 (L * T)) ≤ (c * L) * (1 + 𝒜 (c * L) + 𝒜 (L * T)) :=
      mul_le_mul_of_nonneg_right hcL (by linarith)
    linarith
  have h2 := mul_le_mul_of_nonneg_left hts (by positivity : (0 : ℝ) ≤ L⁻¹)
  linarith [hgn.2]

lemma lem_ends_grid {v : ℝ → ℝ} {L c T : ℝ} (hv : Adm v L c) (d : ℕ) (q : ℝ × ℝ) :
    let h := 2 * π / L
    let τ : ℤ → ℝ := fun k => T + (k : ℝ) * h
    let S : ℝ × ℝ → ℝ := fun p => L⁻¹ * ∑ k ∈ 𝒝 d, phi v (p.1 - τ (k : ℤ)) * phi v (p.2 - τ (k : ℤ))
    let tail_term : ℤ → ℝ × ℝ → ℝ := fun k p =>
      if 0 ≤ k ∧ k < (d : ℤ) then 0 else psiEnv L c (p.1 - τ k) * psiEnv L c (p.2 - τ k)
    Summable (fun k : ℤ => psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k)) ∧
    L⁻¹ * ∑' k : ℤ, psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k) ≤ 5 * L ∧
    |S q| ≤ 5 * L ∧
    |S q - Phi v (q.1 - q.2)| ≤ L⁻¹ * ∑' k : ℤ, tail_term k q := by
  intro h τ S tail_term
  have hL0 : 0 < L := by linarith [hv.hL8]
  have hc0 : 0 < c := by linarith [hv.hc4]
  have h1 := sum_psiEnv_sq_grid_le hv.hL8 hv.hc4 T q.1
  have h2 := sum_psiEnv_sq_grid_le hv.hL8 hv.hc4 T q.2
  have hpt : ∀ k : ℤ, psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k) ≤
      (psiEnv L c (q.1 - τ k) ^ 2 + psiEnv L c (q.2 - τ k) ^ 2) / 2 := fun k => by
    nlinarith [sq_nonneg (psiEnv L c (q.1 - τ k) - psiEnv L c (q.2 - τ k))]
  have hsum_add : Summable (fun k : ℤ => (psiEnv L c (q.1 - τ k) ^ 2 + psiEnv L c (q.2 - τ k) ^ 2) / 2) :=
    (h1.1.add h2.1).div_const 2
  have hsum : Summable (fun k : ℤ => psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k)) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (psiEnv_nonneg hL0 hc0 _) (psiEnv_nonneg hL0 hc0 _)) hpt hsum_add
  have hAinf : L⁻¹ * ∑' k : ℤ, psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k) ≤ 5 * L := by
    have hle : ∑' k : ℤ, psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k) ≤
        ((∑' k : ℤ, psiEnv L c (q.1 - τ k) ^ 2) + ∑' k : ℤ, psiEnv L c (q.2 - τ k) ^ 2) / 2 := by
      calc _ ≤ ∑' k : ℤ, (psiEnv L c (q.1 - τ k) ^ 2 + psiEnv L c (q.2 - τ k) ^ 2) / 2 :=
            hsum.tsum_le_tsum hpt hsum_add
        _ = (∑' k : ℤ, (psiEnv L c (q.1 - τ k) ^ 2 + psiEnv L c (q.2 - τ k) ^ 2)) / 2 := tsum_div_const
        _ = ((∑' k : ℤ, psiEnv L c (q.1 - τ k) ^ 2) + ∑' k : ℤ, psiEnv L c (q.2 - τ k) ^ 2) / 2 := by
            rw [h1.1.tsum_add h2.1]
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ L⁻¹)
    linarith [h1.2, h2.2]
  let F : Finset ℤ := (𝒝 d).image (fun k : ℕ => (k : ℤ))
  have hS_le : |S q| ≤ 5 * L := by
    dsimp only [S]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hL0)]
    have ha : |∑ k ∈ 𝒝 d, phi v (q.1 - τ (k : ℤ)) * phi v (q.2 - τ (k : ℤ))| ≤
        ∑ k ∈ 𝒝 d, psiEnv L c (q.1 - τ (k : ℤ)) * psiEnv L c (q.2 - τ (k : ℤ)) :=
      (𝒴 _ _).trans (𝒩 fun k _ => by
        rw [abs_mul]; exact mul_le_mul (hv.phi_le _) (hv.phi_le _) (abs_nonneg _) (psiEnv_nonneg hL0 hc0 _))
    have hb : ∑ k ∈ 𝒝 d, psiEnv L c (q.1 - τ (k : ℤ)) * psiEnv L c (q.2 - τ (k : ℤ)) ≤
        ∑' k : ℤ, psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k) := by
      calc _ = ∑ k ∈ F, psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k) := by
            rw [𝒿 (fun a _ b _ h' => by exact_mod_cast h')]
        _ ≤ _ := hsum.sum_le_tsum F (fun k _ => mul_nonneg (psiEnv_nonneg hL0 hc0 _) (psiEnv_nonneg hL0 hc0 _))
    exact (mul_le_mul_of_nonneg_left (ha.trans hb) (by positivity)).trans hAinf
  have hS_sub : |S q - Phi v (q.1 - q.2)| ≤ L⁻¹ * ∑' k : ℤ, tail_term k q := by
    have hpois := hv.poisson_phi T q.1 q.2
    have hsum_phi : Summable (fun k : ℤ => phi v (q.1 - τ k) * phi v (q.2 - τ k)) :=
      Summable.of_norm_bounded hsum fun k => by
        rw [𝒞, abs_mul]
        exact mul_le_mul (hv.phi_le _) (hv.phi_le _) (abs_nonneg _) (psiEnv_nonneg hL0 hc0 _)
    have hS_eq : S q = L⁻¹ * ∑ k ∈ F, phi v (q.1 - τ k) * phi v (q.2 - τ k) := by
      dsimp only [S, F]; rw [𝒿 (fun a _ b _ h' => by exact_mod_cast h')]
    have htsum_split : (∑' k : ℤ, phi v (q.1 - τ k) * phi v (q.2 - τ k)) -
        ∑ k ∈ F, phi v (q.1 - τ k) * phi v (q.2 - τ k) =
        ∑' k : ℤ, if k ∈ F then 0 else phi v (q.1 - τ k) * phi v (q.2 - τ k) := by
      have hF_sum : ∑ k ∈ F, phi v (q.1 - τ k) * phi v (q.2 - τ k) =
          ∑' k : ℤ, if k ∈ F then phi v (q.1 - τ k) * phi v (q.2 - τ k) else 0 := by
        rw [tsum_eq_sum (s := F) fun k hk => if_neg hk]
        exact 𝒪 rfl fun k hk => (if_pos hk).symm
      rw [hF_sum, ← hsum_phi.tsum_sub (summable_of_ne_finset_zero (s := F) fun k hk => by simp [hk])]
      refine tsum_congr fun k => by split_ifs <;> ring
    have hF_iff : ∀ k : ℤ, k ∈ F ↔ 0 ≤ k ∧ k < (d : ℤ) := fun k => by
      simp only [F, 𝓆, 𝒯]
      constructor
      · rintro ⟨n, hn, rfl⟩; exact ⟨Int.natCast_nonneg n, by exact_mod_cast hn⟩
      · rintro ⟨h0, hlt⟩; exact ⟨k.toNat, by omega, by omega⟩
    have hsum_t : Summable (fun k : ℤ => tail_term k q) :=
      Summable.of_nonneg_of_le (fun k => by dsimp [tail_term]; split_ifs; exact le_rfl; exact mul_nonneg (psiEnv_nonneg hL0 hc0 _) (psiEnv_nonneg hL0 hc0 _))
        (fun k => by dsimp [tail_term]; split_ifs; exact mul_nonneg (psiEnv_nonneg hL0 hc0 _) (psiEnv_nonneg hL0 hc0 _); exact le_rfl)
        hsum
    have hpt_tail : ∀ k : ℤ, |if k ∈ F then 0 else phi v (q.1 - τ k) * phi v (q.2 - τ k)| ≤ tail_term k q := fun k => by
      dsimp only [tail_term]
      by_cases hk : k ∈ F
      · rw [if_pos hk, if_pos ((hF_iff k).mp hk), abs_zero]
      · rw [if_neg hk, if_neg (mt (hF_iff k).mpr hk), abs_mul]
        exact mul_le_mul (hv.phi_le _) (hv.phi_le _) (abs_nonneg _) (psiEnv_nonneg hL0 hc0 _)
    rw [← hpois, hS_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hL0), abs_sub_comm, htsum_split]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_abs : Summable (fun k : ℤ => |if k ∈ F then 0 else phi v (q.1 - τ k) * phi v (q.2 - τ k)|) :=
      hsum_t.of_nonneg_of_le (fun _ => abs_nonneg _) hpt_tail
    have hsum_norm : Summable (fun k : ℤ => ‖if k ∈ F then 0 else phi v (q.1 - τ k) * phi v (q.2 - τ k)‖) := by
      simpa only [𝒞] using hsum_abs
    have hnorm_le := norm_tsum_le_tsum_norm hsum_norm
    simp only [𝒞] at hnorm_le
    exact hnorm_le.trans (hsum_abs.tsum_le_tsum hpt_tail hsum_t)
  exact ⟨hsum, hAinf, hS_le, hS_sub⟩

lemma integrable_psiEnv_sq {L c : ℝ} (hL8 : 8 ≤ L) (hc4 : 4 ≤ c) :
    Integrable (fun r : ℝ => psiEnv L c r ^ 2) :=
  ((integrable_psiEnv hL8 hc4).const_mul L).mono' ((continuous_psiEnv hL8 hc4).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun r => by
      rw [𝒞, abs_of_nonneg (sq_nonneg _), sq]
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
    simp only [𝒲, mem_Iio, mem_Ioi, abs_neg]; split_ifs <;> first | rfl | linarith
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
        rw [𝒞, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
        have h1 : psiEnv L c r ^ 2 ≤ c ^ 2 / |r| ^ 4 := by
          calc psiEnv L c r ^ 2 ≤ (c / r ^ 2) ^ 2 :=
                pow_le_pow_left₀ (psiEnv_nonneg hL0 hc0 r) (psiEnv_le_c_div hL8 hc4 (abs_pos.mp hr0)) 2
            _ = c ^ 2 / |r| ^ 4 := by rw [div_pow, ← sq_abs r]; ring
        calc |r| * psiEnv L c r ^ 2 ≤ |r| * (c ^ 2 / |r| ^ 4) := mul_le_mul_of_nonneg_left h1 hr0.le
          _ = c ^ 2 * |r| ^ (-3 : ℝ) := by
              rw [𝓛 hr0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, 𝓏]
              field_simp [hr0.ne'])
  exact integrableOn_univ.mp (by rw [← union_compl_self (Icc (-1 : ℝ) 1)]; exact hcomp.union hfar)

lemma Adm.integrable_phi_sq {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) :
    Integrable (fun r : ℝ => phi v r ^ 2) :=
  (integrable_psiEnv_sq hv.hL8 hv.hc4).mono' (hv.continuous_phi.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun r => by
      rw [𝒞, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv.phi_le r) 2)

lemma Adm.integrable_Phi_sq {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) :
    Integrable (fun r : ℝ => Phi v r ^ 2) :=
  (integrable_psiEnv_sq hv.hL8 hv.hc4).mono' (hv.continuous_Phi.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun r => by
      rw [𝒞, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv.Phi_le r) 2)

lemma Adm.Phi_zero {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) :
    Phi v 0 = ∫ u : ℝ, v u ^ 2 := by
  have hi : Integrable (fun u : ℝ => ((v u ^ 2 : ℝ) : ℂ)) :=
    (𝔟.comp (hv.smooth.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (K := Icc (-L / 2) (L / 2)) isCompact_Icc fun u hu => by
        by_contra h
        rw [mem_Icc, not_and_or, not_le, not_le] at h
        have hL0 : 0 < L := by linarith [hv.hL8]
        have hge : L / 2 ≤ |u| := by
          rcases h with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact hu (by simp [hv.supp u hge]))
  have h1 : (fun u : ℝ => ((v u ^ 2 : ℝ) : ℂ) * 𝓻 (𝓧 * (0 : ℝ) * u)) =
      fun u => ((v u ^ 2 : ℝ) : ℂ) := by ext u; simp
  rw [Phi, h1, ← 𝓫, ← 𝓙.integral_comp_comm hi]
  simp only [𝓫, 𝔛]

lemma Adm.int_v_sq_le {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) :
    ∫ u : ℝ, v u ^ 2 ≤ L := by
  have hL0 : 0 < L := by linarith [hv.hL8]
  have h0 : ∫ u : ℝ, v u ^ 2 = ∫ u in Icc (-L / 2) (L / 2), v u ^ 2 := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [𝒲, mem_Icc]
    split_ifs with hu
    · rfl
    · have hge : L / 2 ≤ |u| := by
        rw [not_and_or] at hu; push Not at hu
        rcases hu with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [hv.supp u hge]
  rw [h0]
  calc ∫ u in Icc (-L / 2) (L / 2), v u ^ 2
      ≤ ∫ _u in Icc (-L / 2) (L / 2), (1 : ℝ) :=
        setIntegral_mono_on ((hv.smooth.continuous.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
          (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
          fun u _ => by nlinarith [hv.nonneg u, hv.le_one u]
    _ = L := by rw [setIntegral_const, smul_eq_mul, mul_one, 𝓀 (by linarith)]; ring

lemma sum_cos_arith_le {α β : ℝ} (d : ℕ) (hsin : 𝒸 (β / 2) ≠ 0) :
    |∑ k ∈ 𝒝 d, 𝒧 (α + (k : ℝ) * β)| ≤ 1 / |𝒸 (β / 2)| := by
  have htel : 2 * 𝒸 (β / 2) * ∑ k ∈ 𝒝 d, 𝒧 (α + (k : ℝ) * β) = 𝒸 (α + (d : ℝ) * β - β / 2) - 𝒸 (α - β / 2) := by
    rw [𝒰]
    have hstep : ∀ k : ℕ, 2 * 𝒸 (β / 2) * 𝒧 (α + (k : ℝ) * β) = 𝒸 (α + ((k + 1 : ℕ) : ℝ) * β - β / 2) - 𝒸 (α + (k : ℝ) * β - β / 2) := fun k => by
      have ha : α + ((k + 1 : ℕ) : ℝ) * β - β / 2 = (α + (k : ℝ) * β) + β / 2 := by push_cast; ring
      have hb : α + (k : ℝ) * β - β / 2 = (α + (k : ℝ) * β) - β / 2 := rfl
      rw [ha, hb, 𝔹, 𝔶]; ring
    simp_rw [hstep, 𝔢 (fun k : ℕ => 𝒸 (α + (k : ℝ) * β - β / 2))]; simp
  have h2 : |2 * 𝒸 (β / 2) * ∑ k ∈ 𝒝 d, 𝒧 (α + (k : ℝ) * β)| ≤ 2 := by
    rw [htel]
    exact (abs_sub _ _).trans ((add_le_add (𝓖 _) (𝓖 _)).trans_eq (by norm_num))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
  rw [le_div_iff₀ (abs_pos.mpr hsin)]; linarith

lemma jordan_sin_symm {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ π) :
    (2 / π) * min θ (π - θ) ≤ 𝒸 θ := by
  by_cases h : θ ≤ π / 2
  · rw [min_eq_left (by linarith)]; exact 𝔍 h0 h
  · push Not at h
    rw [min_eq_right (by linarith), ← 𝔷]
    exact 𝔍 (by linarith) (by linarith)

lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ n ∈ 𝒡 0 N, (1 / √(n : ℝ)) ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hI : 𝒡 0 (k + 1) = insert (k + 1) (𝒡 0 k) := by
      ext m; simp only [𝒬, 𝓃]; omega
    rw [hI, 𝓁 (by simp)]
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsq : 1 / √((k + 1 : ℕ) : ℝ) ≤ 2 * √((k + 1 : ℕ) : ℝ) - 2 * √(k : ℝ) := by
      rw [div_le_iff₀ (sqrt_pos.mpr hk1)]
      have h1 : √((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by push_cast; exact sq_sqrt (by positivity)
      have h2 : √(k : ℝ) ^ 2 = (k : ℝ) := sq_sqrt (𝒢 k)
      nlinarith [sq_nonneg (√((k + 1 : ℕ) : ℝ) - √(k : ℝ))]
    linarith

lemma lem_trace_P {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) (T : ℝ) (d : ℕ) :
    let X := rexp L
    let h := 2 * π / L
    |L⁻¹ * ∑ k ∈ 𝒝 d, ∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * PX X τ| ≤
      4 * L * √X := by
  intro X h
  have hL0 : 0 < L := by linarith [hv.hL8]
  have hX1 : 1 ≤ X := 𝓦 hL0.le
  have hphi2_int := hv.integrable_phi_sq
  have hterm_int : ∀ (k n : ℕ), Integrable (fun τ : ℝ =>
      phi v (τ - (T + (k : ℝ) * h)) ^ 2 * (Λ n / √(n : ℝ) * 𝒧 (τ * 𝒜 n))) := fun k n =>
    ((hphi2_int.comp_sub_right (T + (k : ℝ) * h)).const_mul (|Λ n / √(n : ℝ)|)).mono'
      (((hv.continuous_phi.comp (continuous_id.sub continuous_const)).pow 2).mul
        (continuous_const.mul (𝓔.comp (continuous_id.mul continuous_const)))).aestronglyMeasurable
      (Eventually.of_forall fun τ => by
        rw [𝒞, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
        calc phi v (τ - (T + (k : ℝ) * h)) ^ 2 * (|Λ n / √(n : ℝ)| * |𝒧 (τ * 𝒜 n)|)
            ≤ phi v (τ - (T + (k : ℝ) * h)) ^ 2 * (|Λ n / √(n : ℝ)| * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (𝔆 _) (abs_nonneg _)) (sq_nonneg _)
          _ = |Λ n / √(n : ℝ)| * phi v (τ - (T + (k : ℝ) * h)) ^ 2 := by ring)
  have hcos_shift : ∀ (k n : ℕ),
      ∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * 𝒧 (τ * 𝒜 n) = 𝒧 ((T + (k : ℝ) * h) * 𝒜 n) * (2 * π * ∫ u : ℝ, v u * v (u + 𝒜 n)) := fun k n => by
    let a := T + (k : ℝ) * h; let y := 𝒜 n
    have hsh : ∫ τ : ℝ, phi v (τ - a) ^ 2 * 𝒧 (τ * y) = ∫ r : ℝ, phi v r ^ 2 * 𝒧 ((r + a) * y) := by
      have h0 := integral_sub_right_eq_self (μ := volume) (fun τ => phi v τ ^ 2 * 𝒧 ((τ + a) * y)) a
      simpa [sub_add_cancel] using h0
    rw [hsh]
    have hsplit : ∀ r : ℝ, phi v r ^ 2 * 𝒧 ((r + a) * y) = 𝒧 (a * y) * (phi v r ^ 2 * 𝒧 (r * y)) - 𝒸 (a * y) * (phi v r ^ 2 * 𝒸 (r * y)) :=
      fun r => by rw [show (r + a) * y = r * y + a * y by ring, 𝕆]; ring
    simp_rw [hsplit]
    have hi1 : Integrable (fun r : ℝ => phi v r ^ 2 * 𝒧 (r * y)) :=
      hphi2_int.mono' ((hv.continuous_phi.pow 2).mul (𝓔.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
        (Eventually.of_forall fun r => by
          rw [𝒞, abs_mul, abs_of_nonneg (sq_nonneg _)]
          nlinarith [𝔆 (r * y), sq_nonneg (phi v r)])
    have hi2 : Integrable (fun r : ℝ => phi v r ^ 2 * 𝒸 (r * y)) :=
      hphi2_int.mono' ((hv.continuous_phi.pow 2).mul (𝔅.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
        (Eventually.of_forall fun r => by
          rw [𝒞, abs_mul, abs_of_nonneg (sq_nonneg _)]
          nlinarith [𝓖 (r * y), sq_nonneg (phi v r)])
    have hodd : ∫ r : ℝ, phi v r ^ 2 * 𝒸 (r * y) = 0 := by
      have hneg := integral_sub_left_eq_self (fun r : ℝ => phi v r ^ 2 * 𝒸 (r * y)) volume 0
      have heq : (fun r : ℝ => phi v (0 - r) ^ 2 * 𝒸 ((0 - r) * y)) =
          fun r => -(phi v r ^ 2 * 𝒸 (r * y)) := by
        ext r; simp only [zero_sub, hv.phi_even r, neg_mul, 𝔸]; ring
      rw [heq, integral_neg] at hneg; linarith
    rw [integral_sub (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
      hodd, mul_zero, sub_zero, hv.int_phi_sq_cos y]
  have hrew : L⁻¹ * ∑ k ∈ 𝒝 d, ∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * PX X τ =
      -(1 / π) * ∑ n ∈ 𝒡 0 ⌊X⌋₊, (Λ n / √(n : ℝ)) *
        (L⁻¹ * (∑ k ∈ 𝒝 d, 𝒧 ((T + (k : ℝ) * h) * 𝒜 n)) *
          (2 * π * ∫ u : ℝ, v u * v (u + 𝒜 n))) := by
    have hstep : ∀ k ∈ 𝒝 d,
        ∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * PX X τ =
          -(1 / π) * ∑ n ∈ 𝒡 0 ⌊X⌋₊, (Λ n / √(n : ℝ)) *
            (𝒧 ((T + (k : ℝ) * h) * 𝒜 n) * (2 * π * ∫ u : ℝ, v u * v (u + 𝒜 n))) := fun k _ => by
      have hfn : (fun τ : ℝ => phi v (τ - (T + (k : ℝ) * h)) ^ 2 * PX X τ) =
          fun τ => -(1 / π) * ∑ n ∈ 𝒡 0 ⌊X⌋₊,
            phi v (τ - (T + (k : ℝ) * h)) ^ 2 * (Λ n / √(n : ℝ) * 𝒧 (τ * 𝒜 n)) := by
        ext τ; dsimp only [PX]; rw [← mul_assoc, mul_comm _ (-(1 / π)), mul_assoc, 𝒰]
      rw [hfn, integral_const_mul, integral_finsetSum _ fun n _ => hterm_int k n]
      congr 1; refine 𝒪 rfl fun n _ => ?_
      rw [show (fun τ : ℝ => phi v (τ - (T + (k : ℝ) * h)) ^ 2 * (Λ n / √(n : ℝ) * 𝒧 (τ * 𝒜 n))) =
        fun τ => (Λ n / √(n : ℝ)) * (phi v (τ - (T + (k : ℝ) * h)) ^ 2 * 𝒧 (τ * 𝒜 n)) by
        ext τ; ring, integral_const_mul, hcos_shift k n]
    rw [𝒪 rfl hstep, ← 𝒰, 𝔊, ← mul_assoc,
      mul_comm L⁻¹ (-(1 / π)), mul_assoc, 𝒰]
    congr 1; refine 𝒪 rfl fun n _ => ?_
    rw [← 𝒰, ← 𝓨]; ring
  rw [hrew, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
  have hterm_bd : ∀ n ∈ 𝒡 0 ⌊X⌋₊,
      (1 / π) * |(Λ n / √(n : ℝ)) * (L⁻¹ * (∑ k ∈ 𝒝 d, 𝒧 ((T + (k : ℝ) * h) * 𝒜 n)) *
        (2 * π * ∫ u : ℝ, v u * v (u + 𝒜 n)))| ≤ L * (1 / √(n : ℝ)) + Λ n / √(n : ℝ) := fun n hn => by
    have hn0 : 0 < n := (𝒬.mp hn).1
    have hnX : (n : ℝ) ≤ X := le_trans (Nat.cast_le.mpr (𝒬.mp hn).2) (𝒵 (by positivity))
    by_cases hn1 : n = 1
    · subst hn1; simp [𝓓]; positivity
    · have hlog_pos : 0 < 𝒜 n := 𝓳 (by exact_mod_cast (show 1 < n by omega))
      by_cases hgeL : L ≤ 𝒜 n
      · have hconv0 : ∫ u : ℝ, v u * v (u + 𝒜 n) = 0 := by
          have : (fun u : ℝ => v u * v (u + 𝒜 n)) = 0 := by
            ext u; by_cases hu : L / 2 ≤ |u|
            · simp [hv.supp u hu]
            · push Not at hu
              have hu2 : L / 2 ≤ |u + 𝒜 n| := by rw [abs_of_pos (by linarith [(abs_lt.mp hu).1])]; linarith [(abs_lt.mp hu).1]
              simp [hv.supp _ hu2]
          simp [this]
        rw [hconv0, mul_zero, mul_zero, mul_zero, abs_zero, mul_zero]
        have hΛnn : 0 ≤ Λ n := 𝒦; positivity
      · push Not at hgeL
        let y := 𝒜 n
        have hconv_nn : 0 ≤ ∫ u : ℝ, v u * v (u + y) := integral_nonneg fun u => mul_nonneg (hv.nonneg u) (hv.nonneg _)
        have hconv_le : ∫ u : ℝ, v u * v (u + y) ≤ L - y := by
          have h0 : ∫ u : ℝ, v u * v (u + y) = ∫ u in Icc (-L / 2) (L / 2 - y), v u * v (u + y) := by
            rw [← integral_indicator measurableSet_Icc]
            refine integral_congr_ae (Eventually.of_forall fun u => ?_)
            simp only [𝒲, mem_Icc]; split_ifs with hu
            · rfl
            · rw [not_and_or] at hu; push Not at hu
              rcases hu with h1 | h2
              · have : L / 2 ≤ |u| := by rw [abs_of_neg (by linarith)]; linarith
                simp [hv.supp u this]
              · have : L / 2 ≤ |u + y| := by rw [abs_of_pos (by linarith)]; linarith
                simp [hv.supp _ this]
          rw [h0]
          calc ∫ u in Icc (-L / 2) (L / 2 - y), v u * v (u + y)
              ≤ ∫ _u in Icc (-L / 2) (L / 2 - y), (1 : ℝ) :=
                setIntegral_mono_on
                  ((hv.smooth.continuous.mul (hv.smooth.continuous.comp (continuous_id.add continuous_const))).continuousOn.integrableOn_compact isCompact_Icc)
                  (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
                  fun u _ => by nlinarith [hv.nonneg u, hv.le_one u, hv.nonneg (u + y), hv.le_one (u + y)]
            _ = L - y := by rw [setIntegral_const, smul_eq_mul, mul_one, 𝓀 (by linarith)]; ring
        let θ := π * y / L
        have hθ0 : 0 < θ := by positivity
        have hθpi : θ < π := by dsimp [θ]; rw [div_lt_iff₀ hL0]; nlinarith [pi_pos]
        have hsin_ge : (2 / π) * min θ (π - θ) ≤ 𝒸 θ := jordan_sin_symm hθ0.le hθpi.le
        have hsin_pos : 0 < 𝒸 θ := lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 / π) * min θ (π - θ)) hsin_ge
        have hsum_bd : |∑ k ∈ 𝒝 d, 𝒧 ((T + (k : ℝ) * h) * y)| ≤ L / (2 * min y (L - y)) := by
          have hcos_eq : (∑ k ∈ 𝒝 d, 𝒧 ((T + (k : ℝ) * h) * y)) =
              ∑ k ∈ 𝒝 d, 𝒧 (T * y + (k : ℝ) * (h * y)) := 𝒪 rfl fun k _ => by ring_nf
          have hhalf : h * y / 2 = θ := by dsimp [h, θ]; field_simp [hL0.ne']
          rw [hcos_eq]
          have h1 := sum_cos_arith_le (α := T * y) (β := h * y) d (by rw [hhalf]; exact hsin_pos.ne')
          rw [hhalf, abs_of_pos hsin_pos] at h1
          have h3 : (2 / π) * min θ (π - θ) = 2 * min y (L - y) / L := by
            have hmin : min θ (π - θ) = (π / L) * min y (L - y) := by
              rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ π / L)]
              congr 1; · dsimp [θ]; ring
              · dsimp [θ]; field_simp [hL0.ne']
            rw [hmin]; field_simp [pi_ne_zero, hL0.ne']
          exact h1.trans ((one_div_le_one_div_of_le (by positivity) hsin_ge).trans_eq (by rw [h3, one_div_div]))
        have hΛnn : 0 ≤ Λ n := 𝒦
        have hΛle : Λ n ≤ y := 𝓘
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hΛnn (sqrt_nonneg _)),
          abs_of_pos (inv_pos.mpr hL0), abs_of_nonneg (mul_nonneg (by positivity) hconv_nn)]
        have hfac : (1 / π) * (Λ n / √(n : ℝ) * (L⁻¹ * |∑ k ∈ 𝒝 d, 𝒧 ((T + (k : ℝ) * h) * y)| *
            (2 * π * ∫ u : ℝ, v u * v (u + y)))) ≤ (Λ n / √(n : ℝ)) * ((∫ u : ℝ, v u * v (u + y)) / min y (L - y)) := by
          have hcore : (1 / π) * (L⁻¹ * |∑ k ∈ 𝒝 d, 𝒧 ((T + (k : ℝ) * h) * y)| *
              (2 * π * ∫ u : ℝ, v u * v (u + y))) ≤ (∫ u : ℝ, v u * v (u + y)) / min y (L - y) := by
            have h1 : (1 / π) * (L⁻¹ * |∑ k ∈ 𝒝 d, 𝒧 ((T + (k : ℝ) * h) * y)| *
                (2 * π * ∫ u : ℝ, v u * v (u + y))) ≤
                (1 / π) * (L⁻¹ * (L / (2 * min y (L - y))) * (2 * π * ∫ u : ℝ, v u * v (u + y))) := by gcongr
            exact h1.trans_eq (by have hm : min y (L - y) ≠ 0 := (lt_min hlog_pos (by linarith)).ne'; field_simp [pi_ne_zero, hL0.ne', hm])
          calc _ = (Λ n / √(n : ℝ)) * ((1 / π) * (L⁻¹ * |∑ k ∈ 𝒝 d, 𝒧 ((T + (k : ℝ) * h) * y)| *
                (2 * π * ∫ u : ℝ, v u * v (u + y)))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hcore (div_nonneg hΛnn (sqrt_nonneg _))
        by_cases hy : y ≤ L / 2
        · rw [min_eq_left (by linarith)] at hfac
          have hq : (∫ u : ℝ, v u * v (u + y)) / y ≤ L / y := div_le_div_of_nonneg_right (hconv_le.trans (by linarith)) hlog_pos.le
          calc _ ≤ (Λ n / √(n : ℝ)) * (L / y) := hfac.trans (mul_le_mul_of_nonneg_left hq (div_nonneg hΛnn (sqrt_nonneg _)))
            _ = (Λ n / y) * (L * (1 / √(n : ℝ))) := by ring
            _ ≤ 1 * (L * (1 / √(n : ℝ))) := mul_le_mul_of_nonneg_right ((div_le_one hlog_pos).mpr hΛle) (by positivity)
            _ ≤ L * (1 / √(n : ℝ)) + Λ n / √(n : ℝ) := by linarith [div_nonneg hΛnn (sqrt_nonneg (n : ℝ))]
        · push Not at hy; rw [min_eq_right (by linarith)] at hfac
          have hq : (∫ u : ℝ, v u * v (u + y)) / (L - y) ≤ 1 := (div_le_one (by linarith)).mpr hconv_le
          calc _ ≤ (Λ n / √(n : ℝ)) * 1 := hfac.trans (mul_le_mul_of_nonneg_left hq (div_nonneg hΛnn (sqrt_nonneg _)))
            _ ≤ L * (1 / √(n : ℝ)) + Λ n / √(n : ℝ) := by linarith [show (0 : ℝ) ≤ L * (1 / √(n : ℝ)) by positivity]
  calc (1 / π) * |∑ n ∈ 𝒡 0 ⌊X⌋₊, (Λ n / √(n : ℝ)) *
          ((L⁻¹ * ∑ k ∈ 𝒝 d, 𝒧 ((T + (k : ℝ) * h) * 𝒜 n)) *
            (2 * π * ∫ u : ℝ, v u * v (u + 𝒜 n)))|
      ≤ (1 / π) * ∑ n ∈ 𝒡 0 ⌊X⌋₊, |(Λ n / √(n : ℝ)) *
          ((L⁻¹ * ∑ k ∈ 𝒝 d, 𝒧 ((T + (k : ℝ) * h) * 𝒜 n)) *
            (2 * π * ∫ u : ℝ, v u * v (u + 𝒜 n)))| :=
        mul_le_mul_of_nonneg_left (𝒴 _ _) (by positivity)
    _ = ∑ n ∈ 𝒡 0 ⌊X⌋₊, (1 / π) * |(Λ n / √(n : ℝ)) *
          ((L⁻¹ * ∑ k ∈ 𝒝 d, 𝒧 ((T + (k : ℝ) * h) * 𝒜 n)) *
            (2 * π * ∫ u : ℝ, v u * v (u + 𝒜 n)))| := 𝒰 _ _ _
    _ ≤ ∑ n ∈ 𝒡 0 ⌊X⌋₊, (L * (1 / √(n : ℝ)) + Λ n / √(n : ℝ)) := 𝒩 hterm_bd
    _ = L * (∑ n ∈ 𝒡 0 ⌊X⌋₊, 1 / √(n : ℝ)) + ∑ n ∈ 𝒡 0 ⌊X⌋₊, Λ n / √(n : ℝ) := by
        rw [𝒾, 𝒰]
    _ ≤ L * (2 * √(⌊X⌋₊ : ℝ)) + 16 * √X :=
        add_le_add (mul_le_mul_of_nonneg_left (sum_inv_sqrt_le _) hL0.le) (sum_vonMangoldt_div_sqrt_le hX1)
    _ ≤ L * (2 * √X) + 16 * √X := by gcongr; exact 𝒵 (by positivity)
    _ ≤ 4 * L * √X := by nlinarith [hv.hL8, sqrt_nonneg X]

lemma lem_trace_Pi {v : ℝ → ℝ} {L c T : ℝ} (hv : Adm v L c) (hT : max (2 * π * rexp 2) c ≤ T) :
    let X := rexp L
    let h := 2 * π / L
    let d := ⌊L * T / (2 * π)⌋₊
    |L⁻¹ * ∑ k ∈ 𝒝 d, ∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * PiX X τ| ≤
      20 * L * √X := by
  intro X h d
  have hL8 := hv.hL8; have hc4 := hv.hc4
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hX1 : 1 ≤ X := 𝓦 hL0.le
  have hT2 : 2 ≤ T := by
    have : 2 ≤ 2 * π * rexp 2 := by nlinarith [pi_gt_three, 𝒹 (2 : ℝ)]
    linarith [le_max_left (2 * π * rexp 2) c]
  have hT0 : 0 < T := by linarith
  have hcT : c ≤ T := le_trans (le_max_right _ _) hT
  have hphi2_int := hv.integrable_phi_sq
  have hPi_bd : ∀ τ : ℝ, |PiX X τ| ≤ 4 * √X := fun τ =>
    (abs_PiX_le hX1 τ).trans (div_le_self (by positivity) (le_max_left 1 |τ|))
  let J : Set ℝ := Icc (T / 2) (5 * T / 2)
  have hJm : MeasurableSet J := measurableSet_Icc
  have htail_bd : ∫ r in {r : ℝ | T / 2 < |r|}, phi v r ^ 2 ≤ 16 * c ^ 2 / (3 * T ^ 3) := by
    have hset : {r : ℝ | T / 2 < |r|} = Iio (-(T / 2)) ∪ Ioi (T / 2) := by
      ext r; simp only [𝓄, mem_union, mem_Iio, mem_Ioi, lt_abs]; constructor <;> intro hr
      · rcases hr with h1 | h2; exact Or.inr h1; exact Or.inl (by linarith)
      · rcases hr with h1 | h2; exact Or.inr (by linarith); exact Or.inl h2
    have hdisj : Disjoint (Iio (-(T / 2))) (Ioi (T / 2)) := by
      rw [𝓐]; intro r h1 h2; simp only [mem_Iio, mem_Ioi] at h1 h2; linarith
    rw [hset, setIntegral_union hdisj measurableSet_Ioi hphi2_int.integrableOn hphi2_int.integrableOn]
    have hneg : ∫ r in Iio (-(T / 2)), phi v r ^ 2 = ∫ r in Ioi (T / 2), phi v r ^ 2 := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
      have h0 := integral_sub_left_eq_self ((Ioi (T / 2)).indicator (fun r => phi v r ^ 2)) volume 0
      rw [← h0]; refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only [zero_sub, 𝒲, mem_Iio, mem_Ioi, hv.phi_even r]; split_ifs <;> first | rfl | linarith
    rw [hneg, ← two_mul]
    have hdom_int : IntegrableOn (fun r : ℝ => c ^ 2 * r ^ (-4 : ℝ)) (Ioi (T / 2)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) (by positivity)).const_mul _
    have hpos : ∫ r in Ioi (T / 2), phi v r ^ 2 ≤ ∫ r in Ioi (T / 2), c ^ 2 * r ^ (-4 : ℝ) := by
      refine setIntegral_mono_on hphi2_int.integrableOn hdom_int measurableSet_Ioi fun r hr => ?_
      have hr0 : 0 < r := lt_trans (by positivity) hr
      have h1 : phi v r ^ 2 ≤ (c / r ^ 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hv.phi_le r).trans (psiEnv_le_c_div hL8 hc4 hr0.ne')) 2
      exact h1.trans_eq (by
        rw [div_pow, 𝓛 hr0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, 𝓏]
        field_simp [hr0.ne'])
    have hval : ∫ r in Ioi (T / 2), c ^ 2 * r ^ (-4 : ℝ) = 8 * c ^ 2 / (3 * T ^ 3) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) (by positivity)]
      rw [show (-4 : ℝ) + 1 = -3 by norm_num, 𝓛 (by positivity),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, 𝓏]
      field_simp [hT0.ne']; ring
    calc 2 * ∫ r in Ioi (T / 2), phi v r ^ 2 ≤ 2 * (8 * c ^ 2 / (3 * T ^ 3)) := by linarith
      _ = 16 * c ^ 2 / (3 * T ^ 3) := by ring
  have hd_le : (d : ℝ) * h ≤ T := by
    calc (d : ℝ) * h ≤ (L * T / (2 * π)) * (2 * π / L) := mul_le_mul_of_nonneg_right (𝒵 (by positivity)) (by positivity)
      _ = T := by field_simp [hL0.ne', pi_ne_zero]
  have hk_bd : ∀ k ∈ 𝒝 d,
      |∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * PiX X τ| ≤
        64 * L * √X / T + 64 * c ^ 2 * √X / (3 * T ^ 3) := fun k hk => by
    let τk := T + (k : ℝ) * h
    have hkd : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast (𝒯.mp hk).le
    have hτk : τk ∈ Icc T (2 * T) := ⟨by dsimp [τk]; nlinarith [show (0 : ℝ) ≤ h by positivity],
      by dsimp [τk]; nlinarith [show (0 : ℝ) ≤ h by positivity]⟩
    have hf_int : Integrable (fun τ : ℝ => phi v (τ - τk) ^ 2 * PiX X τ) :=
      ((hphi2_int.comp_sub_right τk).const_mul (4 * √X)).mono'
        (((hv.continuous_phi.comp (continuous_id.sub continuous_const)).pow 2).mul (continuous_PiX (by linarith))).aestronglyMeasurable
        (Eventually.of_forall fun τ => by
          rw [𝒞, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm (4 * √X)]
          exact mul_le_mul_of_nonneg_left (hPi_bd τ) (sq_nonneg _))
    have hphi2_le : ∫ r : ℝ, phi v r ^ 2 ≤ 8 * L :=
      (integral_mono hphi2_int (integrable_psiEnv_sq hL8 hc4) fun r => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv.phi_le r) 2).trans (int_psiEnv_sq_le hL8 hc4)
    have hJ : ∫ τ in J, |phi v (τ - τk) ^ 2 * PiX X τ| ≤ 64 * L * √X / T := by
      calc ∫ τ in J, |phi v (τ - τk) ^ 2 * PiX X τ|
          ≤ ∫ τ in J, (8 * √X / T) * phi v (τ - τk) ^ 2 := by
            refine setIntegral_mono_on hf_int.abs.integrableOn ((hphi2_int.comp_sub_right τk).const_mul _).integrableOn hJm fun τ hτ => ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm (8 * √X / T)]
            have h1 : T / 2 ≤ max 1 |τ| := le_trans (by rw [abs_of_pos (by linarith [hτ.1])]; exact hτ.1) (le_max_right 1 |τ|)
            have h2 : |PiX X τ| ≤ 8 * √X / T := (abs_PiX_le hX1 τ).trans
              ((div_le_div_of_nonneg_left (by positivity) (by positivity) h1).trans_eq (by ring))
            exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = (8 * √X / T) * ∫ τ in J, phi v (τ - τk) ^ 2 := integral_const_mul _ _
        _ ≤ (8 * √X / T) * ∫ τ : ℝ, phi v (τ - τk) ^ 2 :=
            mul_le_mul_of_nonneg_left (setIntegral_le_integral (hphi2_int.comp_sub_right τk)
              (Eventually.of_forall fun _ => sq_nonneg _)) (by positivity)
        _ = (8 * √X / T) * ∫ r : ℝ, phi v r ^ 2 := by rw [integral_sub_right_eq_self (fun r => phi v r ^ 2) τk]
        _ ≤ (8 * √X / T) * (8 * L) := mul_le_mul_of_nonneg_left hphi2_le (by positivity)
        _ = 64 * L * √X / T := by ring
    have hJc : ∫ τ in Jᶜ, |phi v (τ - τk) ^ 2 * PiX X τ| ≤ 64 * c ^ 2 * √X / (3 * T ^ 3) := by
      have hsub : Jᶜ ⊆ {τ : ℝ | T / 2 < |τ - τk|} := fun τ hτ => by
        simp only [J, mem_compl_iff, mem_Icc, not_and_or, not_le] at hτ
        simp only [𝓄, lt_abs]
        rcases hτ with h1 | h2
        · exact Or.inr (by linarith [hτk.1])
        · exact Or.inl (by linarith [hτk.2])
      have hm_far : MeasurableSet {r : ℝ | T / 2 < |r|} := measurableSet_lt measurable_const continuous_abs.measurable
      have hm_sh : MeasurableSet {τ : ℝ | T / 2 < |τ - τk|} :=
        measurableSet_lt measurable_const (continuous_id.sub continuous_const).abs.measurable
      have hsh_eq : ∫ τ in {τ : ℝ | T / 2 < |τ - τk|}, phi v (τ - τk) ^ 2 = ∫ r in {r : ℝ | T / 2 < |r|}, phi v r ^ 2 := by
        rw [← integral_indicator hm_sh, ← integral_indicator hm_far]
        exact integral_sub_right_eq_self ({r : ℝ | T / 2 < |r|}.indicator (fun r => phi v r ^ 2)) τk
      calc ∫ τ in Jᶜ, |phi v (τ - τk) ^ 2 * PiX X τ|
          ≤ ∫ τ in Jᶜ, (4 * √X) * phi v (τ - τk) ^ 2 := by
            refine setIntegral_mono_on hf_int.abs.integrableOn ((hphi2_int.comp_sub_right τk).const_mul _).integrableOn hJm.compl fun τ _ => ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm (4 * √X)]
            exact mul_le_mul_of_nonneg_left (hPi_bd τ) (sq_nonneg _)
        _ = (4 * √X) * ∫ τ in Jᶜ, phi v (τ - τk) ^ 2 := integral_const_mul _ _
        _ ≤ (4 * √X) * ∫ τ in {τ : ℝ | T / 2 < |τ - τk|}, phi v (τ - τk) ^ 2 :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set (hphi2_int.comp_sub_right τk).integrableOn
              (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsub)) (by positivity)
        _ = (4 * √X) * ∫ r in {r : ℝ | T / 2 < |r|}, phi v r ^ 2 := by rw [hsh_eq]
        _ ≤ (4 * √X) * (16 * c ^ 2 / (3 * T ^ 3)) := mul_le_mul_of_nonneg_left htail_bd (by positivity)
        _ = 64 * c ^ 2 * √X / (3 * T ^ 3) := by ring
    calc |∫ τ : ℝ, phi v (τ - τk) ^ 2 * PiX X τ|
        ≤ ∫ τ : ℝ, |phi v (τ - τk) ^ 2 * PiX X τ| := abs_integral_le_integral_abs
      _ = (∫ τ in J, |phi v (τ - τk) ^ 2 * PiX X τ|) + ∫ τ in Jᶜ, |phi v (τ - τk) ^ 2 * PiX X τ| :=
          (integral_add_compl hJm hf_int.abs).symm
      _ ≤ 64 * L * √X / T + 64 * c ^ 2 * √X / (3 * T ^ 3) := add_le_add hJ hJc
  rw [abs_mul, abs_of_pos (inv_pos.mpr hL0)]
  calc L⁻¹ * |∑ k ∈ 𝒝 d, ∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * PiX X τ|
      ≤ L⁻¹ * ∑ k ∈ 𝒝 d, |∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * PiX X τ| :=
        mul_le_mul_of_nonneg_left (𝒴 _ _) (by positivity)
    _ ≤ L⁻¹ * ∑ _k ∈ 𝒝 d, (64 * L * √X / T + 64 * c ^ 2 * √X / (3 * T ^ 3)) :=
        mul_le_mul_of_nonneg_left (𝒩 hk_bd) (by positivity)
    _ = L⁻¹ * ((d : ℝ) * (64 * L * √X / T + 64 * c ^ 2 * √X / (3 * T ^ 3))) := by
        rw [𝓴, 𝔈, nsmul_eq_mul]
    _ ≤ L⁻¹ * ((L * T / (2 * π)) * (64 * L * √X / T + 64 * c ^ 2 * √X / (3 * T ^ 3))) := by
        gcongr; exact 𝒵 (by positivity)
    _ = (32 / π) * L * √X + (32 / (3 * π)) * (c / T) ^ 2 * √X := by field_simp [hL0.ne', hT0.ne', pi_ne_zero]; ring
    _ ≤ 12 * L * √X + 4 * √X := by
        have h1 : 32 / π ≤ 12 := by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_three]
        have h2 : 32 / (3 * π) ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith [pi_gt_three]
        have h3 : (c / T) ^ 2 ≤ 1 := by
          have : c / T ≤ 1 := (div_le_one hT0).mpr hcT
          nlinarith [div_nonneg hc0.le hT0.le]
        exact add_le_add (by nlinarith [show (0 : ℝ) ≤ L * √X by positivity])
          (calc (32 / (3 * π)) * (c / T) ^ 2 * √X ≤ 4 * 1 * √X := by gcongr
            _ = 4 * √X := by ring)
    _ ≤ 20 * L * √X := by nlinarith [sqrt_nonneg X]

lemma psiEnv_mul_mu_tail {L c T Cμ τ₀ : ℝ} (hL8 : 8 ≤ L) (hc4 : 4 ≤ c) (hCμ : 0 < Cμ)
    (hμ : ∀ τ : ℝ, |mu τ| ≤ Cμ * (1 + 𝒜 (1 + |τ|)))
    (hT : max (2 * π * rexp 2) c ≤ T) (hτ₀ : τ₀ ∈ Icc T (2 * T)) :
    Integrable (fun τ : ℝ => psiEnv L c (τ - τ₀) * |mu τ|) ∧
    ∫ τ in (Icc (-2 * T) (3 * T))ᶜ, psiEnv L c (τ - τ₀) * |mu τ| ≤ Cμ * (2 * c * (4 + 𝒜 T) / T) := by
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hT2 : 2 ≤ T := by
    have : 2 ≤ 2 * π * rexp 2 := by nlinarith [pi_gt_three, 𝒹 (2 : ℝ)]
    linarith [le_max_left (2 * π * rexp 2) c]
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  let J : Set ℝ := Icc (-2 * T) (3 * T)
  let g : ℝ → ℝ := fun r => Cμ * c * (3 + 𝒜 |r|) / r ^ 2
  have hdom_int : IntegrableOn (fun r : ℝ => Cμ * c * (3 + 𝒜 r) / r ^ 2) (Ioi T) ∧
      ∫ r in Ioi T, Cμ * c * (3 + 𝒜 r) / r ^ 2 ≤ Cμ * c * (4 + 𝒜 T) / T := by
    have hlog := int_Ioi_log_div_sq hT1
    have hinv : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Ioi T) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT0
    have hinv2 : IntegrableOn (fun r : ℝ => (1 : ℝ) / r ^ 2) (Ioi T) :=
      hinv.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
        dsimp only; have hr0 : 0 < r := lt_trans hT0 hr
        rw [𝓛 hr0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, 𝓏, one_div])
    have heq : EqOn (fun r : ℝ => Cμ * c * (3 + 𝒜 r) / r ^ 2)
        (fun r => (3 * Cμ * c) * (1 / r ^ 2) + (Cμ * c) * (𝒜 r / r ^ 2)) (Ioi T) := fun r _ => by ring
    have hint : IntegrableOn (fun r : ℝ => Cμ * c * (3 + 𝒜 r) / r ^ 2) (Ioi T) :=
      ((hinv2.const_mul (3 * Cμ * c)).add (hlog.1.const_mul (Cμ * c))).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => (heq hr).symm)
    refine ⟨hint, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_add (hinv2.const_mul _) (hlog.1.const_mul _), integral_const_mul, integral_const_mul, hlog.2]
    have hinv_val : ∫ r in Ioi T, (1 : ℝ) / r ^ 2 = 1 / T := by
      have h1 : ∫ r in Ioi T, (1 : ℝ) / r ^ 2 = ∫ r in Ioi T, r ^ (-2 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioi fun r (hr : r ∈ Ioi T) => by
          have hr0 : 0 < r := lt_trans hT0 hr
          rw [one_div, ← 𝓏 r 2, show ((2 : ℕ) : ℝ) = 2 by norm_num, ← 𝓛 hr0.le]
      rw [h1, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT0]
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, 𝔺]; field_simp [hT0.ne']
    rw [hinv_val]; exact le_of_eq (by ring)
  have hsub : Jᶜ ⊆ {τ : ℝ | T < |τ - τ₀|} := fun τ hτ => by
    simp only [J, mem_compl_iff, mem_Icc, not_and_or, not_le] at hτ
    simp only [𝓄, lt_abs]
    rcases hτ with h1 | h2
    · exact Or.inr (by linarith [hτ₀.1])
    · exact Or.inl (by linarith [hτ₀.2])
  have hpt : ∀ τ ∈ Jᶜ, psiEnv L c (τ - τ₀) * |mu τ| ≤ g (τ - τ₀) := fun τ hτ => by
    have hrT : T < |τ - τ₀| := hsub hτ
    have hr0 : 0 < |τ - τ₀| := lt_trans hT0 hrT
    have h1 : 1 + |τ| ≤ 4 * |τ - τ₀| := by
      have hτ_le : |τ| ≤ |τ - τ₀| + |τ₀| := by simpa using abs_add_le (τ - τ₀) τ₀
      have hτ0_le : |τ₀| ≤ 2 * T := by rw [abs_of_pos (by linarith [hτ₀.1])]; exact hτ₀.2
      linarith
    have hlog4 : 𝒜 4 ≤ 2 := by
      rw [𝓢 (by norm_num)]
      have := 𝓊 (by norm_num : (0 : ℝ) ≤ 2) 3
      simp [𝒶, 𝒼] at this; linarith
    have hlog_le : 1 + 𝒜 (1 + |τ|) ≤ 3 + 𝒜 |τ - τ₀| := by
      have h2 := 𝒭 (by positivity) h1
      rw [𝓈 (by norm_num) hr0.ne'] at h2; linarith
    calc psiEnv L c (τ - τ₀) * |mu τ|
        ≤ (c / (τ - τ₀) ^ 2) * (Cμ * (1 + 𝒜 (1 + |τ|))) :=
          mul_le_mul (psiEnv_le_c_div hL8 hc4 (abs_pos.mp hr0)) (hμ τ) (abs_nonneg _) (by positivity)
      _ ≤ (c / (τ - τ₀) ^ 2) * (Cμ * (3 + 𝒜 |τ - τ₀|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le hCμ.le) (by positivity)
      _ = g (τ - τ₀) := by dsimp [g]; ring
  have hg_pos : IntegrableOn g (Ioi T) :=
    hdom_int.1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by dsimp [g]; rw [abs_of_pos (lt_trans hT0 hr)])
  have hg_neg : IntegrableOn g (Iio (-T)) := by
    rw [← integrable_indicator_iff measurableSet_Iio]
    refine (((integrable_indicator_iff measurableSet_Ioi).mpr hg_pos).comp_neg).congr (Eventually.of_forall fun r => ?_)
    have hiff : T < -r ↔ r < -T := by constructor <;> intro h <;> linarith
    by_cases hr : r < -T <;> simp [𝒲, hr, hiff, g]
  have hset_far : {r : ℝ | T < |r|} = Iio (-T) ∪ Ioi T := by
    ext r; simp only [𝓄, mem_union, mem_Iio, mem_Ioi, lt_abs]; constructor <;> intro hr
    · rcases hr with h1 | h2; exact Or.inr h1; exact Or.inl (by linarith)
    · rcases hr with h1 | h2; exact Or.inr (by linarith); exact Or.inl h2
  have hg_far : IntegrableOn g {r : ℝ | T < |r|} := hset_far ▸ hg_neg.union hg_pos
  have hm_far : MeasurableSet {r : ℝ | T < |r|} := measurableSet_lt measurable_const continuous_abs.measurable
  have hm_sh : MeasurableSet {τ : ℝ | T < |τ - τ₀|} :=
    measurableSet_lt measurable_const (continuous_id.sub continuous_const).abs.measurable
  have hg_sh_far : IntegrableOn (fun τ : ℝ => g (τ - τ₀)) {τ : ℝ | T < |τ - τ₀|} := by
    rw [← integrable_indicator_iff hm_sh]
    exact (((integrable_indicator_iff hm_far).mpr hg_far).comp_sub_right τ₀).congr (Eventually.of_forall fun τ => by simp [𝒲])
  have hf_Jc : IntegrableOn (fun τ : ℝ => psiEnv L c (τ - τ₀) * |mu τ|) Jᶜ :=
    (hg_sh_far.mono_set hsub).mono'
      (((continuous_psiEnv hL8 hc4).comp (continuous_id.sub continuous_const)).mul continuous_mu.abs).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc.compl fun τ hτ => by
        rw [𝒞, abs_of_nonneg (mul_nonneg (psiEnv_nonneg hL0 hc0 _) (abs_nonneg _))]; exact hpt τ hτ)
  have hf_J : IntegrableOn (fun τ : ℝ => psiEnv L c (τ - τ₀) * |mu τ|) J :=
    (((continuous_psiEnv hL8 hc4).comp (continuous_id.sub continuous_const)).mul continuous_mu.abs).continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨integrableOn_univ.mp (by rw [← union_compl_self J]; exact hf_J.union hf_Jc), ?_⟩
  have hsh_eq : ∫ τ in {τ : ℝ | T < |τ - τ₀|}, g (τ - τ₀) = 2 * ∫ r in Ioi T, Cμ * c * (3 + 𝒜 r) / r ^ 2 := by
    have hsub_ind : {τ : ℝ | T < |τ - τ₀|}.indicator (fun τ => g (τ - τ₀)) = fun τ => {r : ℝ | T < |r|}.indicator g (τ - τ₀) := by
      ext τ; simp [𝒲]
    rw [← integral_indicator hm_sh, hsub_ind, integral_sub_right_eq_self ({r : ℝ | T < |r|}.indicator g) τ₀,
      integral_indicator hm_far, hset_far,
      setIntegral_union (by rw [𝓐]; intro r h1 h2; simp at h1 h2; linarith) measurableSet_Ioi hg_neg hg_pos]
    have hneg_eq : ∫ r in Iio (-T), g r = ∫ r in Ioi T, g r := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
      have h0 := integral_sub_left_eq_self ((Ioi T).indicator g) volume 0
      rw [← h0]; refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      have hiff : T < -r ↔ r < -T := by constructor <;> intro h <;> linarith
      by_cases hr : r < -T <;> simp [𝒲, hr, hiff, g]
    rw [hneg_eq, ← two_mul]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by dsimp [g]; rw [abs_of_pos (lt_trans hT0 hr)]
  calc ∫ τ in Jᶜ, psiEnv L c (τ - τ₀) * |mu τ|
      ≤ ∫ τ in Jᶜ, g (τ - τ₀) := setIntegral_mono_on hf_Jc (hg_sh_far.mono_set hsub) measurableSet_Icc.compl hpt
    _ ≤ ∫ τ in {τ : ℝ | T < |τ - τ₀|}, g (τ - τ₀) :=
        setIntegral_mono_set hg_sh_far
          (ae_restrict_of_forall_mem hm_sh fun τ hτ => by
            dsimp [g]; have := 𝒥 (le_trans hT1 hτ.le); positivity)
          (Eventually.of_forall hsub)
    _ = 2 * ∫ r in Ioi T, Cμ * c * (3 + 𝒜 r) / r ^ 2 := hsh_eq
    _ ≤ 2 * (Cμ * c * (4 + 𝒜 T) / T) := mul_le_mul_of_nonneg_left hdom_int.2 (by norm_num)
    _ = Cμ * (2 * c * (4 + 𝒜 T) / T) := by ring

lemma summable_psiEnv_grid {L c T : ℝ} (hL8 : 8 ≤ L) (hc4 : 4 ≤ c) (τ : ℝ) :
    Summable (fun k : ℤ => psiEnv L c (τ - (T + (k : ℝ) * (2 * π / L)))) := by
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  let h := 2 * π / L
  have hh : 0 < h := by positivity
  have hinv : Summable (fun k : ℤ => (4 * c / h ^ 2) / (k : ℝ) ^ 2) := by
    have : (fun k : ℤ => (4 * c / h ^ 2) / (k : ℝ) ^ 2) = fun k : ℤ => (4 * c / h ^ 2) * ((k : ℝ) ^ 2)⁻¹ := by
      ext k; rw [div_eq_mul_inv]
    rw [this]
    have h1 : Summable (fun k : ℤ => ((k : ℝ) ^ 2)⁻¹) := by
      simpa only [one_div] using 𝔳.mpr (by norm_num : (1 : ℕ) < 2)
    exact h1.mul_left _
  refine Summable.of_norm_bounded_eventually (g := fun k : ℤ => (4 * c / h ^ 2) / (k : ℝ) ^ 2) hinv ?_
  let B : ℝ := 2 + 2 * (|τ - T| / h)
  have hfin : {k : ℤ | ¬ (B ≤ |(k : ℝ)|)}.Finite := by
    refine Set.Finite.subset (Set.finite_Icc (-(⌈B⌉ + 1)) (⌈B⌉ + 1)) fun k hk => ?_
    simp only [𝓄, not_le] at hk
    have h1 := abs_lt.mp hk; have h2 : B ≤ (⌈B⌉ : ℝ) := Int.le_ceil B
    exact ⟨by exact_mod_cast (show (-(⌈B⌉ + 1 : ℤ) : ℝ) ≤ (k : ℝ) by push_cast; linarith),
      by exact_mod_cast (show (k : ℝ) ≤ ((⌈B⌉ + 1 : ℤ) : ℝ) by push_cast; linarith)⟩
  filter_upwards [Filter.mem_cofinite.mpr hfin] with k hk
  have hk : B ≤ |(k : ℝ)| := hk
  rw [𝒞, abs_of_nonneg (psiEnv_nonneg hL0 hc0 _)]
  have hkh : |(k : ℝ)| * h / 2 ≤ |τ - (T + (k : ℝ) * h)| := by
    have h1 : |(k : ℝ) * h| - |τ - T| ≤ |τ - (T + (k : ℝ) * h)| := by
      have := abs_sub_abs_le_abs_sub ((k : ℝ) * h) (τ - T)
      rw [show (k : ℝ) * h - (τ - T) = -(τ - (T + (k : ℝ) * h)) by ring, abs_neg] at this; exact this
    rw [abs_mul, abs_of_pos hh] at h1
    have h2 : |τ - T| ≤ |(k : ℝ)| * h / 2 := by
      have := (div_le_iff₀ hh).mp (show |τ - T| / h ≤ |(k : ℝ)| / 2 by dsimp [B] at hk; linarith)
      linarith
    linarith
  have hne : τ - (T + (k : ℝ) * h) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hkh
    have hk0 : (0 : ℝ) < |(k : ℝ)| := by dsimp [B] at hk; linarith [div_nonneg (abs_nonneg (τ - T)) hh.le]
    nlinarith
  calc psiEnv L c (τ - (T + (k : ℝ) * h)) ≤ c / (τ - (T + (k : ℝ) * h)) ^ 2 := psiEnv_le_c_div hL8 hc4 hne
    _ = c / |τ - (T + (k : ℝ) * h)| ^ 2 := by rw [sq_abs]
    _ ≤ c / (|(k : ℝ)| * h / 2) ^ 2 := div_le_div_of_nonneg_left hc0.le (by
        have : (0 : ℝ) < |(k : ℝ)| := by dsimp [B] at hk; linarith [div_nonneg (abs_nonneg (τ - T)) hh.le]
        positivity) (pow_le_pow_left₀ (by positivity) hkh 2)
    _ = (4 * c / h ^ 2) / (k : ℝ) ^ 2 := by rw [div_pow, mul_pow, sq_abs]; ring

lemma lem_trace_mu_int {v : ℝ → ℝ} {L c T ℓ Cμ : ℝ} (hv : Adm v L c) (hCμ1 : 1 ≤ Cμ)
    (hμ : ∀ τ : ℝ, |mu τ| ≤ Cμ * (1 + 𝒜 (1 + |τ|)))
    (hT : max (2 * π * rexp 2) c ≤ T) (hℓ4 : 4 ≤ ℓ)
    (hlog3T : 𝒜 (1 + 3 * T) ≤ 3 * ℓ) (hlogLT : 𝒜 (L * T) ≤ 4 * ℓ)
    (hlogcL : 𝒜 (c * L) ≤ 2 * 𝒜 ℓ) :
    let h := 2 * π / L
    let d := ⌊L * T / (2 * π)⌋₊
    let W : ℝ → ℝ := fun τ => L⁻¹ * ∑ k ∈ 𝒝 d, phi v (τ - (T + (k : ℝ) * h)) ^ 2
    |(∫ τ in Icc T (2 * T), W τ * mu τ) -
      Phi v 0 * (T / (2 * π) * (𝒜 (T / (2 * π)) + 2 * 𝒜 2 - 1))| ≤
      700 * Cμ * c * L * ℓ ^ 2 := by
  intro h d W
  have hL8 := hv.hL8; have hc4 := hv.hc4
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hCμ : 0 < Cμ := by linarith
  have hT2 : 2 ≤ T := by
    have : 2 ≤ 2 * π * rexp 2 := by nlinarith [pi_gt_three, 𝒹 (2 : ℝ)]
    linarith [le_max_left (2 * π * rexp 2) c]
  have hT1 : 1 ≤ T := by linarith
  let I₁ : Set ℝ := Icc T (2 * T)
  let τg : ℤ → ℝ := fun k => T + (k : ℝ) * h
  have hW_cont : Continuous W := continuous_const.mul (continuous_finsetSum _ fun k _ =>
    (hv.continuous_phi.comp (continuous_id.sub continuous_const)).pow 2)
  have hsplit : (∫ τ in I₁, W τ * mu τ) - Phi v 0 * (T / (2 * π) * (𝒜 (T / (2 * π)) + 2 * 𝒜 2 - 1)) =
      Phi v 0 * ((∫ τ in T..(2 * T), mu τ) - T / (2 * π) * (𝒜 (T / (2 * π)) + 2 * 𝒜 2 - 1)) +
      ∫ τ in I₁, (W τ - Phi v 0) * mu τ := by
    have hsub : ∫ τ in I₁, (W τ - Phi v 0) * mu τ = (∫ τ in I₁, W τ * mu τ) - Phi v 0 * ∫ τ in I₁, mu τ := by
      have hi1 : IntegrableOn (fun τ : ℝ => W τ * mu τ) I₁ :=
        (hW_cont.mul continuous_mu).continuousOn.integrableOn_compact isCompact_Icc
      have hi2 : IntegrableOn (fun τ : ℝ => Phi v 0 * mu τ) I₁ :=
        (continuous_const.mul continuous_mu).continuousOn.integrableOn_compact isCompact_Icc
      rw [setIntegral_congr_fun measurableSet_Icc (fun τ _ => by ring : EqOn (fun τ => (W τ - Phi v 0) * mu τ) (fun τ => W τ * mu τ - Phi v 0 * mu τ) I₁),
        integral_sub hi1 hi2, integral_const_mul]
    have hmu_eq : ∫ τ in I₁, mu τ = ∫ τ in T..(2 * T), mu τ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    rw [hsub, hmu_eq]; ring
  have hmain : |Phi v 0 * ((∫ τ in T..(2 * T), mu τ) - T / (2 * π) * (𝒜 (T / (2 * π)) + 2 * 𝒜 2 - 1))| ≤ L := by
    rw [abs_mul, hv.Phi_zero, abs_of_nonneg (integral_nonneg fun u => sq_nonneg _)]
    have h1 : 3 / π ≤ 1 := by rw [div_le_one pi_pos]; linarith [pi_gt_three]
    exact (mul_le_mul hv.int_v_sq_le (int_mu_asymp hT2) (abs_nonneg _) hL0.le).trans
      ((mul_le_mul_of_nonneg_left h1 hL0.le).trans_eq (mul_one L))
  have hu1D := lem_ends_u1D_bd hL8 hc4 hT1
  let u1D : ℤ → ℝ := fun k => if 0 ≤ k ∧ k < (d : ℤ) then 0 else ∫ q₁ in I₁, psiEnv L c (q₁ - τg k)
  let tfn : ℤ → ℝ → ℝ := fun k τ => if 0 ≤ k ∧ k < (d : ℤ) then 0 else psiEnv L c (τ - τg k)
  have htfn_int : ∀ k : ℤ, IntegrableOn (tfn k) I₁ := fun k => by
    dsimp [tfn]; split_ifs
    · exact integrableOn_zero
    · exact ((continuous_psiEnv hL8 hc4).comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact isCompact_Icc
  have hnorm_sum : Summable (fun k : ℤ => ∫ τ in I₁, ‖tfn k τ‖) := by
    have : (fun k : ℤ => ∫ τ in I₁, ‖tfn k τ‖) = u1D := by
      ext k; dsimp [tfn, u1D]; split_ifs
      · simp
      · exact setIntegral_congr_fun measurableSet_Icc fun τ _ => abs_of_nonneg (psiEnv_nonneg hL0 hc0 _)
    rw [this]; exact hu1D.1
  have hts_int : IntegrableOn (fun τ : ℝ => ∑' k : ℤ, tfn k τ) I₁ := by
    have hnn : ∀ k τ, 0 ≤ tfn k τ := fun k τ => by dsimp [tfn]; split_ifs; exact le_rfl; exact psiEnv_nonneg hL0 hc0 _
    refine ⟨(AEMeasurable.tsum fun k => (htfn_int k).aestronglyMeasurable.aemeasurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun τ => tsum_nonneg fun k => hnn k τ)]
    have hof : ∀ τ, 𝓍 (∑' k : ℤ, tfn k τ) = ∑' k : ℤ, 𝓍 (tfn k τ) := fun τ => 𝓵 (fun k => hnn k τ)
        (Summable.of_nonneg_of_le (fun k => hnn k τ)
          (fun k => by dsimp [tfn]; split_ifs; exact psiEnv_nonneg hL0 hc0 _; exact le_rfl) (summable_psiEnv_grid hL8 hc4 τ))
    simp_rw [hof]
    rw [lintegral_tsum fun k => (htfn_int k).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    have hle : ∀ k : ℤ, ∫⁻ τ in I₁, 𝓍 (tfn k τ) = 𝓍 (∫ τ in I₁, ‖tfn k τ‖) := fun k => by
      rw [← ofReal_integral_eq_lintegral_ofReal (htfn_int k) (Eventually.of_forall fun τ => hnn k τ)]
      congr 1; exact setIntegral_congr_fun measurableSet_Icc fun τ _ => (abs_of_nonneg (hnn k τ)).symm
    simp_rw [hle]
    exact (𝓵 (fun k => integral_nonneg fun _ => norm_nonneg _) hnorm_sum).symm ▸ 𝔚
  have hts_val : ∫ τ in I₁, ∑' k : ℤ, tfn k τ ≤ 18 * c * L * (1 + 𝒜 (c * L) + 𝒜 (L * T)) := by
    rw [← integral_tsum_of_summable_integral_norm htfn_int hnorm_sum]
    have heq : ∀ k : ℤ, ∫ τ in I₁, tfn k τ = u1D k := fun k => by dsimp [tfn, u1D]; split_ifs <;> simp
    simp_rw [heq]
    have h2 := mul_le_mul_of_nonneg_left hu1D.2 hL0.le
    rw [← mul_assoc, mul_inv_cancel₀ hL0.ne', one_mul] at h2; linarith
  have hpt_W : ∀ τ : ℝ, |W τ - Phi v 0| ≤ ∑' k : ℤ, tfn k τ := fun τ => by
    have hg := lem_ends_grid hv (T := T) d (τ, τ)
    have hdiff : |W τ - Phi v 0| ≤ L⁻¹ * ∑' k : ℤ,
        (if 0 ≤ k ∧ k < (d : ℤ) then 0 else psiEnv L c (τ - τg k) * psiEnv L c (τ - τg k)) := by
      have h1 := hg.2.2.2; rw [sub_self] at h1
      have hW' : W τ = L⁻¹ * ∑ k ∈ 𝒝 d, phi v (τ - τg (k : ℤ)) * phi v (τ - τg (k : ℤ)) := by
        dsimp [W, τg]; congr 1; exact 𝒪 rfl fun k _ => by push_cast; rw [sq]
      simpa [hW', τg, h] using h1
    have hsum_t : Summable (fun k : ℤ => if 0 ≤ k ∧ k < (d : ℤ) then 0 else psiEnv L c (τ - τg k) * psiEnv L c (τ - τg k)) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs; exact le_rfl; exact mul_self_nonneg _)
        (fun k => by split_ifs; exact mul_self_nonneg _; exact le_rfl) hg.1
    have hsum_tfn : Summable (fun k : ℤ => tfn k τ) :=
      Summable.of_nonneg_of_le (fun k => by dsimp [tfn]; split_ifs; exact le_rfl; exact psiEnv_nonneg hL0 hc0 _)
        (fun k => by dsimp [tfn]; split_ifs; exact psiEnv_nonneg hL0 hc0 _; exact le_rfl) (summable_psiEnv_grid hL8 hc4 τ)
    calc |W τ - Phi v 0| ≤ L⁻¹ * ∑' k : ℤ, (if 0 ≤ k ∧ k < (d : ℤ) then 0 else psiEnv L c (τ - τg k) * psiEnv L c (τ - τg k)) := hdiff
      _ ≤ L⁻¹ * ∑' k : ℤ, L * tfn k τ := mul_le_mul_of_nonneg_left
          (hsum_t.tsum_le_tsum (fun k => by dsimp [tfn]; split_ifs; simp; exact mul_le_mul_of_nonneg_right (psiEnv_le_L hL8 hc4 _) (psiEnv_nonneg hL0 hc0 _))
            (hsum_tfn.mul_left L)) (by positivity)
      _ = ∑' k : ℤ, tfn k τ := by rw [tsum_mul_left, ← mul_assoc, inv_mul_cancel₀ hL0.ne', one_mul]
  have htail : |∫ τ in I₁, (W τ - Phi v 0) * mu τ| ≤ 600 * Cμ * c * L * ℓ ^ 2 := by
    calc |∫ τ in I₁, (W τ - Phi v 0) * mu τ|
        ≤ ∫ τ in I₁, |(W τ - Phi v 0) * mu τ| := abs_integral_le_integral_abs
      _ ≤ ∫ τ in I₁, (4 * Cμ * ℓ) * (∑' k : ℤ, tfn k τ) := by
          refine setIntegral_mono_on (((hW_cont.sub continuous_const).mul continuous_mu).abs.continuousOn.integrableOn_compact isCompact_Icc)
            (hts_int.const_mul _) measurableSet_Icc fun τ hτ => ?_
          have hmu_le : |mu τ| ≤ 4 * Cμ * ℓ := by
            have h1 : |τ| ≤ 3 * T := by rw [abs_of_pos (by linarith [hτ.1])]; linarith [hτ.2]
            have h2 := 𝒭 (by positivity : (0 : ℝ) < 1 + |τ|) (by linarith : 1 + |τ| ≤ 1 + 3 * T)
            calc |mu τ| ≤ Cμ * (1 + 𝒜 (1 + |τ|)) := hμ τ
              _ ≤ Cμ * (1 + 3 * ℓ) := by gcongr; linarith
              _ ≤ 4 * Cμ * ℓ := by nlinarith
          rw [abs_mul, mul_comm (4 * Cμ * ℓ)]
          exact mul_le_mul (hpt_W τ) hmu_le (abs_nonneg _)
            (tsum_nonneg fun k => by dsimp [tfn]; split_ifs; exact le_rfl; exact psiEnv_nonneg hL0 hc0 _)
      _ = (4 * Cμ * ℓ) * ∫ τ in I₁, ∑' k : ℤ, tfn k τ := integral_const_mul _ _
      _ ≤ (4 * Cμ * ℓ) * (18 * c * L * (1 + 𝒜 (c * L) + 𝒜 (L * T))) := mul_le_mul_of_nonneg_left hts_val (by positivity)
      _ ≤ 600 * Cμ * c * L * ℓ ^ 2 := by
          have hsum_log : 1 + 𝒜 (c * L) + 𝒜 (L * T) ≤ 7 * ℓ := by
            have := 𝒱 (by linarith : (0 : ℝ) < ℓ); linarith
          have h1 : 4 * Cμ * ℓ * (18 * c * L * (1 + 𝒜 (c * L) + 𝒜 (L * T))) ≤
              4 * Cμ * ℓ * (18 * c * L * (7 * ℓ)) := by gcongr
          nlinarith [show (0 : ℝ) ≤ Cμ * c * L * ℓ ^ 2 by positivity]
  rw [hsplit]
  have h1 : 1 ≤ Cμ * c * ℓ ^ 2 := by nlinarith [show (1 : ℝ) ≤ Cμ * c by nlinarith]
  exact (abs_add_le _ _).trans (by nlinarith [show (0 : ℝ) ≤ L by linarith])

lemma lem_trace_mu_ext {v : ℝ → ℝ} {L c T ℓ Cμ : ℝ} (hv : Adm v L c) (hCμ1 : 1 ≤ Cμ)
    (hμ : ∀ τ : ℝ, |mu τ| ≤ Cμ * (1 + 𝒜 (1 + |τ|)))
    (hT : max (2 * π * rexp 2) c ≤ T) (hℓ4 : 4 ≤ ℓ)
    (hlog3T : 𝒜 (1 + 3 * T) ≤ 3 * ℓ) (hlogLT : 𝒜 (L * T) ≤ 4 * ℓ)
    (hlogcL : 𝒜 (c * L) ≤ 2 * 𝒜 ℓ) :
    let h := 2 * π / L
    let d := ⌊L * T / (2 * π)⌋₊
    let W : ℝ → ℝ := fun τ => L⁻¹ * ∑ k ∈ 𝒝 d, phi v (τ - (T + (k : ℝ) * h)) ^ 2
    |∫ τ in (Icc T (2 * T))ᶜ, W τ * mu τ| ≤ 1000 * Cμ * c * L * ℓ ^ 2 := by
  intro h d W
  have hL8 := hv.hL8; have hc4 := hv.hc4
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hCμ : 0 < Cμ := by linarith
  have hT2 : 2 ≤ T := by
    have : 2 ≤ 2 * π * rexp 2 := by nlinarith [pi_gt_three, 𝒹 (2 : ℝ)]
    linarith [le_max_left (2 * π * rexp 2) c]
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hcT : c ≤ T := le_trans (le_max_right _ _) hT
  have hh : 0 < h := by positivity
  let I₁ : Set ℝ := Icc T (2 * T)
  let J3 : Set ℝ := Icc (-2 * T) (3 * T)
  let τg : ℕ → ℝ := fun k => T + (k : ℝ) * h
  have hd_le : (d : ℝ) * h ≤ T := by
    calc (d : ℝ) * h ≤ (L * T / (2 * π)) * (2 * π / L) := mul_le_mul_of_nonneg_right (𝒵 (by positivity)) hh.le
      _ = T := by field_simp [hL0.ne', pi_ne_zero]
  have hτ_in : ∀ k ∈ 𝒝 d, τg k ∈ I₁ := fun k hk => by
    have hkd : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast (𝒯.mp hk).le
    exact ⟨by dsimp [τg]; nlinarith, by dsimp [τg]; nlinarith⟩
  have hterm_int : ∀ k ∈ 𝒝 d, Integrable (fun τ : ℝ => phi v (τ - τg k) ^ 2 * mu τ) := fun k hk =>
    (((psiEnv_mul_mu_tail hL8 hc4 hCμ hμ hT (hτ_in k hk)).1).const_mul L).mono'
      (((hv.continuous_phi.comp (continuous_id.sub continuous_const)).pow 2).mul continuous_mu).aestronglyMeasurable
      (Eventually.of_forall fun τ => by
        rw [𝒞, abs_mul, abs_of_nonneg (sq_nonneg _), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [sq, ← abs_mul_abs_self]
        exact mul_le_mul ((hv.phi_le _).trans (psiEnv_le_L hL8 hc4 _)) (hv.phi_le _) (abs_nonneg _) hL0.le)
  have hsplit : ∫ τ in I₁ᶜ, W τ * mu τ = L⁻¹ * ∑ k ∈ 𝒝 d, ∫ τ in I₁ᶜ, phi v (τ - τg k) ^ 2 * mu τ := by
    have heq : (fun τ : ℝ => W τ * mu τ) = fun τ => L⁻¹ * ∑ k ∈ 𝒝 d, phi v (τ - τg k) ^ 2 * mu τ := by
      ext τ; dsimp [W, τg]; rw [mul_assoc, 𝓨]
    rw [heq, integral_const_mul, integral_finsetSum _ fun k hk => (hterm_int k hk).integrableOn]
  rw [hsplit, abs_mul, abs_of_pos (inv_pos.mpr hL0)]
  have hlogT : 𝒜 T ≤ 3 * ℓ := (𝒭 hT0 (by linarith)).trans hlog3T
  have hk_bd : ∀ k ∈ 𝒝 d,
      |∫ τ in I₁ᶜ, phi v (τ - τg k) ^ 2 * mu τ| ≤
        L * ((4 * Cμ * ℓ) * ((∫ r in Ioi ((k : ℝ) * h), psiEnv L c r) +
          ∫ r in Ioi (((d - k : ℕ) : ℝ) * h), psiEnv L c r) + Cμ * (2 * c * (4 + 𝒜 T) / T)) := fun k hk => by
    have hkd : k < d := 𝒯.mp hk
    have hpm := psiEnv_mul_mu_tail hL8 hc4 hCμ hμ hT (hτ_in k hk)
    have h1 : |∫ τ in I₁ᶜ, phi v (τ - τg k) ^ 2 * mu τ| ≤ L * ∫ τ in I₁ᶜ, psiEnv L c (τ - τg k) * |mu τ| := by
      calc |∫ τ in I₁ᶜ, phi v (τ - τg k) ^ 2 * mu τ|
          ≤ ∫ τ in I₁ᶜ, |phi v (τ - τg k) ^ 2 * mu τ| := abs_integral_le_integral_abs
        _ ≤ ∫ τ in I₁ᶜ, L * (psiEnv L c (τ - τg k) * |mu τ|) := by
            refine setIntegral_mono_on (hterm_int k hk).abs.integrableOn (hpm.1.const_mul L).integrableOn measurableSet_Icc.compl fun τ _ => ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            rw [sq, ← abs_mul_abs_self]
            exact mul_le_mul ((hv.phi_le _).trans (psiEnv_le_L hL8 hc4 _)) (hv.phi_le _) (abs_nonneg _) hL0.le
        _ = L * ∫ τ in I₁ᶜ, psiEnv L c (τ - τg k) * |mu τ| := integral_const_mul _ _
    have h2 : ∫ τ in I₁ᶜ, psiEnv L c (τ - τg k) * |mu τ| =
        (∫ τ in I₁ᶜ ∩ J3, psiEnv L c (τ - τg k) * |mu τ|) + ∫ τ in I₁ᶜ ∩ J3ᶜ, psiEnv L c (τ - τg k) * |mu τ| := by
      rw [← setIntegral_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
        (measurableSet_Icc.compl.inter measurableSet_Icc.compl) hpm.1.integrableOn hpm.1.integrableOn, inter_union_compl]
    have hfar : ∫ τ in I₁ᶜ ∩ J3ᶜ, psiEnv L c (τ - τg k) * |mu τ| ≤ Cμ * (2 * c * (4 + 𝒜 T) / T) :=
      (setIntegral_mono_set hpm.1.integrableOn
        (Eventually.of_forall fun _ => mul_nonneg (psiEnv_nonneg hL0 hc0 _) (abs_nonneg _))
        (Eventually.of_forall inter_subset_right)).trans hpm.2
    have hpsi_sh := (integrable_psiEnv hL8 hc4).comp_sub_right (τg k)
    have hnear : ∫ τ in I₁ᶜ ∩ J3, psiEnv L c (τ - τg k) * |mu τ| ≤
        (4 * Cμ * ℓ) * ((∫ r in Ioi ((k : ℝ) * h), psiEnv L c r) + ∫ r in Ioi (((d - k : ℕ) : ℝ) * h), psiEnv L c r) := by
      have hle1 : ∫ τ in I₁ᶜ ∩ J3, psiEnv L c (τ - τg k) * |mu τ| ≤ (4 * Cμ * ℓ) * ∫ τ in I₁ᶜ, psiEnv L c (τ - τg k) := by
        calc ∫ τ in I₁ᶜ ∩ J3, psiEnv L c (τ - τg k) * |mu τ|
            ≤ ∫ τ in I₁ᶜ ∩ J3, (4 * Cμ * ℓ) * psiEnv L c (τ - τg k) := by
              refine setIntegral_mono_on hpm.1.integrableOn (hpsi_sh.const_mul _).integrableOn
                (measurableSet_Icc.compl.inter measurableSet_Icc) fun τ hτ => ?_
              have hmu_le : |mu τ| ≤ 4 * Cμ * ℓ := by
                have h1' : |τ| ≤ 3 * T := abs_le.mpr ⟨by linarith [hτ.2.1], hτ.2.2⟩
                have h2' := 𝒭 (by positivity : (0 : ℝ) < 1 + |τ|) (by linarith : 1 + |τ| ≤ 1 + 3 * T)
                calc |mu τ| ≤ Cμ * (1 + 𝒜 (1 + |τ|)) := hμ τ
                  _ ≤ Cμ * (1 + 3 * ℓ) := by gcongr; linarith
                  _ ≤ 4 * Cμ * ℓ := by nlinarith
              rw [mul_comm (4 * Cμ * ℓ)]
              exact mul_le_mul_of_nonneg_left hmu_le (psiEnv_nonneg hL0 hc0 _)
          _ = (4 * Cμ * ℓ) * ∫ τ in I₁ᶜ ∩ J3, psiEnv L c (τ - τg k) := integral_const_mul _ _
          _ ≤ (4 * Cμ * ℓ) * ∫ τ in I₁ᶜ, psiEnv L c (τ - τg k) :=
              mul_le_mul_of_nonneg_left (setIntegral_mono_set hpsi_sh.integrableOn
                (Eventually.of_forall fun _ => psiEnv_nonneg hL0 hc0 _) (Eventually.of_forall inter_subset_left)) (by positivity)
      have hleft : ∫ τ in Iio T, psiEnv L c (τ - τg k) = ∫ r in Ioi ((k : ℝ) * h), psiEnv L c r := by
        rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
        have h0 := integral_sub_left_eq_self ((Ioi ((k : ℝ) * h)).indicator (psiEnv L c)) volume (τg k)
        rw [← h0]; refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        simp only [𝒲, mem_Iio, mem_Ioi]
        have h1' : τ < T ↔ (k : ℝ) * h < τg k - τ := by dsimp [τg]; constructor <;> intro <;> linarith
        by_cases hc : τ < T
        · rw [if_pos hc, if_pos (h1'.mp hc), ← psiEnv_even, neg_sub]
        · rw [if_neg hc, if_neg (fun h' => hc (h1'.mpr h'))]
      have hright : ∫ τ in Ioi (2 * T), psiEnv L c (τ - τg k) ≤ ∫ r in Ioi (((d - k : ℕ) : ℝ) * h), psiEnv L c r := by
        have hsh : ∫ τ in Ioi (2 * T), psiEnv L c (τ - τg k) = ∫ r in Ioi (2 * T - τg k), psiEnv L c r := by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
          have h0 := integral_sub_right_eq_self (μ := volume) ((Ioi (2 * T - τg k)).indicator (psiEnv L c)) (τg k)
          rw [← h0]; refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
          simp only [𝒲, mem_Ioi]; by_cases hc : 2 * T < τ
          · rw [if_pos hc, if_pos (by linarith)]
          · rw [if_neg hc, if_neg (by linarith)]
        rw [hsh]
        refine setIntegral_mono_set (integrable_psiEnv hL8 hc4).integrableOn
          (Eventually.of_forall fun _ => psiEnv_nonneg hL0 hc0 _)
          (Eventually.of_forall (Ioi_subset_Ioi (by rw [𝓾 hkd.le]; dsimp [τg]; nlinarith)))
      have hI1c_eq : I₁ᶜ = Iio T ∪ Ioi (2 * T) := by
        ext τ; simp only [I₁, mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
      have hsum_I1c : ∫ τ in I₁ᶜ, psiEnv L c (τ - τg k) ≤
          (∫ r in Ioi ((k : ℝ) * h), psiEnv L c r) + ∫ r in Ioi (((d - k : ℕ) : ℝ) * h), psiEnv L c r := by
        rw [hI1c_eq, setIntegral_union (by rw [𝓐]; intro r h1 h2; simp at h1 h2; linarith)
          measurableSet_Ioi hpsi_sh.integrableOn hpsi_sh.integrableOn, hleft]; linarith
      exact hle1.trans (mul_le_mul_of_nonneg_left hsum_I1c (by positivity))
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hL0.le)
  have hfin_sum : ∑ m ∈ 𝒝 (d + 1), ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r ≤
      8 * c * L * (1 + 𝒜 (c * L) + 𝒜 (L * T)) := by
    have h0 := sum_psiEnv_Ioi_fin_le hL8 hc4 hT1
    have h1 := mul_le_mul_of_nonneg_left h0 hL0.le
    rw [← mul_assoc, mul_inv_cancel₀ hL0.ne', one_mul] at h1
    exact h1.trans_eq (by ring)
  have hsum1 : ∑ k ∈ 𝒝 d, ∫ r in Ioi ((k : ℝ) * h), psiEnv L c r ≤
      ∑ m ∈ 𝒝 (d + 1), ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r := 𝒤 (𝔦 (𝔖 d))
      fun _ _ _ => setIntegral_nonneg measurableSet_Ioi fun _ _ => psiEnv_nonneg hL0 hc0 _
  have hsum2 : ∑ k ∈ 𝒝 d, ∫ r in Ioi (((d - k : ℕ) : ℝ) * h), psiEnv L c r ≤
      ∑ m ∈ 𝒝 (d + 1), ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r := by
    have hinj : Set.InjOn (fun k : ℕ => d - k) (𝒝 d) := fun a ha b hb hab => by
      simp only [𝔨, mem_Iio] at ha hb; dsimp only at hab; omega
    have hmap : ∑ k ∈ 𝒝 d, ∫ r in Ioi (((d - k : ℕ) : ℝ) * h), psiEnv L c r =
        ∑ m ∈ (𝒝 d).image (fun k => d - k), ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r :=
      (𝒿 (f := fun m : ℕ => ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r) hinj).symm
    rw [hmap]
    exact 𝒤
      (fun m hm => by obtain ⟨k, hk, rfl⟩ := 𝓆.mp hm; simp only [𝒯] at hk ⊢; omega)
      fun _ _ _ => setIntegral_nonneg measurableSet_Ioi fun _ _ => psiEnv_nonneg hL0 hc0 _
  have hsum_log : 1 + 𝒜 (c * L) + 𝒜 (L * T) ≤ 7 * ℓ := by
    have := 𝒱 (by linarith : (0 : ℝ) < ℓ); linarith
  have hlogT_nn : 0 ≤ 𝒜 T := 𝒥 hT1
  calc L⁻¹ * |∑ k ∈ 𝒝 d, ∫ τ in I₁ᶜ, phi v (τ - τg k) ^ 2 * mu τ|
      ≤ L⁻¹ * ∑ k ∈ 𝒝 d, |∫ τ in I₁ᶜ, phi v (τ - τg k) ^ 2 * mu τ| :=
        mul_le_mul_of_nonneg_left (𝒴 _ _) (by positivity)
    _ ≤ L⁻¹ * ∑ k ∈ 𝒝 d, (L * ((4 * Cμ * ℓ) * ((∫ r in Ioi ((k : ℝ) * h), psiEnv L c r) +
          ∫ r in Ioi (((d - k : ℕ) : ℝ) * h), psiEnv L c r) + Cμ * (2 * c * (4 + 𝒜 T) / T))) :=
        mul_le_mul_of_nonneg_left (𝒩 hk_bd) (by positivity)
    _ = (4 * Cμ * ℓ) * ((∑ k ∈ 𝒝 d, ∫ r in Ioi ((k : ℝ) * h), psiEnv L c r) +
          ∑ k ∈ 𝒝 d, ∫ r in Ioi (((d - k : ℕ) : ℝ) * h), psiEnv L c r) +
          (d : ℝ) * (Cμ * (2 * c * (4 + 𝒜 T) / T)) := by
        rw [← 𝒰, ← mul_assoc, inv_mul_cancel₀ hL0.ne', one_mul, 𝒾,
          ← 𝒰, 𝒾, 𝓴, 𝔈, nsmul_eq_mul]
    _ ≤ (4 * Cμ * ℓ) * (2 * (8 * c * L * (1 + 𝒜 (c * L) + 𝒜 (L * T)))) +
          (L * T / (2 * π)) * (Cμ * (2 * c * (4 + 3 * ℓ) / T)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) ?_
        have hd1 : (d : ℝ) ≤ L * T / (2 * π) := 𝒵 (by positivity)
        have h2 : Cμ * (2 * c * (4 + 𝒜 T) / T) ≤ Cμ * (2 * c * (4 + 3 * ℓ) / T) := by gcongr
        exact mul_le_mul hd1 h2 (by positivity) (by positivity)
    _ ≤ (4 * Cμ * ℓ) * (2 * (8 * c * L * (7 * ℓ))) + (L * c * Cμ * (4 + 3 * ℓ) / π) := by
        have h1 : (L * T / (2 * π)) * (Cμ * (2 * c * (4 + 3 * ℓ) / T)) = L * c * Cμ * (4 + 3 * ℓ) / π := by
          field_simp [hT0.ne', pi_ne_zero]
        rw [h1]; gcongr
    _ ≤ 1000 * Cμ * c * L * ℓ ^ 2 := by
        have hpi : L * c * Cμ * (4 + 3 * ℓ) / π ≤ L * c * Cμ * (4 + 3 * ℓ) :=
          div_le_self (by positivity) (by linarith [pi_gt_three])
        nlinarith [show (0 : ℝ) ≤ Cμ * c * L * ℓ by positivity, show (0 : ℝ) ≤ Cμ * c * L * ℓ ^ 2 by positivity]

lemma lem_trace_mu {v : ℝ → ℝ} {L c T ℓ Cμ : ℝ} (hv : Adm v L c) (hCμ1 : 1 ≤ Cμ)
    (hμ : ∀ τ : ℝ, |mu τ| ≤ Cμ * (1 + 𝒜 (1 + |τ|)))
    (hT : max (2 * π * rexp 2) c ≤ T) (hℓ4 : 4 ≤ ℓ)
    (hlog3T : 𝒜 (1 + 3 * T) ≤ 3 * ℓ) (hlogLT : 𝒜 (L * T) ≤ 4 * ℓ)
    (hlogcL : 𝒜 (c * L) ≤ 2 * 𝒜 ℓ) :
    let h := 2 * π / L
    let d := ⌊L * T / (2 * π)⌋₊
    |L⁻¹ * (∑ k ∈ 𝒝 d, ∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * mu τ) -
      L⁻¹ * (∫ u : ℝ, v u ^ 2) * L * (T / (2 * π) * (𝒜 (T / (2 * π)) + 2 * 𝒜 2 - 1))| ≤
      1700 * Cμ * c * L * ℓ ^ 2 := by
  intro h d
  have hL0 : 0 < L := by linarith [hv.hL8]
  have hT0 : 0 < T := by linarith [hv.hc4, le_max_right (2 * π * rexp 2) c]
  have hCμ : 0 < Cμ := by linarith
  let W : ℝ → ℝ := fun τ => L⁻¹ * ∑ k ∈ 𝒝 d, phi v (τ - (T + (k : ℝ) * h)) ^ 2
  have hd_le : (d : ℝ) * h ≤ T := by
    calc (d : ℝ) * h ≤ (L * T / (2 * π)) * (2 * π / L) := mul_le_mul_of_nonneg_right (𝒵 (by positivity)) (by positivity)
      _ = T := by field_simp [hL0.ne', pi_ne_zero]
  have hterm_int : ∀ k ∈ 𝒝 d, Integrable (fun τ : ℝ => phi v (τ - (T + (k : ℝ) * h)) ^ 2 * mu τ) := fun k hk => by
    have hkd : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast (𝒯.mp hk).le
    have hτk : T + (k : ℝ) * h ∈ Icc T (2 * T) := ⟨by nlinarith [show (0 : ℝ) ≤ h by positivity], by nlinarith [show (0 : ℝ) ≤ h by positivity]⟩
    exact (((psiEnv_mul_mu_tail hv.hL8 hv.hc4 hCμ hμ hT hτk).1).const_mul L).mono'
      (((hv.continuous_phi.comp (continuous_id.sub continuous_const)).pow 2).mul continuous_mu).aestronglyMeasurable
      (Eventually.of_forall fun τ => by
        rw [𝒞, abs_mul, abs_of_nonneg (sq_nonneg _), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [sq, ← abs_mul_abs_self]
        exact mul_le_mul ((hv.phi_le _).trans (psiEnv_le_L hv.hL8 hv.hc4 _)) (hv.phi_le _) (abs_nonneg _) hL0.le)
  have hW_int : Integrable (fun τ : ℝ => W τ * mu τ) := by
    have heq : (fun τ : ℝ => W τ * mu τ) = fun τ => L⁻¹ * ∑ k ∈ 𝒝 d, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * mu τ := by
      ext τ; dsimp [W]; rw [mul_assoc, 𝓨]
    rw [heq]; exact (integrable_finsetSum _ hterm_int).const_mul L⁻¹
  have hW_eq : L⁻¹ * (∑ k ∈ 𝒝 d, ∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * mu τ) =
      ∫ τ : ℝ, W τ * mu τ := by
    rw [← integral_finsetSum _ hterm_int, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun τ => by dsimp [W]; rw [mul_assoc, 𝓨])
  have hPhi0 : L⁻¹ * (∫ u : ℝ, v u ^ 2) * L = Phi v 0 := by
    rw [hv.Phi_zero, mul_comm L⁻¹, mul_assoc, inv_mul_cancel₀ hL0.ne', mul_one]
  rw [hW_eq, hPhi0, ← integral_add_compl measurableSet_Icc hW_int]
  have hrearr : ((∫ τ in Icc T (2 * T), W τ * mu τ) + ∫ τ in (Icc T (2 * T))ᶜ, W τ * mu τ) -
      Phi v 0 * (T / (2 * π) * (𝒜 (T / (2 * π)) + 2 * 𝒜 2 - 1)) =
      ((∫ τ in Icc T (2 * T), W τ * mu τ) - Phi v 0 * (T / (2 * π) * (𝒜 (T / (2 * π)) + 2 * 𝒜 2 - 1))) +
      ∫ τ in (Icc T (2 * T))ᶜ, W τ * mu τ := by ring
  rw [hrearr]
  have h1 := lem_trace_mu_int hv hCμ1 hμ hT hℓ4 hlog3T hlogLT hlogcL
  have h2 := lem_trace_mu_ext hv hCμ1 hμ hT hℓ4 hlog3T hlogLT hlogcL
  exact (abs_add_le _ _).trans (by linarith)

lemma lem_bilin_Pi_aux {v : ℝ → ℝ} {L c T M₁ M₂ : ℝ} (hv : Adm v L c)
    (hT : 0 < T) (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    {f₁ f₂ : ℝ → ℝ} (hf1 : Continuous f₁) (hf2 : Continuous f₂)
    (hb1 : ∀ q ∈ Icc T (2 * T), |f₁ q| ≤ M₁) (hb2 : ∀ q ∈ Icc T (2 * T), |f₂ q| ≤ M₂) :
    |∫ q : ℝ × ℝ in Icc T (2 * T) ×ˢ Icc T (2 * T), Phi v (q.1 - q.2) ^ 2 * f₁ q.1 * f₂ q.2| ≤
      8 * L * T * M₁ * M₂ := by
  let I₁ : Set ℝ := Icc T (2 * T)
  let I : Set (ℝ × ℝ) := I₁ ×ˢ I₁
  have hPhi2_int := hv.integrable_Phi_sq
  have hint : IntegrableOn (fun q : ℝ × ℝ => Phi v (q.1 - q.2) ^ 2 * f₁ q.1 * f₂ q.2) I :=
    ((((hv.continuous_Phi.comp (continuous_fst.sub continuous_snd)).pow 2).mul (hf1.comp continuous_fst)).mul
      (hf2.comp continuous_snd)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint_Phi : IntegrableOn (fun q : ℝ × ℝ => Phi v (q.1 - q.2) ^ 2) I :=
    ((hv.continuous_Phi.comp (continuous_fst.sub continuous_snd)).pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hPhi2_le : ∫ r : ℝ, Phi v r ^ 2 ≤ 8 * L :=
    (integral_mono hPhi2_int (integrable_psiEnv_sq hv.hL8 hv.hc4) fun r => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv.Phi_le r) 2).trans (int_psiEnv_sq_le hv.hL8 hv.hc4)
  have hPhi_prod : Integrable (fun q : ℝ × ℝ => Phi v (q.1 - q.2) ^ 2)
      ((volume.restrict I₁).prod (volume.restrict I₁)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_Phi
  have hI_Phi : ∫ q in I, Phi v (q.1 - q.2) ^ 2 ≤ 8 * L * T := by
    dsimp only [I]
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hint_Phi)]
    calc ∫ q₁ in I₁, ∫ q₂ in I₁, Phi v (q₁ - q₂) ^ 2
        ≤ ∫ _q₁ in I₁, (8 * L : ℝ) := by
          refine setIntegral_mono_on hPhi_prod.integral_prod_left
            (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc fun q₁ _ => ?_
          have h1 := setIntegral_le_integral (hPhi2_int.comp_sub_left q₁) (s := I₁) (Eventually.of_forall fun _ => sq_nonneg _)
          rw [integral_sub_left_eq_self (fun r => Phi v r ^ 2) volume q₁] at h1
          exact h1.trans hPhi2_le
      _ = 8 * L * T := by rw [setIntegral_const, smul_eq_mul, 𝓀 (by linarith)]; ring
  calc |∫ q in I, Phi v (q.1 - q.2) ^ 2 * f₁ q.1 * f₂ q.2|
      ≤ ∫ q in I, |Phi v (q.1 - q.2) ^ 2 * f₁ q.1 * f₂ q.2| := abs_integral_le_integral_abs
    _ ≤ ∫ q in I, (M₁ * M₂) * Phi v (q.1 - q.2) ^ 2 := by
        refine setIntegral_mono_on hint.abs (hint_Phi.const_mul _) (measurableSet_Icc.prod measurableSet_Icc) fun q hq => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), mul_assoc, mul_comm (M₁ * M₂)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hb1 q.1 hq.1) (hb2 q.2 hq.2) (abs_nonneg _) hM1) (sq_nonneg _)
    _ = (M₁ * M₂) * ∫ q in I, Phi v (q.1 - q.2) ^ 2 := integral_const_mul _ _
    _ ≤ (M₁ * M₂) * (8 * L * T) := mul_le_mul_of_nonneg_left hI_Phi (mul_nonneg hM1 hM2)
    _ = 8 * L * T * M₁ * M₂ := by ring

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
      have hvol : volume (Ioc 0 T ∩ Iio r) = 𝓍 (min T r) :=
        le_antisymm ((measure_mono h2).trans_eq (by rw [𝔰, sub_zero]))
          ((by rw [𝔯, sub_zero] : 𝓍 (min T r) = volume (Ioo 0 (min T r))).trans_le (measure_mono h1))
      rw [Measure.real, hvol, 𝔙 (le_min hT.le hr.le)]
    have hinner_eq : ∀ r : ℝ, 0 < r → ∫ u in Ioc 0 T, ‖F (u, r)‖ = min T r * psiEnv L c r ^ 2 := fun r hr => by
      have heq : ∫ u in Ioc 0 T, ‖F (u, r)‖ = ∫ u in Ioc 0 T ∩ Iio r, psiEnv L c r ^ 2 := by
        rw [← setIntegral_indicator measurableSet_Iio]
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
        dsimp [F, 𝒲, E]; by_cases h1 : u < r <;> simp [h1, mem_Iio, abs_of_nonneg (sq_nonneg (psiEnv L c r))]
      rw [heq, setIntegral_const, smul_eq_mul, hvol_eq r hr]
    have hF_int : Integrable F ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioi 0))) := by
      rw [integrable_prod_iff' hF_meas]
      refine ⟨Eventually.of_forall fun r => ?_, ?_⟩
      · have hFr : (fun u : ℝ => F (u, r)) = (Iio r).indicator (fun _ => psiEnv L c r ^ 2) := by
          ext u; simp [F, E, 𝒲, mem_Iio]
        rw [hFr]
        exact ((integrableOn_const (C := psiEnv L c r ^ 2) (hs := isCompact_Icc.measure_lt_top.ne)).mono_set Ioc_subset_Icc_self).indicator measurableSet_Iio
      · have hmin_int : IntegrableOn (fun r : ℝ => min T r * psiEnv L c r ^ 2) (Ioi 0) :=
          hr_psi2.integrableOn.mono'
            ((continuous_const.min continuous_id).mul ((continuous_psiEnv hL8 hc4).pow 2)).aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
              rw [𝒞, abs_of_nonneg (mul_nonneg (le_min hT.le hr.le) (sq_nonneg _)), abs_of_pos hr]
              exact mul_le_mul_of_nonneg_right (min_le_right T r) (sq_nonneg _))
        exact hmin_int.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => (hinner_eq r hr).symm)
    have hsw := integral_integral_swap (f := fun u r => F (u, r)) hF_int
    have hlhs : ∫ u in Ioc 0 T, ∫ r in Ioi u, psiEnv L c r ^ 2 = ∫ u in Ioc 0 T, ∫ r in Ioi 0, F (u, r) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only [F, E, 𝒲, mem_Ioi, 𝓄]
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
            · simp [F, E, h1, 𝒞]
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
    rw [hset, setIntegral_union (by rw [𝓐]; intro r h1 h2; simp at h1 h2; linarith)
      measurableSet_Ioi (hpsi2.comp_sub_right q₂).integrableOn (hpsi2.comp_sub_right q₂).integrableOn]
    congr 1
    · rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
      rw [← integral_sub_left_eq_self ((Ioi (q₂ - T)).indicator (fun r => psiEnv L c r ^ 2)) volume q₂]
      refine integral_congr_ae (Eventually.of_forall fun q₁ => ?_)
      simp only [𝒲, mem_Iio, mem_Ioi]; by_cases hc : q₁ < T
      · rw [if_pos hc, if_pos (by linarith), ← psiEnv_even, neg_sub]
      · rw [if_neg hc, if_neg (by linarith)]
    · rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      rw [← integral_sub_right_eq_self ((Ioi (2 * T - q₂)).indicator (fun r => psiEnv L c r ^ 2)) q₂]
      refine integral_congr_ae (Eventually.of_forall fun q₁ => ?_)
      simp only [𝒲, mem_Ioi]; by_cases hc : 2 * T < q₁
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

lemma lem_bilin_diag_replace {v : ℝ → ℝ} {L c T ℓ Cμ M : ℝ} (hv : Adm v L c) (hCμ1 : 1 ≤ Cμ)
    (hμ : ∀ τ : ℝ, |mu τ| ≤ Cμ * (1 + 𝒜 (1 + |τ|)))
    (hT4 : 4 ≤ T) (hℓ4 : 4 ≤ ℓ) (hlog3T : 𝒜 (1 + 3 * T) ≤ 3 * ℓ)
    (hlogcL : 𝒜 (c * L) ≤ 2 * 𝒜 ℓ) (hlogℓ : 1 ≤ 𝒜 ℓ)
    (hM : 0 ≤ M) {g : ℝ → ℝ} (hg : Continuous g) (hgb : ∀ q ∈ Icc T (2 * T), |g q| ≤ M) :
    |(∫ q : ℝ × ℝ in Icc T (2 * T) ×ˢ Icc T (2 * T), Phi v (q.1 - q.2) ^ 2 * mu q.1 * g q.2) -
      (2 * π * ∫ u : ℝ, v u ^ 4) * ∫ q₂ in T..(2 * T), mu q₂ * g q₂| ≤
      M * (40 * L + 300 * Cμ * ℓ * 𝒜 ℓ) := by
  have hCμ : 0 < Cμ := by linarith
  have hL8 := hv.hL8; have hc4 := hv.hc4
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by linarith
  let I₁ : Set ℝ := Icc T (2 * T)
  let I : Set (ℝ × ℝ) := I₁ ×ˢ I₁
  have hpsi2 := integrable_psiEnv_sq hL8 hc4
  have hr_psi2 := integrable_abs_mul_psiEnv_sq hL8 hc4
  have hPhi2_int := hv.integrable_Phi_sq
  have hI_int1 : IntegrableOn (fun q : ℝ × ℝ => Phi v (q.1 - q.2) ^ 2 * mu q.1 * g q.2) I :=
    ((((hv.continuous_Phi.comp (continuous_fst.sub continuous_snd)).pow 2).mul (continuous_mu.comp continuous_fst)).mul
      (hg.comp continuous_snd)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hI_int2 : IntegrableOn (fun q : ℝ × ℝ => Phi v (q.1 - q.2) ^ 2 * mu q.2 * g q.2) I :=
    ((((hv.continuous_Phi.comp (continuous_fst.sub continuous_snd)).pow 2).mul (continuous_mu.comp continuous_snd)).mul
      (hg.comp continuous_snd)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hstep1 : |(∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.1 * g q.2) -
      ∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.2 * g q.2| ≤ 40 * M * (L + 𝒜 ℓ) := by
    rw [← integral_sub hI_int1 hI_int2]
    have hsub_eq : EqOn (fun q : ℝ × ℝ => Phi v (q.1 - q.2) ^ 2 * mu q.1 * g q.2 - Phi v (q.1 - q.2) ^ 2 * mu q.2 * g q.2)
        (fun q => Phi v (q.1 - q.2) ^ 2 * (mu q.1 - mu q.2) * g q.2) I := fun _ _ => by ring
    rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hsub_eq]
    have hint_w : IntegrableOn (fun q : ℝ × ℝ => (|q.1 - q.2| + 12) * psiEnv L c (q.1 - q.2) ^ 2) I :=
      (((continuous_fst.sub continuous_snd).abs.add continuous_const).mul
        (((continuous_psiEnv hL8 hc4).comp (continuous_fst.sub continuous_snd)).pow 2)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have h1 : |∫ q in I, Phi v (q.1 - q.2) ^ 2 * (mu q.1 - mu q.2) * g q.2| ≤
        (M / (π * T)) * ∫ q in I, (|q.1 - q.2| + 12) * psiEnv L c (q.1 - q.2) ^ 2 := by
      rw [← integral_const_mul]
      calc _ ≤ ∫ q in I, |Phi v (q.1 - q.2) ^ 2 * (mu q.1 - mu q.2) * g q.2| := abs_integral_le_integral_abs
        _ ≤ _ := by
            refine setIntegral_mono_on ((hI_int1.sub hI_int2).congr_fun hsub_eq (measurableSet_Icc.prod measurableSet_Icc)).abs
              (hint_w.const_mul _) (measurableSet_Icc.prod measurableSet_Icc) fun q hq => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
            have hmu_d := abs_mu_sub_mu_le (τ₁ := q.1) (τ₂ := q.2) hT4 (by linarith [hq.1.1]) (by linarith [hq.2.1])
            have hP : Phi v (q.1 - q.2) ^ 2 ≤ psiEnv L c (q.1 - q.2) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv.Phi_le _) 2
            calc Phi v (q.1 - q.2) ^ 2 * |mu q.1 - mu q.2| * |g q.2|
                ≤ psiEnv L c (q.1 - q.2) ^ 2 * ((|q.1 - q.2| + 12) / (π * T)) * M :=
                  mul_le_mul (mul_le_mul hP hmu_d (abs_nonneg _) (sq_nonneg _)) (hgb q.2 hq.2) (abs_nonneg _) (by positivity)
              _ = (M / (π * T)) * ((|q.1 - q.2| + 12) * psiEnv L c (q.1 - q.2) ^ 2) := by ring
    have h2 : ∫ q in I, ((|q.1 - q.2| + 12) * psiEnv L c (q.1 - q.2) ^ 2) ≤ T * (120 * (L + 𝒜 ℓ)) := by
      have hw_prod : Integrable (fun q : ℝ × ℝ => (|q.1 - q.2| + 12) * psiEnv L c (q.1 - q.2) ^ 2)
          ((volume.restrict I₁).prod (volume.restrict I₁)) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_w
      dsimp only [I]
      rw [Measure.volume_eq_prod, setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hint_w)]
      calc ∫ q₁ in I₁, ∫ q₂ in I₁, (|q₁ - q₂| + 12) * psiEnv L c (q₁ - q₂) ^ 2
          ≤ ∫ _q₁ in I₁, (120 * (L + 𝒜 ℓ) : ℝ) := by
            refine setIntegral_mono_on hw_prod.integral_prod_left
              (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc fun q₁ _ => ?_
            have hadd : Integrable (fun r : ℝ => (|r| + 12) * psiEnv L c r ^ 2) := by
              have : (fun r : ℝ => (|r| + 12) * psiEnv L c r ^ 2) = fun r => |r| * psiEnv L c r ^ 2 + 12 * psiEnv L c r ^ 2 := by ext r; ring
              rw [this]; exact hr_psi2.add (hpsi2.const_mul 12)
            have hle := setIntegral_le_integral (hadd.comp_sub_left q₁) (s := I₁)
              (Eventually.of_forall fun _ => mul_nonneg (by positivity) (sq_nonneg _))
            rw [integral_sub_left_eq_self (fun r => (|r| + 12) * psiEnv L c r ^ 2) volume q₁] at hle
            have hval : ∫ r : ℝ, (|r| + 12) * psiEnv L c r ^ 2 ≤ 120 * (L + 𝒜 ℓ) := by
              have : (fun r : ℝ => (|r| + 12) * psiEnv L c r ^ 2) = fun r => |r| * psiEnv L c r ^ 2 + 12 * psiEnv L c r ^ 2 := by ext r; ring
              rw [this, integral_add hr_psi2 (hpsi2.const_mul 12), integral_const_mul]
              linarith [int_abs_mul_psiEnv_sq_le hL8 hc4, int_psiEnv_sq_le hL8 hc4]
            exact hle.trans hval
        _ = T * (120 * (L + 𝒜 ℓ)) := by rw [setIntegral_const, smul_eq_mul, 𝓀 (by linarith)]; ring
    calc _ ≤ (M / (π * T)) * (T * (120 * (L + 𝒜 ℓ))) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = M * (120 / π) * (L + 𝒜 ℓ) := by field_simp [hT0.ne', pi_ne_zero]
      _ ≤ 40 * M * (L + 𝒜 ℓ) := by
          have : 120 / π ≤ 40 := by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_three]
          nlinarith [show (0 : ℝ) ≤ M * (L + 𝒜 ℓ) by positivity]
  have hstep2 : |(∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.2 * g q.2) -
      (2 * π * ∫ u : ℝ, v u ^ 4) * ∫ q₂ in T..(2 * T), mu q₂ * g q₂| ≤ 256 * M * Cμ * ℓ * 𝒜 ℓ := by
    have hI2_prod : Integrable (fun q : ℝ × ℝ => Phi v (q.1 - q.2) ^ 2 * mu q.2 * g q.2)
        ((volume.restrict I₁).prod (volume.restrict I₁)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hI_int2
    have hsw : ∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.2 * g q.2 =
        ∫ q₂ in I₁, (∫ q₁ in I₁, Phi v (q₁ - q₂) ^ 2) * (mu q₂ * g q₂) := by
      dsimp only [I]
      rw [Measure.volume_eq_prod, setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hI_int2),
        integral_integral_swap (f := fun q₁ q₂ => Phi v (q₁ - q₂) ^ 2 * mu q₂ * g q₂) hI2_prod]
      refine setIntegral_congr_fun measurableSet_Icc fun q₂ _ => ?_
      rw [← integral_mul_const]; exact setIntegral_congr_fun measurableSet_Icc fun q₁ _ => by ring
    have hmain : (2 * π * ∫ u : ℝ, v u ^ 4) * ∫ q₂ in T..(2 * T), mu q₂ * g q₂ =
        ∫ q₂ in I₁, (∫ r : ℝ, Phi v r ^ 2) * (mu q₂ * g q₂) := by
      rw [hv.int_Phi_sq, intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc, integral_const_mul]
    rw [hsw, hmain]
    have hint_lhs : IntegrableOn (fun q₂ : ℝ => (∫ q₁ in I₁, Phi v (q₁ - q₂) ^ 2) * (mu q₂ * g q₂)) I₁ :=
      hI2_prod.integral_prod_right.congr (ae_restrict_of_forall_mem measurableSet_Icc fun q₂ _ => by
        dsimp only; rw [← integral_mul_const]; exact setIntegral_congr_fun measurableSet_Icc fun q₁ _ => by ring)
    have hint_rhs : IntegrableOn (fun q₂ : ℝ => (∫ r : ℝ, Phi v r ^ 2) * (mu q₂ * g q₂)) I₁ :=
      (continuous_const.mul (continuous_mu.mul hg)).continuousOn.integrableOn_compact isCompact_Icc
    rw [← integral_sub hint_lhs hint_rhs]
    have htail_q : ∀ q₂ : ℝ, (∫ q₁ in I₁, Phi v (q₁ - q₂) ^ 2) - (∫ r : ℝ, Phi v r ^ 2) =
        -(∫ q₁ in I₁ᶜ, Phi v (q₁ - q₂) ^ 2) := fun q₂ => by
      have h1 : ∫ r : ℝ, Phi v r ^ 2 = ∫ q₁ : ℝ, Phi v (q₁ - q₂) ^ 2 := (integral_sub_right_eq_self (fun r => Phi v r ^ 2) q₂).symm
      rw [h1, ← integral_add_compl measurableSet_Icc (hPhi2_int.comp_sub_right q₂)]; ring
    have htail_int : IntegrableOn (fun q₂ : ℝ => ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - q₂) ^ 2) I₁ := by
      have h1 : EqOn (fun q₂ : ℝ => ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - q₂) ^ 2)
          (fun q₂ => (∫ r in Ioi (q₂ - T), psiEnv L c r ^ 2) + ∫ r in Ioi (2 * T - q₂), psiEnv L c r ^ 2) I₁ := fun q₂ _ => by
        dsimp only
        have hset : I₁ᶜ = Iio T ∪ Ioi (2 * T) := by
          ext q₁; simp only [I₁, mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
        rw [hset, setIntegral_union (by rw [𝓐]; intro r h1 h2; simp at h1 h2; linarith)
          measurableSet_Ioi (hpsi2.comp_sub_right q₂).integrableOn (hpsi2.comp_sub_right q₂).integrableOn]
        congr 1
        · rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
          rw [← integral_sub_left_eq_self ((Ioi (q₂ - T)).indicator (fun r => psiEnv L c r ^ 2)) volume q₂]
          refine integral_congr_ae (Eventually.of_forall fun q₁ => ?_)
          simp only [𝒲, mem_Iio, mem_Ioi]; by_cases hc : q₁ < T
          · rw [if_pos hc, if_pos (by linarith), ← psiEnv_even, neg_sub]
          · rw [if_neg hc, if_neg (by linarith)]
        · rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
          rw [← integral_sub_right_eq_self ((Ioi (2 * T - q₂)).indicator (fun r => psiEnv L c r ^ 2)) q₂]
          refine integral_congr_ae (Eventually.of_forall fun q₁ => ?_)
          simp only [𝒲, mem_Ioi]; by_cases hc : 2 * T < q₁
          · rw [if_pos hc, if_pos (by linarith)]
          · rw [if_neg hc, if_neg (by linarith)]
      have hanti : AntitoneOn (fun q₂ : ℝ => ∫ r in Ioi (q₂ - T), psiEnv L c r ^ 2) I₁ :=
        fun a _ b _ hab => setIntegral_mono_set hpsi2.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall (Ioi_subset_Ioi (by linarith)))
      have hmono : MonotoneOn (fun q₂ : ℝ => ∫ r in Ioi (2 * T - q₂), psiEnv L c r ^ 2) I₁ :=
        fun a _ b _ hab => setIntegral_mono_set hpsi2.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall (Ioi_subset_Ioi (by linarith)))
      exact ((hanti.integrableOn_isCompact isCompact_Icc).add (hmono.integrableOn_isCompact isCompact_Icc)).congr
        (ae_restrict_of_forall_mem measurableSet_Icc fun q₂ hq₂ => (h1 hq₂).symm)
    calc _ ≤ ∫ q₂ in I₁, |((∫ q₁ in I₁, Phi v (q₁ - q₂) ^ 2) * (mu q₂ * g q₂) - (∫ r : ℝ, Phi v r ^ 2) * (mu q₂ * g q₂))| :=
            abs_integral_le_integral_abs
      _ ≤ ∫ q₂ in I₁, (4 * Cμ * ℓ * M) * ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - q₂) ^ 2 := by
          refine setIntegral_mono_on (hint_lhs.sub hint_rhs).abs (htail_int.const_mul _) measurableSet_Icc fun q₂ hq₂ => ?_
          have hmu_le : |mu q₂| ≤ 4 * Cμ * ℓ := by
            have h1 : |q₂| ≤ 3 * T := by rw [abs_of_pos (by linarith [hq₂.1])]; linarith [hq₂.2]
            have h2 := 𝒭 (by positivity : (0 : ℝ) < 1 + |q₂|) (by linarith : 1 + |q₂| ≤ 1 + 3 * T)
            calc |mu q₂| ≤ Cμ * (1 + 𝒜 (1 + |q₂|)) := hμ q₂
              _ ≤ Cμ * (1 + 3 * ℓ) := by gcongr; linarith
              _ ≤ 4 * Cμ * ℓ := by nlinarith
          rw [← sub_mul, htail_q q₂, abs_mul, abs_neg, abs_mul,
            abs_of_nonneg (setIntegral_nonneg measurableSet_Icc.compl fun _ _ => sq_nonneg _)]
          have h1 : ∫ q₁ in I₁ᶜ, Phi v (q₁ - q₂) ^ 2 ≤ ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - q₂) ^ 2 :=
            setIntegral_mono_on (hPhi2_int.comp_sub_right q₂).integrableOn (hpsi2.comp_sub_right q₂).integrableOn
              measurableSet_Icc.compl fun q₁ _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv.Phi_le _) 2
          rw [mul_comm (4 * Cμ * ℓ * M)]
          exact mul_le_mul h1 (mul_le_mul hmu_le (hgb q₂ hq₂) (abs_nonneg _) (by positivity))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (setIntegral_nonneg measurableSet_Icc.compl fun _ _ => sq_nonneg _)
      _ = (4 * Cμ * ℓ * M) * ∫ q₂ in I₁, ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - q₂) ^ 2 := integral_const_mul _ _
      _ ≤ (4 * Cμ * ℓ * M) * (32 + 16 * 𝒜 (c * L)) := mul_le_mul_of_nonneg_left (lem_bilin_tail_int hL8 hc4 hT0) (by positivity)
      _ ≤ 256 * M * Cμ * ℓ * 𝒜 ℓ := by
          have : 32 + 16 * 𝒜 (c * L) ≤ 64 * 𝒜 ℓ := by linarith
          nlinarith [show (0 : ℝ) ≤ Cμ * ℓ * M by positivity]
  have heq : (∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.1 * g q.2) -
      (2 * π * ∫ u : ℝ, v u ^ 4) * ∫ q₂ in T..(2 * T), mu q₂ * g q₂ =
      ((∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.1 * g q.2) - ∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.2 * g q.2) +
      ((∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.2 * g q.2) - (2 * π * ∫ u : ℝ, v u ^ 4) * ∫ q₂ in T..(2 * T), mu q₂ * g q₂) := by ring
  rw [heq]
  have htri := (abs_add_le _ _).trans (add_le_add hstep1 hstep2)
  have h1 : 40 * M * 𝒜 ℓ ≤ 40 * M * Cμ * ℓ * 𝒜 ℓ := by
    nlinarith [show (1 : ℝ) ≤ Cμ * ℓ by nlinarith, show (0 : ℝ) ≤ M * 𝒜 ℓ by positivity]
  have h2 : 40 * M * (L + 𝒜 ℓ) + 256 * M * Cμ * ℓ * 𝒜 ℓ ≤ M * (40 * L + 300 * Cμ * ℓ * 𝒜 ℓ) := by
    have : 0 ≤ M * Cμ * ℓ * 𝒜 ℓ := by positivity
    linarith
  exact htri.trans h2

lemma lem_int_mu_PX_le {T X ℓ : ℝ} (hT : 2 * π * rexp 4 ≤ T) (hX : 1 ≤ X)
    (hℓ : ℓ = 𝒜 (T / (2 * π))) :
    |∫ τ in T..(2 * T), mu τ * PX X τ| ≤ 12 * ℓ * √X := by
  have hT2 : 2 ≤ T := by nlinarith [pi_gt_three, 𝒹 (4 : ℝ)]
  have hT0 : 0 < T := by linarith
  have hℓ4 : 4 ≤ ℓ := by
    rw [hℓ, 𝓣 (by positivity)]; exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  let f : ℝ → ℝ := fun τ => 𝒜 (τ / (2 * π)) / (2 * π)
  have hfc : ContinuousOn f (uIcc T (2 * T)) :=
    ((continuousOn_id.div_const _).log fun τ hτ => by
      rw [uIcc_of_le (by linarith)] at hτ; exact div_ne_zero (show 0 < τ by linarith [hτ.1]).ne' (by positivity)).div_const _
  have hdiff : |∫ τ in T..(2 * T), (mu τ - f τ) * PX X τ| ≤ 6 * √X := by
    calc |∫ τ in T..(2 * T), (mu τ - f τ) * PX X τ|
        ≤ ∫ τ in T..(2 * T), |(mu τ - f τ) * PX X τ| := intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ _τ in T..(2 * T), (3 / (π * T) * (6 * √X)) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (((continuous_mu.continuousOn.sub hfc).mul (continuous_PX X).continuousOn).abs.intervalIntegrable)
            intervalIntegrable_const fun τ hτ => ?_
          have hτp : 0 < τ := by linarith [hτ.1]
          have h1 := abs_mu_sub_log_le (τ := τ) (by rw [abs_of_pos hτp]; linarith [hτ.1])
          rw [abs_of_pos hτp] at h1
          have h2 : |mu τ - f τ| ≤ 3 / (π * T) :=
            h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hτ.1 pi_pos.le))
          rw [abs_mul]; exact mul_le_mul h2 (abs_PX_le hX τ) (abs_nonneg _) (by positivity)
      _ = 18 * √X / π := by
          rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * T - T = T by ring]
          field_simp [hT0.ne', pi_ne_zero]; ring
      _ ≤ 6 * √X := by
          have : 18 / π ≤ 6 := by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_three]
          calc 18 * √X / π = (18 / π) * √X := by ring
            _ ≤ 6 * √X := mul_le_mul_of_nonneg_right this (sqrt_nonneg X)
  have hmain : |∫ τ in T..(2 * T), f τ * PX X τ| ≤ 6 * ℓ * √X := by
    have hfn : EqOn (fun τ : ℝ => f τ * PX X τ)
        (fun τ => -(1 / π) * ∑ n ∈ 𝒡 0 ⌊X⌋₊, (Λ n / √(n : ℝ)) * (f τ * 𝒧 (τ * 𝒜 n))) (uIcc T (2 * T)) := fun τ _ => by
      dsimp [PX]; rw [← mul_assoc, mul_comm (f τ) (-(1 / π)), mul_assoc, 𝒰]
      congr 1; exact 𝒪 rfl fun n _ => by ring
    have hint_n : ∀ n ∈ 𝒡 0 ⌊X⌋₊,
        IntervalIntegrable (fun τ : ℝ => (Λ n / √(n : ℝ)) * (f τ * 𝒧 (τ * 𝒜 n))) volume T (2 * T) := fun n _ =>
      ((continuousOn_const.mul (hfc.mul (𝓔.comp (continuous_id.mul continuous_const)).continuousOn)) :
        ContinuousOn (fun τ : ℝ => (Λ n / √(n : ℝ)) * (f τ * 𝒧 (τ * 𝒜 n))) (uIcc T (2 * T))).intervalIntegrable
    rw [intervalIntegral.integral_congr hfn, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint_n]
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
    have hibp : ∀ n ∈ 𝒡 0 ⌊X⌋₊,
        |(Λ n / √(n : ℝ)) * ∫ τ in T..(2 * T), f τ * 𝒧 (τ * 𝒜 n)| ≤ 3 * ℓ / (2 * π) * (1 / √(n : ℝ)) := fun n hn => by
      by_cases hn1 : n = 1
      · subst hn1; simp [𝓓]; positivity
      · have hn0 : 0 < n := (𝒬.mp hn).1
        have hlog_pos : 0 < 𝒜 n := 𝓳 (by exact_mod_cast (show 1 < n by omega))
        let y := 𝒜 n; let g₁ : ℝ → ℝ := fun τ => 𝒸 (τ * y) / y
        have hdu : ∀ τ ∈ Ioo (min T (2 * T)) (max T (2 * T)), HasDerivAt f (1 / (2 * π * τ)) τ := fun τ hτ => by
          have hτp : 0 < τ := by rw [min_eq_left (by linarith)] at hτ; linarith [hτ.1]
          have h3 := (((hasDerivAt_id τ).div_const (2 * π)).log (by positivity)).div_const (2 * π)
          exact h3.congr_deriv (by dsimp; field_simp [pi_ne_zero, hτp.ne'])
        have hdg : ∀ τ ∈ Ioo (min T (2 * T)) (max T (2 * T)), HasDerivAt g₁ (𝒧 (τ * y)) τ := fun τ _ => by
          have h3 := ((by simpa using (hasDerivAt_id τ).mul_const y : HasDerivAt (fun τ => τ * y) y τ).sin).div_const y
          exact h3.congr_deriv (by rw [mul_div_cancel_right₀ _ hlog_pos.ne'])
        have hgc : ContinuousOn g₁ (uIcc T (2 * T)) :=
          ((𝔅.comp (continuous_id.mul continuous_const)).div_const y).continuousOn
        have hdu_cont : ContinuousOn (fun τ : ℝ => 1 / (2 * π * τ)) (uIcc T (2 * T)) :=
          continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun τ hτ => by
            rw [uIcc_of_le (by linarith)] at hτ
            have hτp : 0 < τ := by linarith [hτ.1]
            exact mul_ne_zero (by positivity) hτp.ne'
        have hdu_int : IntervalIntegrable (fun τ : ℝ => 1 / (2 * π * τ)) volume T (2 * T) :=
          hdu_cont.intervalIntegrable
        have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hfc hgc hdu hdg hdu_int
          ((𝓔.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _)
        have hlog2 : 𝒜 2 ≤ 1 := by rw [𝓢 (by norm_num)]; linarith [𝒹 (1 : ℝ)]
        have hfT : |f T| = ℓ / (2 * π) := by dsimp [f]; rw [← hℓ, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
        have hf2T : |f (2 * T)| = (ℓ + 𝒜 2) / (2 * π) := by
          dsimp [f]; rw [show 2 * T / (2 * π) = 2 * (T / (2 * π)) by ring, 𝓈 (by norm_num) (by positivity),
            ← hℓ, add_comm, abs_of_nonneg (div_nonneg (by linarith [𝒥 (by norm_num : (1 : ℝ) ≤ 2)]) (by positivity))]
        have hg_bd : ∀ τ, |g₁ τ| ≤ 1 / y := fun τ => by
          dsimp [g₁]; rw [abs_div, abs_of_pos hlog_pos]; exact div_le_div_of_nonneg_right (𝓖 _) hlog_pos.le
        have hint_rem : |∫ τ in T..(2 * T), 1 / (2 * π * τ) * g₁ τ| ≤ 𝒜 2 / (2 * π * y) := by
          calc _ ≤ ∫ τ in T..(2 * T), |1 / (2 * π * τ) * g₁ τ| := intervalIntegral.abs_integral_le_integral_abs (by linarith)
            _ ≤ ∫ τ in T..(2 * T), (1 / (2 * π * y)) * τ⁻¹ := by
                refine intervalIntegral.integral_mono_on (by linarith) (hdu_cont.mul hgc).abs.intervalIntegrable
                  ((continuousOn_const.mul (continuousOn_inv₀.mono fun τ hτ => by
                    rw [uIcc_of_le (by linarith)] at hτ; exact (show 0 < τ by linarith [hτ.1]).ne')).intervalIntegrable) fun τ hτ => ?_
                have hτp : 0 < τ := by linarith [hτ.1]
                rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π * τ))]
                exact (mul_le_mul_of_nonneg_left (hg_bd τ) (by positivity)).trans_eq (by field_simp [pi_ne_zero, hτp.ne', hlog_pos.ne'])
            _ = 𝒜 2 / (2 * π * y) := by
                rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hT0 (by linarith), show 2 * T / T = 2 by field_simp [hT0.ne']]; ring
        have hI_bd : |∫ τ in T..(2 * T), f τ * 𝒧 (τ * y)| ≤ 3 * ℓ / (2 * π * y) := by
          rw [hparts]
          calc |f (2 * T) * g₁ (2 * T) - f T * g₁ T - ∫ x in T..(2 * T), 1 / (2 * π * x) * g₁ x|
              ≤ |f (2 * T) * g₁ (2 * T)| + |f T * g₁ T| + |∫ x in T..(2 * T), 1 / (2 * π * x) * g₁ x| :=
                (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
            _ ≤ ((ℓ + 𝒜 2) / (2 * π)) * (1 / y) + (ℓ / (2 * π)) * (1 / y) + 𝒜 2 / (2 * π * y) := by
                rw [abs_mul, abs_mul, hf2T, hfT]
                exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hg_bd (2 * T)) (by positivity))
                  (mul_le_mul_of_nonneg_left (hg_bd T) (by positivity))) hint_rem
            _ = (2 * ℓ + 2 * 𝒜 2) / (2 * π * y) := by field_simp [pi_ne_zero, hlog_pos.ne']; ring
            _ ≤ 3 * ℓ / (2 * π * y) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hΛnn : 0 ≤ Λ n := 𝒦
        rw [abs_mul, abs_of_nonneg (div_nonneg hΛnn (sqrt_nonneg _))]
        calc Λ n / √(n : ℝ) * |∫ τ in T..(2 * T), f τ * 𝒧 (τ * y)|
            ≤ Λ n / √(n : ℝ) * (3 * ℓ / (2 * π * y)) := mul_le_mul_of_nonneg_left hI_bd (div_nonneg hΛnn (sqrt_nonneg _))
          _ = (Λ n / y) * (3 * ℓ / (2 * π) * (1 / √(n : ℝ))) := by ring
          _ ≤ 1 * (3 * ℓ / (2 * π) * (1 / √(n : ℝ))) :=
              mul_le_mul_of_nonneg_right ((div_le_one hlog_pos).mpr 𝓘) (by positivity)
          _ = 3 * ℓ / (2 * π) * (1 / √(n : ℝ)) := one_mul _
    calc (1 / π) * |∑ n ∈ 𝒡 0 ⌊X⌋₊, ∫ τ in T..(2 * T), (Λ n / √(n : ℝ)) * (f τ * 𝒧 (τ * 𝒜 n))|
        ≤ (1 / π) * ∑ n ∈ 𝒡 0 ⌊X⌋₊, |(Λ n / √(n : ℝ)) * ∫ τ in T..(2 * T), f τ * 𝒧 (τ * 𝒜 n)| := by
          refine mul_le_mul_of_nonneg_left ((𝒴 _ _).trans_eq ?_) (by positivity)
          exact 𝒪 rfl fun n _ => by rw [intervalIntegral.integral_const_mul]
      _ ≤ (1 / π) * ∑ n ∈ 𝒡 0 ⌊X⌋₊, (3 * ℓ / (2 * π) * (1 / √(n : ℝ))) :=
          mul_le_mul_of_nonneg_left (𝒩 hibp) (by positivity)
      _ = (1 / π) * (3 * ℓ / (2 * π) * ∑ n ∈ 𝒡 0 ⌊X⌋₊, (1 / √(n : ℝ))) := by rw [← 𝒰]
      _ ≤ (1 / π) * (3 * ℓ / (2 * π) * (2 * √X)) := by
          gcongr; exact (sum_inv_sqrt_le _).trans (mul_le_mul_of_nonneg_left (𝔵 (𝒵 (by positivity))) (by norm_num))
      _ = (3 / π ^ 2) * ℓ * √X := by field_simp [pi_ne_zero]
      _ ≤ 6 * ℓ * √X := by
          have : 3 / π ^ 2 ≤ 6 := by rw [div_le_iff₀ (by positivity)]; nlinarith [pi_gt_three]
          nlinarith [show (0 : ℝ) ≤ ℓ * √X by positivity]
  have hsplit : ∫ τ in T..(2 * T), mu τ * PX X τ =
      (∫ τ in T..(2 * T), (mu τ - f τ) * PX X τ) + ∫ τ in T..(2 * T), f τ * PX X τ := by
    have hi1 : IntervalIntegrable (fun τ => (mu τ - f τ) * PX X τ) volume T (2 * T) :=
      ((continuous_mu.continuousOn.sub hfc).mul (continuous_PX X).continuousOn).intervalIntegrable
    have hi2 : IntervalIntegrable (fun τ => f τ * PX X τ) volume T (2 * T) :=
      (hfc.mul (continuous_PX X).continuousOn).intervalIntegrable
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun τ _ => by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by nlinarith [sqrt_nonneg X])

lemma lem_h2_trace {v : ℝ → ℝ} {lam L c T ℓ Cμ : ℝ} (hv : Adm v L c) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hL_def : L = lam * ℓ) (hCμ1 : 1 ≤ Cμ)
    (hμ : ∀ τ : ℝ, |mu τ| ≤ Cμ * (1 + 𝒜 (1 + |τ|)))
    (hT : max (2 * π * rexp 2) c ≤ T) (hℓ_def : ℓ = 𝒜 (T / (2 * π))) (hℓ4 : 4 ≤ ℓ)
    (hlog3T : 𝒜 (1 + 3 * T) ≤ 3 * ℓ) (hlogLT : 𝒜 (L * T) ≤ 4 * ℓ)
    (hlogcL : 𝒜 (c * L) ≤ 2 * 𝒜 ℓ) :
    let h := 2 * π / L
    let d := ⌊L * T / (2 * π)⌋₊
    |L⁻¹ * (∑ k ∈ 𝒝 d, ∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) * phi v (τ - (T + (k : ℝ) * h)) * nuX (rexp L) τ) -
      L⁻¹ * (∫ u : ℝ, v u ^ 2) * L * (T / (2 * π) * (ℓ + 2 * 𝒜 2 - 1))| ≤
      (14000 * Cμ * c / lam ^ 2) * (L * √(rexp L)) := by
  intro h d
  have hL0 : 0 < L := by linarith [hv.hL8]
  have hc0 : 0 < c := by linarith [hv.hc4]
  have hT0 : 0 < T := by linarith [le_max_right (2 * π * rexp 2) c]
  have hCμ : 0 < Cμ := by linarith
  let X := rexp L
  have hX1 : 1 ≤ X := 𝓦 hL0.le
  have hd_le : (d : ℝ) * h ≤ T := by
    calc (d : ℝ) * h ≤ (L * T / (2 * π)) * (2 * π / L) := mul_le_mul_of_nonneg_right (𝒵 (by positivity)) (by positivity)
      _ = T := by field_simp [hL0.ne', pi_ne_zero]
  have hnu_split : ∀ k ∈ 𝒝 d,
      ∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) * phi v (τ - (T + (k : ℝ) * h)) * nuX X τ =
        (∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * mu τ) +
        (∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * PiX X τ) +
        ∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * PX X τ := fun k hk => by
    let τk := T + (k : ℝ) * h
    have hkd : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast (𝒯.mp hk).le
    have hτk : τk ∈ Icc T (2 * T) := ⟨by dsimp [τk]; nlinarith [show (0 : ℝ) ≤ h by positivity],
      by dsimp [τk]; nlinarith [show (0 : ℝ) ≤ h by positivity]⟩
    have hphi2 := hv.integrable_phi_sq.comp_sub_right τk
    have hi_mu : Integrable (fun τ : ℝ => phi v (τ - τk) ^ 2 * mu τ) :=
      (((psiEnv_mul_mu_tail hv.hL8 hv.hc4 hCμ hμ hT hτk).1).const_mul L).mono'
        (((hv.continuous_phi.comp (continuous_id.sub continuous_const)).pow 2).mul continuous_mu).aestronglyMeasurable
        (Eventually.of_forall fun τ => by
          rw [𝒞, abs_mul, abs_of_nonneg (sq_nonneg _), ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [sq, ← abs_mul_abs_self]
          exact mul_le_mul ((hv.phi_le _).trans (psiEnv_le_L hv.hL8 hv.hc4 _)) (hv.phi_le _) (abs_nonneg _) hL0.le)
    have hi_Pi : Integrable (fun τ : ℝ => phi v (τ - τk) ^ 2 * PiX X τ) :=
      (hphi2.const_mul (4 * √X)).mono'
        (((hv.continuous_phi.comp (continuous_id.sub continuous_const)).pow 2).mul (continuous_PiX (by linarith))).aestronglyMeasurable
        (Eventually.of_forall fun τ => by
          rw [𝒞, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm (4 * √X)]
          exact mul_le_mul_of_nonneg_left ((abs_PiX_le hX1 τ).trans (div_le_self (by positivity) (le_max_left 1 |τ|))) (sq_nonneg _))
    have hi_P : Integrable (fun τ : ℝ => phi v (τ - τk) ^ 2 * PX X τ) :=
      (hphi2.const_mul (6 * √X)).mono'
        (((hv.continuous_phi.comp (continuous_id.sub continuous_const)).pow 2).mul (continuous_PX X)).aestronglyMeasurable
        (Eventually.of_forall fun τ => by
          rw [𝒞, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm (6 * √X)]
          exact mul_le_mul_of_nonneg_left (abs_PX_le hX1 τ) (sq_nonneg _))
    have heq : (fun τ : ℝ => phi v (τ - τk) * phi v (τ - τk) * nuX X τ) =
        fun τ => (phi v (τ - τk) ^ 2 * mu τ + phi v (τ - τk) ^ 2 * PiX X τ) + phi v (τ - τk) ^ 2 * PX X τ := by
      ext τ; dsimp [nuX]; ring
    have hi12 : Integrable (fun τ : ℝ => phi v (τ - τk) ^ 2 * mu τ + phi v (τ - τk) ^ 2 * PiX X τ) := hi_mu.add hi_Pi
    rw [heq, integral_add hi12 hi_P, integral_add hi_mu hi_Pi]
  rw [𝒪 rfl hnu_split, 𝒾, 𝒾, mul_add, mul_add]
  have hrearr : (L⁻¹ * ∑ k ∈ 𝒝 d, ∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * mu τ) +
      (L⁻¹ * ∑ k ∈ 𝒝 d, ∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * PiX X τ) +
      (L⁻¹ * ∑ k ∈ 𝒝 d, ∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * PX X τ) -
      L⁻¹ * (∫ u : ℝ, v u ^ 2) * L * (T / (2 * π) * (ℓ + 2 * 𝒜 2 - 1)) =
      ((L⁻¹ * ∑ k ∈ 𝒝 d, ∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * mu τ) -
        L⁻¹ * (∫ u : ℝ, v u ^ 2) * L * (T / (2 * π) * (𝒜 (T / (2 * π)) + 2 * 𝒜 2 - 1))) +
      (L⁻¹ * ∑ k ∈ 𝒝 d, ∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * PiX X τ) +
      (L⁻¹ * ∑ k ∈ 𝒝 d, ∫ τ : ℝ, phi v (τ - (T + (k : ℝ) * h)) ^ 2 * PX X τ) := by rw [hℓ_def]; ring
  rw [hrearr]
  have h1 := lem_trace_mu hv hCμ1 hμ hT hℓ4 hlog3T hlogLT hlogcL
  have h2 := lem_trace_Pi hv hT
  have h3 := lem_trace_P hv T d
  dsimp only at h1 h2 h3
  have hsqrtX_ge : L ^ 2 / 8 ≤ √X := by
    have ha : (L / 2) ^ 2 / 2 ≤ rexp (L / 2) := by
      have := 𝓊 (by positivity : (0 : ℝ) ≤ L / 2) 3
      simp [𝒶, 𝒼] at this; linarith
    dsimp [X]; rw [← 𝕂]; linarith
  have hℓ2_le : ℓ ^ 2 ≤ (8 / lam ^ 2) * √X := by
    have h1' : ℓ = L / lam := by rw [hL_def]; field_simp [hlam0.ne']
    rw [h1', div_pow]
    calc L ^ 2 / lam ^ 2 = (8 / lam ^ 2) * (L ^ 2 / 8) := by ring
      _ ≤ (8 / lam ^ 2) * √X := mul_le_mul_of_nonneg_left hsqrtX_ge (by positivity)
  have htri : ∀ a b e : ℝ, |a + b + e| ≤ |a| + |b| + |e| := fun a b e =>
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hb1 : 1700 * Cμ * c * L * ℓ ^ 2 ≤ (13600 * Cμ * c / lam ^ 2) * (L * √X) := by
    calc 1700 * Cμ * c * L * ℓ ^ 2 ≤ 1700 * Cμ * c * L * ((8 / lam ^ 2) * √X) :=
          mul_le_mul_of_nonneg_left hℓ2_le (by positivity)
      _ = (13600 * Cμ * c / lam ^ 2) * (L * √X) := by ring
  have h24_le : 24 * (L * √X) ≤ (400 * Cμ * c / lam ^ 2) * (L * √X) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hv.hc4, show lam ^ 2 ≤ 1 by nlinarith]
  have hcomb : (13600 * Cμ * c / lam ^ 2) * (L * √X) + (400 * Cμ * c / lam ^ 2) * (L * √X) =
      (14000 * Cμ * c / lam ^ 2) * (L * √X) := by ring
  exact (htri _ _ _).trans (by linarith)

lemma lem_h2_bilin {v : ℝ → ℝ} {L c T ℓ Cμ Cν : ℝ} (hv : Adm v L c) (hCμ1 : 1 ≤ Cμ) (hCν1 : 1 ≤ Cν)
    (hμ : ∀ τ : ℝ, |mu τ| ≤ Cμ * (1 + 𝒜 (1 + |τ|)))
    (hν : ∀ {X : ℝ}, 1 ≤ X → ∀ τ : ℝ, |nuX X τ| ≤ Cν * (1 + 𝒜 (1 + |τ|) + √X))
    (hT_exp4 : 2 * π * rexp 4 ≤ T) (hℓ_def : ℓ = 𝒜 (T / (2 * π))) (hℓ4 : 4 ≤ ℓ)
    (_hL_le_ℓ : L ≤ ℓ) (hlog3T : 𝒜 (1 + 3 * T) ≤ 3 * ℓ)
    (hlogcL : 𝒜 (c * L) ≤ 2 * 𝒜 ℓ) (hlogℓ : 1 ≤ 𝒜 ℓ) :
    let I := Set.Icc T (2 * T) ×ˢ Set.Icc T (2 * T)
    |(∫ q : ℝ × ℝ in I, Phi v (q.1 - q.2) ^ 2 * nuX (rexp L) q.1 * nuX (rexp L) q.2) -
      2 * π * (L⁻¹ * ∫ u : ℝ, v u ^ 4) * L * (∫ τ in T..(2 * T), mu τ ^ 2) -
      ∫ q : ℝ × ℝ in I, Phi v (q.1 - q.2) ^ 2 * PX (rexp L) q.1 * PX (rexp L) q.2| ≤
      (10000 * (Cμ + Cν) ^ 2) * (L * ℓ * 𝒜 ℓ * (ℓ ^ 2 + rexp L)) := by
  intro I
  have hL0 : 0 < L := by linarith [hv.hL8]
  have hCμ : 0 < Cμ := by linarith
  have hCν : 0 < Cν := by linarith
  have hT4 : 4 ≤ T := by nlinarith [pi_gt_three, 𝒹 (4 : ℝ)]
  have hT0 : 0 < T := by linarith
  let X := rexp L
  have hX1 : 1 ≤ X := 𝓦 hL0.le
  let I₁ : Set ℝ := Icc T (2 * T)
  have hcoeff : 2 * π * (L⁻¹ * ∫ u : ℝ, v u ^ 4) * L = 2 * π * ∫ u : ℝ, v u ^ 4 := by
    field_simp [hL0.ne']
  rw [hcoeff]
  have hint_prod : ∀ {f₁ f₂ : ℝ → ℝ}, Continuous f₁ → Continuous f₂ →
      IntegrableOn (fun q : ℝ × ℝ => Phi v (q.1 - q.2) ^ 2 * f₁ q.1 * f₂ q.2) I := fun hf1 hf2 =>
    ((((hv.continuous_Phi.comp (continuous_fst.sub continuous_snd)).pow 2).mul (hf1.comp continuous_fst)).mul
      (hf2.comp continuous_snd)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hsymm : ∫ q in I, Phi v (q.1 - q.2) ^ 2 * PX X q.1 * mu q.2 =
      ∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.1 * PX X q.2 := by
    have hI := hint_prod (continuous_PX X) continuous_mu
    have hI2 := hint_prod continuous_mu (continuous_PX X)
    have hI_prod : Integrable (fun q : ℝ × ℝ => Phi v (q.1 - q.2) ^ 2 * PX X q.1 * mu q.2)
        ((volume.restrict I₁).prod (volume.restrict I₁)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hI
    dsimp only [I]
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hI),
      integral_integral_swap (f := fun q₁ q₂ => Phi v (q₁ - q₂) ^ 2 * PX X q₁ * mu q₂) hI_prod,
      setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hI2)]
    refine setIntegral_congr_fun measurableSet_Icc fun q₂ _ => setIntegral_congr_fun measurableSet_Icc fun q₁ _ => ?_
    rw [← hv.Phi_even (q₁ - q₂), neg_sub]; ring
  have hsplit : ∫ q in I, Phi v (q.1 - q.2) ^ 2 * nuX X q.1 * nuX X q.2 =
      (∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.1 * mu q.2) +
      2 * (∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.1 * PX X q.2) +
      (∫ q in I, Phi v (q.1 - q.2) ^ 2 * PX X q.1 * PX X q.2) +
      (∫ q in I, Phi v (q.1 - q.2) ^ 2 * PiX X q.1 * nuX X q.2) +
      (∫ q in I, Phi v (q.1 - q.2) ^ 2 * (mu q.1 + PX X q.1) * PiX X q.2) := by
    have h1 := hint_prod continuous_mu continuous_mu
    have h2 := hint_prod continuous_mu (continuous_PX X)
    have h3 := hint_prod (continuous_PX X) continuous_mu
    have h4 := hint_prod (continuous_PX X) (continuous_PX X)
    have h5 := hint_prod (continuous_PiX (X := X) (by linarith)) (continuous_nuX (X := X) (by linarith))
    have h6 : IntegrableOn (fun q : ℝ × ℝ => Phi v (q.1 - q.2) ^ 2 * (mu q.1 + PX X q.1) * PiX X q.2) I :=
      hint_prod (continuous_mu.add (continuous_PX X)) (continuous_PiX (X := X) (by linarith))
    have heq : EqOn (fun q : ℝ × ℝ => Phi v (q.1 - q.2) ^ 2 * nuX X q.1 * nuX X q.2)
        (fun q => ((((Phi v (q.1 - q.2) ^ 2 * mu q.1 * mu q.2 + Phi v (q.1 - q.2) ^ 2 * mu q.1 * PX X q.2) +
          Phi v (q.1 - q.2) ^ 2 * PX X q.1 * mu q.2) + Phi v (q.1 - q.2) ^ 2 * PX X q.1 * PX X q.2) +
          Phi v (q.1 - q.2) ^ 2 * PiX X q.1 * nuX X q.2) +
          Phi v (q.1 - q.2) ^ 2 * (mu q.1 + PX X q.1) * PiX X q.2) I := fun q _ => by dsimp [nuX]; ring
    have h12 : IntegrableOn (fun q : ℝ × ℝ => Phi v (q.1 - q.2) ^ 2 * mu q.1 * mu q.2 + Phi v (q.1 - q.2) ^ 2 * mu q.1 * PX X q.2) I := h1.add h2
    have h123 : IntegrableOn (fun q : ℝ × ℝ => (Phi v (q.1 - q.2) ^ 2 * mu q.1 * mu q.2 + Phi v (q.1 - q.2) ^ 2 * mu q.1 * PX X q.2) + Phi v (q.1 - q.2) ^ 2 * PX X q.1 * mu q.2) I := h12.add h3
    have h1234 : IntegrableOn (fun q : ℝ × ℝ => ((Phi v (q.1 - q.2) ^ 2 * mu q.1 * mu q.2 + Phi v (q.1 - q.2) ^ 2 * mu q.1 * PX X q.2) + Phi v (q.1 - q.2) ^ 2 * PX X q.1 * mu q.2) + Phi v (q.1 - q.2) ^ 2 * PX X q.1 * PX X q.2) I := h123.add h4
    have h12345 : IntegrableOn (fun q : ℝ × ℝ => (((Phi v (q.1 - q.2) ^ 2 * mu q.1 * mu q.2 + Phi v (q.1 - q.2) ^ 2 * mu q.1 * PX X q.2) + Phi v (q.1 - q.2) ^ 2 * PX X q.1 * mu q.2) + Phi v (q.1 - q.2) ^ 2 * PX X q.1 * PX X q.2) + Phi v (q.1 - q.2) ^ 2 * PiX X q.1 * nuX X q.2) I := h1234.add h5
    rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) heq,
      integral_add h12345 h6, integral_add h1234 h5, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2, hsymm]; ring
  have hmu_I1 : ∀ q ∈ I₁, |mu q| ≤ 4 * Cμ * ℓ := fun q hq => by
    have h1 : |q| ≤ 3 * T := by rw [abs_of_pos (by linarith [hq.1])]; linarith [hq.2]
    have h2 := 𝒭 (by positivity : (0 : ℝ) < 1 + |q|) (by linarith : 1 + |q| ≤ 1 + 3 * T)
    calc |mu q| ≤ Cμ * (1 + 𝒜 (1 + |q|)) := hμ q
      _ ≤ Cμ * (1 + 3 * ℓ) := by gcongr; linarith
      _ ≤ 4 * Cμ * ℓ := by nlinarith
  have hP_I1 : ∀ q ∈ I₁, |PX X q| ≤ 6 * √X := fun q _ => abs_PX_le hX1 q
  have hPi_I1 : ∀ q ∈ I₁, |PiX X q| ≤ 4 * √X / T := fun q hq =>
    (abs_PiX_le hX1 q).trans (div_le_div_of_nonneg_left (by positivity) hT0
      (le_trans (by rw [abs_of_pos (by linarith [hq.1])]; exact hq.1) (le_max_right 1 |q|)))
  have hnu_I1 : ∀ q ∈ I₁, |nuX X q| ≤ 4 * Cν * (ℓ + √X) := fun q hq => by
    have h1 : |q| ≤ 3 * T := by rw [abs_of_pos (by linarith [hq.1])]; linarith [hq.2]
    have h2 := 𝒭 (by positivity : (0 : ℝ) < 1 + |q|) (by linarith : 1 + |q| ≤ 1 + 3 * T)
    calc |nuX X q| ≤ Cν * (1 + 𝒜 (1 + |q|) + √X) := hν hX1 q
      _ ≤ Cν * (1 + 3 * ℓ + √X) := by gcongr; linarith
      _ ≤ 4 * Cν * (ℓ + √X) := by nlinarith [sqrt_nonneg X]
  have hmuP_I1 : ∀ q ∈ I₁, |mu q + PX X q| ≤ 6 * Cμ * (ℓ + √X) := fun q hq =>
    (abs_add_le _ _).trans (by nlinarith [hmu_I1 q hq, hP_I1 q hq, sqrt_nonneg X])
  have hb_mumu : |(∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.1 * mu q.2) -
      (2 * π * ∫ u : ℝ, v u ^ 4) * ∫ τ in T..(2 * T), mu τ ^ 2| ≤
      (4 * Cμ * ℓ) * (40 * L + 300 * Cμ * ℓ * 𝒜 ℓ) := by
    have h := lem_bilin_diag_replace hv hCμ1 hμ hT4 hℓ4 hlog3T hlogcL hlogℓ (by positivity) continuous_mu hmu_I1
    simpa only [sq] using h
  have hv4 : ∫ u : ℝ, v u ^ 4 ≤ L := by
    have h0 : ∫ u : ℝ, v u ^ 4 = ∫ u in Icc (-L / 2) (L / 2), v u ^ 4 := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [𝒲, mem_Icc]; split_ifs with hu
      · rfl
      · rw [not_and_or] at hu; push Not at hu
        have hge : L / 2 ≤ |u| := by
          rcases hu with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        simp [hv.supp u hge]
    rw [h0]
    calc ∫ u in Icc (-L / 2) (L / 2), v u ^ 4
        ≤ ∫ _u in Icc (-L / 2) (L / 2), (1 : ℝ) :=
          setIntegral_mono_on ((hv.smooth.continuous.pow 4).continuousOn.integrableOn_compact isCompact_Icc)
            (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc fun u _ => by
              have h1 : v u ^ 2 ≤ 1 := by nlinarith [hv.nonneg u, hv.le_one u]
              nlinarith [sq_nonneg (v u)]
      _ = L := by rw [setIntegral_const, smul_eq_mul, mul_one, 𝓀 (by linarith)]; ring
  have hb_muP : |∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.1 * PX X q.2| ≤
      (6 * √X) * (40 * L + 300 * Cμ * ℓ * 𝒜 ℓ) + 2 * π * L * (12 * ℓ * √X) := by
    have h1 := lem_bilin_diag_replace hv hCμ1 hμ hT4 hℓ4 hlog3T hlogcL hlogℓ (by positivity) (continuous_PX X) hP_I1
    have h2 := lem_int_mu_PX_le hT_exp4 hX1 hℓ_def
    have h3 : |(2 * π * ∫ u : ℝ, v u ^ 4) * ∫ τ in T..(2 * T), mu τ * PX X τ| ≤ 2 * π * L * (12 * ℓ * √X) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun u => by positivity))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hv4 (by positivity)) h2 (abs_nonneg _) (by positivity)
    have htri := abs_add_le ((∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.1 * PX X q.2) -
      (2 * π * ∫ u : ℝ, v u ^ 4) * ∫ τ in T..(2 * T), mu τ * PX X τ)
      ((2 * π * ∫ u : ℝ, v u ^ 4) * ∫ τ in T..(2 * T), mu τ * PX X τ)
    rw [sub_add_cancel] at htri; linarith
  have hb_Pi1 : |∫ q in I, Phi v (q.1 - q.2) ^ 2 * PiX X q.1 * nuX X q.2| ≤
      128 * Cν * L * √X * (ℓ + √X) :=
    (lem_bilin_Pi_aux hv hT0 (by positivity) (by positivity)
      (continuous_PiX (X := X) (by linarith)) (continuous_nuX (X := X) (by linarith)) hPi_I1 hnu_I1).trans_eq
      (by field_simp [hT0.ne']; ring)
  have hb_Pi2 : |∫ q in I, Phi v (q.1 - q.2) ^ 2 * (mu q.1 + PX X q.1) * PiX X q.2| ≤
      192 * Cμ * L * √X * (ℓ + √X) :=
    (lem_bilin_Pi_aux hv hT0 (by positivity) (by positivity)
      (continuous_mu.add (continuous_PX X)) (continuous_PiX (X := X) (by linarith)) hmuP_I1 hPi_I1).trans_eq
      (by field_simp [hT0.ne']; ring)
  have hrearr : (∫ q in I, Phi v (q.1 - q.2) ^ 2 * nuX X q.1 * nuX X q.2) -
      2 * π * (∫ u : ℝ, v u ^ 4) * (∫ τ in T..(2 * T), mu τ ^ 2) -
      (∫ q in I, Phi v (q.1 - q.2) ^ 2 * PX X q.1 * PX X q.2) =
      ((∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.1 * mu q.2) -
        (2 * π * ∫ u : ℝ, v u ^ 4) * ∫ τ in T..(2 * T), mu τ ^ 2) +
      2 * (∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.1 * PX X q.2) +
      (∫ q in I, Phi v (q.1 - q.2) ^ 2 * PiX X q.1 * nuX X q.2) +
      (∫ q in I, Phi v (q.1 - q.2) ^ 2 * (mu q.1 + PX X q.1) * PiX X q.2) := by linarith [hsplit]
  rw [hrearr]
  have htri4 : ∀ a b e f : ℝ, |a + b + e + f| ≤ |a| + |b| + |e| + |f| := fun a b e f =>
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  let E : ℝ := L * ℓ * 𝒜 ℓ * (ℓ ^ 2 + X)
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  have hsqX : √X * √X = X := mul_self_sqrt (by positivity)
  have hsqX_le : √X * ℓ ≤ ℓ ^ 2 + X := by nlinarith only [sq_nonneg (ℓ - √X), hsqX]
  have hsqX_le2 : √X ≤ ℓ ^ 2 + X := by nlinarith only [sq_nonneg (1 - √X), hsqX, hℓ4]
  have hC1 : Cμ ≤ (Cμ + Cν) ^ 2 := by nlinarith only [hCμ1, hCν1]
  have hC2 : Cμ ^ 2 ≤ (Cμ + Cν) ^ 2 := by nlinarith only [hCμ1, hCν1]
  have hC3 : Cμ + Cν ≤ (Cμ + Cν) ^ 2 := by nlinarith only [hCμ1, hCν1]
  have hC4 : 1 ≤ (Cμ + Cν) ^ 2 := by nlinarith only [hCμ1, hCν1]
  have hE1 : L * ℓ ≤ E := by
    dsimp [E]; have h1 : 1 ≤ 𝒜 ℓ * (ℓ ^ 2 + X) := by nlinarith only [hℓ4, hlogℓ, hX1]
    calc L * ℓ = L * ℓ * 1 := (mul_one _).symm
      _ ≤ L * ℓ * (𝒜 ℓ * (ℓ ^ 2 + X)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = L * ℓ * 𝒜 ℓ * (ℓ ^ 2 + X) := by ring
  have hE2 : ℓ ^ 2 * 𝒜 ℓ ≤ E := by
    dsimp [E]; have h1 : ℓ ^ 2 ≤ ℓ * (ℓ ^ 2 + X) := by nlinarith only [hℓ4, hX1]
    have h2 : ℓ * (ℓ ^ 2 + X) ≤ L * ℓ * (ℓ ^ 2 + X) := by
      calc ℓ * (ℓ ^ 2 + X) = 1 * (ℓ * (ℓ ^ 2 + X)) := (one_mul _).symm
        _ ≤ L * (ℓ * (ℓ ^ 2 + X)) := mul_le_mul_of_nonneg_right (by linarith only [hv.hL8]) (by positivity)
        _ = L * ℓ * (ℓ ^ 2 + X) := by ring
    calc ℓ ^ 2 * 𝒜 ℓ ≤ (L * ℓ * (ℓ ^ 2 + X)) * 𝒜 ℓ := mul_le_mul_of_nonneg_right (h1.trans h2) (by linarith)
      _ = L * ℓ * 𝒜 ℓ * (ℓ ^ 2 + X) := by ring
  have ht1 : 4 * Cμ * ℓ * (40 * L + 300 * Cμ * ℓ * 𝒜 ℓ) ≤ 1400 * (Cμ + Cν) ^ 2 * E := by
    have ha : 160 * Cμ * (L * ℓ) ≤ 160 * (Cμ + Cν) ^ 2 * E := by gcongr
    have hb : 1200 * Cμ ^ 2 * (ℓ ^ 2 * 𝒜 ℓ) ≤ 1200 * (Cμ + Cν) ^ 2 * E := by gcongr
    have h1 : 4 * Cμ * ℓ * (40 * L + 300 * Cμ * ℓ * 𝒜 ℓ) = 160 * Cμ * (L * ℓ) + 1200 * Cμ ^ 2 * (ℓ ^ 2 * 𝒜 ℓ) := by ring
    linarith only [ha, hb, h1, mul_nonneg (by positivity : (0 : ℝ) ≤ (Cμ + Cν) ^ 2) hE_nn]
  have ht2 : 2 * (6 * √X * (40 * L + 300 * Cμ * ℓ * 𝒜 ℓ) + 2 * π * L * (12 * ℓ * √X)) ≤ 5000 * (Cμ + Cν) ^ 2 * E := by
    have h1 : L * √X ≤ E := by
      dsimp [E]; have ha : 1 ≤ ℓ * 𝒜 ℓ := by nlinarith only [hℓ4, hlogℓ]
      calc L * √X ≤ L * (ℓ ^ 2 + X) := mul_le_mul_of_nonneg_left hsqX_le2 hL0.le
        _ = L * 1 * (ℓ ^ 2 + X) := by ring
        _ ≤ L * (ℓ * 𝒜 ℓ) * (ℓ ^ 2 + X) := by gcongr
        _ = L * ℓ * 𝒜 ℓ * (ℓ ^ 2 + X) := by ring
    have h2 : √X * ℓ * 𝒜 ℓ ≤ E := by
      dsimp [E]
      calc √X * ℓ * 𝒜 ℓ ≤ (ℓ ^ 2 + X) * 𝒜 ℓ := mul_le_mul_of_nonneg_right hsqX_le (by linarith only [hlogℓ])
        _ = 1 * 𝒜 ℓ * (ℓ ^ 2 + X) := by ring
        _ ≤ (L * ℓ) * 𝒜 ℓ * (ℓ ^ 2 + X) := by gcongr; nlinarith only [hv.hL8, hℓ4]
    have h3 : L * (ℓ * √X) ≤ E := by
      dsimp [E]
      calc L * (ℓ * √X) ≤ L * (ℓ ^ 2 + X) := mul_le_mul_of_nonneg_left (by linarith only [hsqX_le]) hL0.le
        _ = L * 1 * (ℓ ^ 2 + X) := by ring
        _ ≤ L * (ℓ * 𝒜 ℓ) * (ℓ ^ 2 + X) := by gcongr; nlinarith only [hℓ4, hlogℓ]
        _ = L * ℓ * 𝒜 ℓ * (ℓ ^ 2 + X) := by ring
    have ha : 480 * (L * √X) ≤ 480 * (Cμ + Cν) ^ 2 * E := by
      calc 480 * (L * √X) ≤ 480 * 1 * E := by linarith only [h1]
        _ ≤ 480 * (Cμ + Cν) ^ 2 * E := by gcongr
    have hb : 3600 * Cμ * (√X * ℓ * 𝒜 ℓ) ≤ 3600 * (Cμ + Cν) ^ 2 * E := by gcongr
    have hc : 48 * π * (L * (ℓ * √X)) ≤ 168 * (Cμ + Cν) ^ 2 * E := by
      have h48 : 48 * π ≤ 168 := by linarith only [pi_lt_d2]
      calc 48 * π * (L * (ℓ * √X)) ≤ 168 * E := mul_le_mul h48 h3 (by positivity) (by norm_num)
        _ = 168 * 1 * E := by ring
        _ ≤ 168 * (Cμ + Cν) ^ 2 * E := by gcongr
    have hexp : 2 * (6 * √X * (40 * L + 300 * Cμ * ℓ * 𝒜 ℓ) + 2 * π * L * (12 * ℓ * √X)) =
        480 * (L * √X) + 3600 * Cμ * (√X * ℓ * 𝒜 ℓ) + 48 * π * (L * (ℓ * √X)) := by ring
    linarith only [ha, hb, hc, hexp, mul_nonneg (by positivity : (0 : ℝ) ≤ (Cμ + Cν) ^ 2) hE_nn]
  have ht3 : 128 * Cν * L * √X * (ℓ + √X) + 192 * Cμ * L * √X * (ℓ + √X) ≤ 640 * (Cμ + Cν) ^ 2 * E := by
    have h1 : L * (√X * (ℓ + √X)) ≤ 2 * E := by
      dsimp [E]
      have ha : √X * (ℓ + √X) ≤ 2 * (ℓ ^ 2 + X) := by
        calc √X * (ℓ + √X) = √X * ℓ + √X * √X := by ring
          _ = √X * ℓ + X := by rw [hsqX]
          _ ≤ (ℓ ^ 2 + X) + X := add_le_add hsqX_le le_rfl
          _ ≤ 2 * (ℓ ^ 2 + X) := by nlinarith only [hℓ4]
      have hb : 1 ≤ ℓ * 𝒜 ℓ := by nlinarith only [hℓ4, hlogℓ]
      calc L * (√X * (ℓ + √X)) ≤ L * (2 * (ℓ ^ 2 + X)) := mul_le_mul_of_nonneg_left ha hL0.le
        _ = 2 * (L * 1 * (ℓ ^ 2 + X)) := by ring
        _ ≤ 2 * (L * (ℓ * 𝒜 ℓ) * (ℓ ^ 2 + X)) := by gcongr
        _ = 2 * (L * ℓ * 𝒜 ℓ * (ℓ ^ 2 + X)) := by ring
    have hexp : 128 * Cν * L * √X * (ℓ + √X) + 192 * Cμ * L * √X * (ℓ + √X) ≤
        192 * (Cμ + Cν) * (L * (√X * (ℓ + √X))) := by
      have hdiff : 192 * (Cμ + Cν) * (L * (√X * (ℓ + √X))) - (128 * Cν * L * √X * (ℓ + √X) + 192 * Cμ * L * √X * (ℓ + √X)) =
          64 * Cν * L * √X * (ℓ + √X) := by ring
      have hnn : 0 ≤ 64 * Cν * L * √X * (ℓ + √X) := by positivity
      linarith only [hdiff, hnn]
    have h2 : 192 * (Cμ + Cν) * (L * (√X * (ℓ + √X))) ≤ 384 * (Cμ + Cν) ^ 2 * E := by
      calc 192 * (Cμ + Cν) * (L * (√X * (ℓ + √X))) ≤ 192 * (Cμ + Cν) ^ 2 * (2 * E) := by gcongr
        _ = 384 * (Cμ + Cν) ^ 2 * E := by ring
    linarith only [hexp, h2, mul_nonneg (by positivity : (0 : ℝ) ≤ (Cμ + Cν) ^ 2) hE_nn]
  have hsum_all := htri4 ((∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.1 * mu q.2) -
      (2 * π * ∫ u : ℝ, v u ^ 4) * ∫ τ in T..(2 * T), mu τ ^ 2)
    (2 * ∫ q in I, Phi v (q.1 - q.2) ^ 2 * mu q.1 * PX X q.2)
    (∫ q in I, Phi v (q.1 - q.2) ^ 2 * PiX X q.1 * nuX X q.2)
    (∫ q in I, Phi v (q.1 - q.2) ^ 2 * (mu q.1 + PX X q.1) * PiX X q.2)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsum_all
  have hE_eq : (10000 * (Cμ + Cν) ^ 2) * (L * ℓ * 𝒜 ℓ * (ℓ ^ 2 + rexp L)) = 10000 * (Cμ + Cν) ^ 2 * E := rfl
  rw [hE_eq]
  linarith only [hsum_all, hb_mumu, hb_muP, hb_Pi1, hb_Pi2, ht1, ht2, ht3,
    mul_nonneg (by positivity : (0 : ℝ) ≤ (Cμ + Cν) ^ 2) hE_nn]

theorem h2 :
    let μ : ℝ → ℝ := fun τ => 1 / (2 * π) * (𝔞 (1 / 4 + 𝓧 * τ / 2)).re - 𝒜 π / (2 * π)
    let P : ℝ → ℝ → ℝ := fun X τ => -(1 / π) * ∑ n ∈ 𝒡 0 ⌊X⌋₊, Λ n / √n * 𝒧 (τ * 𝒜 n)
    let ν : ℝ → ℝ → ℝ := fun X τ => μ τ + (1 / (2 * π * (1 / 4 + τ ^ 2)) + 1 / π * (((X : ℂ) ^ (1 / 2 + 𝓧 * τ) - 1) / (1 / 2 + 𝓧 * τ)).re) + P X τ
    ∀ lam c : ℝ, 0 < lam → lam ≤ 1 → ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ v : ℝ → ℝ,
      let ℓ := 𝒜 (T / (2 * π))
      let L := lam * ℓ
      (8 ≤ L ∧ 4 ≤ c ∧ (∀ u, v (-u) = v u) ∧ (∀ u, 0 ≤ v u) ∧ (∀ u, v u ≤ 1) ∧ ContDiff ℝ 2 v ∧ (∀ u, L / 2 ≤ |u| → v u = 0) ∧ ∫ u, |deriv v u| ≤ 2 ∧ ∫ u, |deriv (fun u => v u ^ 2) u| ≤ 2 ∧ ∫ u, |deriv (deriv v) u| ≤ c ∧ ∫ u, |deriv (deriv (fun u => v u ^ 2)) u| ≤ c) → 1 / 2 ≤ L⁻¹ * ∫ u : ℝ, v u ^ 4 →
      let φ : ℝ → ℝ := fun r => (∫ u : ℝ, (v u : ℂ) * 𝓻 (𝓧 * r * u)).re
      let Φ : ℝ → ℝ := fun r => (∫ u : ℝ, ((v u ^ 2 : ℝ) : ℂ) * 𝓻 (𝓧 * r * u)).re
      let I := Set.Icc T (2 * T) ×ˢ Set.Icc T (2 * T)
      |L⁻¹ * (∑ k ∈ 𝒝 ⌊L * T / (2 * π)⌋₊, ∫ τ : ℝ, φ (τ - (T + k * (2 * π / L))) * φ (τ - (T + k * (2 * π / L))) * ν (𝓜 L) τ) - L⁻¹ * (∫ u : ℝ, v u ^ 2) * L * (T / (2 * π) * (ℓ + 2 * 𝒜 2 - 1))| ≤ C * (L * √(𝓜 L)) ∧
      |(∫ q : ℝ × ℝ in I, Φ (q.1 - q.2) ^ 2 * ν (𝓜 L) q.1 * ν (𝓜 L) q.2) - 2 * π * (L⁻¹ * ∫ u : ℝ, v u ^ 4) * L * (∫ τ in T..(2 * T), μ τ ^ 2) - ∫ q : ℝ × ℝ in I, Φ (q.1 - q.2) ^ 2 * P (𝓜 L) q.1 * P (𝓜 L) q.2| ≤ C * (L * ℓ * 𝒜 ℓ * (ℓ ^ 2 + 𝓜 L)) := by
  intro μ P ν lam c hlam0 hlam1
  obtain ⟨Cμ₀, _, hμ_bd₀⟩ := exists_abs_mu_le
  obtain ⟨Cν₀, _, hν_bd₀⟩ := exists_abs_nuX_le
  let Cμ : ℝ := max Cμ₀ 1; let Cν : ℝ := max Cν₀ 1; let c' : ℝ := max c 4
  have hCμ1 : 1 ≤ Cμ := le_max_right _ _
  have hCν1 : 1 ≤ Cν := le_max_right _ _
  have hμ_bd : ∀ τ : ℝ, |mu τ| ≤ Cμ * (1 + 𝒜 (1 + |τ|)) := fun τ =>
    (hμ_bd₀ τ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [𝒥 (by linarith [abs_nonneg τ] : (1 : ℝ) ≤ 1 + |τ|)]))
  have hν_bd : ∀ {X : ℝ}, 1 ≤ X → ∀ τ : ℝ, |nuX X τ| ≤ Cν * (1 + 𝒜 (1 + |τ|) + √X) := fun {X} hX τ =>
    (hν_bd₀ hX τ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [𝒥 (by linarith [abs_nonneg τ] : (1 : ℝ) ≤ 1 + |τ|), sqrt_nonneg X]))
  let K : ℝ := 15000 * (Cμ + Cν) ^ 2 * c' / lam ^ 2
  refine ⟨K, by positivity, max (2 * π * rexp (max (8 / lam) (max 4 c'))) (c' + 1), fun T hT v hv' _ => ?_⟩
  let ℓ : ℝ := 𝒜 (T / (2 * π)); let L : ℝ := lam * ℓ
  have hv : Adm v L c := ⟨hv'.1, hv'.2.1, hv'.2.2.1, hv'.2.2.2.1, hv'.2.2.2.2.1, hv'.2.2.2.2.2.1,
    hv'.2.2.2.2.2.2.1, hv'.2.2.2.2.2.2.2.1, hv'.2.2.2.2.2.2.2.2.1, hv'.2.2.2.2.2.2.2.2.2.1, hv'.2.2.2.2.2.2.2.2.2.2⟩
  have hL0 : 0 < L := by linarith only [hv.hL8]
  have hc0 : 0 < c := by linarith only [hv.hc4]
  have hcc' : c = c' := (max_eq_left hv.hc4).symm
  have hT_exp : 2 * π * rexp (max (8 / lam) (max 4 c')) ≤ T := le_trans (le_max_left _ _) hT
  have hT_exp4 : 2 * π * rexp 4 ≤ T :=
    (mul_le_mul_of_nonneg_left (𝔎.mpr (le_trans (le_max_left 4 c') (le_max_right _ _))) (by positivity)).trans hT_exp
  have hT_c : max (2 * π * rexp 2) c ≤ T := max_le
    ((mul_le_mul_of_nonneg_left (𝔎.mpr (by norm_num : (2 : ℝ) ≤ 4)) (by positivity)).trans hT_exp4)
    (by linarith only [hT, hcc', le_max_right (2 * π * rexp (max (8 / lam) (max 4 c'))) (c' + 1)])
  have hT0 : 0 < T := by nlinarith only [hT_exp4, pi_gt_three, 𝒹 (4 : ℝ)]
  have hℓ_ge : max (8 / lam) (max 4 c') ≤ ℓ := by
    dsimp [ℓ]; rw [𝓣 (by positivity)]; exact (le_div_iff₀ (by positivity)).mpr (by linarith only [hT_exp])
  have hℓ4 : 4 ≤ ℓ := le_trans (le_trans (le_max_left 4 c') (le_max_right _ _)) hℓ_ge
  have hc_le_ℓ : c ≤ ℓ := by rw [hcc']; exact le_trans (le_trans (le_max_right 4 c') (le_max_right _ _)) hℓ_ge
  have hL_le_ℓ : L ≤ ℓ := by dsimp [L]; nlinarith only [hlam1, hℓ4]
  have hlogℓ : 1 ≤ 𝒜 ℓ := by rw [𝓣 (by linarith only [hℓ4])]; linarith only [hℓ4, 𝕁]
  have hq13 : 13 ≤ T / (2 * π) := by
    have he4 : 13 ≤ rexp 4 := by
      have := 𝓊 (by norm_num : (0 : ℝ) ≤ 4) 3
      simp [𝒶, 𝒼] at this; linarith
    rw [le_div_iff₀ (by positivity)]; nlinarith only [he4, hT_exp4, pi_gt_three]
  have hT_eq : T = 2 * π * (T / (2 * π)) := by field_simp [pi_ne_zero]
  have hpi : 2 * π ≤ 7 := by linarith only [pi_lt_d2]
  have hlog3T : 𝒜 (1 + 3 * T) ≤ 3 * ℓ := by
    have h1 : 1 + 3 * T ≤ (T / (2 * π)) ^ 3 := by nlinarith only [hq13, hT_eq, hpi, sq_nonneg (T / (2 * π) - 13)]
    calc 𝒜 (1 + 3 * T) ≤ 𝒜 ((T / (2 * π)) ^ 3) := 𝒭 (by positivity) h1
      _ = 3 * ℓ := by rw [𝓇]; norm_num; rfl
  have hlogLT : 𝒜 (L * T) ≤ 4 * ℓ := by
    have hL_lt : L ≤ T / (2 * π) := by linarith only [hL_le_ℓ, 𝒱 (by positivity : (0 : ℝ) < T / (2 * π))]
    have hT_le : T ≤ (T / (2 * π)) ^ 3 := by nlinarith only [hq13, hT_eq, hpi, sq_nonneg (T / (2 * π) - 13)]
    have h1 : L * T ≤ (T / (2 * π)) ^ 4 := by
      calc L * T ≤ (T / (2 * π)) * (T / (2 * π)) ^ 3 := mul_le_mul hL_lt hT_le hT0.le (by positivity)
        _ = (T / (2 * π)) ^ 4 := by ring
    calc 𝒜 (L * T) ≤ 𝒜 ((T / (2 * π)) ^ 4) := 𝒭 (by positivity) h1
      _ = 4 * ℓ := by rw [𝓇]; norm_num; rfl
  have hlogcL : 𝒜 (c * L) ≤ 2 * 𝒜 ℓ := by
    calc 𝒜 (c * L) ≤ 𝒜 (ℓ ^ 2) := 𝒭 (by positivity) (by nlinarith only [hv.hc4, hv.hL8, hc_le_ℓ, hL_le_ℓ])
      _ = 2 * 𝒜 ℓ := by rw [𝓇]; norm_num
  have hK1 : 14000 * Cμ * c / lam ^ 2 ≤ K := by
    dsimp [K]; rw [← hcc', div_le_div_iff_of_pos_right (by positivity)]
    have hC1 : Cμ ≤ (Cμ + Cν) ^ 2 := by nlinarith only [hCμ1, hCν1]
    calc 14000 * Cμ * c ≤ 14000 * (Cμ + Cν) ^ 2 * c := by gcongr
      _ ≤ 15000 * (Cμ + Cν) ^ 2 * c := by nlinarith only [show (0 : ℝ) ≤ (Cμ + Cν) ^ 2 * c by positivity]
  have hK2 : 10000 * (Cμ + Cν) ^ 2 ≤ K := by
    dsimp [K]; rw [le_div_iff₀ (by positivity)]
    have hlam2 : lam ^ 2 ≤ 1 := by nlinarith only [hlam0, hlam1]
    have hc4' : (4 : ℝ) ≤ c' := le_max_right _ _
    calc 10000 * (Cμ + Cν) ^ 2 * lam ^ 2 ≤ 10000 * (Cμ + Cν) ^ 2 * 1 := by gcongr
      _ ≤ 15000 * (Cμ + Cν) ^ 2 * c' := by nlinarith only [hc4', show (0 : ℝ) ≤ (Cμ + Cν) ^ 2 by positivity]
  have hpart1 := lem_h2_trace hv hlam0 hlam1 rfl hCμ1 hμ_bd hT_c rfl hℓ4 hlog3T hlogLT hlogcL
  have hpart2 := lem_h2_bilin hv hCμ1 hCν1 hμ_bd hν_bd hT_exp4 rfl hℓ4 hL_le_ℓ hlog3T hlogcL hlogℓ
  exact ⟨hpart1.trans (mul_le_mul_of_nonneg_right hK1 (by positivity)),
    hpart2.trans (mul_le_mul_of_nonneg_right hK2 (by positivity))⟩



end
end OMA_RZMeanSq

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_lt_R2_H2_R1_H3_R1.H2 :=
  OMA_RZMeanSq.h2
