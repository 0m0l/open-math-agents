import OMAStatements.S_arxiv_1812_10742
import Mathlib

namespace OMA.X_arxiv_1812_10742

open OMA.S_arxiv_1812_10742 Filter MeasureTheory Set
open scoped Topology

noncomputable def scaleFn (ν x : ℝ) : ℝ := x / ν + x⁻¹

noncomputable def tailModel (ν x : ℝ) : ℝ := scaleFn ν x * densityKernel ν x

lemma scale_pos {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    0 < scaleFn ν x := add_pos (div_pos hx hν) (inv_pos.mpr hx)

lemma scale_formula {ν x : ℝ} (hν : ν ≠ 0) (hx : x ≠ 0) :
    scaleFn ν x = (ν + x ^ 2) / (ν * x) := by
  unfold scaleFn
  field_simp
  ring

lemma base_pos {ν : ℝ} (hν : 0 < ν) (x : ℝ) : 0 < 1 + x ^ 2 / ν := by positivity

lemma density_pos {ν : ℝ} (hν : 0 < ν) (x : ℝ) : 0 < densityKernel ν x :=
  Real.rpow_pos_of_pos (base_pos hν x) _

lemma density_deriv {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    HasDerivAt (densityKernel ν) (-(ν + 1) * x / (ν + x ^ 2) * densityKernel ν x) x := by
  have hf : HasDerivAt (fun t : ℝ => 1 + t ^ 2 / ν) (2 * x / ν) x := by
    simpa using (((hasDerivAt_id x).pow 2).div_const ν).const_add 1
  have hd := hf.rpow_const (p := -(ν + 1) / 2) (Or.inl (base_pos hν x).ne')
  convert hd using 1 <;> try rfl
  unfold densityKernel
  rw [Real.rpow_sub_one (base_pos hν x).ne']
  have hv : ν ≠ 0 := hν.ne'
  have hden : ν + x ^ 2 ≠ 0 := by positivity
  have hbase := (base_pos hν x).ne'
  field_simp

lemma density_continuous {ν : ℝ} (hν : 0 < ν) : Continuous (densityKernel ν) :=
  continuous_iff_continuousAt.mpr fun x => (density_deriv hν x).continuousAt

lemma density_le_one {ν : ℝ} (hν : 0 < ν) (x : ℝ) : densityKernel ν x ≤ 1 := by
  unfold densityKernel
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith)

lemma density_bound {ν : ℝ} (hν : 1 ≤ ν) {x : ℝ} (hx : 0 < x) :
    densityKernel ν x ≤ 2 * x ^ (-2 : ℝ) := by
  have hn : 0 < ν := by linarith
  have h := one_add_mul_self_le_rpow_one_add
    (s := x ^ 2 / ν) (by linarith [show 0 ≤ x ^ 2 / ν by positivity] : -1 ≤ x ^ 2 / ν) (p := (ν + 1) / 2) (by linarith)
  have hb : x ^ 2 / 2 ≤ (1 + x ^ 2 / ν) ^ ((ν + 1) / 2) := by
    apply le_trans _ h
    have hs : 0 ≤ x ^ 2 / ν := by positivity
    have he : ((ν + 1) / 2) * (x ^ 2 / ν) = x ^ 2 / 2 + (x ^ 2 / ν) / 2 := by
      field_simp
    nlinarith [he]
  unfold densityKernel
  rw [show -(ν + 1) / 2 = -((ν + 1) / 2) by ring, Real.rpow_neg (base_pos hn x).le]
  have hinv := inv_le_inv₀ (Real.rpow_pos_of_pos (base_pos hn x) ((ν + 1) / 2))
    (show 0 < x ^ 2 / 2 by positivity)
  refine (hinv.mpr hb).trans_eq ?_
  rw [Real.rpow_neg hx.le, Real.rpow_two]
  ring

lemma density_lower {ν : ℝ} (hν : 1 ≤ ν) (x : ℝ) :
    Real.exp (-(x ^ 2)) ≤ densityKernel ν x := by
  have hn : 0 < ν := by linarith
  have hs : 0 ≤ x ^ 2 / ν := by positivity
  have hlog := Real.log_le_sub_one_of_pos (base_pos hn x)
  unfold densityKernel
  rw [Real.rpow_def_of_pos (base_pos hn x), Real.exp_le_exp]
  have hm := mul_le_mul_of_nonpos_right (show Real.log (1 + x ^ 2 / ν) ≤ x ^ 2 / ν by linarith)
    (show -(ν + 1) / 2 ≤ 0 by linarith)
  apply le_trans _ hm
  have hh : 0 ≤ x ^ 2 * (ν - 1) := mul_nonneg (sq_nonneg _) (by linarith)
  have h : (x ^ 2 / ν) * (-(ν + 1) / 2) = -(x ^ 2) / 2 - (x ^ 2 / ν) / 2 := by
    field_simp
    ring
  have hx : x ^ 2 / ν ≤ x ^ 2 := (div_le_iff₀ hn).mpr (by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hν)])
  linarith

lemma density_int {ν : ℝ} (hν : 1 ≤ ν) : IntegrableOn (densityKernel ν) (Ioi 0) := by
  have hn : 0 < ν := by linarith
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  apply IntegrableOn.union
  · exact (density_continuous hn).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · apply ((integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num)
      (show (0 : ℝ) < 1 by norm_num)).const_mul 2).mono'
    · exact (density_continuous hn).aestronglyMeasurable
    · apply (ae_restrict_iff' measurableSet_Ioi).mpr
      exact ae_of_all _ fun x (hx : 1 < x) => by
        rw [Real.norm_of_nonneg (density_pos hn x).le]
        exact density_bound hν (zero_lt_one.trans hx)

lemma tail_int {ν a : ℝ} (hν : 1 ≤ ν) (ha : 0 ≤ a) :
    IntegrableOn (densityKernel ν) (Ioi a) :=
  (density_int hν).mono_set (Ioi_subset_Ioi ha)

lemma tail_mono {ν a b : ℝ} (hν : 1 ≤ ν) (ha : 0 ≤ a) (hab : a ≤ b) :
    kernelTail ν b ≤ kernelTail ν a := by
  have hn : 0 < ν := by linarith
  exact setIntegral_mono_set (tail_int hν ha) (ae_of_all _ fun x => (density_pos hn x).le)
    (Filter.Eventually.of_forall fun _ hx => Ioi_subset_Ioi hab hx)

lemma tail_lower {ν a : ℝ} (hν : 1 ≤ ν) (ha : 0 ≤ a) :
    Real.exp (-((a + 1) ^ 2)) ≤ kernelTail ν a := by
  have hn : 0 < ν := by linarith
  have hint : IntegrableOn (densityKernel ν) (Ioc a (a + 1)) :=
    (tail_int hν ha).mono_set Ioc_subset_Ioi_self
  calc
    _ = ∫ _ in Ioc a (a + 1), Real.exp (-((a + 1) ^ 2)) := by
      rw [setIntegral_const, Real.volume_real_Ioc, show a + 1 - a = 1 by ring]
      simp
    _ ≤ ∫ x in Ioc a (a + 1), densityKernel ν x := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hint measurableSet_Ioc ?_
      intro x hx
      apply le_trans _ (density_lower hν x)
      rw [Real.exp_le_exp]
      have hx0 := ha.trans hx.1.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ a + 1 + x by linarith)]
    _ ≤ _ := setIntegral_mono_set (tail_int hν ha)
      (ae_of_all _ fun x => (density_pos hn x).le)
      (Filter.Eventually.of_forall fun _ hx => Ioc_subset_Ioi_self hx)

lemma tail_zero_le {ν : ℝ} (hν : 1 ≤ ν) : kernelTail ν 0 ≤ 3 := by
  have hn : 0 < ν := by linarith
  have hd := density_int hν
  have h1 : (∫ x in Ioc (0 : ℝ) 1, densityKernel ν x) ≤ 1 := by
    have h := setIntegral_mono_on (s := Ioc (0 : ℝ) 1) (hd.mono_set Ioc_subset_Ioi_self)
      (integrableOn_const (by simp)) measurableSet_Ioc (fun x _ => density_le_one hn x)
    simpa [setIntegral_const, Real.volume_real_Ioc] using h
  have h2 : (∫ x in Ioi (1 : ℝ), densityKernel ν x) ≤ 2 := by
    have h := setIntegral_mono_on (tail_int hν zero_le_one)
      ((integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num)
        (show (0 : ℝ) < 1 by norm_num)).const_mul 2)
      measurableSet_Ioi (fun x hx => density_bound hν (zero_lt_one.trans hx))
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one] at h
    norm_num at h
    exact h
  have he := intervalIntegral.integral_interval_add_Ioi hd (tail_int hν zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  unfold kernelTail
  linarith

lemma tail_cont {ν : ℝ} (hν : 1 ≤ ν) :
    ContinuousOn (kernelTail ν) (Ici 0) := by
  have hn : 0 < ν := by linarith
  have hc := intervalIntegral.continuous_primitive
    (fun a b => (density_continuous hn).intervalIntegrable (μ := volume) a b) 0
  apply (continuousOn_const.sub hc.continuousOn : ContinuousOn
    (fun b => kernelTail ν 0 - ∫ x in 0..b, densityKernel ν x) (Ici 0)).congr
  intro b hb
  change kernelTail ν b = kernelTail ν 0 - ∫ x in 0..b, densityKernel ν x
  have he := intervalIntegral.integral_interval_add_Ioi (density_int hν) (tail_int hν hb)
  unfold kernelTail
  linarith

lemma tail_quantile {ν : ℝ} (hν : 1 ≤ ν) {k : ℕ} (hk : 3 ≤ k) :
    ∃ b : ℝ, 0 < b ∧ kernelTail ν b = (2 * kernelTail ν 0) / k := by
  have hp : 0 < kernelTail ν 0 := (Real.exp_pos _).trans_le (tail_lower hν le_rfl)
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  let v := (2 * kernelTail ν 0) / (k : ℝ)
  have hv : 0 < v := by positivity
  have hv' : v < kernelTail ν 0 := by
    apply (div_lt_iff₀ (by linarith : (0 : ℝ) < k)).mpr
    nlinarith
  have ht : Tendsto (kernelTail ν) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨M, hM, hMv⟩ := ((eventually_gt_atTop (0 : ℝ)).and (ht.eventually_lt_const hv)).exists
  have hcont := (tail_cont hν).mono (show Icc (0 : ℝ) M ⊆ Ici 0 from fun _ h => h.1)
  obtain ⟨b, hb, hbv⟩ := intermediate_value_Icc' hM.le hcont ⟨hMv.le, hv'.le⟩
  refine ⟨b, lt_of_le_of_ne hb.1 ?_, hbv⟩
  rintro rfl
  exact hv'.ne hbv.symm

lemma model_deriv {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    HasDerivAt (tailModel ν) (-((1 + (x ^ 2)⁻¹) * densityKernel ν x)) x := by
  have hq : HasDerivAt (scaleFn ν) (1 / ν - (x ^ 2)⁻¹) x := by
    change HasDerivAt ((fun t : ℝ => t / ν) + (fun t : ℝ => t⁻¹))
      (1 / ν + -(x ^ 2)⁻¹) x
    exact ((hasDerivAt_id x).div_const ν).add (hasDerivAt_inv hx.ne')
  convert hq.mul (density_deriv hν x) using 1 <;> try rfl
  rw [scale_formula hν.ne' hx.ne']
  have hden : ν + x ^ 2 ≠ 0 := by positivity
  field_simp
  ring

lemma model_zero {ν : ℝ} (hν : 1 ≤ ν) : Tendsto (tailModel ν) atTop (𝓝 0) := by
  have hn : 0 < ν := by linarith
  have h1 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h2 : Tendsto (fun x : ℝ => 2 / ν * x⁻¹ + 2 * (x⁻¹) ^ 3) atTop (𝓝 0) := by
    simpa using (h1.const_mul (2 / ν)).add ((h1.pow 3).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_nonneg (scale_pos hn hx).le (density_pos hn x).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    unfold tailModel
    calc
      _ ≤ scaleFn ν x * (2 * x ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (density_bound hν hx) (scale_pos hn hx).le
      _ = _ := by
        rw [show (-2 : ℝ) = -(2 : ℝ) by ring, Real.rpow_neg hx.le, Real.rpow_two]
        unfold scaleFn
        field_simp

lemma tail_bounds {ν x : ℝ} (hν : 1 ≤ ν) (hx : 0 < x) :
    kernelTail ν x ≤ tailModel ν x ∧
      tailModel ν x ≤ (1 + (x ^ 2)⁻¹) * kernelTail ν x := by
  have hn : 0 < ν := by linarith
  let f := fun t : ℝ => (1 + (t ^ 2)⁻¹) * densityKernel ν t
  have hd (t : ℝ) (ht : t ∈ Ici x) : HasDerivAt (tailModel ν) (-f t) t :=
    model_deriv hn (hx.trans_le ht)
  have hneg (t : ℝ) (_ : t ∈ Ioi x) : -f t ≤ 0 := by
    have hf : 0 ≤ f t := mul_nonneg (by positivity) (density_pos hn t).le
    linarith
  have hfint : IntegrableOn f (Ioi x) := by
    have h := integrableOn_Ioi_deriv_of_nonpos' hd hneg (model_zero hν)
    exact h.neg.congr (Eventually.of_forall fun _ => neg_neg _)
  have he := integral_Ioi_of_hasDerivAt_of_nonpos' hd hneg (model_zero hν)
  rw [integral_neg, zero_sub, neg_inj] at he
  constructor
  · rw [← he]
    apply setIntegral_mono_on (tail_int hν hx.le) hfint measurableSet_Ioi
    intro t _
    exact le_mul_of_one_le_left (density_pos hn t).le (le_add_of_nonneg_right (by positivity))
  · unfold kernelTail
    rw [← he, ← integral_const_mul]
    apply setIntegral_mono_on hfint ((tail_int hν hx.le).const_mul _) measurableSet_Ioi
    intro t ht
    apply mul_le_mul_of_nonneg_right _ (density_pos hn t).le
    apply add_le_add_right
    have ht' : x < t := ht
    have ht0 : 0 < t := hx.trans ht'
    exact (inv_le_inv₀ (by positivity : 0 < t ^ 2) (by positivity : 0 < x ^ 2)).mpr
      (pow_le_pow_left₀ hx.le ht'.le 2)

end OMA.X_arxiv_1812_10742

namespace OMA.X_arxiv_1812_10742

open OMA.S_arxiv_1812_10742 Filter MeasureTheory Set
open scoped Topology

noncomputable def logSlope (z : ℝ) : ℝ := Function.update (fun t => Real.log (1 + t) / t) 0 1 z

lemma logSlope_limit : Tendsto logSlope (𝓝 0) (𝓝 1) := by
  have hd := (Real.hasDerivAt_log (show (1 + (0 : ℝ)) ≠ 0 by norm_num)).comp 0
    ((hasDerivAt_id (0 : ℝ)).const_add 1)
  have hh : HasDerivAt (fun t : ℝ => Real.log (1 + t)) 1 0 := by
    change HasDerivAt (Real.log ∘ (fun t : ℝ => 1 + t)) 1 0
    convert hd using 1 <;> try rfl
    norm_num
  have hc : ContinuousAt logSlope 0 := by
    unfold logSlope
    simpa only [add_zero, Real.log_one, sub_zero] using hh.continuousAt_div
  simpa [logSlope, Function.update_self] using hc.tendsto

lemma mul_logSlope (z : ℝ) : z * logSlope z = Real.log (1 + z) := by
  by_cases hz : z = 0
  · simp [hz]
  · simp [logSlope, Function.update_of_ne hz, mul_div_cancel₀ _ hz]

lemma tail_model_ratio {ν b : ℕ → ℝ} (hν : ∀ k, 1 ≤ ν k) (hb : Tendsto b atTop atTop) :
    Tendsto (fun k => kernelTail (ν k) (b k) / tailModel (ν k) (b k)) atTop (𝓝 1) := by
  have hi := (tendsto_inv_atTop_zero.comp hb).pow 2
  have he : Tendsto (fun k => (1 + (b k ^ 2)⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa [inv_pow] using (hi.const_add 1).inv₀ (show (1 + (0 : ℝ) ^ 2) ≠ 0 by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds ?_ ?_
  · filter_upwards [hb.eventually_gt_atTop (0 : ℝ)] with k hk
    have hn : 0 < ν k := zero_lt_one.trans_le (hν k)
    have hm : 0 < tailModel (ν k) (b k) := mul_pos (scale_pos hn hk) (density_pos hn _)
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hm, one_mul, mul_comm]
    exact (tail_bounds (hν k) hk).2
  · filter_upwards [hb.eventually_gt_atTop (0 : ℝ)] with k hk
    have hn : 0 < ν k := zero_lt_one.trans_le (hν k)
    have hm : 0 < tailModel (ν k) (b k) := mul_pos (scale_pos hn hk) (density_pos hn _)
    simpa only [div_le_iff₀ hm, one_mul] using (tail_bounds (hν k) hk).1

lemma exact_shift_ratio {ν b x : ℝ} (hn : 0 < ν) (hb : 0 < b)
    (hy : 0 < b + scaleFn ν b * x) :
    tailModel ν (b + scaleFn ν b * x) / tailModel ν b =
      let δ := scaleFn ν b * x / b
      let u := (2 * x + x * δ) / ν
      (1 + u) / (1 + δ) *
        Real.exp (-((1 + ν⁻¹) / 2) * (2 * x + x * δ) * logSlope u) := by
  let y := b + scaleFn ν b * x
  let δ := scaleFn ν b * x / b
  let u := (2 * x + x * δ) / ν
  change 0 < y at hy
  change tailModel ν y / tailModel ν b =
    (1 + u) / (1 + δ) * Real.exp (-((1 + ν⁻¹) / 2) * (2 * x + x * δ) * logSlope u)
  have hy' : y = b * (1 + δ) := by
    dsimp [y, δ]
    field_simp
  have hu : (ν + y ^ 2) / (ν + b ^ 2) = 1 + u := by
    dsimp only [y, u, δ]
    rw [scale_formula hn.ne' hb.ne']
    have hd : ν + b ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hdb : 0 < 1 + δ := by
    by_contra! h
    exact hy.not_ge (by rw [hy']; exact mul_nonpos_of_nonneg_of_nonpos hb.le h)
  have hub : 0 < 1 + u := by
    rw [← hu]
    positivity
  unfold tailModel
  rw [mul_div_mul_comm]
  congr 1
  · have hqy : scaleFn ν y = (ν + y ^ 2) / (ν * y) := scale_formula hn.ne' hy.ne'
    have hqb : scaleFn ν b = (ν + b ^ 2) / (ν * b) := scale_formula hn.ne' hb.ne'
    have hdy : 1 + δ = y / b := by rw [hy']; field_simp
    rw [hqy, hqb, ← hu, hdy]
    have hden : ν + b ^ 2 ≠ 0 := by positivity
    field_simp
  · unfold densityKernel
    rw [Real.rpow_def_of_pos (base_pos hn y), Real.rpow_def_of_pos (base_pos hn b), ← Real.exp_sub]
    congr 1
    have hlog : Real.log (1 + y ^ 2 / ν) - Real.log (1 + b ^ 2 / ν) = Real.log (1 + u) := by
      rw [← Real.log_div (base_pos hn y).ne' (base_pos hn b).ne', ← hu]
      field_simp
    have he : (2 * x + x * δ) = ν * u := by
      dsimp only [u]
      field_simp
    calc
      _ = -(ν + 1) / 2 * Real.log (1 + u) := by rw [← hlog]; ring
      _ = _ := by
        rw [← mul_logSlope u, he]
        field_simp

lemma tail_shift_ratio {ν b : ℕ → ℝ} (hν : ∀ k, 1 ≤ ν k)
    (hn : Tendsto ν atTop atTop) (hb : Tendsto b atTop atTop)
    (hb0 : ∀ k, 0 < b k) (x : ℝ) :
    Tendsto (fun k => kernelTail (ν k) (b k + scaleFn (ν k) (b k) * x) / kernelTail (ν k) (b k))
      atTop (𝓝 (Real.exp (-x))) := by
  let δ := fun k => scaleFn (ν k) (b k) * x / b k
  let u := fun k => (2 * x + x * δ k) / ν k
  let y := fun k => b k + scaleFn (ν k) (b k) * x
  have hv := tendsto_inv_atTop_zero.comp hn
  have hi := (tendsto_inv_atTop_zero.comp hb).pow 2
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have ht : Tendsto (fun k => ((ν k)⁻¹ + ((b k)⁻¹) ^ 2) * x) atTop (𝓝 0) := by
      simpa using (hv.add hi).mul_const x
    apply ht.congr
    intro k
    dsimp [δ, scaleFn]
    have hn' : ν k ≠ 0 := (zero_lt_one.trans_le (hν k)).ne'
    have hb' := (hb0 k).ne'
    field_simp
  have hy : Tendsto y atTop atTop := by
    have hc : Tendsto (fun k => 1 + δ k) atTop (𝓝 1) := by simpa using hδ.const_add 1
    apply (hb.atTop_mul_pos zero_lt_one hc).congr
    intro k
    dsimp [δ, y]
    have hb' := (hb0 k).ne'
    field_simp
  have hxu : Tendsto (fun k => 2 * x + x * δ k) atTop (𝓝 (2 * x)) := by
    simpa using (hδ.const_mul x).const_add (2 * x)
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u, div_eq_mul_inv] using hxu.mul hv
  have hfrac : Tendsto (fun k => (1 + u k) / (1 + δ k)) atTop (𝓝 1) := by
    change Tendsto ((fun k => 1 + u k) / (fun k => 1 + δ k)) atTop (𝓝 1)
    convert (hu.const_add 1).div (hδ.const_add 1) (show (1 + (0 : ℝ)) ≠ 0 by norm_num) using 1 <;> norm_num
  have hc : Tendsto (fun k => -((1 + (ν k)⁻¹) / 2)) atTop (𝓝 (-(1 : ℝ) / 2)) := by
    have hh := ((hv.const_add 1).div_const 2).const_mul (-1 : ℝ)
    simpa only [add_zero, neg_one_mul, Function.comp_apply, neg_div] using hh
  have he : Tendsto (fun k => -((1 + (ν k)⁻¹) / 2) * (2 * x + x * δ k) * logSlope (u k))
      atTop (𝓝 (-x)) := by
    have hh : Tendsto (fun k => -((1 + (ν k)⁻¹) / 2) * (2 * x + x * δ k) * logSlope (u k))
        atTop (𝓝 (-(1 : ℝ) / 2 * (2 * x) * 1)) :=
      (hc.mul hxu).mul (logSlope_limit.comp hu)
    convert hh using 1 <;> ring
  have hm : Tendsto (fun k => tailModel (ν k) (y k) / tailModel (ν k) (b k))
      atTop (𝓝 (Real.exp (-x))) := by
    have ht := hfrac.mul (Real.continuous_exp.continuousAt.tendsto.comp he)
    apply (show Tendsto _ atTop (𝓝 (Real.exp (-x))) by simpa using ht).congr'
    filter_upwards [hy.eventually_gt_atTop (0 : ℝ)] with k hk
    simpa only [y, δ, u, neg_mul] using
      (exact_shift_ratio (zero_lt_one.trans_le (hν k)) (hb0 k) hk).symm
  have hr := (tail_model_ratio hν hy).div (tail_model_ratio hν hb) one_ne_zero
  have ht := hr.mul hm
  change Tendsto (fun k => kernelTail (ν k) (y k) / kernelTail (ν k) (b k)) atTop (𝓝 (Real.exp (-x)))
  apply (show Tendsto _ atTop (𝓝 (Real.exp (-x))) by simpa using ht).congr'
  filter_upwards [hy.eventually_gt_atTop (0 : ℝ)] with k hk
  have hn' := zero_lt_one.trans_le (hν k)
  have hmy : tailModel (ν k) (y k) ≠ 0 := (mul_pos (scale_pos hn' hk) (density_pos hn' _)).ne'
  have hmb : tailModel (ν k) (b k) ≠ 0 :=
    (mul_pos (scale_pos hn' (hb0 k)) (density_pos hn' _)).ne'
  have htb : kernelTail (ν k) (b k) ≠ 0 :=
    ((Real.exp_pos _).trans_le (tail_lower (hν k) (hb0 k).le)).ne'
  field_simp

end OMA.X_arxiv_1812_10742

open OMA.S_arxiv_1812_10742 OMA.X_arxiv_1812_10742 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10742.main := by
  intro ν hν hn
  classical
  let v := fun k => (ν k : ℝ)
  have hv (k : ℕ) : 1 ≤ v k := by
    dsimp only [v]
    exact_mod_cast (show 1 ≤ ν k from hν k)
  have hvt : Tendsto v atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hq (k : ℕ) : ∃ b : ℝ, 0 < b ∧
      (3 ≤ k → kernelTail (v k) b = (2 * kernelTail (v k) 0) / k) := by
    by_cases hk : 3 ≤ k
    · obtain ⟨b, hb, he⟩ := tail_quantile (hv k) hk
      exact ⟨b, hb, fun _ => he⟩
    · exact ⟨1, zero_lt_one, fun h => (hk h).elim⟩
  choose b hb0 hb using hq
  have hbt : Tendsto b atTop atTop := by
    apply tendsto_atTop.mpr
    intro T
    let a := max T 0
    let c := Real.exp (-((a + 1) ^ 2))
    have hc : 0 < c := Real.exp_pos _
    have hk := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (6 / c)
    filter_upwards [eventually_ge_atTop (3 : ℕ), hk] with k hk3 hk'
    have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hkle : 6 / (k : ℝ) < c := by
      apply (div_lt_iff₀ hkpos).mpr
      have hh := (div_lt_iff₀ hc).mp hk'
      linarith
    have hsmall : kernelTail (v k) (b k) < c := by
      rw [hb k hk3]
      apply lt_of_le_of_lt _ hkle
      have := tail_zero_le (hv k)
      gcongr
      linarith
    suffices a ≤ b k from (le_max_left _ _).trans this
    by_contra! h
    exact hsmall.not_ge ((tail_lower (hv k) (le_max_right _ _)).trans
      (tail_mono (hv k) (hb0 k).le h.le))
  refine ⟨b, fun k => scaleFn (v k) (b k),
    fun k => scale_pos (zero_lt_one.trans_le (hv k)) (hb0 k), ?_⟩
  intro x
  let y := fun k => b k + scaleFn (v k) (b k) * x
  let g := fun k => kernelTail (v k) (y k) / (2 * kernelTail (v k) 0)
  have hratio := tail_shift_ratio hv hvt hbt hb0 x
  have ht : Tendsto (fun k : ℕ => (k : ℝ) * g k) atTop (𝓝 (Real.exp (-x))) := by
    apply hratio.congr'
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with k hk
    change kernelTail (v k) (y k) / kernelTail (v k) (b k) = (k : ℝ) * g k
    rw [hb k hk]
    dsimp only [g]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have hf := Real.tendsto_one_add_pow_exp_of_tendsto (g := fun k => -(g k))
    (show Tendsto (fun k : ℕ => (k : ℝ) * -(g k)) atTop (𝓝 (-Real.exp (-x))) by
      simpa only [mul_neg] using ht.neg)
  simpa [studentCDF, y, g, sub_eq_add_neg, v] using hf
