-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_220144
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter Topology
open scoped Nat

namespace OMA_mo_220144_Proof

open OMA.S_mo_220144

noncomputable section

/-! ### 1. Properties of `digammaKernel` -/

private lemma digammaKernel_pos {t : ℝ} (ht : 0 < t) : 0 < digammaKernel t := by
  have h1 : -t + 1 < Real.exp (-t) := Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne')
  have h2 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have h3 : 0 < 1 - Real.exp (-t) := sub_pos.mpr h2
  have h4 : 1 - Real.exp (-t) < t := by linarith
  unfold digammaKernel
  rw [sub_pos, one_div_lt_one_div ht h3]
  exact h4

private lemma digammaKernel_lt_one {t : ℝ} (ht : 0 < t) : digammaKernel t < 1 := by
  have h1 : t + 1 < Real.exp t := Real.add_one_lt_exp ht.ne'
  have h2 : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have h3 : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have h4 : t * Real.exp (-t) < 1 - Real.exp (-t) := by
    have hmul := mul_lt_mul_of_pos_right (show t < Real.exp t - 1 by linarith) h3
    rw [sub_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    exact hmul
  unfold digammaKernel
  rw [sub_lt_iff_lt_add, div_lt_iff₀ h2]
  have h5 : (1 + 1 / t) * (1 - Real.exp (-t)) = 1 - Real.exp (-t) + (1 - Real.exp (-t)) / t := by
    ring
  rw [h5]
  have h6 : Real.exp (-t) < (1 - Real.exp (-t)) / t := by
    rwa [lt_div_iff₀ ht, mul_comm]
  linarith

private lemma measurable_digammaKernel : Measurable digammaKernel := by
  unfold digammaKernel
  fun_prop

/-! ### 2. Measurability, nonnegativity, and upper bound for `convolutionTerm` -/

private lemma integrableOn_sub_rpow_Ioo {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => (t - u) ^ (a - 1)) (Ioo 0 t) := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo, ← intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  have h : IntervalIntegrable (fun v : ℝ => v ^ (a - 1)) volume (t - t) (t - 0) := by
    rw [sub_self, sub_zero]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  simpa using (h.comp_sub_left t).symm

private lemma integral_sub_rpow_Ioo {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∫ u in Ioo 0 t, (t - u) ^ (a - 1) = t ^ a / a := by
  rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_comp_sub_left (fun v : ℝ => v ^ (a - 1)) t,
    sub_self, sub_zero, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]

private lemma convolutionTerm_props {p : ℝ} (hp : 0 < p) (n : ℕ) :
    Measurable (convolutionTerm p n) ∧
    (∀ t : ℝ, 0 < t → 0 ≤ convolutionTerm p n t) ∧
    (∀ t : ℝ, 0 < t → convolutionTerm p n t ≤ t ^ (p + n - 1) / Real.Gamma (p + n)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · unfold convolutionTerm
      fun_prop
    · intro t ht
      unfold convolutionTerm
      exact div_nonneg (Real.rpow_nonneg ht.le _) (Real.Gamma_pos_of_pos hp).le
    · intro t ht
      simp [convolutionTerm]
  | succ n ih =>
    rcases ih with ⟨hmeas, hnonneg, hle⟩
    have hpn : 0 < p + (n : ℝ) := by positivity
    have hint : ∀ t : ℝ, 0 < t →
        IntegrableOn (fun u => convolutionTerm p n (t - u) * digammaKernel u) (Ioo 0 t) := by
      intro t ht
      have hdom : IntegrableOn (fun u => (t - u) ^ (p + (n : ℝ) - 1) / Real.Gamma (p + (n : ℝ)))
          (Ioo 0 t) := (integrableOn_sub_rpow_Ioo hpn ht).div_const _
      refine hdom.mono' ?_ ?_
      · exact ((hmeas.comp (measurable_const.sub measurable_id)).mul
          measurable_digammaKernel).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have htu : 0 < t - u := sub_pos.mpr hu.2
        have hu0 : 0 < u := hu.1
        have hc0 : 0 ≤ convolutionTerm p n (t - u) := hnonneg (t - u) htu
        have hk0 : 0 < digammaKernel u := digammaKernel_pos hu0
        have hk1 : digammaKernel u < 1 := digammaKernel_lt_one hu0
        rw [Real.norm_of_nonneg (mul_nonneg hc0 hk0.le)]
        calc convolutionTerm p n (t - u) * digammaKernel u
            ≤ convolutionTerm p n (t - u) * 1 :=
              mul_le_mul_of_nonneg_left hk1.le hc0
          _ = convolutionTerm p n (t - u) := mul_one _
          _ ≤ (t - u) ^ (p + (n : ℝ) - 1) / Real.Gamma (p + (n : ℝ)) := hle (t - u) htu
    refine ⟨?_, ?_, ?_⟩
    · have hS : MeasurableSet {z : ℝ × ℝ | 0 < z.2 ∧ z.2 < z.1} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)
      have hprod : StronglyMeasurable
          (fun z : ℝ × ℝ => Set.indicator {w : ℝ × ℝ | 0 < w.2 ∧ w.2 < w.1}
            (fun w => convolutionTerm p n (w.1 - w.2) * digammaKernel w.2) z) := by
        refine Measurable.stronglyMeasurable ?_
        refine Measurable.indicator ?_ hS
        exact (hmeas.comp (measurable_fst.sub measurable_snd)).mul
          (measurable_digammaKernel.comp measurable_snd)
      have hmeas_int : Measurable (fun t : ℝ =>
          ∫ u : ℝ, Set.indicator {w : ℝ × ℝ | 0 < w.2 ∧ w.2 < w.1}
            (fun w => convolutionTerm p n (w.1 - w.2) * digammaKernel w.2) (t, u)) :=
        hprod.integral_prod_right'.measurable
      have heq : convolutionTerm p (n + 1) = fun t : ℝ =>
          ∫ u : ℝ, Set.indicator {w : ℝ × ℝ | 0 < w.2 ∧ w.2 < w.1}
            (fun w => convolutionTerm p n (w.1 - w.2) * digammaKernel w.2) (t, u) := by
        ext t
        simp only [convolutionTerm]
        rw [← integral_indicator measurableSet_Ioo]
        rfl
      rw [heq]
      exact hmeas_int
    · intro t ht
      simp only [convolutionTerm]
      refine setIntegral_nonneg measurableSet_Ioo (fun u hu => ?_)
      exact mul_nonneg (hnonneg (t - u) (sub_pos.mpr hu.2)) (digammaKernel_pos hu.1).le
    · intro t ht
      simp only [convolutionTerm]
      have hdom : IntegrableOn (fun u => (t - u) ^ (p + (n : ℝ) - 1) / Real.Gamma (p + (n : ℝ)))
          (Ioo 0 t) := (integrableOn_sub_rpow_Ioo hpn ht).div_const _
      calc ∫ u in Ioo 0 t, convolutionTerm p n (t - u) * digammaKernel u
          ≤ ∫ u in Ioo 0 t, (t - u) ^ (p + (n : ℝ) - 1) / Real.Gamma (p + (n : ℝ)) := by
            refine setIntegral_mono_on (hint t ht) hdom measurableSet_Ioo (fun u hu => ?_)
            have htu : 0 < t - u := sub_pos.mpr hu.2
            calc convolutionTerm p n (t - u) * digammaKernel u
                ≤ convolutionTerm p n (t - u) * 1 :=
                  mul_le_mul_of_nonneg_left (digammaKernel_lt_one hu.1).le (hnonneg _ htu)
              _ = convolutionTerm p n (t - u) := mul_one _
              _ ≤ (t - u) ^ (p + (n : ℝ) - 1) / Real.Gamma (p + (n : ℝ)) := hle _ htu
        _ = (∫ u in Ioo 0 t, (t - u) ^ (p + (n : ℝ) - 1)) / Real.Gamma (p + (n : ℝ)) :=
            integral_div _ _
        _ = (t ^ (p + (n : ℝ)) / (p + (n : ℝ))) / Real.Gamma (p + (n : ℝ)) := by
            rw [integral_sub_rpow_Ioo hpn ht]
        _ = t ^ (p + ((n + 1 : ℕ) : ℝ) - 1) / Real.Gamma (p + ((n + 1 : ℕ) : ℝ)) := by
            have h1 : p + ((n + 1 : ℕ) : ℝ) - 1 = p + (n : ℝ) := by push_cast; ring
            have h2 : p + ((n + 1 : ℕ) : ℝ) = (p + (n : ℝ)) + 1 := by push_cast; ring
            rw [h1, h2, Real.Gamma_add_one hpn.ne', div_div]

private lemma convolutionTerm_measurable {p : ℝ} (hp : 0 < p) (n : ℕ) :
    Measurable (convolutionTerm p n) :=
  (convolutionTerm_props hp n).1

private lemma convolutionTerm_nonneg {p : ℝ} (hp : 0 < p) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ convolutionTerm p n t :=
  (convolutionTerm_props hp n).2.1 t ht

private lemma convolutionTerm_le {p : ℝ} (hp : 0 < p) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    convolutionTerm p n t ≤ t ^ (p + n - 1) / Real.Gamma (p + n) :=
  (convolutionTerm_props hp n).2.2 t ht

/-! ### 3. Exponential growth bounds, summability, nonnegativity, and measurability -/

private lemma gamma_add_nat_ge {p : ℝ} (hp : 0 < p) (k : ℕ) :
    Real.Gamma (p + 1) * (k.factorial : ℝ) ≤ Real.Gamma (p + ((k + 1 : ℕ) : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : p + ((k + 2 : ℕ) : ℝ) = (p + ((k + 1 : ℕ) : ℝ)) + 1 := by push_cast; ring
    have hpos : 0 < p + ((k + 1 : ℕ) : ℝ) := by positivity
    rw [h1, Real.Gamma_add_one hpos.ne', Nat.factorial_succ, Nat.cast_mul]
    have hge : ((k + 1 : ℕ) : ℝ) ≤ p + ((k + 1 : ℕ) : ℝ) := by linarith
    calc Real.Gamma (p + 1) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
        = ((k + 1 : ℕ) : ℝ) * (Real.Gamma (p + 1) * (k.factorial : ℝ)) := by ring
      _ ≤ (p + ((k + 1 : ℕ) : ℝ)) * Real.Gamma (p + ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul hge ih (by positivity) hpos.le

private lemma exists_pow_div_gamma_le {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, p ^ n / Real.Gamma (p + n) ≤ M * b ^ n := by
  let M := max (1 / Real.Gamma p) ((p / b) / Real.Gamma (p + 1) * Real.exp (p / b))
  have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  have hGp1 : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨M, hMpos, fun n => ?_⟩
  cases n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, add_zero, mul_one]
    exact le_max_left _ _
  | succ k =>
    have hsum : HasSum (fun m : ℕ => (p / b) ^ m / (m.factorial : ℝ)) (Real.exp (p / b)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (p / b)
    have hterm : (p / b) ^ k / (k.factorial : ℝ) ≤ Real.exp (p / b) := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.le_tsum k (fun m _ => by positivity)
    have hgam : Real.Gamma (p + 1) * (k.factorial : ℝ) ≤ Real.Gamma (p + ((k + 1 : ℕ) : ℝ)) :=
      gamma_add_nat_ge hp k
    have hfk : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    calc p ^ (k + 1) / Real.Gamma (p + ((k + 1 : ℕ) : ℝ))
        ≤ p ^ (k + 1) / (Real.Gamma (p + 1) * (k.factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hgam
      _ = ((p / b) / Real.Gamma (p + 1) * ((p / b) ^ k / (k.factorial : ℝ))) * b ^ (k + 1) := by
          rw [div_pow, pow_succ, pow_succ]
          field_simp [hb.ne', hGp1.ne', hfk.ne']
      _ ≤ ((p / b) / Real.Gamma (p + 1) * Real.exp (p / b)) * b ^ (k + 1) := by
          gcongr
      _ ≤ M * b ^ (k + 1) := by
          gcongr
          exact le_max_right _ _

private lemma summable_series_term {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    Summable (fun n : ℕ => p ^ n / (n.factorial : ℝ) * convolutionTerm p n t) := by
  obtain ⟨M, _, hM⟩ := exists_pow_div_gamma_le hp zero_lt_one
  have hsum_exp : Summable (fun n : ℕ => (M * t ^ (p - 1)) * (t ^ n / (n.factorial : ℝ))) :=
    (NormedSpace.expSeries_div_summable t).mul_left (M * t ^ (p - 1))
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsum_exp
  · exact mul_nonneg (by positivity) (convolutionTerm_nonneg hp n ht)
  · calc p ^ n / (n.factorial : ℝ) * convolutionTerm p n t
        ≤ p ^ n / (n.factorial : ℝ) * (t ^ (p + n - 1) / Real.Gamma (p + n)) := by
          gcongr
          exact convolutionTerm_le hp n ht
      _ = (p ^ n / Real.Gamma (p + n)) * (t ^ (p - 1) * (t ^ n / (n.factorial : ℝ))) := by
          have hrpow : t ^ (p + (n : ℝ) - 1) = t ^ (p - 1) * t ^ n := by
            rw [show p + (n : ℝ) - 1 = (p - 1) + (n : ℝ) by ring, Real.rpow_add ht,
              Real.rpow_natCast]
          rw [hrpow]
          ring
      _ ≤ (M * (1 : ℝ) ^ n) * (t ^ (p - 1) * (t ^ n / (n.factorial : ℝ))) := by
          gcongr
          exact hM n
      _ = (M * t ^ (p - 1)) * (t ^ n / (n.factorial : ℝ)) := by simp [mul_assoc]

private lemma series_le_exp_bound {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 < t →
      (∑' n : ℕ, p ^ n / (n.factorial : ℝ) * convolutionTerm p n t) ≤
        M * t ^ (p - 1) * Real.exp (b * t) := by
  obtain ⟨M, hMpos, hM⟩ := exists_pow_div_gamma_le hp hb
  refine ⟨M, hMpos, fun t ht => ?_⟩
  have hsum_rhs : HasSum (fun n : ℕ => (M * t ^ (p - 1)) * ((b * t) ^ n / (n.factorial : ℝ)))
      (M * t ^ (p - 1) * Real.exp (b * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (b * t)).mul_left (M * t ^ (p - 1))
  rw [← hsum_rhs.tsum_eq]
  refine (summable_series_term hp ht).tsum_le_tsum (fun n => ?_) hsum_rhs.summable
  calc p ^ n / (n.factorial : ℝ) * convolutionTerm p n t
      ≤ p ^ n / (n.factorial : ℝ) * (t ^ (p + n - 1) / Real.Gamma (p + n)) := by
        gcongr
        exact convolutionTerm_le hp n ht
    _ = (p ^ n / Real.Gamma (p + n)) * (t ^ (p - 1) * (t ^ n / (n.factorial : ℝ))) := by
        have hrpow : t ^ (p + (n : ℝ) - 1) = t ^ (p - 1) * t ^ n := by
          rw [show p + (n : ℝ) - 1 = (p - 1) + (n : ℝ) by ring, Real.rpow_add ht,
            Real.rpow_natCast]
        rw [hrpow]
        ring
    _ ≤ (M * b ^ n) * (t ^ (p - 1) * (t ^ n / (n.factorial : ℝ))) := by
        gcongr
        exact hM n
    _ = (M * t ^ (p - 1)) * ((b * t) ^ n / (n.factorial : ℝ)) := by
        rw [mul_pow]
        ring

private lemma inverseMellin_nonneg {p : ℝ} (hp : 0 < p) (x : ℝ) : 0 ≤ inverseMellin p x := by
  unfold inverseMellin
  split_ifs with hx
  · have ht : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
    exact tsum_nonneg (fun n => mul_nonneg (by positivity) (convolutionTerm_nonneg hp n ht))
  · exact le_rfl

private lemma measurable_inverseMellin {p : ℝ} (hp : 0 < p) :
    Measurable (inverseMellin p) := by
  have hpart : ∀ N : ℕ, Measurable (fun x : ℝ =>
      if 0 < x ∧ x < 1 then
        ∑ n ∈ Finset.range N, p ^ n / (n.factorial : ℝ) * convolutionTerm p n (-Real.log x)
      else 0) := by
    intro N
    refine Measurable.ite measurableSet_Ioo ?_ measurable_const
    exact Finset.measurable_sum _ (fun n _ =>
      measurable_const.mul ((convolutionTerm_measurable hp n).comp Real.measurable_log.neg))
  refine measurable_of_tendsto_metrizable hpart (tendsto_pi_nhds.mpr fun x => ?_)
  unfold inverseMellin
  split_ifs with hx
  · exact (summable_series_term hp (neg_pos.mpr (Real.log_neg hx.1 hx.2))).hasSum.tendsto_sum_nat
  · exact tendsto_const_nhds

/-! ### 4. Change of variables `x = exp (-t)` and Laplace transforms on `(0, ∞)` -/

private lemma image_exp_neg_Ioi : (fun t : ℝ => Real.exp (-t)) '' Ioi 0 = Ioo 0 1 := by
  ext x
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Real.exp_pos (-t), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  · rintro ⟨hx0, hx1⟩
    refine ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx0 hx1), ?_⟩
    rw [neg_neg, Real.exp_log hx0]

private lemma integrableOn_Ioo_iff_exp_neg (f : ℝ → ℝ) :
    IntegrableOn f (Ioo 0 1) ↔
      IntegrableOn (fun t : ℝ => Real.exp (-t) * f (Real.exp (-t))) (Ioi 0) := by
  rw [← image_exp_neg_Ioi]
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => Real.exp (-t))
      (-Real.exp (-t)) (Ioi 0) t := by
    intro t _
    simpa using (hasDerivAt_neg t).exp.hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) :=
    fun a _ b _ hab => neg_inj.mp (Real.exp_injective hab)
  rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine integrableOn_congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [abs_neg, abs_of_pos (Real.exp_pos (-t))]

private lemma integral_Ioo_eq_exp_neg (f : ℝ → ℝ) :
    ∫ x in Ioo 0 1, f x = ∫ t in Ioi 0, Real.exp (-t) * f (Real.exp (-t)) := by
  rw [← image_exp_neg_Ioi]
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => Real.exp (-t))
      (-Real.exp (-t)) (Ioi 0) t := by
    intro t _
    simpa using (hasDerivAt_neg t).exp.hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) :=
    fun a _ b _ hab => neg_inj.mp (Real.exp_injective hab)
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  simp [abs_neg, abs_of_pos (Real.exp_pos (-t))]

private lemma integrableOn_exp_neg_mul_rpow {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-s * t) * t ^ (a - 1)) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(s * t)) * (s * t) ^ (a - 1)) (Ioi 0) := by
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) 0 hs).mpr
    rw [mul_zero] at hcomp
    exact hcomp (Real.GammaIntegral_convergent ha)
  have h2 : IntegrableOn (fun t : ℝ =>
      s ^ (-(a - 1)) * (Real.exp (-(s * t)) * (s * t) ^ (a - 1))) (Ioi 0) :=
    h1.const_mul (s ^ (-(a - 1)))
  refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
  dsimp only
  have ht0 : 0 < t := ht
  rw [Real.mul_rpow hs.le ht0.le, ← mul_assoc, mul_comm (s ^ (-(a - 1))) (Real.exp (-(s * t))),
    mul_assoc, ← mul_assoc (s ^ (-(a - 1))) (s ^ (a - 1)), ← Real.rpow_add hs,
    neg_add_cancel, Real.rpow_zero, one_mul, neg_mul]

private lemma integrableOn_exp_neg_mul_digammaKernel {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-s * t) * digammaKernel t) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mono' ?_ ?_
  · exact ((continuous_const.mul continuous_id).rexp.measurable.mul
      measurable_digammaKernel).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (digammaKernel_pos ht).le)]
    calc Real.exp (-s * t) * digammaKernel t
        ≤ Real.exp (-s * t) * 1 := mul_le_mul_of_nonneg_left (digammaKernel_lt_one ht).le
          (Real.exp_pos _).le
      _ = Real.exp (-s * t) := mul_one _

private lemma integrableOn_exp_neg_mul_convolutionTerm {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    (n : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-s * t) * convolutionTerm p n t) (Ioi 0) := by
  have hpn : 0 < p + (n : ℝ) := by positivity
  have hdom : IntegrableOn (fun t : ℝ =>
      Real.exp (-s * t) * (t ^ (p + (n : ℝ) - 1) / Real.Gamma (p + (n : ℝ)))) (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ =>
        Real.exp (-s * t) * t ^ (p + (n : ℝ) - 1) / Real.Gamma (p + (n : ℝ))) (Ioi 0) :=
      (integrableOn_exp_neg_mul_rpow hpn hs).div_const (Real.Gamma (p + (n : ℝ)))
    exact h1.congr_fun (fun t _ => by dsimp only; rw [mul_div_assoc]) measurableSet_Ioi
  refine hdom.mono' ?_ ?_
  · exact ((continuous_const.mul continuous_id).rexp.measurable.mul
      (convolutionTerm_measurable hp n)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (convolutionTerm_nonneg hp n ht))]
    exact mul_le_mul_of_nonneg_left (convolutionTerm_le hp n ht) (Real.exp_pos _).le

private def laplaceKernel (s : ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-s * t) * digammaKernel t

private lemma laplaceKernel_nonneg {s : ℝ} : 0 ≤ laplaceKernel s := by
  unfold laplaceKernel
  exact setIntegral_nonneg measurableSet_Ioi
    (fun t ht => mul_nonneg (Real.exp_pos _).le (digammaKernel_pos ht).le)

private lemma laplaceKernel_le_inv {s : ℝ} (hs : 0 < s) : laplaceKernel s ≤ 1 / s := by
  unfold laplaceKernel
  calc ∫ t in Ioi 0, Real.exp (-s * t) * digammaKernel t
      ≤ ∫ t in Ioi 0, Real.exp (-s * t) := by
        refine setIntegral_mono_on (integrableOn_exp_neg_mul_digammaKernel hs)
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0) measurableSet_Ioi (fun t ht => ?_)
        calc Real.exp (-s * t) * digammaKernel t
            ≤ Real.exp (-s * t) * 1 := mul_le_mul_of_nonneg_left (digammaKernel_lt_one ht).le
              (Real.exp_pos _).le
          _ = Real.exp (-s * t) := mul_one _
    _ = -Real.exp (-s * 0) / (-s) := integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
    _ = 1 / s := by simp [neg_div_neg_eq]

private lemma integral_Ioi_add_left (g : ℝ → ℝ) (u : ℝ) :
    ∫ t in Ioi u, g (t - u) = ∫ v in Ioi 0, g v := by
  have himg : (fun v : ℝ => v + u) '' Ioi 0 = Ioi u := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨v, hv, rfl⟩; linarith
    · intro ht; exact ⟨t - u, sub_pos.mpr ht, sub_add_cancel t u⟩
  rw [← himg]
  have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun v : ℝ => v + u) 1 (Ioi 0) v :=
    fun v _ => ((hasDerivAt_id v).add_const u).hasDerivWithinAt
  have hinj : InjOn (fun v : ℝ => v + u) (Ioi 0) :=
    fun a _ b _ hab => add_right_cancel hab
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  simp

private lemma integrableOn_Ioi_add_left (g : ℝ → ℝ) (u : ℝ) :
    IntegrableOn (fun t : ℝ => g (t - u)) (Ioi u) ↔ IntegrableOn g (Ioi 0) := by
  have himg : (fun v : ℝ => v + u) '' Ioi 0 = Ioi u := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨v, hv, rfl⟩; linarith
    · intro ht; exact ⟨t - u, sub_pos.mpr ht, sub_add_cancel t u⟩
  rw [← himg]
  have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun v : ℝ => v + u) 1 (Ioi 0) v :=
    fun v _ => ((hasDerivAt_id v).add_const u).hasDerivWithinAt
  have hinj : InjOn (fun v : ℝ => v + u) (Ioi 0) :=
    fun a _ b _ hab => add_right_cancel hab
  rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  simp

private lemma integral_exp_neg_mul_convolutionTerm {p s : ℝ} (hp : 0 < p) (hs : 0 < s) (n : ℕ) :
    ∫ t in Ioi 0, Real.exp (-s * t) * convolutionTerm p n t =
      s ^ (-p) * (laplaceKernel s) ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, convolutionTerm]
    have hG : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
    calc ∫ t in Ioi 0, Real.exp (-s * t) * (t ^ (p - 1) / Real.Gamma p)
        = (∫ t in Ioi 0, t ^ (p - 1) * Real.exp (-(s * t))) / Real.Gamma p := by
          rw [← integral_div]
          refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
          rw [neg_mul]
          ring
      _ = ((1 / s) ^ p * Real.Gamma p) / Real.Gamma p := by
          rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hp hs]
      _ = (1 / s) ^ p := mul_div_cancel_right₀ _ hG.ne'
      _ = s ^ (-p) := by rw [one_div, Real.inv_rpow hs.le, Real.rpow_neg hs.le]
  | succ n ih =>
    let F : ℝ → ℝ → ℝ := fun u t =>
      if u < t then
        Real.exp (-s * t) * (convolutionTerm p n (t - u) * digammaKernel u)
      else 0
    have hF_meas : Measurable (Function.uncurry F) := by
      refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
      exact ((continuous_const.mul continuous_id).rexp.measurable.comp measurable_snd).mul
        (((convolutionTerm_measurable hp n).comp (measurable_snd.sub measurable_fst)).mul
          (measurable_digammaKernel.comp measurable_fst))
    have hinner_eq : ∀ u : ℝ, 0 < u →
        (fun t : ℝ => F u t) = (Ioi u).indicator
          (fun t : ℝ => (Real.exp (-s * u) * digammaKernel u) *
            (Real.exp (-s * (t - u)) * convolutionTerm p n (t - u))) := by
      intro u _
      ext t
      simp only [F, Set.indicator_apply, Set.mem_Ioi]
      split_ifs
      · have hexp : Real.exp (-s * u) * Real.exp (-s * (t - u)) = Real.exp (-s * t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc Real.exp (-s * t) * (convolutionTerm p n (t - u) * digammaKernel u)
            = (Real.exp (-s * u) * Real.exp (-s * (t - u))) *
                (convolutionTerm p n (t - u) * digammaKernel u) := by rw [hexp]
          _ = (Real.exp (-s * u) * digammaKernel u) *
                (Real.exp (-s * (t - u)) * convolutionTerm p n (t - u)) := by ring
      · rfl
    have hF_nonneg : ∀ u : ℝ, 0 < u → ∀ t : ℝ, 0 < t → 0 ≤ F u t := by
      intro u hu t _
      simp only [F]
      split_ifs with hlt
      · exact mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (convolutionTerm_nonneg hp n (sub_pos.mpr hlt)) (digammaKernel_pos hu).le)
      · exact le_rfl
    have hF_int_u : ∀ u : ℝ, 0 < u → IntegrableOn (fun t : ℝ => F u t) (Ioi 0) := by
      intro u hu
      rw [hinner_eq u hu, IntegrableOn, integrable_indicator_iff measurableSet_Ioi,
        IntegrableOn, Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hu.le)]
      change IntegrableOn (fun t : ℝ => (Real.exp (-s * u) * digammaKernel u) *
        (Real.exp (-s * (t - u)) * convolutionTerm p n (t - u))) (Ioi u)
      refine Integrable.const_mul ?_ _
      exact (integrableOn_Ioi_add_left (fun v => Real.exp (-s * v) * convolutionTerm p n v) u).mpr
        (integrableOn_exp_neg_mul_convolutionTerm hp hs n)
    have hF_eval_u : ∀ u : ℝ, 0 < u →
        ∫ t in Ioi 0, F u t =
          (Real.exp (-s * u) * digammaKernel u) * (s ^ (-p) * (laplaceKernel s) ^ n) := by
      intro u hu
      rw [hinner_eq u hu, integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hu.le), integral_const_mul,
        integral_Ioi_add_left (fun v => Real.exp (-s * v) * convolutionTerm p n v) u, ih]
    have hF_prod : Integrable (Function.uncurry F)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact hF_int_u u hu
      · have hnorm_eq : EqOn (fun u : ℝ => ∫ t in Ioi 0, ‖F u t‖)
            (fun u : ℝ => (Real.exp (-s * u) * digammaKernel u) *
              (s ^ (-p) * (laplaceKernel s) ^ n)) (Ioi 0) := by
          intro u hu
          dsimp only
          have h1 : ∫ t in Ioi 0, ‖F u t‖ = ∫ t in Ioi 0, F u t :=
            setIntegral_congr_fun measurableSet_Ioi
              (fun t ht => Real.norm_of_nonneg (hF_nonneg u hu t ht))
          rw [h1, hF_eval_u u hu]
        have hmul : IntegrableOn (fun u : ℝ =>
            (Real.exp (-s * u) * digammaKernel u) * (s ^ (-p) * (laplaceKernel s) ^ n)) (Ioi 0) :=
          (integrableOn_exp_neg_mul_digammaKernel hs).mul_const _
        exact hmul.congr_fun hnorm_eq.symm measurableSet_Ioi
    have hswap := MeasureTheory.integral_integral_swap hF_prod
    have hLHS : (∫ u in Ioi 0, ∫ t in Ioi 0, F u t) =
        s ^ (-p) * (laplaceKernel s) ^ (n + 1) := by
      have h1 : ∫ u in Ioi 0, ∫ t in Ioi 0, F u t =
          ∫ u in Ioi 0, (Real.exp (-s * u) * digammaKernel u) *
            (s ^ (-p) * (laplaceKernel s) ^ n) :=
        setIntegral_congr_fun measurableSet_Ioi (fun u hu => hF_eval_u u hu)
      rw [h1, integral_mul_const]
      change laplaceKernel s * (s ^ (-p) * (laplaceKernel s) ^ n) = _
      rw [pow_succ]
      ring
    have hRHS : (∫ t in Ioi 0, ∫ u in Ioi 0, F u t) =
        ∫ t in Ioi 0, Real.exp (-s * t) * convolutionTerm p (n + 1) t := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      simp only [convolutionTerm, ← integral_const_mul]
      have hind : EqOn (fun u : ℝ => F u t)
          ((Ioo 0 t).indicator
            (fun u : ℝ => Real.exp (-s * t) * (convolutionTerm p n (t - u) * digammaKernel u)))
          (Ioi 0) := by
        intro u hu
        simp only [F, Set.indicator_apply, Set.mem_Ioo]
        have hu0 : 0 < u := hu
        by_cases hlt : u < t <;> simp [hu0, hlt]
      rw [setIntegral_congr_fun measurableSet_Ioi hind, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
    rw [← hRHS, ← hswap, hLHS]

/-! ### 5. Real Binet / Gauss identity: `laplaceKernel s = log s - deriv Gamma s / Gamma s` -/

private lemma frullani_exp_integral {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => (Real.exp (-s * t) - Real.exp (-(s + 1) * t)) / t) (Ioi 0) ∧
    ∫ t in Ioi 0, (Real.exp (-s * t) - Real.exp (-(s + 1) * t)) / t =
      Real.log (s + 1) - Real.log s := by
  let G : ℝ → ℝ → ℝ := fun t y => Real.exp (-y * t)
  have hG_meas : Measurable (Function.uncurry G) := by
    dsimp [G, Function.uncurry]
    fun_prop
  have hinner_y : ∀ y ∈ Ioo s (s + 1),
      IntegrableOn (fun t : ℝ => G t y) (Ioi 0) ∧
      ∫ t in Ioi 0, G t y = 1 / y := by
    intro y hy
    have hy0 : 0 < y := lt_trans hs hy.1
    refine ⟨integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hy0) 0, ?_⟩
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hy0) 0]
    simp [neg_div_neg_eq]
  have hG_prod : Integrable (Function.uncurry G)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo s (s + 1)))) := by
    rw [integrable_prod_iff' hG_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact (hinner_y y hy).1
    · have hcont : ContinuousOn (fun y : ℝ => 1 / y) (Icc s (s + 1)) :=
        continuousOn_const.div continuousOn_id (fun y hy => (lt_of_lt_of_le hs hy.1).ne')
      have hint_inv : IntegrableOn (fun y : ℝ => 1 / y) (Ioo s (s + 1)) :=
        hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      refine hint_inv.congr_fun (fun y hy => ?_) measurableSet_Ioo
      dsimp only [Function.uncurry]
      have hnorm : ∫ t in Ioi 0, ‖G t y‖ = ∫ t in Ioi 0, G t y :=
        setIntegral_congr_fun measurableSet_Ioi
          (fun t _ => Real.norm_of_nonneg (Real.exp_pos _).le)
      rw [hnorm, (hinner_y y hy).2]
  have hinner_t : ∀ t ∈ Ioi (0 : ℝ),
      ∫ y in Ioo s (s + 1), G t y = (Real.exp (-s * t) - Real.exp (-(s + 1) * t)) / t := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : s ≤ s + 1)]
    have hd : ∀ y ∈ uIcc s (s + 1),
        HasDerivAt (fun y : ℝ => Real.exp (-y * t) / (-t)) (G t y) y := by
      intro y _
      have h : HasDerivAt (fun y : ℝ => Real.exp (-y * t) / (-t))
          (Real.exp (-y * t) * (-1 * t) / (-t)) y :=
        (((hasDerivAt_id y).neg.mul_const t).exp).div_const (-t)
      refine h.congr_deriv ?_
      dsimp [G]
      rw [neg_one_mul, mul_div_cancel_right₀ _ (neg_ne_zero.mpr ht0.ne')]
    have hint : IntervalIntegrable (fun y : ℝ => G t y) volume s (s + 1) :=
      (by dsimp [G]; fun_prop : Continuous (fun y : ℝ => G t y)).intervalIntegrable s (s + 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    field_simp [ht0.ne']
    ring
  have hint_left_raw : IntegrableOn (fun t : ℝ => ∫ y in Ioo s (s + 1), G t y) (Ioi 0) :=
    hG_prod.integral_prod_left
  have hint_left : IntegrableOn
      (fun t : ℝ => (Real.exp (-s * t) - Real.exp (-(s + 1) * t)) / t) (Ioi 0) :=
    hint_left_raw.congr_fun (fun t ht => hinner_t t ht) measurableSet_Ioi
  refine ⟨hint_left, ?_⟩
  have hswap := MeasureTheory.integral_integral_swap hG_prod
  have h1 : ∫ t in Ioi 0, (Real.exp (-s * t) - Real.exp (-(s + 1) * t)) / t =
      ∫ t in Ioi 0, ∫ y in Ioo s (s + 1), G t y :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hinner_t t ht).symm)
  rw [h1, hswap]
  have h2 : ∫ y in Ioo s (s + 1), ∫ t in Ioi 0, G t y =
      ∫ y in Ioo s (s + 1), y⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioo (fun y hy => by rw [(hinner_y y hy).2, one_div])
  rw [h2, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : s ≤ s + 1),
    integral_inv_of_pos hs (by linarith), Real.log_div (by linarith) hs.ne']

private lemma laplaceKernel_add_one {s : ℝ} (hs : 0 < s) :
    laplaceKernel (s + 1) - laplaceKernel s = Real.log (s + 1) - Real.log s - 1 / s := by
  unfold laplaceKernel
  rw [← integral_sub (integrableOn_exp_neg_mul_digammaKernel (by linarith))
    (integrableOn_exp_neg_mul_digammaKernel hs)]
  have hfrul := frullani_exp_integral hs
  have hexp_int : IntegrableOn (fun t : ℝ => -Real.exp (-s * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).neg
  have hpoint : EqOn (fun t : ℝ =>
      Real.exp (-(s + 1) * t) * digammaKernel t - Real.exp (-s * t) * digammaKernel t)
      (fun t : ℝ =>
        (Real.exp (-s * t) - Real.exp (-(s + 1) * t)) / t + (-Real.exp (-s * t))) (Ioi 0) := by
    intro t ht
    have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
    have hne : 1 - Real.exp (-t) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
    have hexp : Real.exp (-(s + 1) * t) = Real.exp (-s * t) * Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold digammaKernel
    dsimp only
    rw [hexp]
    field_simp [ht0, hne]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_add hfrul.1 hexp_int, hfrul.2,
    integral_neg, integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0]
  simp [neg_div_neg_eq, sub_eq_add_neg]

private lemma complex_digamma_ofReal {s : ℝ} (hs : 0 < s) :
    Complex.digamma (s : ℂ) = ((deriv Real.Gamma s / Real.Gamma s : ℝ) : ℂ) := by
  have hne : ∀ m : ℕ, (s : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have hre := congr_arg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hneR : ∀ m : ℕ, s ≠ -(m : ℝ) := fun m h => by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc : HasDerivAt Complex.Gamma (deriv Complex.Gamma (s : ℂ)) (s : ℂ) :=
    (Complex.differentiableAt_Gamma (s : ℂ) hne).hasDerivAt
  have hr : HasDerivAt Real.Gamma (deriv Real.Gamma s) s :=
    (Real.differentiableAt_Gamma hneR).hasDerivAt
  have hcomp1 : HasDerivAt (fun x : ℝ => Complex.Gamma (x : ℂ)) (deriv Complex.Gamma (s : ℂ)) s :=
    hc.comp_ofReal
  have hcomp2 : HasDerivAt (fun x : ℝ => Complex.Gamma (x : ℂ)) ((deriv Real.Gamma s : ℝ) : ℂ) s := by
    have hfun : (fun x : ℝ => Complex.Gamma (x : ℂ)) = fun x : ℝ => (Real.Gamma x : ℂ) :=
      funext Complex.Gamma_ofReal
    rw [hfun]
    exact hr.ofReal_comp
  have hderiv_eq : deriv Complex.Gamma (s : ℂ) = ((deriv Real.Gamma s : ℝ) : ℂ) :=
    hcomp1.unique hcomp2
  rw [Complex.digamma_def, logDeriv_apply, hderiv_eq, Complex.Gamma_ofReal, Complex.ofReal_div]

private lemma real_digamma_add_one {s : ℝ} (hs : 0 < s) :
    deriv Real.Gamma (s + 1) / Real.Gamma (s + 1) =
      deriv Real.Gamma s / Real.Gamma s + 1 / s := by
  have hne : ∀ m : ℕ, (s : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have hre := congr_arg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := Complex.digamma_apply_add_one (s : ℂ) hne
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, complex_digamma_ofReal hs1,
    complex_digamma_ofReal hs, ← one_div, ← Complex.ofReal_one, ← Complex.ofReal_div,
    ← Complex.ofReal_add] at h
  exact Complex.ofReal_inj.mp h

private lemma real_digamma_bounds {x : ℝ} (hx : 1 < x) :
    Real.log (x - 1) ≤ deriv Real.Gamma x / Real.Gamma x ∧
    deriv Real.Gamma x / Real.Gamma x ≤ Real.log x := by
  let f : ℝ → ℝ := Real.log ∘ Real.Gamma
  have hc : ConvexOn ℝ (Ioi 0) f := Real.convexOn_log_Gamma
  have hx0 : 0 < x := by linarith
  have hne : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m _ => by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hder : DifferentiableAt ℝ f x :=
    (Real.differentiableAt_Gamma hne).log (Real.Gamma_pos_of_pos hx0).ne'
  have hfderiv : deriv f x = deriv Real.Gamma x / Real.Gamma x := by
    change deriv (fun t => Real.log (Real.Gamma t)) x = _
    rw [deriv.log (Real.differentiableAt_Gamma hne) (Real.Gamma_pos_of_pos hx0).ne']
  have hrec : ∀ y : ℝ, 0 < y → f (y + 1) - f y = Real.log y := by
    intro y hy
    simp only [f, Function.comp_apply, Real.Gamma_add_one hy.ne',
      Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne']
    ring
  constructor
  · rw [← hfderiv]
    refine (le_of_eq ?_).trans (hc.slope_le_deriv (show (0 : ℝ) < x - 1 by linarith) hx0
      (by linarith) hder)
    rw [slope_def_field, show x - (x - 1) = (1 : ℝ) by ring, div_one]
    have := hrec (x - 1) (by linarith)
    rw [sub_add_cancel] at this
    exact this.symm
  · rw [← hfderiv]
    refine (hc.deriv_le_slope hx0 (show (0 : ℝ) < x + 1 by linarith) (by linarith) hder).trans
      (le_of_eq ?_)
    rw [slope_def_field, show x + 1 - x = (1 : ℝ) by ring, div_one]
    exact hrec x hx0

private lemma laplaceKernel_eq_log_sub_digamma {s : ℝ} (hs : 0 < s) :
    laplaceKernel s = Real.log s - deriv Real.Gamma s / Real.Gamma s := by
  let g : ℝ → ℝ := fun x => laplaceKernel x - (Real.log x - deriv Real.Gamma x / Real.Gamma x)
  have hper : ∀ x : ℝ, 0 < x → g (x + 1) = g x := by
    intro x hx
    dsimp only [g]
    have h1 := laplaceKernel_add_one hx
    have h2 := real_digamma_add_one hx
    linarith
  have hconst : ∀ n : ℕ, g (s + (n : ℝ)) = g s := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, hper (s + (n : ℝ)) (by positivity), ih]
  have htendL : Tendsto (fun n : ℕ => laplaceKernel (s + ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => laplaceKernel_nonneg)
      (fun n => laplaceKernel_le_inv (by positivity))
    have hinf : Tendsto (fun n : ℕ => s + ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop s
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hinf
  have htendPsi : Tendsto (fun n : ℕ =>
      Real.log (s + ((n + 1 : ℕ) : ℝ)) -
        deriv Real.Gamma (s + ((n + 1 : ℕ) : ℝ)) / Real.Gamma (s + ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have hlow : ∀ n : ℕ, (0 : ℝ) ≤ Real.log (s + ((n + 1 : ℕ) : ℝ)) -
        deriv Real.Gamma (s + ((n + 1 : ℕ) : ℝ)) / Real.Gamma (s + ((n + 1 : ℕ) : ℝ)) := by
      intro n
      have hgt1 : 1 < s + ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith [(real_digamma_bounds hgt1).2]
    have hhigh : ∀ n : ℕ, Real.log (s + ((n + 1 : ℕ) : ℝ)) -
        deriv Real.Gamma (s + ((n + 1 : ℕ) : ℝ)) / Real.Gamma (s + ((n + 1 : ℕ) : ℝ)) ≤
          Real.log (1 + 1 / (s + (n : ℝ))) := by
      intro n
      have hgt1 : 1 < s + ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hsn : 0 < s + (n : ℝ) := by positivity
      have hsub : s + ((n + 1 : ℕ) : ℝ) - 1 = s + (n : ℝ) := by push_cast; ring
      have hbound := (real_digamma_bounds hgt1).1
      rw [hsub] at hbound
      have hdiv : (s + ((n + 1 : ℕ) : ℝ)) / (s + (n : ℝ)) = 1 + 1 / (s + (n : ℝ)) := by
        push_cast
        field_simp [hsn.ne']
        ring
      have hlog : Real.log (s + ((n + 1 : ℕ) : ℝ)) - Real.log (s + (n : ℝ)) =
          Real.log (1 + 1 / (s + (n : ℝ))) := by
        rw [← Real.log_div (by positivity) hsn.ne', hdiv]
      linarith
    have htend_hi : Tendsto (fun n : ℕ => Real.log (1 + 1 / (s + (n : ℝ)))) atTop (𝓝 0) := by
      have hinf : Tendsto (fun n : ℕ => s + (n : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left atTop s tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun n : ℕ => 1 / (s + (n : ℝ))) atTop (𝓝 0) := by
        simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hinf
      have h1 : Tendsto (fun n : ℕ => 1 + 1 / (s + (n : ℝ))) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hinv
      rw [add_zero] at h1
      simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_hi hlow hhigh
  have htend_g : Tendsto (fun n : ℕ => g (s + ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa [sub_zero] using htendL.sub htendPsi
  have hconst_g : Tendsto (fun n : ℕ => g (s + ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (g s)) := by
    simp_rw [hconst]
    exact tendsto_const_nhds
  have hgs : g s = 0 := tendsto_nhds_unique hconst_g htend_g
  dsimp only [g] at hgs
  linarith

/-! ### 6. Real Mellin convergence and exact value on `(0, ∞)` -/

private lemma real_mellin_convergent_and_eq {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x ^ (s - 1) * inverseMellin p x) (Ioi 0) ∧
    ∫ x in Ioi 0, x ^ (s - 1) * inverseMellin p x =
      Real.exp (-p * (deriv Real.Gamma s / Real.Gamma s)) := by
  let g : ℝ → ℝ := fun t => ∑' n : ℕ, p ^ n / (n.factorial : ℝ) * convolutionTerm p n t
  have hF_int : ∀ n : ℕ, IntegrableOn
      (fun t : ℝ => Real.exp (-s * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t))
      (Ioi 0) := by
    intro n
    have h : IntegrableOn (fun t : ℝ =>
        (p ^ n / (n.factorial : ℝ)) * (Real.exp (-s * t) * convolutionTerm p n t)) (Ioi 0) :=
      (integrableOn_exp_neg_mul_convolutionTerm hp hs n).const_mul (p ^ n / (n.factorial : ℝ))
    refine h.congr_fun (fun t _ => by dsimp only; ring) measurableSet_Ioi
  have hF_eval : ∀ n : ℕ,
      ∫ t in Ioi 0, Real.exp (-s * t) * (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t) =
        s ^ (-p) * ((p * laplaceKernel s) ^ n / (n.factorial : ℝ)) := by
    intro n
    have h1 : (fun t : ℝ => Real.exp (-s * t) *
        (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t)) =
        (fun t : ℝ => (p ^ n / (n.factorial : ℝ)) *
          (Real.exp (-s * t) * convolutionTerm p n t)) := by ext t; ring
    rw [h1, integral_const_mul, integral_exp_neg_mul_convolutionTerm hp hs n, mul_pow]
    ring
  have hF_sum : Summable (fun n : ℕ =>
      ∫ t in Ioi 0, ‖Real.exp (-s * t) *
        (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t)‖) := by
    have heq : (fun n : ℕ => ∫ t in Ioi 0, ‖Real.exp (-s * t) *
        (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t)‖) =
        fun n : ℕ => s ^ (-p) * ((p * laplaceKernel s) ^ n / (n.factorial : ℝ)) := by
      ext n
      rw [← hF_eval n]
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      exact Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (by positivity) (convolutionTerm_nonneg hp n ht)))
    rw [heq]
    exact (NormedSpace.expSeries_div_summable (p * laplaceKernel s)).mul_left (s ^ (-p))
  have hlaplace_int : IntegrableOn (fun t : ℝ => Real.exp (-s * t) * g t) (Ioi 0) := by
    obtain ⟨M, hMpos, hM⟩ := series_le_exp_bound hp (half_pos hs)
    have hdom : IntegrableOn (fun t : ℝ => M * (Real.exp (-(s / 2) * t) * t ^ (p - 1))) (Ioi 0) :=
      (integrableOn_exp_neg_mul_rpow hp (half_pos hs)).const_mul M
    have hmeas_g : AEStronglyMeasurable (fun t : ℝ => Real.exp (-s * t) * g t)
        (volume.restrict (Ioi 0)) := by
      have hpart : ∀ N : ℕ, Measurable (fun t : ℝ =>
          if 0 < t then
            Real.exp (-s * t) *
              ∑ n ∈ Finset.range N, p ^ n / (n.factorial : ℝ) * convolutionTerm p n t
          else 0) := by
        intro N
        refine Measurable.ite measurableSet_Ioi ?_ measurable_const
        exact ((continuous_const.mul continuous_id).rexp.measurable).mul
          (Finset.measurable_sum _ (fun n _ => measurable_const.mul (convolutionTerm_measurable hp n)))
      have hmeas_ind : Measurable (fun t : ℝ =>
          if 0 < t then Real.exp (-s * t) * g t else 0) := by
        refine measurable_of_tendsto_metrizable hpart (tendsto_pi_nhds.mpr fun t => ?_)
        split_ifs with ht
        · exact ((summable_series_term hp ht).hasSum.tendsto_sum_nat).const_mul _
        · exact tendsto_const_nhds
      refine hmeas_ind.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp [show 0 < t from ht]
    refine hdom.mono' hmeas_g ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hg0 : 0 ≤ g t :=
      tsum_nonneg (fun n => mul_nonneg (by positivity) (convolutionTerm_nonneg hp n ht))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hg0)]
    calc Real.exp (-s * t) * g t
        ≤ Real.exp (-s * t) * (M * t ^ (p - 1) * Real.exp (s / 2 * t)) :=
          mul_le_mul_of_nonneg_left (hM t ht) (Real.exp_pos _).le
      _ = M * ((Real.exp (-s * t) * Real.exp (s / 2 * t)) * t ^ (p - 1)) := by ring
      _ = M * (Real.exp (-(s / 2) * t) * t ^ (p - 1)) := by
          rw [← Real.exp_add]
          congr 3
          ring
  have hlaplace_eq : ∫ t in Ioi 0, Real.exp (-s * t) * g t =
      Real.exp (-p * (deriv Real.Gamma s / Real.Gamma s)) := by
    have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
    have hpoint : EqOn (fun t : ℝ => Real.exp (-s * t) * g t)
        (fun t : ℝ => ∑' n : ℕ, Real.exp (-s * t) *
          (p ^ n / (n.factorial : ℝ) * convolutionTerm p n t)) (Ioi 0) := by
      intro t _
      exact tsum_mul_left.symm
    rw [setIntegral_congr_fun measurableSet_Ioi hpoint, ← htsum_eq]
    simp_rw [hF_eval]
    rw [tsum_mul_left]
    have hexp_sum : (∑' n : ℕ, (p * laplaceKernel s) ^ n / (n.factorial : ℝ)) =
        Real.exp (p * laplaceKernel s) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (p * laplaceKernel s)).tsum_eq
    rw [hexp_sum, laplaceKernel_eq_log_sub_digamma hs, Real.rpow_def_of_pos hs, ← Real.exp_add]
    congr 1
    ring
  have hind_eq : EqOn (fun x : ℝ => x ^ (s - 1) * inverseMellin p x)
      ((Ioo 0 1).indicator (fun x : ℝ => x ^ (s - 1) * inverseMellin p x)) (Ioi 0) := by
    intro x _
    simp only [Set.indicator_apply, Set.mem_Ioo]
    split_ifs with hx
    · rfl
    · simp [inverseMellin, hx]
  have hcov_eq : EqOn (fun t : ℝ => Real.exp (-t) *
      ((Real.exp (-t)) ^ (s - 1) * inverseMellin p (Real.exp (-t))))
      (fun t : ℝ => Real.exp (-s * t) * g t) (Ioi 0) := by
    intro t ht
    have hmem : 0 < Real.exp (-t) ∧ Real.exp (-t) < 1 :=
      ⟨Real.exp_pos (-t), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
    have hinv : inverseMellin p (Real.exp (-t)) = g t := by
      simp [inverseMellin, hmem, Real.log_exp, g]
    dsimp only
    rw [hinv, ← mul_assoc, ← Real.exp_mul, ← Real.exp_add]
    congr 2
    ring
  have hIoo_int : IntegrableOn (fun x : ℝ => x ^ (s - 1) * inverseMellin p x) (Ioo 0 1) := by
    rw [integrableOn_Ioo_iff_exp_neg]
    exact hlaplace_int.congr_fun hcov_eq.symm measurableSet_Ioi
  have hIoi_int : IntegrableOn (fun x : ℝ => x ^ (s - 1) * inverseMellin p x) (Ioi 0) := by
    rw [integrableOn_congr_fun hind_eq measurableSet_Ioi, IntegrableOn,
      integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
    exact hIoo_int
  refine ⟨hIoi_int, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hind_eq, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self, integral_Ioo_eq_exp_neg,
    setIntegral_congr_fun measurableSet_Ioi hcov_eq, hlaplace_eq]

/-! ### 7. Complex convergence, holomorphy, and identity theorem -/

private lemma complex_mellinConvergent {p : ℝ} (hp : 0 < p) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun x => (inverseMellin p x : ℂ)) s := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (inverseMellin p x : ℂ))
      (volume.restrict (Ioi 0)) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_inverseMellin hp)).aestronglyMeasurable
  rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hmeas]
  refine (real_mellin_convergent_and_eq hp hs).1.congr_fun (fun x _ => ?_) measurableSet_Ioi
  rw [Complex.norm_real, Real.norm_of_nonneg (inverseMellin_nonneg hp x)]

private lemma complex_mellin_ofReal {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    mellin (fun x => (inverseMellin p x : ℂ)) (s : ℂ) =
      Complex.exp (-(p : ℂ) * Complex.digamma (s : ℂ)) := by
  rw [mellin]
  have h1 : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((s : ℂ) - 1) • (inverseMellin p x : ℂ) =
      ((∫ x in Ioi (0 : ℝ), x ^ (s - 1) * inverseMellin p x : ℝ) : ℂ) := by
    have hcoe : ∫ x in Ioi (0 : ℝ), ((x ^ (s - 1) * inverseMellin p x : ℝ) : ℂ) =
        ((∫ x in Ioi (0 : ℝ), x ^ (s - 1) * inverseMellin p x : ℝ) : ℂ) :=
      integral_ofReal
    rw [← hcoe]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hx0,
      Complex.ofReal_mul]
  rw [h1, (real_mellin_convergent_and_eq hp hs).2, complex_digamma_ofReal hs,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]

private lemma isBigO_inverseMellin_zero {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    (fun x : ℝ => (inverseMellin p x : ℂ)) =O[𝓝[>] 0] fun x : ℝ => x ^ (-b) := by
  have hb2 : 0 < b / 2 := half_pos hb
  obtain ⟨M, hMpos, hM⟩ := series_le_exp_bound hp hb2
  have htend : Tendsto (fun t : ℝ => t ^ (p - 1) * Real.exp (-(b / 2) * t)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p - 1) (b / 2) hb2
  have hev_t : ∀ᶠ t : ℝ in atTop, t ^ (p - 1) * Real.exp (-(b / 2) * t) ≤ 1 :=
    (htend.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ h => h.le)
  have hlog_top : Tendsto (fun x : ℝ => -Real.log x) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hev_x : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ),
      x ∈ Ioo (0 : ℝ) 1 ∧ (-Real.log x) ^ (p - 1) * Real.exp (-(b / 2) * (-Real.log x)) ≤ 1 := by
    refine Filter.Eventually.and ?_ (hlog_top.eventually hev_t)
    exact eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  refine Asymptotics.IsBigO.of_bound M (hev_x.mono fun x hx => ?_)
  rcases hx with ⟨⟨hx0, hx1⟩, hbound⟩
  have ht : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx0 hx1)
  have hnorm_lhs : ‖(inverseMellin p x : ℂ)‖ =
      ∑' n : ℕ, p ^ n / (n.factorial : ℝ) * convolutionTerm p n (-Real.log x) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inverseMellin_nonneg hp x)]
    simp [inverseMellin, hx0, hx1]
  have hnorm_rhs : ‖x ^ (-b)‖ = x ^ (-b) :=
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)
  rw [hnorm_lhs, hnorm_rhs]
  have hpow1 : (-Real.log x) ^ (p - 1) ≤ Real.exp (b / 2 * (-Real.log x)) := by
    have hpos : 0 < Real.exp (-(b / 2) * (-Real.log x)) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hbound (Real.exp_pos (b / 2 * (-Real.log x))).le
    rw [mul_assoc, ← Real.exp_add, show -(b / 2) * (-Real.log x) + b / 2 * (-Real.log x) = 0 by ring,
      Real.exp_zero, mul_one, one_mul] at hmul
    exact hmul
  have hexp_eq : Real.exp (b / 2 * (-Real.log x)) * Real.exp (b / 2 * (-Real.log x)) =
      x ^ (-b) := by
    rw [← Real.exp_add, Real.rpow_def_of_pos hx0]
    congr 1
    ring
  calc ∑' n : ℕ, p ^ n / (n.factorial : ℝ) * convolutionTerm p n (-Real.log x)
      ≤ M * (-Real.log x) ^ (p - 1) * Real.exp (b / 2 * (-Real.log x)) := hM (-Real.log x) ht
    _ ≤ M * Real.exp (b / 2 * (-Real.log x)) * Real.exp (b / 2 * (-Real.log x)) := by
        gcongr
    _ = M * x ^ (-b) := by rw [mul_assoc, hexp_eq]

private lemma complex_mellin_eq {p : ℝ} (hp : 0 < p) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x => (inverseMellin p x : ℂ)) s =
      Complex.exp (-(p : ℂ) * Complex.digamma s) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_preconn : IsPreconnected U := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      have hy' : 0 < y.re := hy
      rw [hb1]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb (le_of_lt hy))
  have hloc : LocallyIntegrableOn (fun x : ℝ => (inverseMellin p x : ℂ)) (Ioi 0) := by
    have h1 : IntegrableOn (fun x : ℝ => (inverseMellin p x : ℂ)) (Ioi 0) := by
      have hm := complex_mellinConvergent hp (show (0 : ℝ) < (1 : ℂ).re by simp)
      refine hm.congr_fun (fun x _ => ?_) measurableSet_Ioi
      simp
    exact h1.locallyIntegrableOn
  have htop : ∀ a : ℝ, (fun x : ℝ => (inverseMellin p x : ℂ)) =O[atTop] (· ^ (-a)) := by
    intro a
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have h0 : inverseMellin p x = 0 := by
      simp [inverseMellin, not_lt.mpr hx]
    simp [h0]
  have hdiff_lhs : DifferentiableOn ℂ (mellin (fun x => (inverseMellin p x : ℂ))) U := by
    intro z hz
    have hz_re : 0 < z.re := hz
    exact (mellin_differentiableAt_of_isBigO_rpow hloc (htop (z.re + 1)) (by linarith)
      (isBigO_inverseMellin_zero hp (half_pos hz_re)) (by linarith)).differentiableWithinAt
  have hana_lhs : AnalyticOnNhd ℂ (mellin (fun x => (inverseMellin p x : ℂ))) U :=
    hdiff_lhs.analyticOnNhd hU_open
  have hGamma_ne : ∀ z ∈ U, Complex.Gamma z ≠ 0 := by
    intro z hz
    refine Complex.Gamma_ne_zero (fun m h => ?_)
    have hre := congr_arg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [show 0 < z.re from hz, Nat.cast_nonneg (α := ℝ) m]
  have hGamma_diff : DifferentiableOn ℂ Complex.Gamma U := by
    intro z hz
    refine (Complex.differentiableAt_Gamma z (fun m h => ?_)).differentiableWithinAt
    have hre := congr_arg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [show 0 < z.re from hz, Nat.cast_nonneg (α := ℝ) m]
  have hdigamma_diff : DifferentiableOn ℂ Complex.digamma U := by
    have hfun : Complex.digamma = fun z => deriv Complex.Gamma z / Complex.Gamma z := by
      ext z; rw [Complex.digamma_def, logDeriv_apply]
    rw [hfun]
    exact (hGamma_diff.deriv hU_open).div hGamma_diff hGamma_ne
  have hdiff_rhs : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (-(p : ℂ) * Complex.digamma z)) U :=
    (hdigamma_diff.const_mul (-(p : ℂ))).cexp
  have hana_rhs : AnalyticOnNhd ℂ (fun z : ℂ => Complex.exp (-(p : ℂ) * Complex.digamma z)) U :=
    hdiff_rhs.analyticOnNhd hU_open
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      mellin (fun x => (inverseMellin p x : ℂ)) z =
        Complex.exp (-(p : ℂ) * Complex.digamma z) := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    rcases hV with ⟨W, hW_open, h1W, hWV⟩
    rcases Metric.isOpen_iff.mp hW_open 1 h1W with ⟨r, hr_pos, hr_sub⟩
    let x : ℝ := 1 + r / 2
    have hx_pos : 0 < x := by positivity
    have hx_ne : (x : ℂ) ≠ 1 := by
      intro h
      have hre := congr_arg Complex.re h
      simp only [Complex.ofReal_re, Complex.one_re, x] at hre
      linarith
    have hx_ball : (x : ℂ) ∈ Metric.ball (1 : ℂ) r := by
      rw [Metric.mem_ball, Complex.dist_eq, show (x : ℂ) - 1 = ((r / 2 : ℝ) : ℂ) by
        push_cast [x]; ring, Complex.norm_real, Real.norm_of_nonneg (half_pos hr_pos).le]
      linarith
    exact ⟨(x : ℂ), hWV ⟨hr_sub hx_ball, hx_ne⟩, complex_mellin_ofReal hp hx_pos⟩
  exact hana_lhs.eqOn_of_preconnected_of_frequently_eq hana_rhs hU_preconn
    (show (1 : ℂ) ∈ U by simp [U]) hfreq hs

end

end OMA_mo_220144_Proof

theorem OMA.solution : type_of% @OMA.S_mo_220144.main := by
  intro p hp
  refine ⟨fun t ht => OMA_mo_220144_Proof.summable_series_term hp ht,
    fun x => OMA_mo_220144_Proof.inverseMellin_nonneg hp x,
    fun s hs => ⟨OMA_mo_220144_Proof.complex_mellinConvergent hp hs,
      OMA_mo_220144_Proof.complex_mellin_eq hp hs⟩⟩
