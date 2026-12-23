import OMAStatements.S_mo_272122
import Mathlib

open scoped BigOperators
open MeasureTheory
open scoped NNReal ENNReal

namespace OMA.S_mo_272122

theorem pointwise (μ L ε x : ℝ) (hμ : 0 < μ) (hL : 0 < L) (hε : 0 < ε)
    (h3 : 3 * ε = Real.exp (-L)) (hx1 : 2 * ε ≤ x) (hx2 : x ≤ 3 * ε) :
    logPotential μ ((Set.Icc 0 ε).indicator (fun _ => (1 : ℝ))) x ≤
      -(L / (3 * ε) ^ μ) * ε := by
  set g : ℝ → ℝ := fun y => Real.log |y - x| / |y - x| ^ μ
  have heq : (fun y => (Set.Icc 0 ε).indicator (fun _ => (1 : ℝ)) y * Real.log |y - x| /
      |y - x| ^ μ) = (Set.Icc 0 ε).indicator g := by
    funext y
    by_cases hy : y ∈ Set.Icc 0 ε
    · simp [Set.indicator_of_mem hy, g]
    · simp [Set.indicator_of_notMem hy]
  unfold logPotential
  rw [heq, MeasureTheory.integral_indicator measurableSet_Icc]
  have hpos : ∀ y ∈ Set.Icc 0 ε, 0 < |y - x| := by
    intro y hy
    rw [abs_pos]; intro h; linarith [hy.2]
  have hcont : ContinuousOn g (Set.Icc 0 ε) := by
    apply ContinuousOn.div
    · exact ((continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn).log
        (fun y hy => (hpos y hy).ne')
    · exact ((continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn).rpow_const
        (fun y hy => Or.inr hμ.le)
    · exact fun y hy => (Real.rpow_pos_of_pos (hpos y hy) μ).ne'
  have hbound : ∀ y ∈ Set.Icc 0 ε, g y ≤ -(L / (3 * ε) ^ μ) := by
    intro y hy
    have hd : |y - x| = x - y := by rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.2])]
    have hd1 : ε ≤ x - y := by linarith [hy.2]
    have hd2 : x - y ≤ 3 * ε := by linarith [hy.1]
    have hdpos : 0 < x - y := by linarith
    simp only [g, hd]
    have hlog : Real.log (x - y) ≤ -L := by
      rw [← Real.log_exp (-L), ← h3]
      exact Real.log_le_log hdpos hd2
    have hpow : (x - y) ^ μ ≤ (3 * ε) ^ μ := Real.rpow_le_rpow hdpos.le hd2 hμ.le
    have hpp : 0 < (x - y) ^ μ := Real.rpow_pos_of_pos hdpos μ
    calc Real.log (x - y) / (x - y) ^ μ ≤ -L / (x - y) ^ μ :=
          div_le_div_of_nonneg_right hlog hpp.le
      _ ≤ -(L / (3 * ε) ^ μ) := by
          rw [neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hL.le hpp hpow
  calc ∫ y in Set.Icc 0 ε, g y ≤ ∫ y in Set.Icc 0 ε, -(L / (3 * ε) ^ μ) :=
        MeasureTheory.setIntegral_mono_on (hcont.integrableOn_Icc) (by simp)
          measurableSet_Icc hbound
    _ = -(L / (3 * ε) ^ μ) * ε := by
        simp [Real.volume_Icc, hε.le]
        ring


end OMA.S_mo_272122

open OMA.S_mo_272122

theorem OMA.solution : type_of% @OMA.S_mo_272122.main := by
  intro p q hp hpq ⟨C, hC⟩
  set μ := 1 + 1 / q - 1 / p with hμdef
  have hq : 1 < q := hp.trans hpq
  have hμ : 0 < μ := by
    have : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    have : 0 < 1 / q := by positivity
    linarith
  set L : ℝ := (3 : ℝ) ^ μ * ((C : ℝ) + 1) with hLdef
  have hL : 0 < L := by positivity
  set ε : ℝ := Real.exp (-L) / 3 with hεdef
  have hε : 0 < ε := by positivity
  have h3 : 3 * ε = Real.exp (-L) := by rw [hεdef]; ring
  set K : ℝ := L / (3 * ε) ^ μ
  have hK : 0 < K := by positivity
  set f := (Set.Icc 0 ε).indicator (fun _ => (1 : ℝ))
  have hf : MemLp f (ENNReal.ofReal p) := memLp_indicator_const _ measurableSet_Icc 1
    (Or.inr (by simp [Real.volume_Icc]))
  have h1 := hC f hf
  have hfnorm : eLpNorm f (ENNReal.ofReal p) volume = ENNReal.ofReal (ε ^ (1 / p)) := by
    rw [eLpNorm_indicator_const measurableSet_Icc (by simp; linarith) (by simp),
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), sub_zero,
      ENNReal.ofReal_rpow_of_nonneg hε.le (by positivity)]
    simp
  have hlow : eLpNorm ((Set.Icc (2 * ε) (3 * ε)).indicator (fun _ => K * ε)) (ENNReal.ofReal q)
      volume ≤ eLpNorm (logPotential μ f) (ENNReal.ofReal q) volume := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ Set.Icc (2 * ε) (3 * ε)
    · rw [Set.indicator_of_mem hx]
      have := pointwise μ L ε x hμ hL hε h3 hx.1 hx.2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [abs_of_neg (by nlinarith)]
      linarith
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
  have hlown : eLpNorm ((Set.Icc (2 * ε) (3 * ε)).indicator (fun _ => K * ε)) (ENNReal.ofReal q)
      volume = ENNReal.ofReal (K * ε * ε ^ (1 / q)) := by
    rw [eLpNorm_indicator_const measurableSet_Icc (by simp; linarith) (by simp),
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      show 3 * ε - 2 * ε = ε by ring,
      ENNReal.ofReal_rpow_of_nonneg hε.le (by positivity), ENNReal.ofReal_mul (by positivity),
      Real.enorm_of_nonneg (by positivity)]
  have key := hlow.trans h1
  rw [hlown, hfnorm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  -- K * ε * ε^(1/q) = (C+1) * ε^(1/p)
  have hcomp : K * ε * ε ^ (1 / q) = ((C : ℝ) + 1) * ε ^ (1 / p) := by
    have e1 : (3 * ε) ^ μ = (3 : ℝ) ^ μ * ε ^ μ := Real.mul_rpow (by norm_num) hε.le
    have e2 : ε ^ (1 / p) = ε * ε ^ (1 / q) / ε ^ μ := by
      rw [hμdef, Real.rpow_sub hε, Real.rpow_add hε, Real.rpow_one]
      field_simp
    have h3pos : 0 < (3 : ℝ) ^ μ := by positivity
    have hεμ : 0 < ε ^ μ := by positivity
    rw [e2]
    simp only [K, e1, hLdef]
    field_simp
  rw [hcomp] at key
  have : 0 < ε ^ (1 / p) := by positivity
  nlinarith
