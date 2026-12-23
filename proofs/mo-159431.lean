import OMAStatements.S_mo_159431
import Mathlib

open MeasureTheory Set Filter OMA.S_mo_159431
open scoped Topology BigOperators

namespace RankCounterexample

/-- The CDF of the negative logarithm of an exponential variable with rate a. -/
noncomputable def cumulative (a x : ℝ) : ℝ := Real.exp (-(a * Real.exp (-x)))

noncomputable def rateDensity (a x : ℝ) : ℝ := a * (Real.exp (-x) * cumulative a x)

lemma rateDensity_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < rateDensity a x := by
  unfold rateDensity cumulative
  positivity

lemma cumulative_le_one {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : cumulative a x ≤ 1 := by
  rw [cumulative, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg ha (Real.exp_pos _).le))

lemma cumulative_deriv (a x : ℝ) : HasDerivAt (cumulative a) (rateDensity a x) x := by
  have hn : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
  have h := (((hn.exp).const_mul a).neg).exp
  convert h using 1
  · rfl
  · simp only [rateDensity, cumulative, Pi.neg_apply]
    ring

lemma rateDensity_integrable {a : ℝ} (ha : 0 < a) : Integrable (rateDensity a) := by
  have hc : Continuous (rateDensity a) := by unfold rateDensity cumulative; fun_prop
  refine integrable_of_intervalIntegral_norm_bounded (l := atTop) (a := fun x : ℝ => -x)
    (b := id) 1 (fun i => hc.integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id ?_
  apply Eventually.of_forall
  intro t
  change (∫ x in (-t)..t, ‖rateDensity a x‖) ≤ 1
  simp only [Real.norm_eq_abs, abs_of_pos (rateDensity_pos ha _)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => cumulative_deriv a x)
    (hc.intervalIntegrable _ _)]
  exact sub_le_self _ (Real.exp_pos _).le |>.trans (cumulative_le_one ha.le _)

lemma cumulative_bot {a : ℝ} (ha : 0 < a) : Tendsto (cumulative a) atBot (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.exp (-x)) atBot atTop :=
    Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
  have h' : Tendsto (fun x : ℝ => -a * Real.exp (-x)) atBot atBot :=
    h.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
  change Tendsto (fun x => Real.exp (-(a * Real.exp (-x)))) atBot (𝓝 0)
  simpa only [neg_mul, Function.comp_def] using Real.tendsto_exp_atBot.comp h'

lemma cumulative_top (a : ℝ) : Tendsto (cumulative a) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  change Tendsto (fun x => Real.exp (-(a * Real.exp (-x)))) atTop (𝓝 1)
  simpa only [Function.comp_def, mul_zero, neg_zero, Real.exp_zero] using
    (Real.continuous_exp.continuousAt.tendsto.comp ((h.const_mul a).neg))

lemma rateDensity_integral {a : ℝ} (ha : 0 < a) : (∫ x : ℝ, rateDensity a x) = 1 := by
  simpa using integral_of_hasDerivAt_of_tendsto (cumulative_deriv a)
    (rateDensity_integrable ha) (cumulative_bot ha) (cumulative_top a)

lemma cdf_rateDensity {a : ℝ} (ha : 0 < a) (x : ℝ) :
    cdf (rateDensity a) x = cumulative a x := by
  simpa [cdf] using integral_Iic_of_hasDerivAt_of_tendsto'
    (a := x) (fun t _ => cumulative_deriv a t) (rateDensity_integrable ha).integrableOn (cumulative_bot ha)

lemma rateDensity_mlr {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    StrictMLRP (rateDensity a) (rateDensity b) := by
  intro x y hxy
  have ha := hb.trans hba
  apply (div_lt_div_iff₀ (rateDensity_pos ha y) (rateDensity_pos hb y)).2
  have h : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (neg_lt_neg hxy)
  have H : -(a * Real.exp (-x)) + -(b * Real.exp (-y)) <
      -(b * Real.exp (-x)) + -(a * Real.exp (-y)) := by
    nlinarith [mul_pos (sub_pos.mpr hba) (sub_pos.mpr h)]
  have He := Real.exp_lt_exp.mpr H
  rw [Real.exp_add, Real.exp_add] at He
  unfold rateDensity cumulative
  convert mul_lt_mul_of_pos_left He
    (show 0 < a * b * Real.exp (-x) * Real.exp (-y) by positivity) using 1 <;> ring

lemma cumulative_mul (a b x : ℝ) : cumulative a x * cumulative b x = cumulative (a + b) x := by
  rw [cumulative, cumulative, cumulative, ← Real.exp_add]
  congr 1
  ring

noncomputable def densityTimesCdf (a b x : ℝ) : ℝ := rateDensity a x * cumulative b x

lemma densityTimesCdf_eq {a b : ℝ} (h : 0 < a + b) :
    densityTimesCdf a b = fun x => (a / (a + b)) * rateDensity (a + b) x := by
  ext x
  unfold densityTimesCdf rateDensity
  rw [show a * (Real.exp (-x) * cumulative a x) * cumulative b x =
      a * (Real.exp (-x) * (cumulative a x * cumulative b x)) by ring, cumulative_mul]
  field_simp

lemma densityTimesCdf_integrable {a b : ℝ} (h : 0 < a + b) : Integrable (densityTimesCdf a b) := by
  rw [densityTimesCdf_eq h]
  exact (rateDensity_integrable h).const_mul _

lemma densityTimesCdf_integral {a b : ℝ} (h : 0 < a + b) : (∫ x : ℝ, densityTimesCdf a b x) = a / (a + b) := by
  rw [densityTimesCdf_eq h, integral_const_mul, rateDensity_integral h, mul_one]

/-- Expand the survival factor and integrate each resulting product. -/
lemma one_exceeds {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (∫ x : ℝ, rateDensity a x * (1 - cumulative b x) * (cumulative c x * cumulative d x)) =
      a / (a + (c + d)) - a / (a + (b + (c + d))) := by
  have h₁ : 0 < a + (c + d) := by linarith
  have h₂ : 0 < a + (b + (c + d)) := by linarith
  have heq : (fun x : ℝ => rateDensity a x * (1 - cumulative b x) * (cumulative c x * cumulative d x)) =
      densityTimesCdf a (c + d) - densityTimesCdf a (b + (c + d)) := by
    ext x
    simp only [Pi.sub_apply, densityTimesCdf, ← cumulative_mul]
    ring
  rw [heq, integral_sub' (densityTimesCdf_integrable h₁) (densityTimesCdf_integrable h₂),
    densityTimesCdf_integral h₁, densityTimesCdf_integral h₂]

/-- Expand the two survival factors by inclusion-exclusion. -/
lemma two_exceed {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (∫ x : ℝ, rateDensity a x * ((1 - cumulative b x) * (1 - cumulative c x)) * cumulative d x) =
      a / (a + d) - a / (a + (b + d)) - a / (a + (c + d)) + a / (a + (b + (c + d))) := by
  have h₁ : 0 < a + d := by linarith
  have h₂ : 0 < a + (b + d) := by linarith
  have h₃ : 0 < a + (c + d) := by linarith
  have h₄ : 0 < a + (b + (c + d)) := by linarith
  have heq : (fun x : ℝ => rateDensity a x * ((1 - cumulative b x) * (1 - cumulative c x)) * cumulative d x) =
      densityTimesCdf a d - densityTimesCdf a (b + d) - densityTimesCdf a (c + d) + densityTimesCdf a (b + (c + d)) := by
    ext x
    simp only [Pi.sub_apply, Pi.add_apply, densityTimesCdf, ← cumulative_mul]
    ring
  have hi₁ := densityTimesCdf_integrable h₁
  have hi₂ := densityTimesCdf_integrable h₂
  have hi₃ := densityTimesCdf_integrable h₃
  have hi₄ := densityTimesCdf_integrable h₄
  rw [heq, integral_add' ((hi₁.sub hi₂).sub hi₃) hi₄,
    integral_sub' (hi₁.sub hi₂) hi₃, integral_sub' hi₁ hi₂,
    densityTimesCdf_integral h₁, densityTimesCdf_integral h₂,
    densityTimesCdf_integral h₃, densityTimesCdf_integral h₄]

noncomputable def rate (i : Fin 4) : ℝ := ![17, 16, 2, 1] i

lemma rate_pos (i : Fin 4) : 0 < rate i := by
  fin_cases i <;> norm_num [rate]

lemma rate_anti {i j : Fin 4} (h : i < j) : rate j < rate i := by
  fin_cases i <;> fin_cases j <;> norm_num [rate] at *

noncomputable def density (i : Fin 4) : ℝ → ℝ := rateDensity (rate i)

lemma rate_zero : rate 0 = 17 := rfl
lemma rate_one : rate 1 = 16 := rfl
lemma rate_two : rate 2 = 2 := rfl
lemma rate_three : rate 3 = 1 := rfl

lemma density_cdf (i : Fin 4) (x : ℝ) : cdf (density i) x = cumulative (rate i) x :=
  cdf_rateDensity (rate_pos i) x

lemma case_2_1 : rankProb density (2 : Fin 4) (1 : Fin 4) = 191 / 1995 := by
  have hp : (Finset.univ.erase (2 : Fin 4)).powersetCard 1 = {{0}, {1}, {3}} := by decide
  have hc0 : (Finset.univ.erase (2 : Fin 4)) \ {0} = {1, 3} := by decide
  have hc1 : (Finset.univ.erase (2 : Fin 4)) \ {1} = {0, 3} := by decide
  have hc2 : (Finset.univ.erase (2 : Fin 4)) \ {3} = {0, 1} := by decide
  change (∑ S ∈ (Finset.univ.erase (2 : Fin 4)).powersetCard 1,
    ∫ x : ℝ, density 2 x * (∏ j ∈ S, (1 - cdf (density j) x)) *
      (∏ l ∈ (Finset.univ.erase (2 : Fin 4)) \ S, cdf (density l) x)) = _
  simp (disch := decide) only [hp, Finset.sum_insert, Finset.sum_singleton, hc0, hc1, hc2,
    Finset.prod_insert, Finset.prod_singleton, density_cdf]
  simp only [density, rate_zero, rate_one, rate_two, rate_three]
  norm_num [one_exceeds, two_exceed]

lemma case_2_2 : rankProb density (2 : Fin 4) (2 : Fin 4) = 6283 / 11970 := by
  have hp : (Finset.univ.erase (2 : Fin 4)).powersetCard 2 = {{0, 1}, {0, 3}, {1, 3}} := by decide
  have hc0 : (Finset.univ.erase (2 : Fin 4)) \ {0, 1} = {3} := by decide
  have hc1 : (Finset.univ.erase (2 : Fin 4)) \ {0, 3} = {1} := by decide
  have hc2 : (Finset.univ.erase (2 : Fin 4)) \ {1, 3} = {0} := by decide
  change (∑ S ∈ (Finset.univ.erase (2 : Fin 4)).powersetCard 2,
    ∫ x : ℝ, density 2 x * (∏ j ∈ S, (1 - cdf (density j) x)) *
      (∏ l ∈ (Finset.univ.erase (2 : Fin 4)) \ S, cdf (density l) x)) = _
  simp (disch := decide) only [hp, Finset.sum_insert, Finset.sum_singleton, hc0, hc1, hc2,
    Finset.prod_insert, Finset.prod_singleton, density_cdf]
  simp only [density, rate_zero, rate_one, rate_two, rate_three]
  norm_num [one_exceeds, two_exceed]

lemma case_3_1 : rankProb density (3 : Fin 4) (1 : Fin 4) = 236 / 4845 := by
  have hp : (Finset.univ.erase (3 : Fin 4)).powersetCard 1 = {{0}, {1}, {2}} := by decide
  have hc0 : (Finset.univ.erase (3 : Fin 4)) \ {0} = {1, 2} := by decide
  have hc1 : (Finset.univ.erase (3 : Fin 4)) \ {1} = {0, 2} := by decide
  have hc2 : (Finset.univ.erase (3 : Fin 4)) \ {2} = {0, 1} := by decide
  change (∑ S ∈ (Finset.univ.erase (3 : Fin 4)).powersetCard 1,
    ∫ x : ℝ, density 3 x * (∏ j ∈ S, (1 - cdf (density j) x)) *
      (∏ l ∈ (Finset.univ.erase (3 : Fin 4)) \ S, cdf (density l) x)) = _
  simp (disch := decide) only [hp, Finset.sum_insert, Finset.sum_singleton, hc0, hc1, hc2,
    Finset.prod_insert, Finset.prod_singleton, density_cdf]
  simp only [density, rate_zero, rate_one, rate_two, rate_three]
  norm_num [one_exceeds, two_exceed]

lemma case_3_2 : rankProb density (3 : Fin 4) (2 : Fin 4) = 913 / 3420 := by
  have hp : (Finset.univ.erase (3 : Fin 4)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by decide
  have hc0 : (Finset.univ.erase (3 : Fin 4)) \ {0, 1} = {2} := by decide
  have hc1 : (Finset.univ.erase (3 : Fin 4)) \ {0, 2} = {1} := by decide
  have hc2 : (Finset.univ.erase (3 : Fin 4)) \ {1, 2} = {0} := by decide
  change (∑ S ∈ (Finset.univ.erase (3 : Fin 4)).powersetCard 2,
    ∫ x : ℝ, density 3 x * (∏ j ∈ S, (1 - cdf (density j) x)) *
      (∏ l ∈ (Finset.univ.erase (3 : Fin 4)) \ S, cdf (density l) x)) = _
  simp (disch := decide) only [hp, Finset.sum_insert, Finset.sum_singleton, hc0, hc1, hc2,
    Finset.prod_insert, Finset.prod_singleton, density_cdf]
  simp only [density, rate_zero, rate_one, rate_two, rate_three]
  norm_num [one_exceeds, two_exceed]

end RankCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159431.main) := by
  intro h
  open RankCounterexample in
  have hp := h 4 density (fun i => rateDensity_pos (rate_pos i))
    (fun i => rateDensity_integrable (rate_pos i)) (fun i => rateDensity_integral (rate_pos i))
    (fun _ j hij => rateDensity_mlr (rate_pos j) (rate_anti hij))
    (2 : Fin 4) (3 : Fin 4) (by decide) (1 : Fin 4) (2 : Fin 4) (by decide)
  rw [RankCounterexample.case_2_1, RankCounterexample.case_2_2,
    RankCounterexample.case_3_1, RankCounterexample.case_3_2] at hp
  norm_num at hp
