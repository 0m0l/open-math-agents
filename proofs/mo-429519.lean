import OMAStatements.S_mo_429519

-- Adapted from the Apache-2.0 open batch PR #192093 by xor2k.

/-!
Following the two-component construction in
[Ofer Zeitouni's MathOverflow answer](https://mathoverflow.net/q/429519),
use Gaussians of variance `n` and means `0` and `n`, with relative weights
`1` and `exp (-n)`. The Gaussian variance gives a strictly convex quadratic
term, and the relative weight places the corner of the limiting cumulant at `1`.
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open OMA.S_mo_429519
open scoped ENNReal NNReal

namespace Mo429519

private noncomputable def weight (n : ℕ) : ℝ := Real.exp (-(n : ℝ))

private noncomputable def law (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 + weight n)⁻¹ •
    (gaussianReal 0 (n : ℝ≥0) + ENNReal.ofReal (weight n) • gaussianReal n (n : ℝ≥0))

private noncomputable def cumulant (t : ℝ) : ℝ := t ^ 2 / 2 + max 0 (t - 1)

private lemma weight_pos (n : ℕ) : 0 < weight n := Real.exp_pos _

private lemma law_probability (n : ℕ) : IsProbabilityMeasure (law n) := by
  have hw := weight_pos n
  have hd : 0 < 1 + weight n := by positivity
  constructor
  simp only [law, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul, mul_one]
  calc
    _ = ENNReal.ofReal ((1 + weight n)⁻¹ * (1 + weight n)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one hw.le,
        ENNReal.ofReal_one]
    _ = 1 := by rw [inv_mul_cancel₀ hd.ne', ENNReal.ofReal_one]

private lemma law_integrable (n : ℕ) (t : ℝ) :
    Integrable (fun x => Real.exp (t * x)) (law n) := by
  unfold law
  exact ((integrable_exp_mul_gaussianReal t).add_measure
    ((integrable_exp_mul_gaussianReal t).smul_measure ENNReal.ofReal_ne_top)).smul_measure
      ENNReal.ofReal_ne_top

private lemma integral_law (n : ℕ) {f : ℝ → ℝ}
    (h₀ : Integrable f (gaussianReal 0 (n : ℝ≥0)))
    (h₁ : Integrable f (gaussianReal n (n : ℝ≥0))) :
    (∫ x, f x ∂law n) =
      ((∫ x, f x ∂gaussianReal 0 (n : ℝ≥0)) +
        weight n * ∫ x, f x ∂gaussianReal n (n : ℝ≥0)) / (1 + weight n) := by
  have hw := weight_pos n
  rw [law, integral_smul_measure,
    integral_add_measure h₀ (h₁.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal hw.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 + weight n)⁻¹)]
  rw [div_eq_mul_inv, mul_comm]

private lemma law_mgf (n : ℕ) (t : ℝ) :
    mgf id (law n) t =
      Real.exp ((n : ℝ) * (t ^ 2 / 2)) * (1 + Real.exp ((n : ℝ) * (t - 1))) /
        (1 + weight n) := by
  change (∫ x, Real.exp (t * x) ∂law n) = _
  rw [integral_law n (integrable_exp_mul_gaussianReal t) (integrable_exp_mul_gaussianReal t)]
  change (mgf id (gaussianReal 0 (n : ℝ≥0)) t +
    weight n * mgf id (gaussianReal n (n : ℝ≥0)) t) / (1 + weight n) = _
  simp only [mgf_id_gaussianReal, NNReal.coe_natCast, zero_mul, zero_add]
  congr 1
  rw [mul_add, mul_one, weight, ← Real.exp_add, ← Real.exp_add]
  congr 1 <;> ring_nf

private lemma law_cgf (n : ℕ) (t : ℝ) :
    cgf id (law n) t = (n : ℝ) * (t ^ 2 / 2) +
      Real.log (1 + Real.exp ((n : ℝ) * (t - 1))) -
      Real.log (1 + Real.exp ((n : ℝ) * (-1))) := by
  have hw := weight_pos n
  rw [cgf, law_mgf, Real.log_div (by positivity) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, weight, mul_neg_one]

private lemma log_sum_exp_bounds (x : ℝ) :
    max 0 x ≤ Real.log (1 + Real.exp x) ∧
      Real.log (1 + Real.exp x) ≤ max 0 x + Real.log 2 := by
  constructor
  · refine max_le (Real.log_nonneg (by linarith [Real.exp_pos x])) ?_
    calc
      x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith)
  · have h₀ := Real.exp_le_exp.mpr (le_max_left 0 x)
    have h₁ := Real.exp_le_exp.mpr (le_max_right 0 x)
    rw [Real.exp_zero] at h₀
    calc
      Real.log (1 + Real.exp x) ≤ Real.log (Real.exp (max 0 x) * 2) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = _ := by rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp]

private lemma log_sum_exp_limit (t : ℝ) :
    Tendsto (fun n : ℕ => Real.log (1 + Real.exp ((n : ℝ) * t)) / (n : ℝ))
      atTop (𝓝 (max 0 t)) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      max 0 t ≤ Real.log (1 + Real.exp ((n : ℝ) * t)) / (n : ℝ) ∧
      Real.log (1 + Real.exp ((n : ℝ) * t)) / (n : ℝ) ≤ max 0 t + Real.log 2 / (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hmul : (n : ℝ) * max 0 t = max 0 ((n : ℝ) * t) := by
      rw [mul_max_of_nonneg _ _ hn'.le, mul_zero]
    have hnorm : max 0 ((n : ℝ) * t) / (n : ℝ) = max 0 t := by
      rw [← hmul, mul_comm, mul_div_cancel_right₀ _ hn'.ne']
    obtain ⟨hl, hu⟩ := log_sum_exp_bounds ((n : ℝ) * t)
    constructor
    · rw [← hnorm]
      exact div_le_div_of_nonneg_right hl hn'.le
    · rw [← hnorm, ← add_div]
      exact div_le_div_of_nonneg_right hu hn'.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
  simpa only [add_zero] using tendsto_const_nhds.add
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))

private lemma law_cgf_limit (t : ℝ) :
    Tendsto (fun n : ℕ => cgf id (law n) t / (n : ℝ)) atTop (𝓝 (cumulant t)) := by
  have hlim := (tendsto_const_nhds (x := t ^ 2 / 2)).add (log_sum_exp_limit (t - 1))
  have hlim := hlim.sub (log_sum_exp_limit (-1))
  simp only [show max (0 : ℝ) (-1) = 0 by norm_num, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [law_cgf, sub_div, add_div, mul_comm (n : ℝ) (t ^ 2 / 2), mul_div_cancel_right₀ _ hn']

private lemma cumulant_strictConvex : StrictConvexOn ℝ univ cumulant := by
  have hsq : StrictConvexOn ℝ univ (fun t : ℝ => t ^ 2) :=
    (show Even (2 : ℕ) by decide).strictConvexOn_pow (by decide)
  have hquad : StrictConvexOn ℝ univ (fun t : ℝ => t ^ 2 / 2) := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    simpa only [smul_eq_mul, add_div, mul_div_assoc] using
      div_lt_div_of_pos_right (hsq.2 hx hy hxy ha hb hab) (by norm_num : (0 : ℝ) < 2)
  have hshift : ConvexOn ℝ univ (fun t : ℝ => t - 1) := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    linarith
  exact hquad.add_convexOn ((convexOn_const 0 convex_univ).sup hshift)

private lemma gaussian_tail (n : ℕ) (m a t : ℝ) (ht : 0 ≤ t) :
    gaussianReal m (n : ℝ≥0) (Ici a) ≤
      ENNReal.ofReal (Real.exp (-t * a + (m * t + (n : ℝ) * t ^ 2 / 2))) := by
  have h := measure_ge_le_exp_mul_mgf (X := id) (μ := gaussianReal m (n : ℝ≥0))
    a ht (integrable_exp_mul_gaussianReal t)
  rw [mgf_id_gaussianReal, ← Real.exp_add, NNReal.coe_natCast] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal m (n : ℝ≥0)) (Ici a))]
  exact ENNReal.ofReal_le_ofReal h

/-- The Chernoff tilts `3/2` and `1/2` give the same exponent after weighting. -/
private lemma law_tail (n : ℕ) :
    law n (Ici ((n : ℝ) * (3 / 2))) ≤ ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * (9 / 8))) := by
  let a := (n : ℝ) * (3 / 2)
  have h₀ := gaussian_tail n 0 a (3 / 2) (by norm_num)
  have h₁ := gaussian_tail n (n : ℝ) a (1 / 2) (by norm_num)
  rw [show -(3 / 2 : ℝ) * a + (0 * (3 / 2) + (n : ℝ) * (3 / 2) ^ 2 / 2) =
    -(n : ℝ) * (9 / 8) by dsimp [a]; ring] at h₀
  rw [show -(1 / 2 : ℝ) * a + ((n : ℝ) * (1 / 2) + (n : ℝ) * (1 / 2) ^ 2 / 2) =
    -(n : ℝ) / 8 by dsimp [a]; ring] at h₁
  have hnorm : ENNReal.ofReal (1 + weight n)⁻¹ ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (by linarith [weight_pos n]))
  change law n (Ici a) ≤ _
  rw [law, Measure.smul_apply, Measure.add_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  calc
    _ ≤ 1 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * (9 / 8))) +
        ENNReal.ofReal (weight n) * ENNReal.ofReal (Real.exp (-(n : ℝ) / 8))) :=
      mul_le_mul' hnorm (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    _ = _ := by
      rw [one_mul, ← ENNReal.ofReal_mul (weight_pos n).le, weight, ← Real.exp_add,
        show -(n : ℝ) + -(n : ℝ) / 8 = -(n : ℝ) * (9 / 8) by ring,
        ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      congr 1
      ring

private lemma scaledLog_le_tail {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞}
    (hp : p ≤ ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * (9 / 8)))) :
    scaledLog n p ≤ ((Real.log 2 / (n : ℝ) - 9 / 8 : ℝ) : EReal) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold scaledLog
  calc
    _ ≤ ((1 / (n : ℝ) : ℝ) : EReal) *
        (ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * (9 / 8)))).log :=
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone hp) (by positivity)
    _ = _ := by
      rw [ENNReal.log_ofReal_of_pos (by positivity),
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, ← EReal.coe_mul]
      congr 1
      field_simp
      ring

private lemma liminf_le_tail_rate (events : ℕ → Set ℝ)
    (hsub : ∀ᶠ n in atTop, events n ⊆ Ici ((n : ℝ) * (3 / 2))) :
    liminf (fun n => scaledLog n (law n (events n))) atTop ≤ ((-9 / 8 : ℝ) : EReal) := by
  have hlim : Tendsto (fun n : ℕ => ((Real.log 2 / (n : ℝ) - 9 / 8 : ℝ) : EReal))
      atTop (𝓝 ((-9 / 8 : ℝ) : EReal)) := by
    apply continuous_coe_real_ereal.continuousAt.tendsto.comp
    simpa only [zero_sub, neg_div] using
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).sub_const (9 / 8)
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf (by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hsub] with n hn hs
    exact scaledLog_le_tail hn ((measure_mono hs).trans (law_tail n)))

/-- Every slope in `[1, 2]` attains its Legendre supremum at the corner `t = 1`. -/
private lemma legendre_eq {a : ℝ} (ha₀ : 1 ≤ a) (ha₁ : a ≤ 2) :
    legendre cumulant a = ((a - 1 / 2 : ℝ) : EReal) := by
  unfold legendre
  apply le_antisymm
  · refine iSup_le fun t => EReal.coe_le_coe_iff.mpr ?_
    by_cases ht : t ≤ 1
    · rw [cumulant, max_eq_left (sub_nonpos.mpr ht)]
      nlinarith [sq_nonneg (t - 1), mul_nonneg (sub_nonneg.mpr ha₀) (sub_nonneg.mpr ht)]
    · have ht' := (lt_of_not_ge ht).le
      rw [cumulant, max_eq_right (sub_nonneg.mpr ht')]
      nlinarith [sq_nonneg (t - 1), mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr ht')]
  · simpa [cumulant] using le_iSup (fun t : ℝ => ((t * a - cumulant t : ℝ) : EReal)) 1

private lemma law_mean_limit :
    Tendsto (fun n => (∫ x, x ∂law n) / (n : ℝ)) atTop (𝓝 0) := by
  have hw : Tendsto weight atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hratio : Tendsto (fun n => weight n / (1 + weight n)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Pi.div_def, add_zero, zero_div] using
      hw.div (hw.const_add 1) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  refine hratio.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hf (m : ℝ) : Integrable (fun x : ℝ => x) (gaussianReal m (n : ℝ≥0)) :=
    integrable_of_mem_interior_integrableExpSet (by simp)
  rw [integral_law n (hf 0) (hf n), integral_id_gaussianReal, integral_id_gaussianReal, zero_add]
  have hd : 1 + weight n ≠ 0 := by linarith [weight_pos n]
  field_simp

private lemma law_fails_conclusions :
    (¬ hasLDP law cumulant) ∧
      ¬ (∃ m : ℝ, Tendsto (fun n => (∫ x, x ∂law n) / (n : ℝ)) atTop (𝓝 m) ∧
        ∀ a > m, Tendsto (fun n => scaledLog n (law n (Ici ((n : ℝ) * a))))
          atTop (𝓝 (-legendre cumulant a))) := by
  constructor
  · intro h
    let G := Ioi (3 / 2 : ℝ)
    have hupper := liminf_le_tail_rate (fun n => (fun x : ℝ => x / (n : ℝ)) ⁻¹' G) (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      intro x hx
      have hdiv : 3 / 2 < x / (n : ℝ) := hx
      simpa only [mem_Ici, mul_comm] using ((lt_div_iff₀ hn').mp hdiv).le)
    have hrate := legendre_eq (a := 8 / 5) (by norm_num) (by norm_num)
    rw [show (8 / 5 : ℝ) - 1 / 2 = 11 / 10 by norm_num] at hrate
    have hInf : (⨅ a : G, legendre cumulant a) ≤ ((11 / 10 : ℝ) : EReal) :=
      (iInf_le (fun a : G => legendre cumulant a) ⟨8 / 5, by norm_num [G]⟩).trans hrate.le
    have hlower := (EReal.neg_le_neg_iff.mpr hInf).trans (h.2 G isOpen_Ioi)
    have hlt : ((-9 / 8 : ℝ) : EReal) < -((11 / 10 : ℝ) : EReal) := by
      rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
      norm_num
    exact hlt.not_ge (hlower.trans hupper)
  · rintro ⟨m, hm, ht⟩
    have hm0 := tendsto_nhds_unique hm law_mean_limit
    subst m
    have hlim := ht (3 / 2) (by norm_num)
    have hrate := legendre_eq (a := 3 / 2) (by norm_num) (by norm_num)
    rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num] at hrate
    rw [hrate] at hlim
    have hupper := liminf_le_tail_rate (fun n => Ici ((n : ℝ) * (3 / 2)))
      (.of_forall fun _ => Subset.rfl)
    rw [hlim.liminf_eq, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hupper
    norm_num at hupper

end Mo429519

open Mo429519 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429519.main) := by
  intro h
  have hclaim := h law (fun n _ => law_probability n) (fun n t _ => law_integrable n t)
    cumulant law_cgf_limit cumulant_strictConvex
  exact law_fails_conclusions.1 hclaim.1
