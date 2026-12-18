import OMAStatements.S_mo_465964
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
open Real

open OMA.S_mo_465964 MeasureTheory

/-! ### Helper definitions and elementary trigonometric facts -/

private noncomputable def φ (x : ℝ) : ℝ :=
  cos x / sqrt (1 + cos x ^ 2)

private noncomputable def maxCoord (x y : ℝ) : ℝ :=
  max (max (sin y * |cos x|) (sin y * |sin x|)) |cos y|

private noncomputable def innerInt (κ x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..Real.pi, sin y * exp (κ * maxCoord x y)

private noncomputable def pieceA (κ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(π / 4), ∫ u in φ x..(1 : ℝ), exp (κ * u)

private noncomputable def pieceB (κ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(π / 4),
    ∫ y in arctan (1 / cos x)..(π / 2),
      sin y * exp (κ * (sin y * cos x))

private lemma continuous_phi : Continuous φ :=
  continuous_cos.div (continuous_sqrt.comp (by fun_prop))
    (fun x => (sqrt_pos.mpr (by positivity)).ne')

private lemma inv_sqrt_two_eq : 1 / sqrt 2 = sqrt 2 / 2 := by
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  nlinarith [mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private lemma inv_sqrt_two_sq : (1 / sqrt 2) ^ 2 = 1 / 2 := by
  rw [div_pow, one_pow, sq_sqrt (by norm_num)]

private lemma inv_sqrt_three_sq : (1 / sqrt 3) ^ 2 = 1 / 3 := by
  rw [div_pow, one_pow, sq_sqrt (by norm_num)]

private lemma inv_sqrt_three_lt_inv_sqrt_two : 1 / sqrt 3 < 1 / sqrt 2 :=
  one_div_lt_one_div_of_lt (by positivity) (sqrt_lt_sqrt (by norm_num) (by norm_num))

private lemma inv_sqrt_two_lt_one : 1 / sqrt 2 < (1 : ℝ) := by
  rw [div_lt_one (by positivity)]
  have : (1 : ℝ) < sqrt 2 ^ 2 := by rw [sq_sqrt (by norm_num)]; norm_num
  nlinarith [sqrt_nonneg 2]

private lemma arcsin_half : arcsin (1 / 2) = π / 6 := by
  rw [← sin_pi_div_six,
    arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]

private lemma arccos_inv_sqrt_two : arccos (1 / sqrt 2) = π / 4 := by
  rw [inv_sqrt_two_eq, ← cos_pi_div_four,
    arccos_cos (by positivity) (by linarith [pi_pos])]

private lemma cos_ge_inv_sqrt_two {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) :
    1 / sqrt 2 ≤ cos x := by
  have hle : cos (π / 4) ≤ cos x :=
    antitoneOn_cos ⟨hx.1, hx.2.trans (by linarith [pi_pos])⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hx.2
  rw [cos_pi_div_four] at hle
  linarith [inv_sqrt_two_eq]

private lemma cos_pos_of_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) :
    0 < cos x :=
  lt_of_lt_of_le (by positivity) (cos_ge_inv_sqrt_two hx)

private lemma sin_nonneg_of_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) :
    0 ≤ sin x :=
  sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans (by linarith [pi_pos]))

private lemma sin_le_cos_of_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) :
    sin x ≤ cos x := by
  rw [← cos_pi_div_two_sub]
  exact antitoneOn_cos
    ⟨hx.1, hx.2.trans (by linarith [pi_pos])⟩
    ⟨by linarith [hx.2, pi_pos], by linarith [hx.1, pi_pos]⟩
    (by linarith [hx.2])

private lemma cos_gt_inv_sqrt_two {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (π / 4)) :
    1 / sqrt 2 < cos x := by
  have hlt : cos (π / 4) < cos x :=
    strictAntiOn_cos ⟨hx.1.le, hx.2.le.trans (by linarith [pi_pos])⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hx.2
  rw [cos_pi_div_four] at hlt
  linarith [inv_sqrt_two_eq]

private lemma cos_lt_one_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (π / 4)) :
    cos x < 1 := by
  have hlt : cos x < cos 0 :=
    strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩
      ⟨hx.1.le, hx.2.le.trans (by linarith [pi_pos])⟩ hx.1
  simpa using hlt

private lemma phi_ge_inv_sqrt_three {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) :
    1 / sqrt 3 ≤ φ x := by
  have hc : 1 / sqrt 2 ≤ cos x := cos_ge_inv_sqrt_two hx
  have hc0 : 0 < cos x := cos_pos_of_Icc hx
  have h12 : (1 : ℝ) / 2 ≤ cos x ^ 2 := by
    have : (1 / sqrt 2) ^ 2 ≤ cos x ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ 1 / sqrt 2 by positivity]
    linarith [inv_sqrt_two_sq]
  rw [φ, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [← sqrt_sq (mul_nonneg hc0.le (by positivity : (0 : ℝ) ≤ sqrt 3)),
    mul_pow, sq_sqrt (by norm_num)]
  exact sqrt_le_sqrt (by linarith)

private lemma phi_le_inv_sqrt_two {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) :
    φ x ≤ 1 / sqrt 2 := by
  have hc0 : 0 < cos x := cos_pos_of_Icc hx
  have hc1 : cos x ≤ 1 := cos_le_one x
  rw [φ, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [← sqrt_sq (mul_nonneg hc0.le (by positivity : (0 : ℝ) ≤ sqrt 2)),
    mul_pow, sq_sqrt (by norm_num)]
  exact sqrt_le_sqrt (by nlinarith)

private lemma phi_lt_inv_sqrt_two {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (π / 4)) :
    φ x < 1 / sqrt 2 := by
  have hc0 : 0 < cos x := cos_pos_of_Icc ⟨hx.1.le, hx.2.le⟩
  have hc1 : cos x < 1 := cos_lt_one_of_Ioo hx
  rw [φ, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [← sqrt_sq (mul_nonneg hc0.le (by positivity : (0 : ℝ) ≤ sqrt 2)),
    mul_pow, sq_sqrt (by norm_num)]
  exact sqrt_lt_sqrt (by positivity) (by nlinarith)

private lemma phi_gt_inv_sqrt_three {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (π / 4)) :
    1 / sqrt 3 < φ x := by
  have hc : 1 / sqrt 2 < cos x := cos_gt_inv_sqrt_two hx
  have hc0 : 0 < cos x := cos_pos_of_Icc ⟨hx.1.le, hx.2.le⟩
  have h12 : (1 : ℝ) / 2 < cos x ^ 2 := by
    have : (1 / sqrt 2) ^ 2 < cos x ^ 2 := by
      nlinarith [show (0 : ℝ) < 1 / sqrt 2 by positivity]
    linarith [inv_sqrt_two_sq]
  rw [φ, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [← sqrt_sq (mul_nonneg hc0.le (by positivity : (0 : ℝ) ≤ sqrt 3)),
    mul_pow, sq_sqrt (by norm_num)]
  exact sqrt_lt_sqrt (by positivity) (by linarith)

private lemma phi_lt_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) : φ x < 1 :=
  (phi_le_inv_sqrt_two hx).trans_lt inv_sqrt_two_lt_one

private lemma phi_pos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) : 0 < φ x :=
  lt_of_lt_of_le (by positivity) (phi_ge_inv_sqrt_three hx)

private lemma sqrt_one_add_inv_cos_sq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) :
    sqrt (1 + (1 / cos x) ^ 2) = sqrt (1 + cos x ^ 2) / cos x := by
  have hc : 0 < cos x := cos_pos_of_Icc hx
  rw [eq_div_iff hc.ne', ← sqrt_sq (mul_nonneg (sqrt_nonneg _) hc.le),
    mul_pow, sq_sqrt (by positivity)]
  congr 1
  field_simp [hc.ne']
  ring

private lemma cos_arctan_inv_cos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) :
    cos (arctan (1 / cos x)) = φ x := by
  rw [cos_arctan, sqrt_one_add_inv_cos_sq hx, one_div_div, φ]

private lemma sin_arctan_inv_cos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) :
    sin (arctan (1 / cos x)) = 1 / sqrt (1 + cos x ^ 2) := by
  have hc : 0 < cos x := cos_pos_of_Icc hx
  rw [sin_arctan, sqrt_one_add_inv_cos_sq hx]
  field_simp [hc.ne']

private lemma arctan_inv_cos_mem_Ioo {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) :
    arctan (1 / cos x) ∈ Set.Ioo (0 : ℝ) (π / 2) := by
  have hc : 0 < cos x := cos_pos_of_Icc hx
  refine ⟨?_, (arctan_mem_Ioo _).2⟩
  rw [← arctan_zero]
  exact arctan_strictMono (by positivity)

/-! ### Part 1: Exact boundary curve on `I₁ = (0, π/4) × (0, π/2)` -/

private lemma part1 :
    ∀ x ∈ Set.Ioo (0 : ℝ) (π / 4), ∀ y ∈ Set.Ioo (0 : ℝ) (π / 2),
      sin y * |sin x| ≤ sin y * |cos x| ∧
      (cos y ≥ sin y * cos x ↔ y ≤ arctan (1 / cos x)) ∧
      arctan (1 / cos x) = π / 2 - arctan (cos x) := by
  intro x hx y hy
  have hx' : x ∈ Set.Icc (0 : ℝ) (π / 4) := ⟨hx.1.le, hx.2.le⟩
  have hcx : 0 < cos x := cos_pos_of_Icc hx'
  have hsx : 0 ≤ sin x := sin_nonneg_of_Icc hx'
  have hsy : 0 < sin y := sin_pos_of_pos_of_lt_pi hy.1 (hy.2.trans (by linarith [pi_pos]))
  have hcy : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_pos], hy.2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg hsx, abs_of_pos hcx]
    exact mul_le_mul_of_nonneg_left (sin_le_cos_of_Icc hx') hsy.le
  · have htan_iff : cos y ≥ sin y * cos x ↔ tan y ≤ 1 / cos x := by
      rw [tan_eq_sin_div_cos, div_le_div_iff₀ hcy hcx, one_mul]
    rw [htan_iff]
    constructor
    · intro hle
      have h1 := arctan_strictMono.monotone hle
      rwa [arctan_tan (by linarith [hy.1, pi_pos]) hy.2] at h1
    · intro hle
      have h1 := strictMonoOn_tan.monotoneOn
        ⟨by linarith [hy.1, pi_pos], hy.2⟩
        (arctan_mem_Ioo _) hle
      rwa [tan_arctan] at h1
  · rw [one_div, arctan_inv_of_pos hcx]

/-! ### Shared continuity and measure helpers -/

private lemma continuous_maxCoord (x : ℝ) : Continuous (fun y => maxCoord x y) := by
  unfold maxCoord; fun_prop

private lemma continuous_innerInt (κ : ℝ) : Continuous (innerInt κ) := by
  unfold innerInt
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => sin y * exp (κ * maxCoord x y)) ?_ 0 π
  unfold maxCoord; fun_prop

private lemma continuousOn_pieceA_integrand (κ : ℝ) :
    ContinuousOn (fun x => ∫ u in φ x..(1 : ℝ), exp (κ * u))
      (Set.Icc 0 (π / 4)) := by
  have hcont_exp : Continuous (fun u : ℝ => exp (κ * u)) := by fun_prop
  have hF : Continuous (fun a : ℝ => ∫ u in a..(1 : ℝ), exp (κ * u)) := by
    have h1 : ∀ a : ℝ, ∫ u in a..(1 : ℝ), exp (κ * u) =
        (∫ u in (0 : ℝ)..(1 : ℝ), exp (κ * u)) - ∫ u in (0 : ℝ)..a, exp (κ * u) :=
      fun a => by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hcont_exp.intervalIntegrable (μ := volume) 0 a)
          (hcont_exp.intervalIntegrable (μ := volume) a 1)]
    have heq : (fun a : ℝ => ∫ u in a..(1 : ℝ), exp (κ * u)) =
        fun a => (∫ u in (0 : ℝ)..(1 : ℝ), exp (κ * u)) - ∫ u in (0 : ℝ)..a, exp (κ * u) :=
      funext h1
    rw [heq]
    exact continuous_const.sub
      (intervalIntegral.continuous_primitive (fun a b => hcont_exp.intervalIntegrable a b) 0)
  exact hF.comp_continuousOn continuous_phi.continuousOn

private lemma continuousOn_pieceB_integrand (κ : ℝ) :
    ContinuousOn
      (fun x => ∫ y in arctan (1 / cos x)..(π / 2),
        sin y * exp (κ * (sin y * cos x)))
      (Set.Icc 0 (π / 4)) := by
  have hsub : ∀ x ∈ Set.Icc (0 : ℝ) (π / 4),
      (∫ y in arctan (1 / cos x)..(π / 2),
        sin y * exp (κ * (sin y * cos x))) =
      (∫ y in (0 : ℝ)..(π / 2), sin y * exp (κ * (sin y * cos x))) -
      (∫ y in (0 : ℝ)..(arctan (1 / cos x)),
        sin y * exp (κ * (sin y * cos x))) := by
    intro x _
    have hc : Continuous (fun y => sin y * exp (κ * (sin y * cos x))) := by
      fun_prop
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (arctan (1 / cos x)))
      (hc.intervalIntegrable (μ := volume) (arctan (1 / cos x)) (π / 2))]
  refine ContinuousOn.congr ?_ hsub
  have h1 : Continuous (fun x => ∫ y in (0 : ℝ)..(π / 2),
      sin y * exp (κ * (sin y * cos x))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => sin y * exp (κ * (sin y * cos x)))
      (by fun_prop) 0 (π / 2)
  have h2 : Continuous (fun p : ℝ × ℝ => ∫ y in (0 : ℝ)..p.2,
      sin y * exp (κ * (sin y * cos p.1))) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun x y => sin y * exp (κ * (sin y * cos x))) (a₀ := 0)
      (by fun_prop)
  have h3 : ContinuousOn (fun x => (x, arctan (1 / cos x))) (Set.Icc 0 (π / 4)) :=
    continuousOn_id.prodMk (continuous_arctan.comp_continuousOn
      (continuousOn_const.div continuous_cos.continuousOn
        (fun x hx => (cos_pos_of_Icc hx).ne')))
  exact h1.continuousOn.sub (h2.comp_continuousOn h3)

private lemma ae_eq_Ioo_split :
    (Set.Ioo (1 / sqrt 3) (1 : ℝ) : Set ℝ) =ᵐ[(volume : Measure ℝ)]
      (Set.Ioo (1 / sqrt 3) (1 / sqrt 2) ∪ Set.Ioo (1 / sqrt 2) 1 : Set ℝ) := by
  have hdiff : Set.Ioo (1 / sqrt 3) (1 : ℝ) \
      (Set.Ioo (1 / sqrt 3) (1 / sqrt 2) ∪ Set.Ioo (1 / sqrt 2) 1) =
      {1 / sqrt 2} := by
    ext u
    simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, hnot⟩
      push Not at hnot
      refine le_antisymm ?_ (hnot.1 h1)
      by_contra hlt
      push Not at hlt
      linarith [hnot.2 hlt]
    · rintro rfl
      exact ⟨⟨inv_sqrt_three_lt_inv_sqrt_two, inv_sqrt_two_lt_one⟩, by simp⟩
  have hsub : (Set.Ioo (1 / sqrt 3) (1 / sqrt 2) ∪ Set.Ioo (1 / sqrt 2) 1) ⊆
      Set.Ioo (1 / sqrt 3) 1 := by
    rintro u (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans inv_sqrt_two_lt_one⟩
    · exact ⟨inv_sqrt_three_lt_inv_sqrt_two.trans h1, h2⟩
  refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
  · rw [hdiff]; simp
  · rw [Set.sdiff_eq_empty.mpr hsub]; simp

private lemma continuousOn_low_slice (κ : ℝ) :
    ContinuousOn
      (fun u => (π / 4 - arccos (u / sqrt (1 - u ^ 2))) * exp (κ * u))
      (Set.Icc (1 / sqrt 3) (1 / sqrt 2)) := by
  refine (continuousOn_const.sub ?_).mul (by fun_prop)
  refine continuous_arccos.comp_continuousOn ?_
  refine continuousOn_id.div (continuous_sqrt.comp_continuousOn (by fun_prop)) ?_
  intro u hu
  have hu0 : 0 ≤ u := le_trans (by positivity) hu.1
  have hu2 : u ^ 2 ≤ 1 / 2 := by
    have : u ^ 2 ≤ (1 / sqrt 2) ^ 2 := by
      nlinarith [hu.2, show (0 : ℝ) ≤ 1 / sqrt 2 by positivity]
    linarith [inv_sqrt_two_sq]
  exact (sqrt_pos.mpr (by linarith)).ne'

private lemma ofReal_intervalIntegral_eq_lintegral_Ioo {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf_nonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f x)
    (hf_int : IntervalIntegrable f volume a b) :
    ENNReal.ofReal (∫ x in a..b, f x) = ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (f x) := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have h2 : IntegrableOn f (Set.Ioo a b) volume := hf_int.1.mono_set Set.Ioo_subset_Ioc_self
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal h2]
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hf_nonneg)

/-! ### Part 2 Step 1: Reduction of `expTrigIntegral κ` to `16 * (pieceA κ + pieceB κ)` -/

private lemma innerInt_eq_two_mul_half (κ x : ℝ) :
    innerInt κ x = 2 * ∫ y in (0 : ℝ)..(π / 2), sin y * exp (κ * maxCoord x y) := by
  have hcont : Continuous (fun y => sin y * exp (κ * maxCoord x y)) :=
    continuous_sin.mul (continuous_exp.comp (continuous_const.mul (continuous_maxCoord x)))
  rw [innerInt, ← intervalIntegral.integral_add_adjacent_intervals
    (b := π / 2) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hsym : ∫ y in (π / 2)..Real.pi, sin y * exp (κ * maxCoord x y) =
      ∫ y in (0 : ℝ)..(π / 2), sin y * exp (κ * maxCoord x y) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun y => sin y * exp (κ * maxCoord x y)) π (a := π / 2) (b := π)
    have h1 : π - π = 0 := sub_self π
    have h2 : π - π / 2 = π / 2 := by ring
    rw [h1, h2] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp [maxCoord, sin_pi_sub, cos_pi_sub]
  rw [hsym]; ring

private lemma innerInt_add_pi_div_two (κ x : ℝ) :
    innerInt κ (x + π / 2) = innerInt κ x := by
  unfold innerInt
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [maxCoord, cos_add_pi_div_two, sin_add_pi_div_two, abs_neg]
  rw [max_comm (sin y * |sin x|) (sin y * |cos x|)]

private lemma innerInt_pi_div_two_sub (κ x : ℝ) :
    innerInt κ (π / 2 - x) = innerInt κ x := by
  unfold innerInt
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [maxCoord, cos_pi_div_two_sub, sin_pi_div_two_sub]
  rw [max_comm (sin y * |sin x|) (sin y * |cos x|)]

private lemma expTrigIntegral_eq_sixteen (κ : ℝ) :
    expTrigIntegral κ =
      16 * ∫ x in (0 : ℝ)..(π / 4),
        ∫ y in (0 : ℝ)..(π / 2), sin y * exp (κ * maxCoord x y) := by
  have hcont := continuous_innerInt κ
  have hq1 : ∫ x in (π / 2)..Real.pi, innerInt κ x =
      ∫ x in (0 : ℝ)..(π / 2), innerInt κ x := by
    have h := intervalIntegral.integral_comp_add_right (innerInt κ) (π / 2)
      (a := 0) (b := π / 2)
    simp only [zero_add, add_halves, innerInt_add_pi_div_two] at h
    exact h.symm
  have hq2 : ∫ x in π..(3 * π / 2), innerInt κ x =
      ∫ x in (0 : ℝ)..(π / 2), innerInt κ x := by
    have h := intervalIntegral.integral_comp_add_right (innerInt κ) (π / 2)
      (a := π / 2) (b := π)
    have ha : π / 2 + π / 2 = π := by ring
    have hb : π + π / 2 = 3 * π / 2 := by ring
    rw [ha, hb] at h
    simp only [innerInt_add_pi_div_two] at h
    rw [← h, hq1]
  have hq3 : ∫ x in (3 * π / 2)..(2 * π), innerInt κ x =
      ∫ x in (0 : ℝ)..(π / 2), innerInt κ x := by
    have h := intervalIntegral.integral_comp_add_right (innerInt κ) (π / 2)
      (a := π) (b := 3 * π / 2)
    have ha : π + π / 2 = 3 * π / 2 := by ring
    have hb : 3 * π / 2 + π / 2 = 2 * π := by ring
    rw [ha, hb] at h
    simp only [innerInt_add_pi_div_two] at h
    rw [← h, hq2]
  have h4 : expTrigIntegral κ = 4 * ∫ x in (0 : ℝ)..(π / 2), innerInt κ x := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (a := 0) (b := π) (c := 2 * π)
      (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (a := 0) (b := π / 2) (c := π)
      (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
    have hsplit3 := intervalIntegral.integral_add_adjacent_intervals
      (a := π) (b := 3 * π / 2) (c := 2 * π)
      (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
    change ∫ x in (0 : ℝ)..(2 * π), innerInt κ x = _
    linarith [hsplit1, hsplit2, hsplit3, hq1, hq2, hq3]
  have h2 : ∫ x in (0 : ℝ)..(π / 2), innerInt κ x =
      2 * ∫ x in (0 : ℝ)..(π / 4), innerInt κ x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 4)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have href : ∫ x in (π / 4)..(π / 2), innerInt κ x =
        ∫ x in (0 : ℝ)..(π / 4), innerInt κ x := by
      have h := intervalIntegral.integral_comp_sub_left (innerInt κ) (π / 2)
        (a := π / 4) (b := π / 2)
      have ha : π / 2 - π / 2 = 0 := sub_self _
      have hb : π / 2 - π / 4 = π / 4 := by ring
      rw [ha, hb] at h
      simp only [innerInt_pi_div_two_sub] at h
      exact h
    rw [href]; ring
  rw [h4, h2]
  have hmul : ∫ x in (0 : ℝ)..(π / 4), innerInt κ x =
      2 * ∫ x in (0 : ℝ)..(π / 4),
        ∫ y in (0 : ℝ)..(π / 2), sin y * exp (κ * maxCoord x y) := by
    simp_rw [innerInt_eq_two_mul_half, intervalIntegral.integral_const_mul]
  rw [hmul]; ring

private lemma inner_pieceA_sub (κ : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) :
    ∫ y in (0 : ℝ)..(arctan (1 / cos x)),
      sin y * exp (κ * cos y) =
    ∫ u in φ x..(1 : ℝ), exp (κ * u) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := 0) (b := arctan (1 / cos x))
    (f := cos) (f' := fun y => -sin y)
    (g := fun u => -exp (κ * u))
    (fun y _ => hasDerivAt_cos y)
    (continuous_sin.neg.continuousOn)
    ((continuous_exp.comp (continuous_const.mul continuous_id)).neg.continuousOn)
  have hsub' : ∫ y in (0 : ℝ)..(arctan (1 / cos x)),
      sin y * exp (κ * cos y) =
      ∫ u in (1 : ℝ)..(φ x), -exp (κ * u) := by
    have h := hsub
    simp only [cos_zero, cos_arctan_inv_cos hx] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun y _ => ?_
    dsimp [Function.comp]
    ring
  rw [hsub', intervalIntegral.integral_neg, intervalIntegral.integral_symm (φ x) 1, neg_neg]

private lemma expTrigIntegral_eq_sixteen_add (κ : ℝ) :
    expTrigIntegral κ = 16 * (pieceA κ + pieceB κ) := by
  rw [expTrigIntegral_eq_sixteen]
  have hsplit : ∀ x ∈ Set.Icc (0 : ℝ) (π / 4),
      ∫ y in (0 : ℝ)..(π / 2), sin y * exp (κ * maxCoord x y) =
      (∫ u in φ x..(1 : ℝ), exp (κ * u)) +
      (∫ y in arctan (1 / cos x)..(π / 2),
        sin y * exp (κ * (sin y * cos x))) := by
    intro x hx
    set y₀ := arctan (1 / cos x)
    have hy₀ : y₀ ∈ Set.Ioo (0 : ℝ) (π / 2) := arctan_inv_cos_mem_Ioo hx
    have hcont : Continuous (fun y => sin y * exp (κ * maxCoord x y)) :=
      continuous_sin.mul (continuous_exp.comp (continuous_const.mul (continuous_maxCoord x)))
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := y₀)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hcx : 0 < cos x := cos_pos_of_Icc hx
    have hsx : 0 ≤ sin x := sin_nonneg_of_Icc hx
    have hlow : ∫ y in (0 : ℝ)..y₀, sin y * exp (κ * maxCoord x y) =
        ∫ y in (0 : ℝ)..y₀, sin y * exp (κ * cos y) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hy₀.1.le] at hy
      have hsy : 0 ≤ sin y :=
        sin_nonneg_of_nonneg_of_le_pi hy.1 (hy.2.trans (hy₀.2.le.trans (by linarith [pi_pos])))
      have hcy : 0 ≤ cos y :=
        cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, pi_pos], hy.2.trans hy₀.2.le⟩
      have hcy_pos : 0 < cos y :=
        cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_pos], hy.2.trans_lt hy₀.2⟩
      have htan : tan y ≤ 1 / cos x := by
        have h1 := strictMonoOn_tan.monotoneOn
          ⟨by linarith [hy.1, pi_pos], hy.2.trans_lt hy₀.2⟩
          (arctan_mem_Ioo _) hy.2
        rwa [tan_arctan] at h1
      have hle1 : sin y * cos x ≤ cos y := by
        rw [tan_eq_sin_div_cos, div_le_div_iff₀ hcy_pos hcx, one_mul] at htan
        exact htan
      have hM : maxCoord x y = cos y := by
        unfold maxCoord
        rw [abs_of_pos hcx, abs_of_nonneg hsx, abs_of_nonneg hcy,
          max_eq_left (mul_le_mul_of_nonneg_left (sin_le_cos_of_Icc hx) hsy),
          max_eq_right hle1]
      rw [hM]
    have hhigh : ∫ y in y₀..(π / 2), sin y * exp (κ * maxCoord x y) =
        ∫ y in y₀..(π / 2), sin y * exp (κ * (sin y * cos x)) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hy₀.2.le] at hy
      have hsy : 0 ≤ sin y :=
        sin_nonneg_of_nonneg_of_le_pi (hy₀.1.le.trans hy.1) (hy.2.trans (by linarith [pi_pos]))
      have hcy : 0 ≤ cos y :=
        cos_nonneg_of_mem_Icc ⟨by linarith [hy₀.1, hy.1, pi_pos], hy.2⟩
      have hle2 : cos y ≤ sin y * cos x := by
        rcases eq_or_lt_of_le hy.2 with rfl | hylt
        · simp [cos_pi_div_two, sin_pi_div_two, hcx.le]
        · have hcy_pos : 0 < cos y :=
            cos_pos_of_mem_Ioo ⟨by linarith [hy₀.1, hy.1, pi_pos], hylt⟩
          have htan : 1 / cos x ≤ tan y := by
            have h1 := strictMonoOn_tan.monotoneOn
              (arctan_mem_Ioo _) ⟨by linarith [hy₀.1, hy.1, pi_pos], hylt⟩ hy.1
            rwa [tan_arctan] at h1
          rw [tan_eq_sin_div_cos, div_le_div_iff₀ hcx hcy_pos, one_mul] at htan
          exact htan
      have hM : maxCoord x y = sin y * cos x := by
        unfold maxCoord
        rw [abs_of_pos hcx, abs_of_nonneg hsx, abs_of_nonneg hcy,
          max_eq_left (mul_le_mul_of_nonneg_left (sin_le_cos_of_Icc hx) hsy),
          max_eq_left hle2]
      rw [hM]
    rw [hlow, inner_pieceA_sub κ hx, hhigh]
  have hcongr : ∫ x in (0 : ℝ)..(π / 4),
      ∫ y in (0 : ℝ)..(π / 2), sin y * exp (κ * maxCoord x y) =
      ∫ x in (0 : ℝ)..(π / 4),
        ((∫ u in φ x..(1 : ℝ), exp (κ * u)) +
        (∫ y in arctan (1 / cos x)..(π / 2),
          sin y * exp (κ * (sin y * cos x)))) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hx
    exact hsplit x hx
  rw [hcongr, intervalIntegral.integral_add
    ((continuousOn_pieceA_integrand κ).intervalIntegrable_of_Icc (by positivity))
    ((continuousOn_pieceB_integrand κ).intervalIntegrable_of_Icc (by positivity))]
  rfl

/-! ### Part 2 Step 2 & Part 3: Fubini `u`-slice for `pieceA` and `pieceB = 2 * pieceA` -/

private lemma phi_lt_iff {x u : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (π / 4))
    (hu : u ∈ Set.Ioo (1 / sqrt 3) (1 / sqrt 2)) :
    φ x < u ↔ arccos (u / sqrt (1 - u ^ 2)) < x := by
  have hx' : x ∈ Set.Icc (0 : ℝ) (π / 4) := ⟨hx.1.le, hx.2.le⟩
  have hcx : 0 < cos x := cos_pos_of_Icc hx'
  have hu0 : 0 < u := lt_trans (by positivity) hu.1
  have hu2 : u ^ 2 < 1 / 2 := by
    have : u ^ 2 < (1 / sqrt 2) ^ 2 := by
      nlinarith [hu.2, show (0 : ℝ) < 1 / sqrt 2 by positivity]
    linarith [inv_sqrt_two_sq]
  have h1u2 : 0 < 1 - u ^ 2 := by linarith
  have hratio_lt1 : u / sqrt (1 - u ^ 2) < 1 := by
    rw [div_lt_one (sqrt_pos.mpr h1u2)]
    have hsq : u ^ 2 < sqrt (1 - u ^ 2) ^ 2 := by rw [sq_sqrt h1u2.le]; linarith
    nlinarith [sqrt_nonneg (1 - u ^ 2), hu0]
  have hratio_pos : 0 < u / sqrt (1 - u ^ 2) := div_pos hu0 (sqrt_pos.mpr h1u2)
  have h1 : φ x < u ↔ cos x < u / sqrt (1 - u ^ 2) := by
    rw [φ, div_lt_iff₀ (by positivity), lt_div_iff₀ (sqrt_pos.mpr h1u2)]
    constructor
    · intro h
      have hsq : cos x ^ 2 < (u * sqrt (1 + cos x ^ 2)) ^ 2 := by
        nlinarith [hcx, mul_pos hu0 (sqrt_pos.mpr (by positivity : 0 < 1 + cos x ^ 2))]
      rw [mul_pow, sq_sqrt (by positivity)] at hsq
      have hsq' : (cos x * sqrt (1 - u ^ 2)) ^ 2 < u ^ 2 := by
        rw [mul_pow, sq_sqrt h1u2.le]; linarith
      nlinarith [mul_pos hcx (sqrt_pos.mpr h1u2), hu0]
    · intro h
      have hsq : (cos x * sqrt (1 - u ^ 2)) ^ 2 < u ^ 2 := by
        nlinarith [mul_pos hcx (sqrt_pos.mpr h1u2), hu0]
      rw [mul_pow, sq_sqrt h1u2.le] at hsq
      have hsq' : cos x ^ 2 < (u * sqrt (1 + cos x ^ 2)) ^ 2 := by
        rw [mul_pow, sq_sqrt (by positivity)]; linarith
      nlinarith [hcx, mul_pos hu0 (sqrt_pos.mpr (by positivity : 0 < 1 + cos x ^ 2))]
  rw [h1]
  have harccos : arccos (cos x) = x :=
    arccos_cos hx.1.le (hx.2.le.trans (by linarith [pi_pos]))
  constructor
  · intro h
    rw [← harccos]
    exact arccos_lt_arccos (by linarith [hcx]) h hratio_lt1.le
  · intro h
    have hcos := strictAntiOn_cos
      ⟨arccos_nonneg _, arccos_le_pi _⟩
      ⟨hx.1.le, hx.2.le.trans (by linarith [pi_pos])⟩ h
    rwa [cos_arccos (by linarith) hratio_lt1.le] at hcos

private lemma u_lt_cos_iff {x u : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (π / 4))
    (hu : u ∈ Set.Ioo (1 / sqrt 2) 1) :
    u < cos x ↔ x < arccos u := by
  have hu0 : 0 < u := lt_trans (by positivity) hu.1
  have harccos : arccos (cos x) = x :=
    arccos_cos hx.1.le (hx.2.le.trans (by linarith [pi_pos]))
  constructor
  · intro h
    rw [← harccos]
    exact arccos_lt_arccos (by linarith) h (cos_le_one x)
  · intro h
    have hcos := strictAntiOn_cos
      ⟨hx.1.le, hx.2.le.trans (by linarith [pi_pos])⟩
      ⟨arccos_nonneg _, arccos_le_pi _⟩ h
    rwa [cos_arccos (by linarith) hu.2.le] at hcos

private lemma arccos_ratio_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (1 / sqrt 3) (1 / sqrt 2)) :
    arccos (u / sqrt (1 - u ^ 2)) ∈ Set.Ioo (0 : ℝ) (π / 4) := by
  have hu0 : 0 < u := lt_trans (by positivity) hu.1
  have hu2_hi : u ^ 2 < 1 / 2 := by
    have : u ^ 2 < (1 / sqrt 2) ^ 2 := by
      nlinarith [hu.2, show (0 : ℝ) < 1 / sqrt 2 by positivity]
    linarith [inv_sqrt_two_sq]
  have hu2_lo : 1 / 3 < u ^ 2 := by
    have : (1 / sqrt 3) ^ 2 < u ^ 2 := by
      nlinarith [hu.1, show (0 : ℝ) < 1 / sqrt 3 by positivity]
    linarith [inv_sqrt_three_sq]
  have h1u2 : 0 < 1 - u ^ 2 := by linarith
  have hlt1 : u / sqrt (1 - u ^ 2) < 1 := by
    rw [div_lt_one (sqrt_pos.mpr h1u2)]
    have hsq : u ^ 2 < sqrt (1 - u ^ 2) ^ 2 := by rw [sq_sqrt h1u2.le]; linarith
    nlinarith [sqrt_nonneg (1 - u ^ 2), hu0]
  have hgt : 1 / sqrt 2 < u / sqrt (1 - u ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (sqrt_pos.mpr h1u2), one_mul]
    rw [← sqrt_sq (mul_nonneg hu0.le (by positivity : (0 : ℝ) ≤ sqrt 2)),
      mul_pow, sq_sqrt (by norm_num)]
    exact sqrt_lt_sqrt h1u2.le (by linarith)
  constructor
  · rw [← arccos_one]
    exact arccos_lt_arccos
      (by linarith [div_pos hu0 (sqrt_pos.mpr h1u2)]) hlt1 le_rfl
  · rw [← arccos_inv_sqrt_two]
    exact arccos_lt_arccos (by linarith [show (0 : ℝ) < 1 / sqrt 2 by positivity]) hgt hlt1.le

private lemma arccos_mem_Ioo_of_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (1 / sqrt 2) 1) :
    arccos u ∈ Set.Ioo (0 : ℝ) (π / 4) := by
  have hu0 : 0 < u := lt_trans (by positivity) hu.1
  constructor
  · rw [← arccos_one]
    exact arccos_lt_arccos (by linarith) hu.2 le_rfl
  · rw [← arccos_inv_sqrt_two]
    exact arccos_lt_arccos (by linarith [show (0 : ℝ) < 1 / sqrt 2 by positivity]) hu.1 hu.2.le

private lemma hasDerivAt_arcsin_slice {u x : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) (π / 2)) (huc : u < cos x) :
    HasDerivAt (fun t => arcsin (u * tan t / sqrt (1 - u ^ 2)))
      (u / (cos x * sqrt (cos x ^ 2 - u ^ 2))) x := by
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hcx : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩
  have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [pi_pos]))
  have hcu2 : 0 < cos x ^ 2 - u ^ 2 := by nlinarith [hu.1, huc]
  let w : ℝ → ℝ := fun t => u * tan t / sqrt (1 - u ^ 2)
  have hw_deriv : HasDerivAt w (u / (cos x ^ 2 * sqrt (1 - u ^ 2))) x :=
    (((hasDerivAt_tan hcx.ne').const_mul u).div_const (sqrt (1 - u ^ 2))).congr_deriv
      (by ring)
  have hwx_pos : 0 < w x := by
    dsimp [w]
    have htan_pos : 0 < tan x := by rw [tan_eq_sin_div_cos]; exact div_pos hsx hcx
    exact div_pos (mul_pos hu.1 htan_pos) (sqrt_pos.mpr h1u2)
  have h1mw2 : 1 - (w x) ^ 2 = (cos x ^ 2 - u ^ 2) / ((1 - u ^ 2) * cos x ^ 2) := by
    dsimp [w]
    rw [div_pow, mul_pow, tan_eq_sin_div_cos, div_pow, sq_sqrt h1u2.le]
    have hsc : sin x ^ 2 = 1 - cos x ^ 2 := by linarith [sin_sq_add_cos_sq x]
    rw [hsc]
    field_simp [h1u2.ne', hcx.ne']
    ring
  have hwx_lt1 : w x < 1 := by
    have hpos : 0 < 1 - (w x) ^ 2 := by rw [h1mw2]; positivity
    nlinarith [hwx_pos]
  refine ((hasDerivAt_arcsin (by linarith : w x ≠ -1) hwx_lt1.ne).comp x hw_deriv).congr_deriv ?_
  rw [h1mw2, sqrt_div hcu2.le, sqrt_mul h1u2.le, sqrt_sq hcx.le]
  field_simp [hcx.ne', (sqrt_pos.mpr h1u2).ne', (sqrt_pos.mpr hcu2).ne']

private lemma lintegral_slice_high {u : ℝ} (hu : u ∈ Set.Ioo (1 / sqrt 2) 1) :
    ∫⁻ x in Set.Ioo (0 : ℝ) (arccos u),
      ENNReal.ofReal (u / (cos x * sqrt (cos x ^ 2 - u ^ 2))) =
    ENNReal.ofReal (π / 2) := by
  have hu0 : 0 < u := lt_trans (by positivity) hu.1
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu0, hu.2]
  have hb : arccos u ∈ Set.Ioo (0 : ℝ) (π / 4) := arccos_mem_Ioo_of_Ioo hu
  let F : ℝ → ℝ := fun t => arcsin (u * tan t / sqrt (1 - u ^ 2))
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (arccos u),
      HasDerivAt F (u / (cos x * sqrt (cos x ^ 2 - u ^ 2))) x := by
    intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) (π / 4) := ⟨hx.1, hx.2.trans hb.2⟩
    have huc : u < cos x := (u_lt_cos_iff hx' hu).mpr hx.2
    exact hasDerivAt_arcsin_slice ⟨hu0, hu.2⟩ ⟨hx.1, hx'.2.trans (by linarith [pi_pos])⟩ huc
  have hF_cont : ContinuousOn F (Set.Icc 0 (arccos u)) := by
    refine continuous_arcsin.comp_continuousOn ?_
    refine (continuousOn_const.mul ?_).div_const _
    exact continuousOn_tan.mono fun x hx =>
      (cos_pos_of_Icc ⟨hx.1, hx.2.trans hb.2.le⟩).ne'
  have hF_mono : StrictMonoOn F (Set.Icc 0 (arccos u)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hF_cont ?_
    rw [interior_Icc]
    intro x hx
    rw [(hF_deriv x hx).deriv]
    have hx' : x ∈ Set.Ioo (0 : ℝ) (π / 4) := ⟨hx.1, hx.2.trans hb.2⟩
    have hcx : 0 < cos x := cos_pos_of_Icc ⟨hx.1.le, hx'.2.le⟩
    have huc : u < cos x := (u_lt_cos_iff hx' hu).mpr hx.2
    have hcu2 : 0 < cos x ^ 2 - u ^ 2 := by nlinarith [hu0, huc]
    positivity
  have hF0 : F 0 = 0 := by simp [F]
  have hFb : F (arccos u) = π / 2 := by
    dsimp [F]
    rw [tan_eq_sin_div_cos, sin_arccos, cos_arccos (by linarith) hu.2.le]
    have h1 : u * (sqrt (1 - u ^ 2) / u) / sqrt (1 - u ^ 2) = 1 := by
      field_simp [hu0.ne', (sqrt_pos.mpr h1u2).ne']
    rw [h1, arcsin_one]
  have himg : F '' Set.Ioo 0 (arccos u) = Set.Ioo 0 (π / 2) := by
    rw [hF_cont.image_Ioo_of_strictMonoOn hb.1.le hF_mono, hF0, hFb]
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioo (fun x hx => (hF_deriv x hx).hasDerivWithinAt)
    (hF_mono.injOn.mono Set.Ioo_subset_Icc_self) (fun _ => 1)
  rw [himg, setLIntegral_one, volume_Ioo, sub_zero] at hjac
  rw [hjac]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx' : x ∈ Set.Ioo (0 : ℝ) (π / 4) := ⟨hx.1, hx.2.trans hb.2⟩
  have hcx : 0 < cos x := cos_pos_of_Icc ⟨hx.1.le, hx'.2.le⟩
  have huc : u < cos x := (u_lt_cos_iff hx' hu).mpr hx.2
  have hcu2 : 0 < cos x ^ 2 - u ^ 2 := by nlinarith [hu0, huc]
  rw [mul_one, abs_of_pos (by positivity)]

private lemma lintegral_slice_low {u : ℝ} (hu : u ∈ Set.Ioo (1 / sqrt 3) (1 / sqrt 2)) :
    ∫⁻ x in Set.Ioo (arccos (u / sqrt (1 - u ^ 2))) (π / 4),
      ENNReal.ofReal (u / (cos x * sqrt (cos x ^ 2 - u ^ 2))) =
    ENNReal.ofReal (2 * (π / 4 - arccos (u / sqrt (1 - u ^ 2)))) := by
  have hu0 : 0 < u := lt_trans (by positivity) hu.1
  have hu2 : u ^ 2 < 1 / 2 := by
    have : u ^ 2 < (1 / sqrt 2) ^ 2 := by
      nlinarith [hu.2, show (0 : ℝ) < 1 / sqrt 2 by positivity]
    linarith [inv_sqrt_two_sq]
  have h1u2 : 0 < 1 - u ^ 2 := by linarith
  have hu1 : u < 1 := by nlinarith [hu0]
  have ha : arccos (u / sqrt (1 - u ^ 2)) ∈ Set.Ioo (0 : ℝ) (π / 4) :=
    arccos_ratio_mem_Ioo hu
  set a := arccos (u / sqrt (1 - u ^ 2))
  let F : ℝ → ℝ := fun t => arcsin (u * tan t / sqrt (1 - u ^ 2))
  have hF_deriv : ∀ x ∈ Set.Ioo a (π / 4),
      HasDerivAt F (u / (cos x * sqrt (cos x ^ 2 - u ^ 2))) x := by
    intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) (π / 4) := ⟨ha.1.trans hx.1, hx.2⟩
    have huc : u < cos x := hu.2.trans (cos_gt_inv_sqrt_two hx')
    exact hasDerivAt_arcsin_slice ⟨hu0, hu1⟩ ⟨hx'.1, hx'.2.trans (by linarith [pi_pos])⟩ huc
  have hF_cont : ContinuousOn F (Set.Icc a (π / 4)) := by
    refine continuous_arcsin.comp_continuousOn ?_
    refine (continuousOn_const.mul ?_).div_const _
    exact continuousOn_tan.mono fun x hx =>
      (cos_pos_of_Icc ⟨ha.1.le.trans hx.1, hx.2⟩).ne'
  have hF_mono : StrictMonoOn F (Set.Icc a (π / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hF_cont ?_
    rw [interior_Icc]
    intro x hx
    rw [(hF_deriv x hx).deriv]
    have hx' : x ∈ Set.Ioo (0 : ℝ) (π / 4) := ⟨ha.1.trans hx.1, hx.2⟩
    have hcx : 0 < cos x := cos_pos_of_Icc ⟨hx'.1.le, hx'.2.le⟩
    have huc : u < cos x := hu.2.trans (cos_gt_inv_sqrt_two hx')
    have hcu2 : 0 < cos x ^ 2 - u ^ 2 := by nlinarith [hu0, huc]
    positivity
  have hratio_lt1 : u / sqrt (1 - u ^ 2) < 1 := by
    rw [div_lt_one (sqrt_pos.mpr h1u2)]
    have hsq : u ^ 2 < sqrt (1 - u ^ 2) ^ 2 := by rw [sq_sqrt h1u2.le]; linarith
    nlinarith [sqrt_nonneg (1 - u ^ 2), hu0]
  have hratio_pos : 0 < u / sqrt (1 - u ^ 2) := div_pos hu0 (sqrt_pos.mpr h1u2)
  have hFa : F a = a := by
    dsimp [F]
    rw [tan_eq_sin_div_cos]
    have hca : cos a = u / sqrt (1 - u ^ 2) :=
      cos_arccos (by linarith) hratio_lt1.le
    have hval : u * (sin a / cos a) / sqrt (1 - u ^ 2) = sin a := by
      rw [hca]
      field_simp [hu0.ne', (sqrt_pos.mpr h1u2).ne']
    rw [hval, arcsin_sin (by linarith [ha.1, pi_pos]) (by linarith [ha.2, pi_pos])]
  have hFpi4 : F (π / 4) = π / 2 - a := by
    dsimp [F, a]
    rw [tan_pi_div_four, mul_one, arcsin_eq_pi_div_two_sub_arccos]
  have himg : F '' Set.Ioo a (π / 4) = Set.Ioo a (π / 2 - a) := by
    rw [hF_cont.image_Ioo_of_strictMonoOn ha.2.le hF_mono, hFa, hFpi4]
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioo (fun x hx => (hF_deriv x hx).hasDerivWithinAt)
    (hF_mono.injOn.mono Set.Ioo_subset_Icc_self) (fun _ => 1)
  rw [himg, setLIntegral_one, volume_Ioo] at hjac
  have hdiff : π / 2 - a - a = 2 * (π / 4 - a) := by ring
  rw [hdiff] at hjac
  rw [hjac]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx' : x ∈ Set.Ioo (0 : ℝ) (π / 4) := ⟨ha.1.trans hx.1, hx.2⟩
  have hcx : 0 < cos x := cos_pos_of_Icc ⟨hx'.1.le, hx'.2.le⟩
  have huc : u < cos x := hu.2.trans (cos_gt_inv_sqrt_two hx')
  have hcu2 : 0 < cos x ^ 2 - u ^ 2 := by nlinarith [hu0, huc]
  rw [mul_one, abs_of_pos (by positivity)]

private lemma lintegral_pieceB_inner (κ : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (π / 4)) :
    ∫⁻ y in Set.Ioo (arctan (1 / cos x)) (π / 2),
      ENNReal.ofReal (sin y * exp (κ * (sin y * cos x))) =
    ∫⁻ u in Set.Ioo (φ x) (cos x),
      ENNReal.ofReal (exp (κ * u) * (u / (cos x * sqrt (cos x ^ 2 - u ^ 2)))) := by
  have hx' : x ∈ Set.Icc (0 : ℝ) (π / 4) := ⟨hx.1.le, hx.2.le⟩
  have hcx : 0 < cos x := cos_pos_of_Icc hx'
  set y₀ := arctan (1 / cos x)
  have hy₀ : y₀ ∈ Set.Ioo (0 : ℝ) (π / 2) := arctan_inv_cos_mem_Ioo hx'
  let f : ℝ → ℝ := fun y => sin y * cos x
  have hf_deriv : ∀ y ∈ Set.Ioo y₀ (π / 2), HasDerivAt f (cos y * cos x) y :=
    fun y _ => (hasDerivAt_sin y).mul_const (cos x)
  have hf_cont : ContinuousOn f (Set.Icc y₀ (π / 2)) := by
    unfold f; fun_prop
  have hf_mono : StrictMonoOn f (Set.Icc y₀ (π / 2)) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    exact mul_lt_mul_of_pos_right
      (strictMonoOn_sin ⟨by linarith [hy₀.1, hy₁.1, pi_pos], hy₁.2⟩
        ⟨by linarith [hy₀.1, hy₂.1, pi_pos], hy₂.2⟩ hlt) hcx
  have hf_y₀ : f y₀ = φ x := by
    dsimp [f, y₀]
    rw [sin_arctan_inv_cos hx', φ]
    ring
  have hf_pi2 : f (π / 2) = cos x := by
    simp [f, sin_pi_div_two]
  have himg : f '' Set.Ioo y₀ (π / 2) = Set.Ioo (φ x) (cos x) := by
    rw [hf_cont.image_Ioo_of_strictMonoOn hy₀.2.le hf_mono, hf_y₀, hf_pi2]
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioo (fun y hy => (hf_deriv y hy).hasDerivWithinAt)
    (hf_mono.injOn.mono Set.Ioo_subset_Icc_self)
    (fun u => ENNReal.ofReal (exp (κ * u) * (u / (cos x * sqrt (cos x ^ 2 - u ^ 2)))))
  rw [himg] at hjac
  rw [hjac]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  have hcy : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [hy₀.1, hy.1, pi_pos], hy.2⟩
  have hsq : sqrt (cos x ^ 2 - (f y) ^ 2) = cos x * cos y := by
    dsimp [f]
    have hcalc : cos x ^ 2 - (sin y * cos x) ^ 2 = (cos x * cos y) ^ 2 := by
      have hsc := sin_sq_add_cos_sq y
      nlinarith
    rw [hcalc, sqrt_sq (mul_pos hcx hcy).le]
  rw [abs_of_pos (mul_pos hcy hcx), ← ENNReal.ofReal_mul (mul_pos hcy hcx).le]
  congr 1
  rw [hsq]
  dsimp [f]
  field_simp [hcx.ne', hcy.ne']

private lemma lintegral_pieceA_eq_slice (κ : ℝ) :
    ENNReal.ofReal (pieceA κ) =
      ENNReal.ofReal ((π / 4) * ∫ u in (1 / sqrt 2)..(1 : ℝ), exp (κ * u)) +
      ENNReal.ofReal (∫ u in (1 / sqrt 3)..(1 / sqrt 2),
        (π / 4 - arccos (u / sqrt (1 - u ^ 2))) * exp (κ * u)) := by
  have hpi4 : (0 : ℝ) ≤ π / 4 := by positivity
  have h13_12 : 1 / sqrt 3 ≤ 1 / sqrt 2 := inv_sqrt_three_lt_inv_sqrt_two.le
  have h12_1 : 1 / sqrt 2 ≤ (1 : ℝ) := inv_sqrt_two_lt_one.le
  have hA_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) (π / 4),
      0 ≤ ∫ u in φ x..(1 : ℝ), exp (κ * u) := fun x hx =>
    intervalIntegral.integral_nonneg (phi_lt_one ⟨hx.1.le, hx.2.le⟩).le fun u _ => (exp_pos _).le
  rw [pieceA, ofReal_intervalIntegral_eq_lintegral_Ioo hpi4 hA_nonneg
    ((continuousOn_pieceA_integrand κ).intervalIntegrable_of_Icc hpi4)]
  let G : ℝ → ℝ → ENNReal := fun x u =>
    if φ x < u then ENNReal.ofReal (exp (κ * u)) else 0
  have hG_meas : Measurable (Function.uncurry G) := by
    have hset : MeasurableSet {p : ℝ × ℝ | φ p.1 < p.2} :=
      measurableSet_lt (continuous_phi.measurable.comp measurable_fst) measurable_snd
    refine Measurable.ite hset ?_ measurable_const
    exact (continuous_exp.comp (continuous_const.mul continuous_snd)).measurable.ennreal_ofReal
  have hstep1 : ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4),
      ENNReal.ofReal (∫ u in φ x..(1 : ℝ), exp (κ * u)) =
      ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), ∫⁻ u in Set.Ioo (1 / sqrt 3) 1, G x u := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hφ_lt : φ x < 1 := phi_lt_one ⟨hx.1.le, hx.2.le⟩
    have hφ_gt : 1 / sqrt 3 < φ x := phi_gt_inv_sqrt_three hx
    rw [ofReal_intervalIntegral_eq_lintegral_Ioo hφ_lt.le (fun u _ => (exp_pos _).le)
      ((by fun_prop : Continuous (fun u => exp (κ * u))).intervalIntegrable _ _)]
    rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo,
      ← MeasureTheory.lintegral_indicator measurableSet_Ioo]
    congr 1
    ext u
    by_cases hu : u ∈ Set.Ioo (1 / sqrt 3) 1
    · by_cases hlu : φ x < u
      · have hmem : u ∈ Set.Ioo (φ x) 1 := ⟨hlu, hu.2⟩
        simp only [Set.indicator, hu, hmem, hlu, G, ↓reduceIte]
      · have hnot : u ∉ Set.Ioo (φ x) 1 := fun h => hlu h.1
        simp only [Set.indicator, hu, hnot, hlu, G, ↓reduceIte]
    · have hnot : u ∉ Set.Ioo (φ x) 1 := fun h => hu ⟨hφ_gt.trans h.1, h.2⟩
      simp only [Set.indicator, hu, hnot, ↓reduceIte]
  rw [hstep1, MeasureTheory.lintegral_lintegral_swap hG_meas.aemeasurable]
  rw [MeasureTheory.setLIntegral_congr ae_eq_Ioo_split,
    MeasureTheory.lintegral_union measurableSet_Ioo
      (Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2.le h2.1), add_comm]
  congr 1
  · have hhi : ∫⁻ u in Set.Ioo (1 / sqrt 2) 1,
        ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), G x u =
        ∫⁻ u in Set.Ioo (1 / sqrt 2) 1,
          ENNReal.ofReal ((π / 4) * exp (κ * u)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hinner : ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), G x u =
          ∫⁻ _ in Set.Ioo (0 : ℝ) (π / 4), ENNReal.ofReal (exp (κ * u)) :=
        setLIntegral_congr_fun measurableSet_Ioo fun x hx => by
          simp [G, (phi_lt_inv_sqrt_two hx).trans hu.1]
      rw [hinner, MeasureTheory.setLIntegral_const, volume_Ioo, sub_zero,
        ← ENNReal.ofReal_mul (exp_pos _).le, mul_comm]
    rw [hhi, ← intervalIntegral.integral_const_mul,
      ofReal_intervalIntegral_eq_lintegral_Ioo h12_1
        (fun u _ => mul_nonneg hpi4 (exp_pos _).le)
        ((by fun_prop : Continuous (fun u => (π / 4) * exp (κ * u))).intervalIntegrable _ _)]
  · have hlo : ∫⁻ u in Set.Ioo (1 / sqrt 3) (1 / sqrt 2),
        ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), G x u =
        ∫⁻ u in Set.Ioo (1 / sqrt 3) (1 / sqrt 2),
          ENNReal.ofReal ((π / 4 - arccos (u / sqrt (1 - u ^ 2))) * exp (κ * u)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have ha := arccos_ratio_mem_Ioo hu
      have hinner : ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), G x u =
          ∫⁻ _ in Set.Ioo (arccos (u / sqrt (1 - u ^ 2))) (π / 4),
            ENNReal.ofReal (exp (κ * u)) := by
        rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo,
          ← MeasureTheory.lintegral_indicator measurableSet_Ioo]
        congr 1
        ext x
        by_cases hx : x ∈ Set.Ioo (0 : ℝ) (π / 4)
        · by_cases hax : arccos (u / sqrt (1 - u ^ 2)) < x
          · have hφu : φ x < u := (phi_lt_iff hx hu).mpr hax
            have hmem : x ∈ Set.Ioo (arccos (u / sqrt (1 - u ^ 2))) (π / 4) :=
              ⟨hax, hx.2⟩
            simp [Set.indicator, hx, hmem, hφu, G]
          · have hφu : ¬ (φ x < u) := fun h => hax ((phi_lt_iff hx hu).mp h)
            have hnot : x ∉ Set.Ioo (arccos (u / sqrt (1 - u ^ 2))) (π / 4) :=
              fun h => hax h.1
            simp [Set.indicator, hx, hnot, hφu, G]
        · have hnot : x ∉ Set.Ioo (arccos (u / sqrt (1 - u ^ 2))) (π / 4) :=
            fun h => hx ⟨ha.1.trans h.1, h.2⟩
          simp [Set.indicator, hx, hnot]
      rw [hinner, MeasureTheory.setLIntegral_const, volume_Ioo,
        ← ENNReal.ofReal_mul (exp_pos _).le, mul_comm]
    have hnonneg_lo : ∀ u ∈ Set.Ioo (1 / sqrt 3) (1 / sqrt 2),
        0 ≤ (π / 4 - arccos (u / sqrt (1 - u ^ 2))) * exp (κ * u) :=
      fun u hu => mul_nonneg (sub_nonneg.mpr (arccos_ratio_mem_Ioo hu).2.le) (exp_pos _).le
    rw [hlo, ofReal_intervalIntegral_eq_lintegral_Ioo h13_12 hnonneg_lo
      ((continuousOn_low_slice κ).intervalIntegrable_of_Icc h13_12)]

private lemma pieceB_eq_two_mul_pieceA (κ : ℝ) : pieceB κ = 2 * pieceA κ := by
  have hpi4 : (0 : ℝ) ≤ π / 4 := by positivity
  have h13_12 : 1 / sqrt 3 ≤ 1 / sqrt 2 := inv_sqrt_three_lt_inv_sqrt_two.le
  have h12_1 : 1 / sqrt 2 ≤ (1 : ℝ) := inv_sqrt_two_lt_one.le
  have hB_nonneg_pt : ∀ x ∈ Set.Ioo (0 : ℝ) (π / 4),
      0 ≤ ∫ y in arctan (1 / cos x)..(π / 2),
        sin y * exp (κ * (sin y * cos x)) := by
    intro x hx
    have hy₀ := arctan_inv_cos_mem_Ioo ⟨hx.1.le, hx.2.le⟩
    refine intervalIntegral.integral_nonneg hy₀.2.le fun y hy => ?_
    exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (hy₀.1.le.trans hy.1)
      (hy.2.trans (by linarith [pi_pos]))) (exp_pos _).le
  have hB_nonneg : 0 ≤ pieceB κ :=
    intervalIntegral.integral_nonneg hpi4 fun x hx => by
      have hy₀ := arctan_inv_cos_mem_Ioo hx
      exact intervalIntegral.integral_nonneg hy₀.2.le fun y hy =>
        mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (hy₀.1.le.trans hy.1)
          (hy.2.trans (by linarith [pi_pos]))) (exp_pos _).le
  have hA_nonneg : 0 ≤ pieceA κ :=
    intervalIntegral.integral_nonneg hpi4 fun x hx =>
      intervalIntegral.integral_nonneg (phi_lt_one hx).le fun u _ => (exp_pos _).le
  have heq_enn : ENNReal.ofReal (pieceB κ) = ENNReal.ofReal (2 * pieceA κ) := by
    rw [pieceB, ofReal_intervalIntegral_eq_lintegral_Ioo hpi4 hB_nonneg_pt
      ((continuousOn_pieceB_integrand κ).intervalIntegrable_of_Icc hpi4)]
    let K : ℝ → ℝ → ENNReal := fun x u =>
      if φ x < u ∧ u < cos x then
        ENNReal.ofReal (exp (κ * u) *
          (u / (cos x * sqrt (cos x ^ 2 - u ^ 2))))
      else 0
    have hK_meas : Measurable (Function.uncurry K) := by
      have hset : MeasurableSet {p : ℝ × ℝ | φ p.1 < p.2 ∧ p.2 < cos p.1} :=
        (measurableSet_lt (continuous_phi.measurable.comp measurable_fst) measurable_snd).inter
          (measurableSet_lt measurable_snd (continuous_cos.measurable.comp measurable_fst))
      refine Measurable.ite hset ?_ measurable_const
      refine Measurable.ennreal_ofReal ?_
      have h1 : Measurable (fun p : ℝ × ℝ => exp (κ * p.2)) := by fun_prop
      have h2 : Measurable (fun p : ℝ × ℝ =>
          p.2 / (cos p.1 * sqrt (cos p.1 ^ 2 - p.2 ^ 2))) := by fun_prop
      exact h1.mul h2
    have hstep1 : ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4),
        ENNReal.ofReal (∫ y in arctan (1 / cos x)..(π / 2),
          sin y * exp (κ * (sin y * cos x))) =
        ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), ∫⁻ u in Set.Ioo (1 / sqrt 3) 1, K x u := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hx' : x ∈ Set.Icc (0 : ℝ) (π / 4) := ⟨hx.1.le, hx.2.le⟩
      have hy₀ := arctan_inv_cos_mem_Ioo hx'
      rw [ofReal_intervalIntegral_eq_lintegral_Ioo hy₀.2.le
        (fun y hy => mul_nonneg
          (sin_nonneg_of_nonneg_of_le_pi (hy₀.1.le.trans hy.1.le)
            (hy.2.le.trans (by linarith [pi_pos])))
          (exp_pos _).le)
        ((by fun_prop : Continuous (fun y => sin y * exp (κ * (sin y * cos x)))).intervalIntegrable _ _)]
      rw [lintegral_pieceB_inner κ hx]
      rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo,
        ← MeasureTheory.lintegral_indicator measurableSet_Ioo]
      congr 1
      ext u
      have hφ_gt : 1 / sqrt 3 < φ x := phi_gt_inv_sqrt_three hx
      have hc_lt1 : cos x < 1 := cos_lt_one_of_Ioo hx
      by_cases hu : u ∈ Set.Ioo (1 / sqrt 3) 1
      · by_cases hlu : φ x < u ∧ u < cos x
        · have hmem : u ∈ Set.Ioo (φ x) (cos x) := hlu
          simp only [Set.indicator, hu, hmem, hlu, K, and_self, ↓reduceIte]
        · have hnot : u ∉ Set.Ioo (φ x) (cos x) := hlu
          simp only [Set.indicator, hu, hnot, hlu, K, ↓reduceIte]
      · have hnot : u ∉ Set.Ioo (φ x) (cos x) :=
          fun h => hu ⟨hφ_gt.trans h.1, h.2.trans hc_lt1⟩
        simp only [Set.indicator, hu, hnot, ↓reduceIte]
    rw [hstep1, MeasureTheory.lintegral_lintegral_swap hK_meas.aemeasurable]
    rw [MeasureTheory.setLIntegral_congr ae_eq_Ioo_split,
      MeasureTheory.lintegral_union measurableSet_Ioo
        (Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2.le h2.1)]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), lintegral_pieceA_eq_slice κ, mul_add, add_comm]
    congr 1
    · have hhi : ∫⁻ u in Set.Ioo (1 / sqrt 2) 1,
          ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), K x u =
          ∫⁻ u in Set.Ioo (1 / sqrt 2) 1,
            ENNReal.ofReal (exp (κ * u)) * ENNReal.ofReal (π / 2) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        have hb := arccos_mem_Ioo_of_Ioo hu
        have hinner : ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), K x u =
            ∫⁻ x in Set.Ioo (0 : ℝ) (arccos u),
              ENNReal.ofReal (exp (κ * u)) *
                ENNReal.ofReal (u / (cos x * sqrt (cos x ^ 2 - u ^ 2))) := by
          rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo,
            ← MeasureTheory.lintegral_indicator measurableSet_Ioo]
          congr 1
          ext x
          by_cases hx : x ∈ Set.Ioo (0 : ℝ) (π / 4)
          · have hφu : φ x < u := (phi_lt_inv_sqrt_two hx).trans hu.1
            by_cases hxb : x < arccos u
            · have huc : u < cos x := (u_lt_cos_iff hx hu).mpr hxb
              have hmem : x ∈ Set.Ioo (0 : ℝ) (arccos u) := ⟨hx.1, hxb⟩
              simp only [Set.indicator, hx, hmem, hφu, huc, K, and_self, ↓reduceIte]
              exact ENNReal.ofReal_mul (exp_pos _).le
            · have huc : ¬ (u < cos x) := fun h => hxb ((u_lt_cos_iff hx hu).mp h)
              have hnot : x ∉ Set.Ioo (0 : ℝ) (arccos u) := fun h => hxb h.2
              simp [Set.indicator, hx, hnot, huc, K]
          · have hnot : x ∉ Set.Ioo (0 : ℝ) (arccos u) := fun h => hx ⟨h.1, h.2.trans hb.2⟩
            simp [Set.indicator, hx, hnot]
        rw [hinner, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_slice_high hu]
      rw [hhi, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ofReal_intervalIntegral_eq_lintegral_Ioo h12_1
          (fun u _ => mul_nonneg (by positivity) (mul_nonneg hpi4 (exp_pos _).le))
          ((by fun_prop : Continuous (fun u => 2 * (π / 4 * exp (κ * u)))).intervalIntegrable _ _)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
      rw [← ENNReal.ofReal_mul (exp_pos _).le]
      congr 1; ring
    · have hlo : ∫⁻ u in Set.Ioo (1 / sqrt 3) (1 / sqrt 2),
          ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), K x u =
          ∫⁻ u in Set.Ioo (1 / sqrt 3) (1 / sqrt 2),
            ENNReal.ofReal (exp (κ * u)) *
              ENNReal.ofReal (2 * (π / 4 - arccos (u / sqrt (1 - u ^ 2)))) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        have ha := arccos_ratio_mem_Ioo hu
        have hinner : ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), K x u =
            ∫⁻ x in Set.Ioo (arccos (u / sqrt (1 - u ^ 2))) (π / 4),
              ENNReal.ofReal (exp (κ * u)) *
                ENNReal.ofReal (u / (cos x * sqrt (cos x ^ 2 - u ^ 2))) := by
          rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo,
            ← MeasureTheory.lintegral_indicator measurableSet_Ioo]
          congr 1
          ext x
          by_cases hx : x ∈ Set.Ioo (0 : ℝ) (π / 4)
          · have huc : u < cos x := hu.2.trans (cos_gt_inv_sqrt_two hx)
            by_cases hax : arccos (u / sqrt (1 - u ^ 2)) < x
            · have hφu : φ x < u := (phi_lt_iff hx hu).mpr hax
              have hmem : x ∈ Set.Ioo (arccos (u / sqrt (1 - u ^ 2))) (π / 4) :=
                ⟨hax, hx.2⟩
              simp only [Set.indicator, hx, hmem, hφu, huc, K, and_self, ↓reduceIte]
              exact ENNReal.ofReal_mul (exp_pos _).le
            · have hφu : ¬ (φ x < u) := fun h => hax ((phi_lt_iff hx hu).mp h)
              have hnot : x ∉ Set.Ioo (arccos (u / sqrt (1 - u ^ 2))) (π / 4) :=
                fun h => hax h.1
              simp [Set.indicator, hx, hnot, hφu, K]
          · have hnot : x ∉ Set.Ioo (arccos (u / sqrt (1 - u ^ 2))) (π / 4) :=
              fun h => hx ⟨ha.1.trans h.1, h.2⟩
            simp [Set.indicator, hx, hnot]
        rw [hinner, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_slice_low hu]
      have hnonneg_lo : ∀ u ∈ Set.Ioo (1 / sqrt 3) (1 / sqrt 2),
          0 ≤ 2 * ((π / 4 - arccos (u / sqrt (1 - u ^ 2))) * exp (κ * u)) :=
        fun u hu => mul_nonneg (by norm_num)
          (mul_nonneg (sub_nonneg.mpr (arccos_ratio_mem_Ioo hu).2.le) (exp_pos _).le)
      rw [hlo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← intervalIntegral.integral_const_mul,
        ofReal_intervalIntegral_eq_lintegral_Ioo h13_12 hnonneg_lo
          ((continuousOn_const.mul (continuousOn_low_slice κ)).intervalIntegrable_of_Icc h13_12)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
      rw [← ENNReal.ofReal_mul (exp_pos _).le]
      congr 1; ring
  have hto := congrArg ENNReal.toReal heq_enn
  rw [ENNReal.toReal_ofReal hB_nonneg, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hA_nonneg)] at hto
  exact hto

private lemma part2a (κ : ℝ) :
    expTrigIntegral κ =
      48 * ∫ x in (0 : ℝ)..(π / 4),
        ∫ u in (cos x / sqrt (1 + cos x ^ 2))..(1 : ℝ), exp (κ * u) := by
  rw [expTrigIntegral_eq_sixteen_add, pieceB_eq_two_mul_pieceA]
  dsimp [pieceA, φ]
  ring

private lemma part2b (κ : ℝ) (hκ : κ ≠ 0) :
    expTrigIntegral κ =
      (48 / κ) * ∫ x in (0 : ℝ)..(π / 4),
        (exp κ - exp (κ * cos x / sqrt (1 + cos x ^ 2))) ∧
    expTrigIntegral κ =
      (12 * π / κ) * exp κ -
        (48 / κ) * ∫ x in (0 : ℝ)..(π / 4),
          exp (κ * cos x / sqrt (1 + cos x ^ 2)) := by
  have hinner : ∀ x : ℝ,
      ∫ u in (cos x / sqrt (1 + cos x ^ 2))..(1 : ℝ), exp (κ * u) =
      (exp κ - exp (κ * cos x / sqrt (1 + cos x ^ 2))) / κ := by
    intro x
    have hderiv : ∀ u ∈ Set.uIcc (cos x / sqrt (1 + cos x ^ 2)) 1,
        HasDerivAt (fun t => exp (κ * t) / κ) (exp (κ * u)) u := fun u _ =>
      (((hasDerivAt_id u).const_mul κ).exp.div_const κ).congr_deriv (by
        simp only [id_eq]; field_simp [hκ])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun u => exp (κ * u))).intervalIntegrable _ _)
    rw [hftc, mul_one, mul_div_assoc', sub_div]
  have hfirst : expTrigIntegral κ =
      (48 / κ) * ∫ x in (0 : ℝ)..(π / 4),
        (exp κ - exp (κ * cos x / sqrt (1 + cos x ^ 2))) := by
    rw [part2a κ]
    simp_rw [hinner, intervalIntegral.integral_div]
    ring
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  have hcont : Continuous (fun x => exp (κ * cos x / sqrt (1 + cos x ^ 2))) :=
    continuous_exp.comp ((continuous_const.mul continuous_cos).div
      (continuous_sqrt.comp (by fun_prop)) (fun x => (sqrt_pos.mpr (by positivity)).ne'))
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

private lemma part3 (κ : ℝ) :
    expTrigIntegral κ =
      12 * π * (∫ u in (1 / sqrt 2)..(1 : ℝ), exp (κ * u)) +
      48 * (∫ u in (1 / sqrt 3)..(1 / sqrt 2),
        (π / 4 - arccos (u / sqrt (1 - u ^ 2))) * exp (κ * u)) := by
  have hpi4 : (0 : ℝ) ≤ π / 4 := by positivity
  have h13_12 : 1 / sqrt 3 ≤ 1 / sqrt 2 := inv_sqrt_three_lt_inv_sqrt_two.le
  have h12_1 : 1 / sqrt 2 ≤ (1 : ℝ) := inv_sqrt_two_lt_one.le
  have hA_nonneg : 0 ≤ pieceA κ :=
    intervalIntegral.integral_nonneg hpi4 fun x hx =>
      intervalIntegral.integral_nonneg (phi_lt_one hx).le fun u _ => (exp_pos _).le
  have h1_nonneg : 0 ≤ (π / 4) * ∫ u in (1 / sqrt 2)..(1 : ℝ), exp (κ * u) :=
    mul_nonneg hpi4 (intervalIntegral.integral_nonneg h12_1 fun u _ => (exp_pos _).le)
  have h2_nonneg : 0 ≤ ∫ u in (1 / sqrt 3)..(1 / sqrt 2),
      (π / 4 - arccos (u / sqrt (1 - u ^ 2))) * exp (κ * u) := by
    refine intervalIntegral.integral_nonneg h13_12 fun u hu => ?_
    refine mul_nonneg (sub_nonneg.mpr ?_) (exp_pos _).le
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · have hval : (1 / sqrt 3) / sqrt (1 - (1 / sqrt 3) ^ 2) = 1 / sqrt 2 := by
        rw [inv_sqrt_three_sq]
        have h23 : 1 - (1 : ℝ) / 3 = 2 / 3 := by norm_num
        rw [h23, sqrt_div (by norm_num)]
        field_simp [(by positivity : (0 : ℝ) < sqrt 3).ne',
          (by positivity : (0 : ℝ) < sqrt 2).ne']
      rw [hval, arccos_inv_sqrt_two]
    · rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · have hval : (1 / sqrt 2) / sqrt (1 - (1 / sqrt 2) ^ 2) = 1 := by
          rw [inv_sqrt_two_sq]
          have hsub : 1 - (1 : ℝ) / 2 = 1 / 2 := by norm_num
          rw [hsub, sqrt_div (by norm_num), sqrt_one]
          exact div_self (by positivity)
        rw [hval, arccos_one]; positivity
      · exact (arccos_ratio_mem_Ioo ⟨hgt, hlt⟩).2.le
  have heq := lintegral_pieceA_eq_slice κ
  rw [← ENNReal.ofReal_add h1_nonneg h2_nonneg] at heq
  have hA : pieceA κ =
      (π / 4) * (∫ u in (1 / sqrt 2)..(1 : ℝ), exp (κ * u)) +
      (∫ u in (1 / sqrt 3)..(1 / sqrt 2),
        (π / 4 - arccos (u / sqrt (1 - u ^ 2))) * exp (κ * u)) := by
    have hto := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_ofReal hA_nonneg, ENNReal.toReal_ofReal (add_nonneg h1_nonneg h2_nonneg)] at hto
    exact hto
  rw [expTrigIntegral_eq_sixteen_add, pieceB_eq_two_mul_pieceA]
  have : 16 * (pieceA κ + 2 * pieceA κ) = 48 * pieceA κ := by ring
  rw [this, hA]
  ring

/-! ### Part 4: Power series and closed-form evaluations of `c₀, c₁, c₂` -/

private lemma hasSum_exp_real (t : ℝ) :
    HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (exp t) := by
  have h := NormedSpace.expSeries_div_hasSum_exp t
  rwa [← exp_eq_exp_ℝ] at h

private lemma part4_hasSum (κ : ℝ) :
    HasSum (fun n : ℕ => seriesCoeff n / (n.factorial : ℝ) * κ ^ n) (expTrigIntegral κ) := by
  have hsum_abs : Summable (fun n : ℕ => |κ| ^ n / (n.factorial : ℝ)) :=
    (hasSum_exp_real |κ|).summable
  have hinner : ∀ x ∈ Set.Icc (0 : ℝ) (π / 4),
      HasSum (fun n : ℕ => (κ ^ n / (n.factorial : ℝ)) * ((1 - φ x ^ (n + 1)) / ((n : ℝ) + 1)))
        (∫ u in φ x..(1 : ℝ), exp (κ * u)) := by
    intro x hx
    have hφ0 : 0 ≤ φ x := (phi_pos hx).le
    have hφ1 : φ x ≤ 1 := (phi_lt_one hx).le
    have hdom : HasSum (fun n : ℕ => ∫ u in φ x..(1 : ℝ), (κ * u) ^ n / (n.factorial : ℝ))
        (∫ u in φ x..(1 : ℝ), exp (κ * u)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ => |κ| ^ n / (n.factorial : ℝ)) ?_ ?_ ?_ ?_ ?_
      · intro n
        exact (((continuous_const.mul continuous_id).pow n).div_const _).aestronglyMeasurable
      · intro n
        refine Filter.Eventually.of_forall fun u hu => ?_
        rw [Set.uIoc_of_le hφ1] at hu
        rw [norm_eq_abs, abs_div, abs_pow, abs_mul,
          abs_of_nonneg (a := (n.factorial : ℝ)) (Nat.cast_nonneg _),
          abs_of_nonneg (a := u) (hφ0.trans hu.1.le)]
        gcongr
        · exact mul_nonneg (abs_nonneg κ) (hφ0.trans hu.1.le)
        · exact mul_le_of_le_one_right (abs_nonneg κ) hu.2
      · exact Filter.Eventually.of_forall fun _ _ => hsum_abs
      · exact intervalIntegrable_const
      · exact Filter.Eventually.of_forall fun u _ => hasSum_exp_real (κ * u)
    refine hdom.congr_fun fun n => ?_
    have heq : (fun u : ℝ => (κ * u) ^ n / (n.factorial : ℝ)) =
        fun u => (κ ^ n / (n.factorial : ℝ)) * u ^ n := by
      ext u; rw [mul_pow]; ring
    have hpow : ∫ u in φ x..(1 : ℝ), u ^ n = (1 - φ x ^ (n + 1)) / ((n : ℝ) + 1) := by
      have hderiv : ∀ u ∈ Set.uIcc (φ x) 1,
          HasDerivAt (fun t : ℝ => t ^ (n + 1) / ((n : ℝ) + 1)) (u ^ n) u := fun u _ =>
        ((hasDerivAt_pow (n + 1) u).div_const ((n : ℝ) + 1)).congr_deriv (by
          push_cast; field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_id.pow n).intervalIntegrable _ _), one_pow, sub_div]
    rw [heq, intervalIntegral.integral_const_mul, hpow]
  have houter : HasSum
      (fun n : ℕ => ∫ x in (0 : ℝ)..(π / 4),
        (κ ^ n / (n.factorial : ℝ)) * ((1 - φ x ^ (n + 1)) / ((n : ℝ) + 1)))
      (∫ x in (0 : ℝ)..(π / 4), ∫ u in φ x..(1 : ℝ), exp (κ * u)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => |κ| ^ n / (n.factorial : ℝ)) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (continuous_const.mul
        ((continuous_const.sub (continuous_phi.pow (n + 1))).div_const _)).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun x hx => ?_
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hx
      have hx' : x ∈ Set.Icc (0 : ℝ) (π / 4) := ⟨hx.1.le, hx.2⟩
      have hφ0 : 0 ≤ φ x := (phi_pos hx').le
      have hφ1 : φ x ≤ 1 := (phi_lt_one hx').le
      have hpow0 : 0 ≤ φ x ^ (n + 1) := pow_nonneg hφ0 _
      have hpow1 : φ x ^ (n + 1) ≤ 1 := pow_le_one₀ hφ0 hφ1
      have hfrac_le : (1 - φ x ^ (n + 1)) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hfrac_nn : 0 ≤ (1 - φ x ^ (n + 1)) / ((n : ℝ) + 1) := div_nonneg (by linarith) (by positivity)
      rw [norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (a := (n.factorial : ℝ)) (Nat.cast_nonneg _),
        abs_of_nonneg hfrac_nn]
      exact mul_le_of_le_one_right (by positivity) hfrac_le
    · exact Filter.Eventually.of_forall fun _ _ => hsum_abs
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun x hx => ?_
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hx
      exact hinner x ⟨hx.1.le, hx.2⟩
  have hmul := houter.mul_left 48
  change HasSum _ (48 * ∫ x in (0 : ℝ)..(π / 4),
    ∫ u in (cos x / sqrt (1 + cos x ^ 2))..(1 : ℝ), exp (κ * u)) at hmul
  rw [← part2a κ] at hmul
  refine hmul.congr_fun fun n => ?_
  simp only [seriesCoeff, φ]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
  ring

private lemma hasDerivAt_arcsin_sin_div_sqrt2 {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) :
    HasDerivAt (fun t => arcsin (sin t / sqrt 2)) (φ x) x := by
  have hsx : sin x ≤ 1 / sqrt 2 := by
    have h1 : sin x ≤ sin (π / 4) :=
      strictMonoOn_sin.monotoneOn
        ⟨by linarith [hx.1, pi_pos], hx.2.trans (by linarith [pi_pos])⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hx.2
    rw [sin_pi_div_four] at h1
    linarith [inv_sqrt_two_eq]
  have hlt1 : sin x / sqrt 2 < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 : 1 / sqrt 2 < sqrt 2 := by
      rw [div_lt_iff₀ (by positivity), mul_self_sqrt (by norm_num)]; norm_num
    linarith
  have hgt : -1 < sin x / sqrt 2 := by
    have : 0 ≤ sin x / sqrt 2 := div_nonneg (sin_nonneg_of_Icc hx) (by positivity)
    linarith
  have hinner := (hasDerivAt_sin x).div_const (sqrt 2)
  refine ((hasDerivAt_arcsin hgt.ne' hlt1.ne).comp x hinner).congr_deriv ?_
  have h1ms : 1 - (sin x / sqrt 2) ^ 2 = (1 + cos x ^ 2) / 2 := by
    rw [div_pow, sq_sqrt (by norm_num)]
    linarith [sin_sq_add_cos_sq x]
  rw [h1ms, sqrt_div (by positivity), φ]
  field_simp [(by positivity : (0 : ℝ) < sqrt 2).ne',
    (by positivity : (0 : ℝ) < sqrt (1 + cos x ^ 2)).ne']

private lemma integral_phi :
    ∫ x in (0 : ℝ)..(π / 4), φ x = π / 6 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (π / 4),
      HasDerivAt (fun t => arcsin (sin t / sqrt 2)) (φ x) x := by
    intro x hx
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hx
    exact hasDerivAt_arcsin_sin_div_sqrt2 hx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_phi.intervalIntegrable _ _)]
  rw [sin_pi_div_four, sin_zero, zero_div, arcsin_zero, sub_zero]
  have hhalf : sqrt 2 / 2 / sqrt 2 = 1 / 2 := by
    field_simp [(by positivity : (0 : ℝ) < sqrt 2).ne']
  rw [hhalf, arcsin_half]

private lemma seriesCoeff_zero : seriesCoeff 0 = 4 * π := by
  unfold seriesCoeff
  simp only [Nat.cast_zero, zero_add, div_one, pow_one]
  change 48 * ∫ x in (0 : ℝ)..(π / 4), (1 - φ x) = 4 * π
  rw [intervalIntegral.integral_sub intervalIntegrable_const (continuous_phi.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, integral_phi]
  ring

private lemma expTrigIntegral_zero : expTrigIntegral 0 = 4 * π := by
  rw [part2a 0]
  simp only [zero_mul, exp_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have h := seriesCoeff_zero
  unfold seriesCoeff at h
  simpa using h

private lemma seriesCoeff_one :
    seriesCoeff 1 = 12 * sqrt 2 * arctan (1 / sqrt 2) := by
  unfold seriesCoeff
  have hsimp : ∀ x : ℝ,
      1 - (cos x / sqrt (1 + cos x ^ 2)) ^ 2 = 1 / (1 + cos x ^ 2) := by
    intro x
    rw [div_pow, sq_sqrt (by positivity)]
    field_simp [(by positivity : (0 : ℝ) < 1 + cos x ^ 2).ne']
    ring
  simp only [Nat.cast_one, show (1 : ℕ) + 1 = 2 from rfl, hsimp]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (π / 4),
      HasDerivAt (fun t => arctan (tan t / sqrt 2) / sqrt 2)
        (1 / (1 + cos x ^ 2)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hx
    have hcx : 0 < cos x := cos_pos_of_Icc hx
    refine (((hasDerivAt_tan hcx.ne').div_const (sqrt 2)).arctan.div_const
      (sqrt 2)).congr_deriv ?_
    rw [tan_eq_sin_div_cos, div_pow, div_pow, sq_sqrt (by norm_num)]
    have hsc : sin x ^ 2 + cos x ^ 2 = 1 := sin_sq_add_cos_sq x
    have hsq2 : sqrt 2 * sqrt 2 = 2 := mul_self_sqrt (by norm_num)
    field_simp [hcx.ne', (by positivity : (0 : ℝ) < sqrt 2).ne',
      (by positivity : (0 : ℝ) < 1 + cos x ^ 2).ne']
    nlinarith [hsc, hsq2]
  have hcont : Continuous (fun x => 1 / (1 + cos x ^ 2)) :=
    continuous_const.div (by fun_prop) (fun x => (by positivity : (0 : ℝ) < 1 + cos x ^ 2).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  rw [tan_pi_div_four, tan_zero, zero_div, arctan_zero, zero_div, sub_zero]
  have hsq2 : sqrt 2 * sqrt 2 = 2 := mul_self_sqrt (by norm_num)
  field_simp [(by positivity : (0 : ℝ) < sqrt 2).ne']
  nlinarith [hsq2]

private lemma seriesCoeff_two :
    seriesCoeff 2 = 4 * π / 3 + 8 / sqrt 3 := by
  have hcont_phi3 : Continuous (fun x => φ x ^ 3) := continuous_phi.pow 3
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (π / 4),
      HasDerivAt (fun t => arcsin (sin t / sqrt 2) -
        sin t / (2 * sqrt (2 - sin t ^ 2)))
        (φ x ^ 3) x := by
    intro x hx
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hx
    have hD_eq : 2 - sin x ^ 2 = 1 + cos x ^ 2 := by
      linarith [sin_sq_add_cos_sq x]
    have hD_pos : 0 < 2 - sin x ^ 2 := by rw [hD_eq]; positivity
    have h1 : HasDerivAt (fun t => arcsin (sin t / sqrt 2)) (φ x) x :=
      hasDerivAt_arcsin_sin_div_sqrt2 hx
    have h2 : HasDerivAt (fun t => sin t / (2 * sqrt (2 - sin t ^ 2)))
        (cos x / (sqrt (1 + cos x ^ 2)) ^ 3) x := by
      have hD_deriv : HasDerivAt (fun t => 2 - sin t ^ 2) (-(2 * sin x * cos x)) x :=
        ((hasDerivAt_const x (2 : ℝ)).sub ((hasDerivAt_sin x).pow 2)).congr_deriv (by ring)
      have hden_deriv := (hD_deriv.sqrt hD_pos.ne').const_mul 2
      refine ((hasDerivAt_sin x).div hden_deriv (by positivity)).congr_deriv ?_
      rw [hD_eq]
      have hsqD : sqrt (1 + cos x ^ 2) ^ 2 = 1 + cos x ^ 2 :=
        sq_sqrt (by positivity)
      have hsc : sin x ^ 2 + cos x ^ 2 = 1 := sin_sq_add_cos_sq x
      field_simp [(sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + cos x ^ 2)).ne']
      rw [hsqD]
      linear_combination cos x * hsc
    refine (h1.sub h2).congr_deriv ?_
    rw [φ, div_pow]
    have hsqD : sqrt (1 + cos x ^ 2) ^ 2 = 1 + cos x ^ 2 :=
      sq_sqrt (by positivity)
    field_simp [(sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + cos x ^ 2)).ne']
    rw [hsqD]
    ring
  have hint_phi3 : ∫ x in (0 : ℝ)..(π / 4), φ x ^ 3 =
      π / 6 - 1 / (2 * sqrt 3) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_phi3.intervalIntegrable _ _)]
    rw [sin_pi_div_four, sin_zero, zero_div, arcsin_zero, zero_div, sub_zero, sub_zero]
    have hhalf : sqrt 2 / 2 / sqrt 2 = 1 / 2 := by
      field_simp [(by positivity : (0 : ℝ) < sqrt 2).ne']
    rw [hhalf, arcsin_half]
    congr 1
    have h2m : 2 - (sqrt 2 / 2) ^ 2 = 3 / 2 := by
      rw [div_pow, sq_sqrt (by norm_num)]; norm_num
    rw [h2m, sqrt_div (by norm_num)]
    have hsq2 : sqrt 2 * sqrt 2 = 2 := mul_self_sqrt (by norm_num)
    field_simp [(by positivity : (0 : ℝ) < sqrt 2).ne',
      (by positivity : (0 : ℝ) < sqrt 3).ne']
    nlinarith [hsq2]
  unfold seriesCoeff
  change (48 / ((2 : ℝ) + 1)) * ∫ x in (0 : ℝ)..(π / 4), (1 - φ x ^ 3) = _
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont_phi3.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, hint_phi3]
  ring

/-! ### Part 5: Sharp elementary two-sided bounds for `κ ≥ 0` -/

private lemma part5 (κ : ℝ) (hκ : 0 ≤ κ) :
    4 * π * exp (κ / sqrt 3) ≤ expTrigIntegral κ ∧
    expTrigIntegral κ ≤ 4 * π * exp κ := by
  have hpi4 : (0 : ℝ) ≤ π / 4 := by positivity
  have hmass : 48 * ∫ x in (0 : ℝ)..(π / 4), (1 - φ x) = 4 * π := by
    have h := seriesCoeff_zero
    unfold seriesCoeff at h
    simpa [φ] using h
  rw [part2a κ]
  constructor
  · have hle : ∀ x ∈ Set.Icc (0 : ℝ) (π / 4),
        exp (κ / sqrt 3) * (1 - φ x) ≤ ∫ u in φ x..(1 : ℝ), exp (κ * u) := by
      intro x hx
      have hφ1 : φ x ≤ 1 := (phi_lt_one hx).le
      have hφ3 : 1 / sqrt 3 ≤ φ x := phi_ge_inv_sqrt_three hx
      have h1 : ∫ _ in φ x..(1 : ℝ), exp (κ / sqrt 3) ≤
          ∫ u in φ x..(1 : ℝ), exp (κ * u) := by
        refine intervalIntegral.integral_mono_on hφ1 intervalIntegrable_const
          ((by fun_prop : Continuous (fun u => exp (κ * u))).intervalIntegrable _ _) ?_
        intro u hu
        refine exp_le_exp.mpr ?_
        calc κ / sqrt 3 = κ * (1 / sqrt 3) := by ring
          _ ≤ κ * u := mul_le_mul_of_nonneg_left (hφ3.trans hu.1) hκ
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
    have hint : ∫ x in (0 : ℝ)..(π / 4), exp (κ / sqrt 3) * (1 - φ x) ≤
        ∫ x in (0 : ℝ)..(π / 4), ∫ u in φ x..(1 : ℝ), exp (κ * u) :=
      intervalIntegral.integral_mono_on hpi4
        ((continuous_const.mul (continuous_const.sub continuous_phi)).intervalIntegrable _ _)
        ((continuousOn_pieceA_integrand κ).intervalIntegrable_of_Icc hpi4) hle
    rw [intervalIntegral.integral_const_mul] at hint
    change 4 * π * exp (κ / sqrt 3) ≤ 48 * ∫ x in (0 : ℝ)..(π / 4),
      ∫ u in φ x..(1 : ℝ), exp (κ * u)
    calc 4 * π * exp (κ / sqrt 3)
        = exp (κ / sqrt 3) * (48 * ∫ x in (0 : ℝ)..(π / 4), (1 - φ x)) := by
            rw [hmass]; ring
      _ = 48 * (exp (κ / sqrt 3) * ∫ x in (0 : ℝ)..(π / 4), (1 - φ x)) := by ring
      _ ≤ 48 * ∫ x in (0 : ℝ)..(π / 4), ∫ u in φ x..(1 : ℝ), exp (κ * u) :=
            mul_le_mul_of_nonneg_left hint (by norm_num)
  · have hle : ∀ x ∈ Set.Icc (0 : ℝ) (π / 4),
        ∫ u in φ x..(1 : ℝ), exp (κ * u) ≤ exp κ * (1 - φ x) := by
      intro x hx
      have hφ1 : φ x ≤ 1 := (phi_lt_one hx).le
      have h1 : ∫ u in φ x..(1 : ℝ), exp (κ * u) ≤
          ∫ _ in φ x..(1 : ℝ), exp κ := by
        refine intervalIntegral.integral_mono_on hφ1
          ((by fun_prop : Continuous (fun u => exp (κ * u))).intervalIntegrable _ _)
          intervalIntegrable_const ?_
        intro u hu
        refine exp_le_exp.mpr ?_
        calc κ * u ≤ κ * 1 := mul_le_mul_of_nonneg_left hu.2 hκ
          _ = κ := mul_one κ
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
    have hint : ∫ x in (0 : ℝ)..(π / 4), ∫ u in φ x..(1 : ℝ), exp (κ * u) ≤
        ∫ x in (0 : ℝ)..(π / 4), exp κ * (1 - φ x) :=
      intervalIntegral.integral_mono_on hpi4
        ((continuousOn_pieceA_integrand κ).intervalIntegrable_of_Icc hpi4)
        ((continuous_const.mul (continuous_const.sub continuous_phi)).intervalIntegrable _ _) hle
    rw [intervalIntegral.integral_const_mul] at hint
    change 48 * ∫ x in (0 : ℝ)..(π / 4), ∫ u in φ x..(1 : ℝ), exp (κ * u) ≤
      4 * π * exp κ
    calc 48 * ∫ x in (0 : ℝ)..(π / 4), ∫ u in φ x..(1 : ℝ), exp (κ * u)
        ≤ 48 * (exp κ * ∫ x in (0 : ℝ)..(π / 4), (1 - φ x)) :=
            mul_le_mul_of_nonneg_left hint (by norm_num)
      _ = exp κ * (48 * ∫ x in (0 : ℝ)..(π / 4), (1 - φ x)) := by ring
      _ = 4 * π * exp κ := by rw [hmass]; ring

theorem OMA.solution : type_of% @OMA.S_mo_465964.main :=
  ⟨part1, part2a, part2b, part3, part4_hasSum,
    seriesCoeff_zero, expTrigIntegral_zero, seriesCoeff_one, seriesCoeff_two, part5⟩
