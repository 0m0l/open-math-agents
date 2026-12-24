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

open Real OMA.S_mo_465964 MeasureTheory

private noncomputable def φ (x : ℝ) : ℝ := cos x / sqrt (1 + cos x ^ 2)

private noncomputable def maxCoord (x y : ℝ) : ℝ :=
  max (max (sin y * |cos x|) (sin y * |sin x|)) |cos y|

private noncomputable def innerInt (κ x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..π, sin y * exp (κ * maxCoord x y)

private noncomputable def pieceA (κ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(π / 4), ∫ u in φ x..(1 : ℝ), exp (κ * u)

private noncomputable def pieceB (κ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(π / 4),
    ∫ y in arctan (1 / cos x)..(π / 2), sin y * exp (κ * (sin y * cos x))

private lemma continuous_phi : Continuous φ :=
  continuous_cos.div (continuous_sqrt.comp (by fun_prop)) fun _ => (sqrt_pos.mpr (by positivity)).ne'

private lemma inv_sq2_eq : 1 / sqrt 2 = sqrt 2 / 2 := by
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  nlinarith [mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private lemma inv3_lt_inv2 : 1 / sqrt 3 < 1 / sqrt 2 :=
  one_div_lt_one_div_of_lt (by positivity) (sqrt_lt_sqrt (by norm_num) (by norm_num))

private lemma inv2_lt_one : 1 / sqrt 2 < (1 : ℝ) := by
  rw [div_lt_one (by positivity)]; nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]

private lemma arccos_inv2 : arccos (1 / sqrt 2) = π / 4 := by
  rw [inv_sq2_eq, ← cos_pi_div_four, arccos_cos (by positivity) (by linarith [pi_pos])]

private lemma cos_ge {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) : 1 / sqrt 2 ≤ cos x := by
  have h := antitoneOn_cos ⟨hx.1, hx.2.trans (by linarith [pi_pos])⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hx.2
  rw [cos_pi_div_four, ← inv_sq2_eq] at h; exact h

private lemma cos_pos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) : 0 < cos x :=
  lt_of_lt_of_le (by positivity) (cos_ge hx)

private lemma sin_nn {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) : 0 ≤ sin x :=
  sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans (by linarith [pi_pos]))

private lemma sin_le_cos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) : sin x ≤ cos x := by
  rw [← cos_pi_div_two_sub]
  exact antitoneOn_cos ⟨hx.1, hx.2.trans (by linarith [pi_pos])⟩
    ⟨by linarith [hx.2, pi_pos], by linarith [hx.1, pi_pos]⟩ (by linarith [hx.2])

private lemma cos_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (π / 4)) : 1 / sqrt 2 < cos x ∧ cos x < 1 := by
  refine ⟨?_, ?_⟩
  · have h := strictAntiOn_cos ⟨hx.1.le, hx.2.le.trans (by linarith [pi_pos])⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hx.2
    rw [cos_pi_div_four, ← inv_sq2_eq] at h; exact h
  · simpa using strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩
      ⟨hx.1.le, hx.2.le.trans (by linarith [pi_pos])⟩ hx.1

private lemma div_sqrt_lt_iff {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (hu1 : u ^ 2 < 1) :
    c / sqrt (1 + c ^ 2) < u ↔ c < u / sqrt (1 - u ^ 2) := by
  have h1 : 0 < 1 - u ^ 2 := by linarith
  rw [div_lt_iff₀ (by positivity), lt_div_iff₀ (sqrt_pos.mpr h1)]
  have hA : c < u * sqrt (1 + c ^ 2) ↔ c ^ 2 < u ^ 2 * (1 + c ^ 2) := by
    rw [← sq_lt_sq₀ hc.le (by positivity), mul_pow, sq_sqrt (by positivity)]
  have hB : c * sqrt (1 - u ^ 2) < u ↔ c ^ 2 * (1 - u ^ 2) < u ^ 2 := by
    rw [← sq_lt_sq₀ (by positivity) hu.le, mul_pow, sq_sqrt h1.le]
  rw [hA, hB]; constructor <;> intro h <;> linarith

private lemma lt_div_sqrt_iff {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (hu1 : u ^ 2 < 1) :
    u < c / sqrt (1 + c ^ 2) ↔ u / sqrt (1 - u ^ 2) < c := by
  have h1 : 0 < 1 - u ^ 2 := by linarith
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (sqrt_pos.mpr h1)]
  have hA : u * sqrt (1 + c ^ 2) < c ↔ u ^ 2 * (1 + c ^ 2) < c ^ 2 := by
    rw [← sq_lt_sq₀ (by positivity) hc.le, mul_pow, sq_sqrt (by positivity)]
  have hB : u < c * sqrt (1 - u ^ 2) ↔ u ^ 2 < c ^ 2 * (1 - u ^ 2) := by
    rw [← sq_lt_sq₀ hu.le (by positivity), mul_pow, sq_sqrt h1.le]
  rw [hA, hB]; constructor <;> intro h <;> linarith

private lemma ratio_inv2 : (1 / sqrt 2) / sqrt (1 - (1 / sqrt 2) ^ 2) = 1 := by
  rw [div_pow, one_pow, sq_sqrt (by norm_num)]
  have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [this, sqrt_div (by norm_num), sqrt_one, div_self (by positivity)]

private lemma ratio_inv3 : (1 / sqrt 3) / sqrt (1 - (1 / sqrt 3) ^ 2) = 1 / sqrt 2 := by
  rw [div_pow, one_pow, sq_sqrt (by norm_num)]
  have : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  rw [this, sqrt_div (by norm_num)]
  field_simp [(by positivity : (0 : ℝ) < sqrt 3).ne', (by positivity : (0 : ℝ) < sqrt 2).ne']

private lemma phi_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) :
    1 / sqrt 3 ≤ φ x ∧ φ x ≤ 1 / sqrt 2 := by
  have hc := cos_pos hx
  have h3 : (1 / sqrt 3) ^ 2 < 1 := by rw [div_pow, one_pow, sq_sqrt (by norm_num)]; norm_num
  have h2 : (1 / sqrt 2) ^ 2 < 1 := by rw [div_pow, one_pow, sq_sqrt (by norm_num)]; norm_num
  refine ⟨not_lt.mp fun h => ?_, not_lt.mp fun h => ?_⟩
  · rw [φ, div_sqrt_lt_iff hc (by positivity) h3, ratio_inv3] at h
    exact (cos_ge hx).not_gt h
  · rw [φ, lt_div_sqrt_iff hc (by positivity) h2, ratio_inv2] at h
    exact (cos_le_one x).not_gt h

private lemma phi_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (π / 4)) :
    1 / sqrt 3 < φ x ∧ φ x < 1 / sqrt 2 := by
  have hc := cos_pos ⟨hx.1.le, hx.2.le⟩
  have h3 : (1 / sqrt 3) ^ 2 < 1 := by rw [div_pow, one_pow, sq_sqrt (by norm_num)]; norm_num
  have h2 : (1 / sqrt 2) ^ 2 < 1 := by rw [div_pow, one_pow, sq_sqrt (by norm_num)]; norm_num
  rw [φ, lt_div_sqrt_iff hc (by positivity) h3, div_sqrt_lt_iff hc (by positivity) h2,
    ratio_inv3, ratio_inv2]
  exact cos_Ioo hx

private lemma sqrt_one_add_inv_cos_sq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) :
    sqrt (1 + (1 / cos x) ^ 2) = sqrt (1 + cos x ^ 2) / cos x := by
  have hc := cos_pos hx
  rw [eq_div_iff hc.ne', ← sqrt_sq (by positivity : 0 ≤ sqrt (1 + (1 / cos x) ^ 2) * cos x),
    mul_pow, sq_sqrt (by positivity)]
  congr 1; field_simp [hc.ne']; ring

private lemma arctan_inv_cos_props {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) :
    arctan (1 / cos x) ∈ Set.Ioo (0 : ℝ) (π / 2) ∧
    cos (arctan (1 / cos x)) = φ x ∧
    sin (arctan (1 / cos x)) = 1 / sqrt (1 + cos x ^ 2) := by
  have hc := cos_pos hx
  refine ⟨⟨by rw [← arctan_zero]; exact arctan_strictMono (by positivity), (arctan_mem_Ioo _).2⟩,
    ?_, ?_⟩
  · rw [cos_arctan, sqrt_one_add_inv_cos_sq hx, one_div_div, φ]
  · rw [sin_arctan, sqrt_one_add_inv_cos_sq hx]; field_simp [hc.ne']

private lemma part1 :
    ∀ x ∈ Set.Ioo (0 : ℝ) (π / 4), ∀ y ∈ Set.Ioo (0 : ℝ) (π / 2),
      sin y * |sin x| ≤ sin y * |cos x| ∧
      (cos y ≥ sin y * cos x ↔ y ≤ arctan (1 / cos x)) ∧
      arctan (1 / cos x) = π / 2 - arctan (cos x) := by
  intro x hx y hy
  have hx' : x ∈ Set.Icc (0 : ℝ) (π / 4) := ⟨hx.1.le, hx.2.le⟩
  have hcx := cos_pos hx'
  have hsy := sin_pos_of_pos_of_lt_pi hy.1 (hy.2.trans (by linarith [pi_pos]))
  have hcy := cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_pos], hy.2⟩
  refine ⟨?_, ?_, by rw [one_div, arctan_inv_of_pos hcx]⟩
  · rw [abs_of_nonneg (sin_nn hx'), abs_of_pos hcx]
    exact mul_le_mul_of_nonneg_left (sin_le_cos hx') hsy.le
  · rw [show (cos y ≥ sin y * cos x ↔ tan y ≤ 1 / cos x) by
      rw [tan_eq_sin_div_cos, div_le_div_iff₀ hcy hcx, one_mul]]
    exact ⟨fun h => by simpa [arctan_tan (by linarith [hy.1, pi_pos]) hy.2] using arctan_strictMono.monotone h,
      fun h => by
        simpa [tan_arctan] using strictMonoOn_tan.monotoneOn
          ⟨by linarith [hy.1, pi_pos], hy.2⟩ (arctan_mem_Ioo _) h⟩

private lemma continuous_innerInt (κ : ℝ) : Continuous (innerInt κ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => sin y * exp (κ * maxCoord x y)) (by unfold maxCoord; fun_prop) 0 π

private lemma continuousOn_pieceA (κ : ℝ) :
    ContinuousOn (fun x => ∫ u in φ x..(1 : ℝ), exp (κ * u)) (Set.Icc 0 (π / 4)) := by
  have he : Continuous (fun u : ℝ => exp (κ * u)) := by fun_prop
  have hF : Continuous (fun a : ℝ => ∫ u in a..(1 : ℝ), exp (κ * u)) := by
    have heq : (fun a : ℝ => ∫ u in a..(1 : ℝ), exp (κ * u)) =
        fun a => (∫ u in (0 : ℝ)..(1 : ℝ), exp (κ * u)) - ∫ u in (0 : ℝ)..a, exp (κ * u) :=
      funext fun a => by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (he.intervalIntegrable (μ := volume) 0 a) (he.intervalIntegrable (μ := volume) a 1)]
    rw [heq]
    exact continuous_const.sub (intervalIntegral.continuous_primitive (fun a b => he.intervalIntegrable a b) 0)
  exact hF.comp_continuousOn continuous_phi.continuousOn

private lemma continuousOn_pieceB (κ : ℝ) :
    ContinuousOn
      (fun x => ∫ y in arctan (1 / cos x)..(π / 2), sin y * exp (κ * (sin y * cos x)))
      (Set.Icc 0 (π / 4)) := by
  have hsub : ∀ x ∈ Set.Icc (0 : ℝ) (π / 4),
      (∫ y in arctan (1 / cos x)..(π / 2), sin y * exp (κ * (sin y * cos x))) =
      (∫ y in (0 : ℝ)..(π / 2), sin y * exp (κ * (sin y * cos x))) -
      (∫ y in (0 : ℝ)..(arctan (1 / cos x)), sin y * exp (κ * (sin y * cos x))) := fun x _ => by
    have hc : Continuous (fun y => sin y * exp (κ * (sin y * cos x))) := by fun_prop
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (arctan (1 / cos x)))
      (hc.intervalIntegrable (μ := volume) (arctan (1 / cos x)) (π / 2))]
  refine ContinuousOn.congr ?_ hsub
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => sin y * exp (κ * (sin y * cos x))) (by fun_prop) 0 (π / 2)).continuousOn.sub
    ((intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun x y => sin y * exp (κ * (sin y * cos x))) (a₀ := 0) (by fun_prop)).comp_continuousOn
      (continuousOn_id.prodMk (continuous_arctan.comp_continuousOn
        (continuousOn_const.div continuous_cos.continuousOn fun x hx => (cos_pos hx).ne'))))

private lemma continuousOn_low_slice (κ : ℝ) :
    ContinuousOn (fun u => (π / 4 - arccos (u / sqrt (1 - u ^ 2))) * exp (κ * u))
      (Set.Icc (1 / sqrt 3) (1 / sqrt 2)) := by
  refine (continuousOn_const.sub (continuous_arccos.comp_continuousOn
    (continuousOn_id.div (continuous_sqrt.comp_continuousOn (by fun_prop)) fun u hu => ?_))).mul
    (by fun_prop)
  have hu2 : u ^ 2 ≤ 1 / 2 := by
    have : u ^ 2 ≤ (1 / sqrt 2) ^ 2 := by nlinarith [hu.1, hu.2, show (0 : ℝ) ≤ 1 / sqrt 3 by positivity]
    rwa [div_pow, one_pow, sq_sqrt (by norm_num)] at this
  exact (sqrt_pos.mpr (by linarith)).ne'

private lemma ofReal_int_eq_lint {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo a b, 0 ≤ f x) (hi : IntervalIntegrable f volume a b) :
    ENNReal.ofReal (∫ x in a..b, f x) = ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (f x) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hi.1.mono_set Set.Ioo_subset_Ioc_self)]
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hf)

private lemma lintegral_swap_split (F : ℝ → ℝ → ENNReal) (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), ∫⁻ u in Set.Ioo (1 / sqrt 3) 1, F x u) =
    (∫⁻ u in Set.Ioo (1 / sqrt 2) 1, ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), F x u) +
    (∫⁻ u in Set.Ioo (1 / sqrt 3) (1 / sqrt 2), ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), F x u) := by
  have hae : (Set.Ioo (1 / sqrt 3) (1 : ℝ) : Set ℝ) =ᵐ[volume]
      (Set.Ioo (1 / sqrt 3) (1 / sqrt 2) ∪ Set.Ioo (1 / sqrt 2) 1 : Set ℝ) := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have : Set.Ioo (1 / sqrt 3) (1 : ℝ) \
          (Set.Ioo (1 / sqrt 3) (1 / sqrt 2) ∪ Set.Ioo (1 / sqrt 2) 1) = {1 / sqrt 2} := by
        ext u; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h⟩; push Not at h; linarith [h.1 h1, not_lt.mp fun hlt => not_le.mpr h2 (h.2 hlt)]
        · rintro rfl; exact ⟨⟨inv3_lt_inv2, inv2_lt_one⟩, by simp⟩
      rw [this]; simp
    · have hsub : (Set.Ioo (1 / sqrt 3) (1 / sqrt 2) ∪ Set.Ioo (1 / sqrt 2) 1) ⊆
          Set.Ioo (1 / sqrt 3) (1 : ℝ) := by
        rintro u (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans inv2_lt_one⟩
        · exact ⟨inv3_lt_inv2.trans h1, h2⟩
      rw [Set.sdiff_eq_empty.mpr hsub]; simp
  rw [lintegral_lintegral_swap hF.aemeasurable]
  rw [setLIntegral_congr hae,
    lintegral_union measurableSet_Ioo (Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2.le h2.1),
    add_comm]

private lemma expTrigIntegral_eq_sixteen_add (κ : ℝ) :
    expTrigIntegral κ = 16 * (pieceA κ + pieceB κ) := by
  have hpi4 : (0 : ℝ) ≤ π / 4 := by positivity
  have hinner_half : ∀ x, innerInt κ x =
      2 * ∫ y in (0 : ℝ)..(π / 2), sin y * exp (κ * maxCoord x y) := fun x => by
    have hc : Continuous (fun y => sin y * exp (κ * maxCoord x y)) := by unfold maxCoord; fun_prop
    rw [innerInt, ← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have hs := intervalIntegral.integral_comp_sub_left
      (fun y => sin y * exp (κ * maxCoord x y)) π (a := π / 2) (b := π)
    rw [sub_self, show π - π / 2 = π / 2 by ring] at hs
    have heq : ∫ y in (π / 2)..π, sin y * exp (κ * maxCoord x y) =
        ∫ y in (0 : ℝ)..(π / 2), sin y * exp (κ * maxCoord x y) := by
      rw [← hs]; exact intervalIntegral.integral_congr fun y _ => by
        simp [maxCoord, sin_pi_sub, cos_pi_sub]
    rw [heq]; ring
  have hper : ∀ x, innerInt κ (x + π / 2) = innerInt κ x := fun x =>
    intervalIntegral.integral_congr fun y _ => by
      simp only [maxCoord, cos_add_pi_div_two, sin_add_pi_div_two, abs_neg]
      rw [max_comm (sin y * |sin x|)]
  have hshift : ∀ a : ℝ, ∫ x in (a + π / 2)..(a + π), innerInt κ x =
      ∫ x in a..(a + π / 2), innerInt κ x := fun a => by
    have h := intervalIntegral.integral_comp_add_right (innerInt κ) (π / 2) (a := a) (b := a + π / 2)
    rw [show a + π / 2 + π / 2 = a + π by ring] at h
    simpa only [hper] using h.symm
  have hcI := continuous_innerInt κ
  have h4 : expTrigIntegral κ = 4 * ∫ x in (0 : ℝ)..(π / 2), innerInt κ x := by
    have h1 := hshift 0; rw [zero_add, zero_add] at h1
    have h2 := hshift (π / 2); rw [add_halves, show π / 2 + π = 3 * π / 2 by ring] at h2
    have h3 := hshift π; rw [show π + π / 2 = 3 * π / 2 by ring, show π + π = 2 * π by ring] at h3
    change ∫ x in (0 : ℝ)..(2 * π), innerInt κ x = _
    linarith [intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := π) (c := 2 * π)
        (hcI.intervalIntegrable (μ := volume) _ _) (hcI.intervalIntegrable (μ := volume) _ _),
      intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := π / 2) (c := π)
        (hcI.intervalIntegrable (μ := volume) _ _) (hcI.intervalIntegrable (μ := volume) _ _),
      intervalIntegral.integral_add_adjacent_intervals (a := π) (b := 3 * π / 2) (c := 2 * π)
        (hcI.intervalIntegrable (μ := volume) _ _) (hcI.intervalIntegrable (μ := volume) _ _)]
  have h2 : ∫ x in (0 : ℝ)..(π / 2), innerInt κ x = 2 * ∫ x in (0 : ℝ)..(π / 4), innerInt κ x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 4)
      (hcI.intervalIntegrable _ _) (hcI.intervalIntegrable _ _)]
    have hr := intervalIntegral.integral_comp_sub_left (innerInt κ) (π / 2) (a := π / 4) (b := π / 2)
    rw [sub_self, show π / 2 - π / 4 = π / 4 by ring] at hr
    have href : ∫ x in (π / 4)..(π / 2), innerInt κ x = ∫ x in (0 : ℝ)..(π / 4), innerInt κ x := by
      rw [← hr]; exact intervalIntegral.integral_congr fun x _ =>
        intervalIntegral.integral_congr fun y _ => by
          simp only [maxCoord, cos_pi_div_two_sub, sin_pi_div_two_sub]
          rw [max_comm (sin y * |sin x|)]
    rw [href]; ring
  have h16 : expTrigIntegral κ = 16 * ∫ x in (0 : ℝ)..(π / 4),
      ∫ y in (0 : ℝ)..(π / 2), sin y * exp (κ * maxCoord x y) := by
    rw [h4, h2]; simp_rw [hinner_half, intervalIntegral.integral_const_mul]; ring
  rw [h16]
  have hsplit : ∀ x ∈ Set.Icc (0 : ℝ) (π / 4),
      ∫ y in (0 : ℝ)..(π / 2), sin y * exp (κ * maxCoord x y) =
      (∫ u in φ x..(1 : ℝ), exp (κ * u)) +
      (∫ y in arctan (1 / cos x)..(π / 2), sin y * exp (κ * (sin y * cos x))) := by
    intro x hx
    set y₀ := arctan (1 / cos x)
    have ⟨hy₀, hcosy₀, _⟩ := arctan_inv_cos_props hx
    have hcx := cos_pos hx
    have hcm : Continuous (fun y => sin y * exp (κ * maxCoord x y)) := by unfold maxCoord; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := y₀)
      (hcm.intervalIntegrable _ _) (hcm.intervalIntegrable _ _)]
    congr 1
    · have hlow : ∫ y in (0 : ℝ)..y₀, sin y * exp (κ * maxCoord x y) =
          ∫ y in (0 : ℝ)..y₀, sin y * exp (κ * cos y) :=
        intervalIntegral.integral_congr fun y hy => by
          rw [Set.uIcc_of_le hy₀.1.le] at hy
          have hsy := sin_nonneg_of_nonneg_of_le_pi hy.1 (hy.2.trans (hy₀.2.le.trans (by linarith [pi_pos])))
          have hcy := cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_pos], hy.2.trans_lt hy₀.2⟩
          have htan : tan y ≤ 1 / cos x := by
            simpa [tan_arctan] using strictMonoOn_tan.monotoneOn
              ⟨by linarith [hy.1, pi_pos], hy.2.trans_lt hy₀.2⟩ (arctan_mem_Ioo _) hy.2
          rw [tan_eq_sin_div_cos, div_le_div_iff₀ hcy hcx, one_mul] at htan
          simp only [maxCoord, abs_of_pos hcx, abs_of_nonneg (sin_nn hx), abs_of_pos hcy,
            max_eq_left (mul_le_mul_of_nonneg_left (sin_le_cos hx) hsy), max_eq_right htan]
      rw [hlow]
      have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := y₀)
        (f := cos) (f' := fun y => -sin y) (g := fun u => -exp (κ * u))
        (fun y _ => hasDerivAt_cos y) continuous_sin.neg.continuousOn (by fun_prop)
      simp only [y₀, cos_zero, hcosy₀, intervalIntegral.integral_neg,
        intervalIntegral.integral_symm (φ x) 1, neg_neg] at hsub
      rw [← hsub]; exact intervalIntegral.integral_congr fun y _ => by dsimp; ring
    · exact intervalIntegral.integral_congr fun y hy => by
        rw [Set.uIcc_of_le hy₀.2.le] at hy
        have hsy := sin_nonneg_of_nonneg_of_le_pi (hy₀.1.le.trans hy.1) (hy.2.trans (by linarith [pi_pos]))
        have hcy := cos_nonneg_of_mem_Icc ⟨by linarith [hy₀.1, hy.1, pi_pos], hy.2⟩
        have hle : cos y ≤ sin y * cos x := by
          rcases eq_or_lt_of_le hy.2 with rfl | hylt
          · simp [cos_pi_div_two, sin_pi_div_two, hcx.le]
          · have hcy' := cos_pos_of_mem_Ioo ⟨by linarith [hy₀.1, hy.1, pi_pos], hylt⟩
            have htan : 1 / cos x ≤ tan y := by
              simpa [tan_arctan] using strictMonoOn_tan.monotoneOn
                (arctan_mem_Ioo _) ⟨by linarith [hy₀.1, hy.1, pi_pos], hylt⟩ hy.1
            rwa [tan_eq_sin_div_cos, div_le_div_iff₀ hcx hcy', one_mul] at htan
        simp only [maxCoord, abs_of_pos hcx, abs_of_nonneg (sin_nn hx), abs_of_nonneg hcy,
          max_eq_left (mul_le_mul_of_nonneg_left (sin_le_cos hx) hsy), max_eq_left hle]
  rw [intervalIntegral.integral_congr fun x hx => hsplit x (by rwa [Set.uIcc_of_le hpi4] at hx),
    intervalIntegral.integral_add
      ((continuousOn_pieceA κ).intervalIntegrable_of_Icc hpi4)
      ((continuousOn_pieceB κ).intervalIntegrable_of_Icc hpi4)]
  rfl

private lemma arccos_ratio_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (1 / sqrt 3) (1 / sqrt 2)) :
    arccos (u / sqrt (1 - u ^ 2)) ∈ Set.Ioo (0 : ℝ) (π / 4) ∧
    u / sqrt (1 - u ^ 2) ∈ Set.Ioo (1 / sqrt 2) 1 := by
  have hu0 : 0 < u := lt_trans (by positivity) hu.1
  have hu2 : u ^ 2 < 1 / 2 := by
    have : u ^ 2 < (1 / sqrt 2) ^ 2 := by nlinarith [hu.2, show (0 : ℝ) < 1 / sqrt 2 by positivity]
    rwa [div_pow, one_pow, sq_sqrt (by norm_num)] at this
  have hu3 : 1 / 3 < u ^ 2 := by
    have : (1 / sqrt 3) ^ 2 < u ^ 2 := by nlinarith [hu.1, show (0 : ℝ) < 1 / sqrt 3 by positivity]
    rwa [div_pow, one_pow, sq_sqrt (by norm_num)] at this
  have h1u : 0 < 1 - u ^ 2 := by linarith
  have hlt1 : u / sqrt (1 - u ^ 2) < 1 := by
    rw [div_lt_one (sqrt_pos.mpr h1u), ← sq_lt_sq₀ hu0.le (sqrt_nonneg _), sq_sqrt h1u.le]; linarith
  have hgt : 1 / sqrt 2 < u / sqrt (1 - u ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (sqrt_pos.mpr h1u), one_mul,
      ← sq_lt_sq₀ (sqrt_nonneg _) (by positivity), mul_pow, sq_sqrt h1u.le, sq_sqrt (by norm_num)]
    linarith
  exact ⟨⟨by rw [← arccos_one]; exact arccos_lt_arccos (by linarith [div_pos hu0 (sqrt_pos.mpr h1u)]) hlt1 le_rfl,
    by rw [← arccos_inv2]; exact arccos_lt_arccos (by linarith [show (0 : ℝ) < 1 / sqrt 2 by positivity]) hgt hlt1.le⟩,
    hgt, hlt1⟩

private lemma phi_lt_iff {x u : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (π / 4))
    (hu : u ∈ Set.Ioo (1 / sqrt 3) (1 / sqrt 2)) :
    φ x < u ↔ arccos (u / sqrt (1 - u ^ 2)) < x := by
  have hu0 : 0 < u := lt_trans (by positivity) hu.1
  have hu1 : u ^ 2 < 1 := by nlinarith [hu.2, inv2_lt_one]
  have hrat := (arccos_ratio_Ioo hu).2
  rw [φ, div_sqrt_lt_iff (cos_pos ⟨hx.1.le, hx.2.le⟩) hu0 hu1]
  have harc : arccos (cos x) = x := arccos_cos hx.1.le (hx.2.le.trans (by linarith [pi_pos]))
  exact ⟨fun h => by rw [← harc]; exact arccos_lt_arccos (by linarith [cos_pos ⟨hx.1.le, hx.2.le⟩]) h hrat.2.le,
    fun h => by
      simpa [cos_arccos (by linarith [show (0:ℝ) < 1/sqrt 2 by positivity, hrat.1]) hrat.2.le] using
        strictAntiOn_cos ⟨arccos_nonneg _, arccos_le_pi _⟩
          ⟨hx.1.le, hx.2.le.trans (by linarith [pi_pos])⟩ h⟩

private lemma u_lt_cos_iff {x u : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (π / 4))
    (hu : u ∈ Set.Ioo (1 / sqrt 2) 1) : u < cos x ↔ x < arccos u := by
  have hu0 : 0 < u := lt_trans (by positivity) hu.1
  have harc : arccos (cos x) = x := arccos_cos hx.1.le (hx.2.le.trans (by linarith [pi_pos]))
  exact ⟨fun h => by rw [← harc]; exact arccos_lt_arccos (by linarith) h (cos_le_one x),
    fun h => by
      simpa [cos_arccos (by linarith) hu.2.le] using strictAntiOn_cos
        ⟨hx.1.le, hx.2.le.trans (by linarith [pi_pos])⟩ ⟨arccos_nonneg _, arccos_le_pi _⟩ h⟩

private lemma lintegral_slice {u a b : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 4) (huc : ∀ x ∈ Set.Ioo a b, u < cos x) :
    ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (u / (cos x * sqrt (cos x ^ 2 - u ^ 2))) =
    ENNReal.ofReal (arcsin (u * tan b / sqrt (1 - u ^ 2)) - arcsin (u * tan a / sqrt (1 - u ^ 2))) := by
  have hu0 : 0 < u := hu.1
  have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  let F : ℝ → ℝ := fun t => arcsin (u * tan t / sqrt (1 - u ^ 2))
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (u / (cos x * sqrt (cos x ^ 2 - u ^ 2))) x := by
    intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) (π / 4) := ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
    have hcx := cos_pos ⟨hx'.1.le, hx'.2.le⟩
    have hsx := sin_pos_of_pos_of_lt_pi hx'.1 (hx'.2.trans (by linarith [pi_pos]))
    have hcu : 0 < cos x ^ 2 - u ^ 2 := by nlinarith [hu0, huc x hx]
    let w : ℝ → ℝ := fun t => u * tan t / sqrt (1 - u ^ 2)
    have hw_d : HasDerivAt w (u / (cos x ^ 2 * sqrt (1 - u ^ 2))) x :=
      (((hasDerivAt_tan hcx.ne').const_mul u).div_const _).congr_deriv (by ring)
    have hw_pos : 0 < w x := by
      dsimp [w]; rw [tan_eq_sin_div_cos]; exact div_pos (mul_pos hu0 (div_pos hsx hcx)) (sqrt_pos.mpr h1u)
    have h1mw : 1 - (w x) ^ 2 = (cos x ^ 2 - u ^ 2) / ((1 - u ^ 2) * cos x ^ 2) := by
      dsimp [w]; rw [div_pow, mul_pow, tan_eq_sin_div_cos, div_pow, sq_sqrt h1u.le,
        show sin x ^ 2 = 1 - cos x ^ 2 by linarith [sin_sq_add_cos_sq x]]
      field_simp [h1u.ne', hcx.ne']; ring
    have hw_lt1 : w x < 1 := by
      have hpos : 0 < 1 - (w x) ^ 2 := by rw [h1mw]; positivity
      nlinarith [hw_pos]
    refine ((hasDerivAt_arcsin (by linarith) hw_lt1.ne).comp x hw_d).congr_deriv ?_
    rw [h1mw, sqrt_div hcu.le, sqrt_mul h1u.le, sqrt_sq hcx.le]
    field_simp [hcx.ne', (sqrt_pos.mpr h1u).ne', (sqrt_pos.mpr hcu).ne']
  have hcont : ContinuousOn F (Set.Icc a b) :=
    continuous_arcsin.comp_continuousOn ((continuousOn_const.mul
      (continuousOn_tan.mono fun x hx => (cos_pos ⟨ha.trans hx.1, hx.2.trans hb⟩).ne')).div_const _)
  have hmono : StrictMonoOn F (Set.Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hderiv x hx).deriv]
    have hcx := cos_pos ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
    have hcu : 0 < cos x ^ 2 - u ^ 2 := by nlinarith [hu0, huc x hx]
    positivity
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun x hx => (hderiv x hx).hasDerivWithinAt) (hmono.injOn.mono Set.Ioo_subset_Icc_self) (fun _ => 1)
  rw [hcont.image_Ioo_of_strictMonoOn hab hmono, setLIntegral_one, volume_Ioo] at hjac
  rw [hjac]
  exact setLIntegral_congr_fun measurableSet_Ioo fun x hx => by
    have hcx := cos_pos ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
    have hcu : 0 < cos x ^ 2 - u ^ 2 := by nlinarith [hu0, huc x hx]
    rw [mul_one, abs_of_pos (by positivity)]

private lemma lintegral_pieceA_eq_slice (κ : ℝ) :
    ENNReal.ofReal (pieceA κ) =
      ENNReal.ofReal ((π / 4) * ∫ u in (1 / sqrt 2)..(1 : ℝ), exp (κ * u)) +
      ENNReal.ofReal (∫ u in (1 / sqrt 3)..(1 / sqrt 2),
        (π / 4 - arccos (u / sqrt (1 - u ^ 2))) * exp (κ * u)) := by
  have hpi4 : (0 : ℝ) ≤ π / 4 := by positivity
  rw [pieceA, ofReal_int_eq_lint hpi4
    (fun x hx => intervalIntegral.integral_nonneg ((phi_Icc ⟨hx.1.le, hx.2.le⟩).2.trans inv2_lt_one.le)
      fun _ _ => (exp_pos _).le)
    ((continuousOn_pieceA κ).intervalIntegrable_of_Icc hpi4)]
  let G : ℝ → ℝ → ENNReal := fun x u => if φ x < u then ENNReal.ofReal (exp (κ * u)) else 0
  have hG : Measurable (Function.uncurry G) :=
    Measurable.ite (measurableSet_lt (continuous_phi.measurable.comp measurable_fst) measurable_snd)
      (continuous_exp.comp (continuous_const.mul continuous_snd)).measurable.ennreal_ofReal
      measurable_const
  have h1 : (∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), ENNReal.ofReal (∫ u in φ x..(1 : ℝ), exp (κ * u))) =
      ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), ∫⁻ u in Set.Ioo (1 / sqrt 3) 1, G x u :=
    setLIntegral_congr_fun measurableSet_Ioo fun x hx => by
      have ⟨hφ3, hφ2⟩ := phi_Ioo hx
      rw [ofReal_int_eq_lint (hφ2.le.trans inv2_lt_one.le) (fun _ _ => (exp_pos _).le)
        ((by fun_prop : Continuous (fun u => exp (κ * u))).intervalIntegrable _ _),
        ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext u; simp only [Set.indicator, Set.mem_Ioo, G]
      split_ifs <;> first | rfl | grind
  rw [h1, lintegral_swap_split G hG]
  congr 1
  · have hhi : (∫⁻ u in Set.Ioo (1 / sqrt 2) 1, ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), G x u) =
        ∫⁻ u in Set.Ioo (1 / sqrt 2) 1, ENNReal.ofReal ((π / 4) * exp (κ * u)) :=
      setLIntegral_congr_fun measurableSet_Ioo fun u hu => by
        have hin : (∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), G x u) =
            ∫⁻ _ in Set.Ioo (0 : ℝ) (π / 4), ENNReal.ofReal (exp (κ * u)) :=
          setLIntegral_congr_fun measurableSet_Ioo fun x hx => by simp [G, (phi_Ioo hx).2.trans hu.1]
        rw [hin, setLIntegral_const, volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (exp_pos _).le, mul_comm]
    rw [hhi, ← intervalIntegral.integral_const_mul,
      ofReal_int_eq_lint inv2_lt_one.le (fun _ _ => mul_nonneg hpi4 (exp_pos _).le)
        ((by fun_prop : Continuous (fun u => (π / 4) * exp (κ * u))).intervalIntegrable _ _)]
  · have hlo : (∫⁻ u in Set.Ioo (1 / sqrt 3) (1 / sqrt 2), ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), G x u) =
        ∫⁻ u in Set.Ioo (1 / sqrt 3) (1 / sqrt 2),
          ENNReal.ofReal ((π / 4 - arccos (u / sqrt (1 - u ^ 2))) * exp (κ * u)) :=
      setLIntegral_congr_fun measurableSet_Ioo fun u hu => by
        have ha := (arccos_ratio_Ioo hu).1
        have hin : (∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), G x u) =
            ∫⁻ _ in Set.Ioo (arccos (u / sqrt (1 - u ^ 2))) (π / 4), ENNReal.ofReal (exp (κ * u)) := by
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
          congr 1; ext x; simp only [Set.indicator, Set.mem_Ioo, G]
          by_cases hx : 0 < x ∧ x < π / 4
          · simp [hx, phi_lt_iff hx hu]
          · have : ¬ (arccos (u / sqrt (1 - u ^ 2)) < x ∧ x < π / 4) := fun h => hx ⟨ha.1.trans h.1, h.2⟩
            simp [hx, this]
        rw [hin, setLIntegral_const, volume_Ioo, ← ENNReal.ofReal_mul (exp_pos _).le, mul_comm]
    rw [hlo, ofReal_int_eq_lint inv3_lt_inv2.le
      (fun u hu => mul_nonneg (sub_nonneg.mpr (arccos_ratio_Ioo hu).1.2.le) (exp_pos _).le)
      ((continuousOn_low_slice κ).intervalIntegrable_of_Icc inv3_lt_inv2.le)]

private lemma pieceB_eq_two_mul_pieceA (κ : ℝ) : pieceB κ = 2 * pieceA κ := by
  have hpi4 : (0 : ℝ) ≤ π / 4 := by positivity
  have hB_pt : ∀ x ∈ Set.Icc (0 : ℝ) (π / 4),
      0 ≤ ∫ y in arctan (1 / cos x)..(π / 2), sin y * exp (κ * (sin y * cos x)) := fun x hx => by
    have hy₀ := (arctan_inv_cos_props hx).1
    exact intervalIntegral.integral_nonneg hy₀.2.le fun y hy =>
      mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (hy₀.1.le.trans hy.1) (hy.2.trans (by linarith [pi_pos])))
        (exp_pos _).le
  have hB_nn : 0 ≤ pieceB κ := intervalIntegral.integral_nonneg hpi4 hB_pt
  have hA_nn : 0 ≤ pieceA κ := intervalIntegral.integral_nonneg hpi4 fun x hx =>
    intervalIntegral.integral_nonneg ((phi_Icc hx).2.trans inv2_lt_one.le) fun _ _ => (exp_pos _).le
  have heq : ENNReal.ofReal (pieceB κ) = ENNReal.ofReal (2 * pieceA κ) := by
    rw [pieceB, ofReal_int_eq_lint hpi4 (fun x hx => hB_pt x ⟨hx.1.le, hx.2.le⟩)
      ((continuousOn_pieceB κ).intervalIntegrable_of_Icc hpi4)]
    let K : ℝ → ℝ → ENNReal := fun x u =>
      if φ x < u ∧ u < cos x then
        ENNReal.ofReal (exp (κ * u) * (u / (cos x * sqrt (cos x ^ 2 - u ^ 2)))) else 0
    have hK : Measurable (Function.uncurry K) :=
      Measurable.ite
        ((measurableSet_lt (continuous_phi.measurable.comp measurable_fst) measurable_snd).inter
          (measurableSet_lt measurable_snd (continuous_cos.measurable.comp measurable_fst)))
        ((by fun_prop : Measurable fun p : ℝ × ℝ =>
          exp (κ * p.2) * (p.2 / (cos p.1 * sqrt (cos p.1 ^ 2 - p.2 ^ 2)))).ennreal_ofReal)
        measurable_const
    have h1 : (∫⁻ x in Set.Ioo (0 : ℝ) (π / 4),
        ENNReal.ofReal (∫ y in arctan (1 / cos x)..(π / 2), sin y * exp (κ * (sin y * cos x)))) =
        ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), ∫⁻ u in Set.Ioo (1 / sqrt 3) 1, K x u :=
      setLIntegral_congr_fun measurableSet_Ioo fun x hx => by
        have hx' : x ∈ Set.Icc (0 : ℝ) (π / 4) := ⟨hx.1.le, hx.2.le⟩
        have hcx := cos_pos hx'
        have ⟨hy₀, _, hsiny₀⟩ := arctan_inv_cos_props hx'
        rw [ofReal_int_eq_lint hy₀.2.le (fun y hy => mul_nonneg
            (sin_nonneg_of_nonneg_of_le_pi (hy₀.1.le.trans hy.1.le) (hy.2.le.trans (by linarith [pi_pos])))
            (exp_pos _).le)
          ((by fun_prop : Continuous fun y => sin y * exp (κ * (sin y * cos x))).intervalIntegrable _ _)]
        let f : ℝ → ℝ := fun y => sin y * cos x
        have hfm : StrictMonoOn f (Set.Icc (arctan (1 / cos x)) (π / 2)) := fun y₁ hy₁ y₂ hy₂ hlt =>
          mul_lt_mul_of_pos_right (strictMonoOn_sin ⟨by linarith [hy₀.1, hy₁.1, pi_pos], hy₁.2⟩
            ⟨by linarith [hy₀.1, hy₂.1, pi_pos], hy₂.2⟩ hlt) hcx
        have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
          (fun y _ => ((hasDerivAt_sin y).mul_const (cos x)).hasDerivWithinAt)
          (hfm.injOn.mono Set.Ioo_subset_Icc_self)
          (fun u => ENNReal.ofReal (exp (κ * u) * (u / (cos x * sqrt (cos x ^ 2 - u ^ 2)))))
        have himg : f '' Set.Ioo (arctan (1 / cos x)) (π / 2) = Set.Ioo (φ x) (cos x) := by
          rw [(by unfold f; fun_prop : ContinuousOn f _).image_Ioo_of_strictMonoOn hy₀.2.le hfm]
          simp only [f, hsiny₀, sin_pi_div_two, one_mul, φ]; congr 1; ring
        rw [himg] at hjac
        have hsub : (∫⁻ y in Set.Ioo (arctan (1 / cos x)) (π / 2),
              ENNReal.ofReal (sin y * exp (κ * (sin y * cos x)))) =
            ∫⁻ u in Set.Ioo (φ x) (cos x),
              ENNReal.ofReal (exp (κ * u) * (u / (cos x * sqrt (cos x ^ 2 - u ^ 2)))) := by
          rw [hjac]; exact setLIntegral_congr_fun measurableSet_Ioo fun y hy => by
            have hcy := cos_pos_of_mem_Ioo ⟨by linarith [hy₀.1, hy.1, pi_pos], hy.2⟩
            have hsq : sqrt (cos x ^ 2 - (f y) ^ 2) = cos x * cos y := by
              rw [show cos x ^ 2 - (f y) ^ 2 = (cos x * cos y) ^ 2 by
                dsimp [f]; nlinarith [sin_sq_add_cos_sq y], sqrt_sq (mul_pos hcx hcy).le]
            rw [abs_of_pos (mul_pos hcy hcx), ← ENNReal.ofReal_mul (mul_pos hcy hcx).le]
            congr 1; rw [hsq]; field_simp [hcx.ne', hcy.ne']
        rw [hsub, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        have hφ3 := (phi_Ioo hx).1; have hc1 := (cos_Ioo hx).2
        congr 1; ext u; simp only [Set.indicator, Set.mem_Ioo, K]
        split_ifs <;> first | rfl | grind
    rw [h1, lintegral_swap_split K hK, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      lintegral_pieceA_eq_slice κ, mul_add]
    congr 1
    · have hhi : (∫⁻ u in Set.Ioo (1 / sqrt 2) 1, ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), K x u) =
          ∫⁻ u in Set.Ioo (1 / sqrt 2) 1, ENNReal.ofReal (2 * ((π / 4) * exp (κ * u))) :=
        setLIntegral_congr_fun measurableSet_Ioo fun u hu => by
          have hu0 : 0 < u := lt_trans (by positivity) hu.1
          have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.2]
          have hb : arccos u ∈ Set.Ioo (0 : ℝ) (π / 4) :=
            ⟨by rw [← arccos_one]; exact arccos_lt_arccos (by linarith) hu.2 le_rfl,
             by rw [← arccos_inv2]; exact arccos_lt_arccos (by linarith [show (0:ℝ) < 1/sqrt 2 by positivity]) hu.1 hu.2.le⟩
          have hin : (∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), K x u) =
              ∫⁻ x in Set.Ioo (0 : ℝ) (arccos u),
                ENNReal.ofReal (exp (κ * u)) * ENNReal.ofReal (u / (cos x * sqrt (cos x ^ 2 - u ^ 2))) := by
            rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
            congr 1; ext x; simp only [Set.indicator, Set.mem_Ioo, K]
            by_cases hx : 0 < x ∧ x < π / 4
            · simp only [hx, (phi_Ioo hx).2.trans hu.1, u_lt_cos_iff hx hu, true_and, and_true, ↓reduceIte]
              split_ifs with h
              · exact ENNReal.ofReal_mul (exp_pos _).le
              · rfl
            · have : ¬ (0 < x ∧ x < arccos u) := fun h => hx ⟨h.1, h.2.trans hb.2⟩
              simp [hx, this]
          rw [hin, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_slice ⟨hu0, hu.2⟩ le_rfl hb.1.le hb.2.le (fun x hx =>
              (u_lt_cos_iff ⟨hx.1, hx.2.trans hb.2⟩ hu).mpr hx.2)]
          rw [tan_zero, mul_zero, zero_div, arcsin_zero, sub_zero, tan_eq_sin_div_cos,
            sin_arccos, cos_arccos (by linarith) hu.2.le,
            show u * (sqrt (1 - u ^ 2) / u) / sqrt (1 - u ^ 2) = 1 by
              field_simp [hu0.ne', (sqrt_pos.mpr h1u).ne'],
            arcsin_one, ← ENNReal.ofReal_mul (exp_pos _).le]
          congr 1; ring
      rw [hhi, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ofReal_int_eq_lint inv2_lt_one.le (fun _ _ => by positivity)
          ((by fun_prop : Continuous fun u => 2 * (π / 4 * exp (κ * u))).intervalIntegrable _ _)]
    · have hlo : (∫⁻ u in Set.Ioo (1 / sqrt 3) (1 / sqrt 2), ∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), K x u) =
          ∫⁻ u in Set.Ioo (1 / sqrt 3) (1 / sqrt 2),
            ENNReal.ofReal (2 * ((π / 4 - arccos (u / sqrt (1 - u ^ 2))) * exp (κ * u))) :=
        setLIntegral_congr_fun measurableSet_Ioo fun u hu => by
          have hu0 : 0 < u := lt_trans (by positivity) hu.1
          have hu1 : u < 1 := hu.2.trans inv2_lt_one
          have h1u : 0 < 1 - u ^ 2 := by nlinarith
          have ⟨ha, hrat⟩ := arccos_ratio_Ioo hu
          set a := arccos (u / sqrt (1 - u ^ 2))
          have hin : (∫⁻ x in Set.Ioo (0 : ℝ) (π / 4), K x u) =
              ∫⁻ x in Set.Ioo a (π / 4),
                ENNReal.ofReal (exp (κ * u)) * ENNReal.ofReal (u / (cos x * sqrt (cos x ^ 2 - u ^ 2))) := by
            rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
            congr 1; ext x; simp only [Set.indicator, Set.mem_Ioo, K]
            by_cases hx : 0 < x ∧ x < π / 4
            · simp only [hx, hu.2.trans (cos_Ioo hx).1, phi_lt_iff hx hu, and_true, ↓reduceIte]
              split_ifs with h
              · exact ENNReal.ofReal_mul (exp_pos _).le
              · rfl
            · have : ¬ (a < x ∧ x < π / 4) := fun h => hx ⟨ha.1.trans h.1, h.2⟩
              simp [hx, this]
          rw [hin, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_slice ⟨hu0, hu1⟩ ha.1.le ha.2.le le_rfl (fun x hx =>
              hu.2.trans (cos_Ioo ⟨ha.1.trans hx.1, hx.2⟩).1)]
          have hca : cos a = u / sqrt (1 - u ^ 2) :=
            cos_arccos (by linarith [show (0:ℝ) < 1/sqrt 2 by positivity, hrat.1]) hrat.2.le
          rw [tan_pi_div_four, mul_one, arcsin_eq_pi_div_two_sub_arccos, tan_eq_sin_div_cos,
            show u * (sin a / cos a) / sqrt (1 - u ^ 2) = sin a by
              rw [hca]; field_simp [hu0.ne', (sqrt_pos.mpr h1u).ne'],
            arcsin_sin (by linarith [ha.1, pi_pos]) (by linarith [ha.2, pi_pos]),
            ← ENNReal.ofReal_mul (exp_pos _).le]
          congr 1; ring
      rw [hlo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← intervalIntegral.integral_const_mul,
        ofReal_int_eq_lint inv3_lt_inv2.le
          (fun u hu => mul_nonneg (by norm_num)
            (mul_nonneg (sub_nonneg.mpr (arccos_ratio_Ioo hu).1.2.le) (exp_pos _).le))
          ((continuousOn_const.mul (continuousOn_low_slice κ)).intervalIntegrable_of_Icc inv3_lt_inv2.le)]
  have hto := congrArg ENNReal.toReal heq
  rwa [ENNReal.toReal_ofReal hB_nn, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hA_nn)] at hto

private lemma part2a (κ : ℝ) :
    expTrigIntegral κ = 48 * ∫ x in (0 : ℝ)..(π / 4),
      ∫ u in (cos x / sqrt (1 + cos x ^ 2))..(1 : ℝ), exp (κ * u) := by
  rw [expTrigIntegral_eq_sixteen_add, pieceB_eq_two_mul_pieceA]; dsimp [pieceA, φ]; ring

private lemma part2b (κ : ℝ) (hκ : κ ≠ 0) :
    expTrigIntegral κ =
      (48 / κ) * ∫ x in (0 : ℝ)..(π / 4),
        (exp κ - exp (κ * cos x / sqrt (1 + cos x ^ 2))) ∧
    expTrigIntegral κ =
      (12 * π / κ) * exp κ -
        (48 / κ) * ∫ x in (0 : ℝ)..(π / 4),
          exp (κ * cos x / sqrt (1 + cos x ^ 2)) := by
  have h1 : expTrigIntegral κ = (48 / κ) * ∫ x in (0 : ℝ)..(π / 4),
      (exp κ - exp (κ * cos x / sqrt (1 + cos x ^ 2))) := by
    rw [part2a κ]
    have hin : ∀ x, ∫ u in (cos x / sqrt (1 + cos x ^ 2))..(1 : ℝ), exp (κ * u) =
        (exp κ - exp (κ * cos x / sqrt (1 + cos x ^ 2))) / κ := fun x => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => exp (κ * t) / κ)
        (fun u _ => (((hasDerivAt_id u).const_mul κ).exp.div_const κ).congr_deriv (by
          simp only [id_eq]; field_simp [hκ]))
        ((by fun_prop : Continuous fun u => exp (κ * u)).intervalIntegrable _ _),
        mul_one, mul_div_assoc', sub_div]
    simp_rw [hin, intervalIntegral.integral_div]; ring
  refine ⟨h1, ?_⟩
  have hce : Continuous (fun x => exp (κ * cos x / sqrt (1 + cos x ^ 2))) :=
    continuous_exp.comp ((continuous_const.mul continuous_cos).div
      (continuous_sqrt.comp (by fun_prop)) fun _ => (sqrt_pos.mpr (by positivity)).ne')
  rw [h1, intervalIntegral.integral_sub intervalIntegrable_const (hce.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

private lemma part3 (κ : ℝ) :
    expTrigIntegral κ =
      12 * π * (∫ u in (1 / sqrt 2)..(1 : ℝ), exp (κ * u)) +
      48 * (∫ u in (1 / sqrt 3)..(1 / sqrt 2),
        (π / 4 - arccos (u / sqrt (1 - u ^ 2))) * exp (κ * u)) := by
  have hA_nn : 0 ≤ pieceA κ := intervalIntegral.integral_nonneg (by positivity) fun x hx =>
    intervalIntegral.integral_nonneg ((phi_Icc hx).2.trans inv2_lt_one.le) fun _ _ => (exp_pos _).le
  have h1_nn : 0 ≤ (π / 4) * ∫ u in (1 / sqrt 2)..(1 : ℝ), exp (κ * u) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg inv2_lt_one.le fun _ _ => (exp_pos _).le)
  have h2_nn : 0 ≤ ∫ u in (1 / sqrt 3)..(1 / sqrt 2),
      (π / 4 - arccos (u / sqrt (1 - u ^ 2))) * exp (κ * u) :=
    intervalIntegral.integral_nonneg inv3_lt_inv2.le fun u hu => by
      refine mul_nonneg (sub_nonneg.mpr ?_) (exp_pos _).le
      rcases eq_or_lt_of_le hu.1 with rfl | hgt
      · rw [ratio_inv3, arccos_inv2]
      · rcases eq_or_lt_of_le hu.2 with rfl | hlt
        · rw [ratio_inv2, arccos_one]; positivity
        · exact (arccos_ratio_Ioo ⟨hgt, hlt⟩).1.2.le
  have heq := lintegral_pieceA_eq_slice κ
  rw [← ENNReal.ofReal_add h1_nn h2_nn] at heq
  have hA := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal hA_nn, ENNReal.toReal_ofReal (add_nonneg h1_nn h2_nn)] at hA
  rw [expTrigIntegral_eq_sixteen_add, pieceB_eq_two_mul_pieceA,
    show 16 * (pieceA κ + 2 * pieceA κ) = 48 * pieceA κ by ring, hA]
  ring

private lemma part4_hasSum (κ : ℝ) :
    HasSum (fun n : ℕ => seriesCoeff n / (n.factorial : ℝ) * κ ^ n) (expTrigIntegral κ) := by
  have hexp : ∀ t : ℝ, HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (exp t) := fun t => by
    simpa [exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp t
  have hsum : Summable (fun n : ℕ => |κ| ^ n / (n.factorial : ℝ)) := (hexp |κ|).summable
  have hinner : ∀ x ∈ Set.Icc (0 : ℝ) (π / 4),
      HasSum (fun n : ℕ => (κ ^ n / (n.factorial : ℝ)) * ((1 - φ x ^ (n + 1)) / ((n : ℝ) + 1)))
        (∫ u in φ x..(1 : ℝ), exp (κ * u)) := fun x hx => by
    have hφ := phi_Icc hx
    have hφ0 : 0 ≤ φ x := le_trans (by positivity) hφ.1
    have hφ1 : φ x ≤ 1 := hφ.2.trans inv2_lt_one.le
    have hdom : HasSum (fun n : ℕ => ∫ u in φ x..(1 : ℝ), (κ * u) ^ n / (n.factorial : ℝ))
        (∫ u in φ x..(1 : ℝ), exp (κ * u)) :=
      intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ => |κ| ^ n / (n.factorial : ℝ))
        (fun n => (((continuous_const.mul continuous_id).pow n).div_const _).aestronglyMeasurable)
        (fun n => Filter.Eventually.of_forall fun u hu => by
          rw [Set.uIoc_of_le hφ1] at hu
          rw [norm_eq_abs, abs_div, abs_pow, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial),
            abs_of_nonneg (hφ0.trans hu.1.le)]
          gcongr
          · exact mul_nonneg (abs_nonneg κ) (hφ0.trans hu.1.le)
          · exact mul_le_of_le_one_right (abs_nonneg κ) hu.2)
        (Filter.Eventually.of_forall fun _ _ => hsum) intervalIntegrable_const
        (Filter.Eventually.of_forall fun u _ => hexp (κ * u))
    refine hdom.congr_fun fun n => ?_
    have hpow : ∫ u in φ x..(1 : ℝ), u ^ n = (1 - φ x ^ (n + 1)) / ((n : ℝ) + 1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t ^ (n + 1) / ((n : ℝ) + 1))
        (fun u _ => ((hasDerivAt_pow (n + 1) u).div_const _).congr_deriv (by
          push_cast; field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1).ne']))
        ((by fun_prop : Continuous fun u : ℝ => u ^ n).intervalIntegrable _ _), one_pow, sub_div]
    rw [show (fun u : ℝ => (κ * u) ^ n / (n.factorial : ℝ)) =
        fun u => (κ ^ n / (n.factorial : ℝ)) * u ^ n from funext fun u => by rw [mul_pow]; ring,
      intervalIntegral.integral_const_mul, hpow]
  have houter : HasSum
      (fun n : ℕ => ∫ x in (0 : ℝ)..(π / 4),
        (κ ^ n / (n.factorial : ℝ)) * ((1 - φ x ^ (n + 1)) / ((n : ℝ) + 1)))
      (∫ x in (0 : ℝ)..(π / 4), ∫ u in φ x..(1 : ℝ), exp (κ * u)) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => |κ| ^ n / (n.factorial : ℝ))
      (fun n => (continuous_const.mul ((continuous_const.sub (continuous_phi.pow (n + 1))).div_const _)).aestronglyMeasurable)
      (fun n => Filter.Eventually.of_forall fun x hx => by
        rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hx
        have hφ := phi_Icc ⟨hx.1.le, hx.2⟩
        have hφ0 : 0 ≤ φ x := le_trans (by positivity) hφ.1
        have hp0 : 0 ≤ φ x ^ (n + 1) := pow_nonneg hφ0 (n + 1)
        have hp1 : φ x ^ (n + 1) ≤ 1 := pow_le_one₀ hφ0 (hφ.2.trans inv2_lt_one.le)
        have hfnn : 0 ≤ (1 - φ x ^ (n + 1)) / ((n : ℝ) + 1) := div_nonneg (by linarith) (by positivity)
        have hfle : (1 - φ x ^ (n + 1)) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        rw [norm_eq_abs, abs_mul, abs_div, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial), abs_of_nonneg hfnn]
        exact mul_le_of_le_one_right (by positivity) hfle)
      (Filter.Eventually.of_forall fun _ _ => hsum) intervalIntegrable_const
      (Filter.Eventually.of_forall fun x hx => by
        rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hx
        exact hinner x ⟨hx.1.le, hx.2⟩)
  have hmul := houter.mul_left 48
  change HasSum _ (48 * ∫ x in (0 : ℝ)..(π / 4),
    ∫ u in (cos x / sqrt (1 + cos x ^ 2))..(1 : ℝ), exp (κ * u)) at hmul
  rw [← part2a κ] at hmul
  refine hmul.congr_fun fun n => ?_
  simp only [seriesCoeff, φ]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div]; ring

private lemma hasDerivAt_arcsin_sin_div_sq2 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 4)) :
    HasDerivAt (fun t => arcsin (sin t / sqrt 2)) (φ x) x := by
  have hsx : sin x ≤ 1 / sqrt 2 := by
    have h := strictMonoOn_sin.monotoneOn
      ⟨by linarith [hx.1, pi_pos], hx.2.trans (by linarith [pi_pos])⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hx.2
    rw [sin_pi_div_four, ← inv_sq2_eq] at h; exact h
  have hlt1 : sin x / sqrt 2 < 1 := by
    rw [div_lt_one (by positivity)]
    have : 1 / sqrt 2 < sqrt 2 := by rw [div_lt_iff₀ (by positivity), mul_self_sqrt (by norm_num)]; norm_num
    linarith
  have hgt : -1 < sin x / sqrt 2 := by have : 0 ≤ sin x / sqrt 2 := div_nonneg (sin_nn hx) (by positivity); linarith
  refine ((hasDerivAt_arcsin hgt.ne' hlt1.ne).comp x ((hasDerivAt_sin x).div_const (sqrt 2))).congr_deriv ?_
  rw [show 1 - (sin x / sqrt 2) ^ 2 = (1 + cos x ^ 2) / 2 by
      rw [div_pow, sq_sqrt (by norm_num)]; linarith [sin_sq_add_cos_sq x],
    sqrt_div (by positivity), φ]
  field_simp [(by positivity : (0 : ℝ) < sqrt 2).ne', (by positivity : (0 : ℝ) < sqrt (1 + cos x ^ 2)).ne']

private lemma seriesCoeff_zero : seriesCoeff 0 = 4 * π := by
  have hint : ∫ x in (0 : ℝ)..(π / 4), φ x = π / 6 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hasDerivAt_arcsin_sin_div_sq2 (by rwa [Set.uIcc_of_le (by positivity : (0:ℝ) ≤ π / 4)] at hx))
      (continuous_phi.intervalIntegrable _ _),
      sin_pi_div_four, sin_zero, zero_div, arcsin_zero, sub_zero,
      show sqrt 2 / 2 / sqrt 2 = 1 / 2 by field_simp [(by positivity : (0:ℝ) < sqrt 2).ne'],
      ← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  unfold seriesCoeff
  simp only [Nat.cast_zero, zero_add, div_one, pow_one]
  change 48 * ∫ x in (0 : ℝ)..(π / 4), (1 - φ x) = 4 * π
  rw [intervalIntegral.integral_sub intervalIntegrable_const (continuous_phi.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, hint]; ring

private lemma int_sin_pi : ∫ y in (0 : ℝ)..π, sin y = 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -cos t)
    (fun y _ => (hasDerivAt_cos y).neg.congr_deriv (neg_neg _)) (continuous_sin.intervalIntegrable _ _)]
  simp [cos_pi]; ring

private lemma expTrigIntegral_zero : expTrigIntegral 0 = 4 * π := by
  unfold expTrigIntegral
  simp only [zero_mul, exp_zero, mul_one, int_sin_pi, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero]
  ring

private lemma seriesCoeff_one : seriesCoeff 1 = 12 * sqrt 2 * arctan (1 / sqrt 2) := by
  unfold seriesCoeff
  have hs : ∀ x : ℝ, 1 - (cos x / sqrt (1 + cos x ^ 2)) ^ 2 = 1 / (1 + cos x ^ 2) := fun x => by
    rw [div_pow, sq_sqrt (by positivity)]; field_simp [(by positivity : (0:ℝ) < 1 + cos x ^ 2).ne']; ring
  simp only [Nat.cast_one, show (1 : ℕ) + 1 = 2 from rfl, hs]
  have hsq2 : sqrt 2 * sqrt 2 = 2 := mul_self_sqrt (by norm_num)
  have hcont : Continuous (fun x => 1 / (1 + cos x ^ 2)) :=
    continuous_const.div (by fun_prop) fun _ => (by positivity : (0 : ℝ) < 1 + cos _ ^ 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => arctan (tan t / sqrt 2) / sqrt 2)
    (fun x hx => by
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hx
      have hcx := cos_pos hx
      refine (((hasDerivAt_tan hcx.ne').div_const (sqrt 2)).arctan.div_const (sqrt 2)).congr_deriv ?_
      rw [tan_eq_sin_div_cos, div_pow, div_pow, sq_sqrt (by norm_num)]
      field_simp [hcx.ne', (by positivity : (0:ℝ) < sqrt 2).ne', (by positivity : (0:ℝ) < 1 + cos x ^ 2).ne']
      nlinarith [sin_sq_add_cos_sq x, hsq2])
    (hcont.intervalIntegrable _ _),
    tan_pi_div_four, tan_zero, zero_div, arctan_zero, zero_div, sub_zero]
  field_simp [(by positivity : (0 : ℝ) < sqrt 2).ne']; nlinarith [hsq2]

private lemma seriesCoeff_two : seriesCoeff 2 = 4 * π / 3 + 8 / sqrt 3 := by
  have hc3 : Continuous (fun x => φ x ^ 3) := continuous_phi.pow 3
  have hint : ∫ x in (0 : ℝ)..(π / 4), φ x ^ 3 = π / 6 - 1 / (2 * sqrt 3) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => arcsin (sin t / sqrt 2) - sin t / (2 * sqrt (2 - sin t ^ 2)))
      (fun x hx => by
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hx
        have hDeq : 2 - sin x ^ 2 = 1 + cos x ^ 2 := by linarith [sin_sq_add_cos_sq x]
        have hDpos : 0 < 2 - sin x ^ 2 := by rw [hDeq]; positivity
        have hD : HasDerivAt (fun t => 2 - sin t ^ 2) (-(2 * sin x * cos x)) x :=
          ((hasDerivAt_const x (2 : ℝ)).sub ((hasDerivAt_sin x).pow 2)).congr_deriv (by ring)
        refine ((hasDerivAt_arcsin_sin_div_sq2 hx).sub
          ((hasDerivAt_sin x).div ((hD.sqrt hDpos.ne').const_mul 2) (by positivity))).congr_deriv ?_
        rw [hDeq, φ, div_pow]
        have hsq := sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + cos x ^ 2)
        field_simp [(sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + cos x ^ 2)).ne']
        rw [hsq]; linear_combination -cos x * sin_sq_add_cos_sq x)
      (hc3.intervalIntegrable _ _),
      sin_pi_div_four, sin_zero, zero_div, arcsin_zero, zero_div, sub_zero, sub_zero,
      show sqrt 2 / 2 / sqrt 2 = 1 / 2 by field_simp [(by positivity : (0:ℝ) < sqrt 2).ne'],
      ← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos]),
      show 2 - (sqrt 2 / 2) ^ 2 = 3 / 2 by rw [div_pow, sq_sqrt (by norm_num)]; norm_num,
      sqrt_div (by norm_num)]
    congr 1
    field_simp [(by positivity : (0:ℝ) < sqrt 2).ne', (by positivity : (0:ℝ) < sqrt 3).ne']
    nlinarith [mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  unfold seriesCoeff
  change (48 / ((2 : ℝ) + 1)) * ∫ x in (0 : ℝ)..(π / 4), (1 - φ x ^ 3) = _
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc3.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, hint]
  ring

private lemma part5 (κ : ℝ) (hκ : 0 ≤ κ) :
    4 * π * exp (κ / sqrt 3) ≤ expTrigIntegral κ ∧ expTrigIntegral κ ≤ 4 * π * exp κ := by
  have hm : ∀ x : ℝ, ∀ y ∈ Set.Icc (0 : ℝ) π, 1 / sqrt 3 ≤ maxCoord x y ∧ maxCoord x y ≤ 1 := by
    intro x y hy
    have hsy : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2
    have hsum : (sin y * |cos x|) ^ 2 + (sin y * |sin x|) ^ 2 + |cos y| ^ 2 = 1 := by
      simp only [mul_pow, sq_abs]
      linear_combination sin y ^ 2 * sin_sq_add_cos_sq x + sin_sq_add_cos_sq y
    set M := maxCoord x y
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_right _ _)
    have ha : sin y * |cos x| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hb : sin y * |sin x| ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have hc : |cos y| ≤ M := le_max_right _ _
    have h3 : (1 / sqrt 3) ^ 2 ≤ M ^ 2 := by
      rw [div_pow, one_pow, sq_sqrt (by norm_num)]
      have h1 : (sin y * |cos x|) ^ 2 ≤ M ^ 2 := by nlinarith [mul_nonneg hsy (abs_nonneg (cos x))]
      have h2 : (sin y * |sin x|) ^ 2 ≤ M ^ 2 := by nlinarith [mul_nonneg hsy (abs_nonneg (sin x))]
      have h3' : |cos y| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (cos y)]
      linarith
    exact ⟨by nlinarith [show (0 : ℝ) ≤ 1 / sqrt 3 by positivity],
      max_le (max_le (mul_le_one₀ (sin_le_one y) (abs_nonneg _) (abs_cos_le_one x))
        (mul_le_one₀ (sin_le_one y) (abs_nonneg _) (abs_sin_le_one x))) (abs_cos_le_one y)⟩
  have h1 : ∀ C : ℝ, (∀ x, ∀ y ∈ Set.Icc (0 : ℝ) π, C ≤ exp (κ * maxCoord x y)) →
      4 * π * C ≤ expTrigIntegral κ := fun C hC => by
    have hinner : ∀ x, 2 * C ≤ innerInt κ x := fun x => by
      have hi := intervalIntegral.integral_mono_on pi_pos.le
        ((by fun_prop : Continuous fun y => sin y * C).intervalIntegrable (μ := volume) _ _)
        ((by unfold maxCoord; fun_prop : Continuous fun y => sin y * exp (κ * maxCoord x y)).intervalIntegrable (μ := volume) _ _)
        (fun y hy => mul_le_mul_of_nonneg_left (hC x y hy) (sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2))
      rw [intervalIntegral.integral_mul_const, int_sin_pi] at hi; exact hi
    have ho : ∫ _ in (0 : ℝ)..(2 * π), (2 * C) ≤ ∫ x in (0 : ℝ)..(2 * π), innerInt κ x :=
      intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
        intervalIntegrable_const ((continuous_innerInt κ).intervalIntegrable _ _) (fun x _ => hinner x)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at ho
    change 4 * π * C ≤ ∫ x in (0 : ℝ)..(2 * π), innerInt κ x; linarith
  have h2 : ∀ C : ℝ, (∀ x, ∀ y ∈ Set.Icc (0 : ℝ) π, exp (κ * maxCoord x y) ≤ C) →
      expTrigIntegral κ ≤ 4 * π * C := fun C hC => by
    have hinner : ∀ x, innerInt κ x ≤ 2 * C := fun x => by
      have hi := intervalIntegral.integral_mono_on pi_pos.le
        ((by unfold maxCoord; fun_prop : Continuous fun y => sin y * exp (κ * maxCoord x y)).intervalIntegrable (μ := volume) _ _)
        ((by fun_prop : Continuous fun y => sin y * C).intervalIntegrable (μ := volume) _ _)
        (fun y hy => mul_le_mul_of_nonneg_left (hC x y hy) (sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2))
      rw [intervalIntegral.integral_mul_const, int_sin_pi] at hi; exact hi
    have ho : ∫ x in (0 : ℝ)..(2 * π), innerInt κ x ≤ ∫ _ in (0 : ℝ)..(2 * π), (2 * C) :=
      intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
        ((continuous_innerInt κ).intervalIntegrable _ _) intervalIntegrable_const (fun x _ => hinner x)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at ho
    change ∫ x in (0 : ℝ)..(2 * π), innerInt κ x ≤ 4 * π * C; linarith
  exact ⟨h1 _ fun x y hy => exp_le_exp.mpr (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (hm x y hy).1 hκ),
    h2 _ fun x y hy => exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left (hm x y hy).2 hκ)⟩

theorem OMA.solution : type_of% @OMA.S_mo_465964.main :=
  ⟨part1, part2a, part2b, part3, part4_hasSum,
    seriesCoeff_zero, expTrigIntegral_zero, seriesCoeff_one, seriesCoeff_two, part5⟩
