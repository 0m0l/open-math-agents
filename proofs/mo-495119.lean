import OMAStatements.S_mo_495119

open OMA.S_mo_495119
open Filter Set
open scoped Topology

namespace OMA.P_mo_495119

noncomputable def roundCurve (r : ℝ) : Curve :=
  fun t => (r * Real.cos t, r * Real.sin t)

noncomputable def radius (n : ℕ) : ℝ :=
  1 - (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))

lemma radius_bounds (n : ℕ) : (1 / 2 : ℝ) ≤ radius n ∧ radius n < 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hlo : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos one_pos hd
  have hhi : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  unfold radius
  constructor <;> linarith

lemma radius_pos (n : ℕ) : 0 < radius n :=
  (by norm_num : (0 : ℝ) < 1 / 2).trans_le (radius_bounds n).1

lemma radius_tendsto : Tendsto radius atTop (𝓝 1) := by
  have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (1 / 2 : ℝ)).const_sub (1 : ℝ)
  rw [mul_zero, sub_zero] at h
  exact h.congr' (Eventually.of_forall fun _ => rfl)

lemma cosine_velocity (r : ℝ) :
    deriv (fun t => (roundCurve r t).1) = fun t => r * (-Real.sin t) := by
  simp only [roundCurve, deriv_const_mul_field', Real.deriv_cos']

lemma sine_velocity (r : ℝ) :
    deriv (fun t => (roundCurve r t).2) = fun t => r * Real.cos t := by
  simp only [roundCurve, deriv_const_mul_field', Real.deriv_sin]

lemma speed_round (r t : ℝ) (hr : 0 ≤ r) : speed (roundCurve r) t = r := by
  rw [speed, cosine_velocity, sine_velocity]
  have h : (r * -Real.sin t) ^ 2 + (r * Real.cos t) ^ 2 = r ^ 2 := by
    calc
      _ = r ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [h, Real.sqrt_sq hr]

noncomputable def roundLine (t : ℝ) : Plane :=
  (Real.sin t ^ 2 - Real.cos t ^ 2, -(2 * Real.sin t * Real.cos t))

lemma line_round (r t : ℝ) (hr : 0 < r) : line (roundCurve r) t = roundLine t := by
  simp only [line, roundLine, cosine_velocity, sine_velocity, speed_round r t hr.le]
  apply Prod.ext
  · change ((r * -Real.sin t) ^ 2 - (r * Real.cos t) ^ 2) / r ^ 2 = _
    field_simp
  · change (2 * (r * -Real.sin t) * (r * Real.cos t)) / r ^ 2 = _
    field_simp

lemma curvature_round (r : ℝ) (hr : 0 < r) :
    curvature (roundCurve r) = fun _ => 1 / r := by
  funext t
  have hx : iteratedDeriv 2 (fun t => (roundCurve r t).1) t =
      r * (-Real.cos t) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, cosine_velocity]
    rw [deriv_const_mul_field]
    change r * deriv (-Real.sin) t = _
    rw [deriv.neg, Real.deriv_sin]
  have hy : iteratedDeriv 2 (fun t => (roundCurve r t).2) t =
      r * (-Real.sin t) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, sine_velocity]
    simp only [deriv_const_mul_field, Real.deriv_cos']
  rw [curvature, hx, hy, cosine_velocity, sine_velocity, speed_round r t hr.le]
  have h : r * -Real.sin t * (r * -Real.sin t) -
      r * Real.cos t * (r * -Real.cos t) = r ^ 2 := by
    calc
      _ = r ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [h]
  field_simp

lemma arcDist_nonneg (q : Curve) (s t : ℝ) : 0 ≤ arcDist q s t := by
  apply le_csInf (range_nonempty _)
  rintro x ⟨k, rfl⟩
  exact abs_nonneg _

lemma bounds_round (n : ℕ) :
    CurvatureBound (roundCurve (radius n)) (1 / 2) (1 / 2) 3 2 := by
  have hr := radius_pos n
  have hrb := radius_bounds n
  have hu : 1 / radius n ≤ (2 : ℝ) := (div_le_iff₀ hr).2 (by linarith [hrb.1])
  have hl : (1 / 2 : ℝ) < 1 / radius n := (lt_div_iff₀ hr).2 (by linarith [hrb.2])
  have hz (t : ℝ) : arcDerivCurvature (roundCurve (radius n)) t = 0 := by
    simp [arcDerivCurvature, curvature_round _ hr]
  refine ⟨fun t => ?_, fun s t => ?_⟩
  · rw [curvature_round _ hr, hz, abs_zero, abs_of_nonneg (by positivity : 0 ≤ 1 / radius n)]
    exact ⟨hl, hu.trans_lt (by norm_num), hu, by norm_num⟩
  · rw [hz, hz, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (arcDist_nonneg _ _ _) _)

lemma embedded_round (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    EmbeddedCurve (roundCurve r) := by
  refine ⟨?_, fun t => by rw [speed_round r t hr.le]; exact hr, ?_, ?_⟩
  · exact (Real.contDiff_cos.const_smul r).prodMk (Real.contDiff_sin.const_smul r)
  · intro t
    simp [Function.comp_apply, roundCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro s t h
    have h₁ : (↑(r * Real.cos s) : AddCircle (2 : ℝ)) = ↑(r * Real.cos t) :=
      congrArg Prod.fst h
    have h₂ : r * Real.sin s = r * Real.sin t := congrArg Prod.snd h
    have hmem (u : ℝ) : r * Real.cos u ∈ Ico (-1 : ℝ) (-1 + 2) := by
      have hu := mul_le_mul_of_nonneg_left (Real.cos_le_one u) hr.le
      have hl := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos u) hr.le
      constructor <;> linarith
    let _ : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem s) (hmem t)).mp h₁
    exact Real.Angle.cos_sin_inj (mul_left_cancel₀ hr.ne' he) (mul_left_cancel₀ hr.ne' h₂)

lemma length_round (r : ℝ) (hr : 0 ≤ r) : length (roundCurve r) = (2 * Real.pi) * r := by
  simp only [length, speed_round r _ hr, intervalIntegral.integral_const, smul_eq_mul,
    startAngle, endAngle]
  ring

lemma continuous_project : Continuous project :=
  ((AddCircle.continuous_mk' (2 : ℝ)).comp continuous_fst).prodMk continuous_snd

lemma continuous_roundLine : Continuous roundLine := by
  unfold roundLine
  fun_prop

lemma induced_round (r : ℝ) (hr : 0 < r) (φ : C(Bundle, ℝ)) :
    induced (roundCurve r) φ =
      ∫ t in startAngle..endAngle, φ (project (roundCurve r t), roundLine t) * r := by
  simp only [induced, OMA.S_mo_495119.curveIntegral, speed_round r _ hr.le, line_round r _ hr]

lemma weakLimit_round :
    WeakLimit (fun n => roundCurve (radius n)) (induced (roundCurve 1)) := by
  intro φ _
  let F (r t : ℝ) := φ (project (roundCurve r t), roundLine t) * r
  have hF : Continuous (Function.uncurry F) := by
    have hpos : Continuous (fun p : ℝ × ℝ => roundCurve p.1 p.2) := by
      unfold roundCurve
      fun_prop
    exact (φ.continuous.comp ((continuous_project.comp hpos).prodMk
      (continuous_roundLine.comp continuous_snd))).mul continuous_fst
  have hI := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hF startAngle endAngle
  have ht := (hI.tendsto (1 : ℝ)).comp radius_tendsto
  simp only [Function.comp_def] at ht
  simpa only [induced_round _ (radius_pos _), induced_round 1 one_pos] using ht

lemma round_mem_support (p : Plane) (t : ℝ) (ht : t ∈ Icc startAngle endAngle)
    (hp : project p = project (roundCurve 1 t)) :
    p ∈ liftedSupport (induced (roundCurve 1)) := by
  intro ε hε
  rw [induced_round _ one_pos]
  simp only [mul_one]
  have hc : Continuous (fun u : ℝ =>
      tent (project p) ε (project (roundCurve 1 u), roundLine u)) := by
    have hq : Continuous (roundCurve 1) := by
      unfold roundCurve
      fun_prop
    exact (tent (project p) ε).continuous.comp
      ((continuous_project.comp hq).prodMk continuous_roundLine)
  refine intervalIntegral.integral_pos (by unfold startAngle endAngle; linarith [Real.pi_pos])
    hc.continuousOn (fun u _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)) ⟨t, ht, ?_⟩
  have hs : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hn : ‖roundLine t‖ ≤ 1 := by
    change max ‖Real.sin t ^ 2 - Real.cos t ^ 2‖ ‖-(2 * Real.sin t * Real.cos t)‖ ≤ 1
    rw [max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_le, abs_le]
    exact ⟨⟨by nlinarith [sq_nonneg (Real.sin t)], by nlinarith [sq_nonneg (Real.cos t)]⟩,
      ⟨by nlinarith [sq_nonneg (Real.sin t + Real.cos t)],
        by nlinarith [sq_nonneg (Real.sin t - Real.cos t)]⟩⟩
  change 0 < max 0 (ε - dist (project (roundCurve 1 t)) (project p)) *
    max 0 (2 - ‖roundLine t‖)
  rw [hp, dist_self, sub_zero]
  exact mul_pos (lt_max_of_lt_right hε) (lt_max_of_lt_right (by linarith))

lemma graph_coordinates {S : Set Plane} {a b δ η : ℝ} {g : ℝ → ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) (hg : HasGraph S (1, 0) a b δ η g)
    {x y : ℝ} (hm : (x + 1, y) ∈ S)
    (ht : a * x + b * y ∈ Ioo (-δ) δ) (hz : -b * x + a * y ∈ Ioo (-η) η) :
    g (a * x + b * y) = -b * x + a * y := by
  have hc : chart (1, 0) a b (a * x + b * y) (-b * x + a * y) = (x + 1, y) := by
    apply Prod.ext
    · change 1 + (a * (a * x + b * y) - b * (-b * x + a * y)) = x + 1
      linear_combination x * hab
    · change 0 + (b * (a * x + b * y) + a * (-b * x + a * y)) = y
      linear_combination y * hab
  exact ((hg.2.2 _ ht _ hz).mp (hc ▸ hm)).symm

lemma no_graph_round (Y : ℕ → Curve) : ¬ GraphicalLimit Y (induced (roundCurve 1)) := by
  intro h
  let S := liftedSupport (induced (roundCurve 1))
  have hp : (1, 0) ∈ S := by
    apply round_mem_support (1, 0) 0
    · unfold startAngle endAngle
      constructor <;> linarith [Real.pi_pos]
    · simp [roundCurve, project]
  obtain ⟨a, b, δ, η, g, hab, hδ, hη, _, _, hdg, hg, _, _⟩ := h (1, 0) hp
  let X (t : ℝ) := Real.cos t - 1
  let T (x y : ℝ) := a * x + b * y
  let Z (x y : ℝ) := -b * x + a * y
  have htend (s : ℝ) :
      ∀ᶠ t in 𝓝 0, T (s * X t) (Real.sin t) ∈ Ioo (-δ) δ ∧
        Z (s * X t) (Real.sin t) ∈ Ioo (-η) η := by
    have ht : Continuous (fun t => T (s * X t) (Real.sin t)) := by
      unfold T X
      fun_prop
    have hz : Continuous (fun t => Z (s * X t) (Real.sin t)) := by
      unfold Z X
      fun_prop
    have htd : Ioo (-δ) δ ∈ 𝓝 (T (s * X 0) (Real.sin 0)) := by
      simpa [T, X] using (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)
    have hzd : Ioo (-η) η ∈ 𝓝 (Z (s * X 0) (Real.sin 0)) := by
      simpa [Z, X] using (Ioo_mem_nhds (neg_lt_zero.mpr hη) hη)
    exact Filter.Eventually.and ((ht.tendsto 0).eventually htd) ((hz.tendsto 0).eventually hzd)
  have hangle : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Icc startAngle endAngle ∧
      Real.pi - t ∈ Icc startAngle endAngle := by
    have h0 : startAngle < 0 ∧ (0 : ℝ) < endAngle := by
      unfold startAngle endAngle
      constructor <;> linarith [Real.pi_pos]
    have hπ : startAngle < Real.pi ∧ Real.pi < endAngle := by
      unfold startAngle endAngle
      constructor <;> linarith [Real.pi_pos]
    have hc : Continuous (fun t : ℝ => Real.pi - t) := by fun_prop
    have he := (hc.tendsto 0) (Ioo_mem_nhds (by simpa using hπ.1) (by simpa using hπ.2))
    filter_upwards [Ioo_mem_nhds h0.1 h0.2, he] with t ht hu
    exact ⟨Ioo_subset_Icc_self ht, Ioo_subset_Icc_self hu⟩
  have hleft : (fun t => g (T (X t) (Real.sin t))) =ᶠ[𝓝 0]
      (fun t => Z (X t) (Real.sin t)) := by
    filter_upwards [hangle, htend 1] with t ht huv
    have hm : (X t + 1, Real.sin t) ∈ S := by
      apply round_mem_support _ t ht.1
      simp [X, roundCurve]
    exact graph_coordinates hab hg hm (by simpa only [one_mul] using huv.1)
      (by simpa only [one_mul] using huv.2)
  have hright : (fun t => g (T (-X t) (Real.sin t))) =ᶠ[𝓝 0]
      (fun t => Z (-X t) (Real.sin t)) := by
    filter_upwards [hangle, htend (-1)] with t ht huv
    have hm : (-X t + 1, Real.sin t) ∈ S := by
      apply round_mem_support _ (Real.pi - t) ht.2
      have he : -X t + 1 = -Real.cos t + 2 := by dsimp [X]; ring
      simp only [project, roundCurve, one_mul, Real.sin_pi_sub, Real.cos_pi_sub, he,
        AddCircle.coe_add_period]
    exact graph_coordinates hab hg hm (by simpa only [neg_one_mul] using huv.1)
      (by simpa only [neg_one_mul] using huv.2)
  have hx : HasDerivAt X 0 0 := by
    simpa [X] using (Real.hasDerivAt_cos 0).sub_const 1
  have hy : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hT : HasDerivAt (fun t => T (X t) (Real.sin t)) b 0 := by
    simpa [T, Pi.add_def] using (hx.const_mul a).add (hy.const_mul b)
  have hZ : HasDerivAt (fun t => Z (X t) (Real.sin t)) a 0 := by
    simpa [Z, Pi.add_def] using (hx.const_mul (-b)).add (hy.const_mul a)
  have hg' : HasDerivAt g 0 (T (X 0) (Real.sin 0)) := by
    simpa [T, X] using hdg
  have hcomp : HasDerivAt (fun t => g (T (X t) (Real.sin t))) 0 0 := by
    simpa [Function.comp_def] using hg'.comp 0 hT
  have ha : a = 0 := hZ.unique (hcomp.congr_of_eventuallyEq hleft.symm)
  have hb : b ≠ 0 := by
    intro hb
    simp [ha, hb] at hab
  have hflat : ∀ᶠ t in 𝓝 0, Real.cos t = 1 := by
    filter_upwards [hleft, hright] with t hl hr
    simp only [T, Z, ha, zero_mul, zero_add, add_zero] at hl hr
    have he := hl.symm.trans hr
    have hbx : b * X t = 0 := by linarith
    have hxzero := (mul_eq_zero.mp hbx).resolve_left hb
    exact sub_eq_zero.mp hxzero
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp hflat
  let t := min d Real.pi / 2
  have htpos : 0 < t := half_pos (lt_min hd Real.pi_pos)
  have htd : t < d := by
    dsimp [t]
    linarith [min_le_left d Real.pi]
  have htπ : t < 2 * Real.pi := by
    dsimp [t]
    linarith [min_le_right d Real.pi, Real.pi_pos]
  have hmem : t ∈ Metric.ball 0 d := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos htpos] using htd
  have hcos := hball hmem
  have hzero := (Real.cos_eq_one_iff_of_lt_of_lt (x := t)
    (by linarith [Real.pi_pos]) htπ).mp hcos
  exact htpos.ne' hzero

end OMA.P_mo_495119

open OMA.P_mo_495119

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495119.main) := by
  intro h
  let Y (n : ℕ) := roundCurve (radius n)
  have hY (n : ℕ) :
      EmbeddedCurve (Y n) ∧ CurvatureBound (Y n) (1 / 2) (1 / 2) 3 2 ∧
        length (Y n) ≤ 2 * Real.pi := by
    refine ⟨embedded_round _ (radius_pos n) (radius_bounds n).2, bounds_round n, ?_⟩
    rw [show Y n = roundCurve (radius n) from rfl, length_round _ (radius_pos n).le]
    simpa using mul_le_mul_of_nonneg_left (radius_bounds n).2.le
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  exact no_graph_round Y
    (h Y (induced (roundCurve 1)) (1 / 2) (1 / 2) 3 2 (2 * Real.pi)
      (by norm_num) (by norm_num) (by norm_num) hY weakLimit_round)
