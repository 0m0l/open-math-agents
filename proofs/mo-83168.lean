import OMAStatements.S_mo_83168
import Mathlib

open MeasureTheory Real Set

namespace P83168

open OMA.S_mo_83168

noncomputable def c : ℝ := (Real.sqrt 6)⁻¹

theorem c_pos : 0 < c := by unfold c; positivity

theorem c_sq : c ^ 2 = 1 / 6 := by
  unfold c; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem s3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

noncomputable def co (x : H 3) (i : Fin 3) : ℝ := (x : EuclideanSpace ℝ (Fin 3)) i

theorem sum_zero (x : H 3) : co x 0 + co x 1 + co x 2 = 0 := by
  have := x.2
  simp only [H, LinearMap.mem_ker, sumFun, LinearMap.coe_mk, AddHom.coe_mk,
    Fin.sum_univ_three] at this
  exact this

noncomputable def X (x : H 3) : ℝ := Real.sqrt 3 * c * (co x 0 - co x 1)
noncomputable def Y (x : H 3) : ℝ := c * (co x 0 + co x 1 - 2 * co x 2)

theorem inner_id (x y : H 3) : X x * X y + Y x * Y y = inner ℝ x y := by
  rw [Submodule.coe_inner]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  have hx := sum_zero x
  have hy := sum_zero y
  have hx2 : co x 2 = -co x 0 - co x 1 := by linarith
  have hy2 : co y 2 = -co y 0 - co y 1 := by linarith
  change X x * X y + Y x * Y y = co y 0 * co x 0 + co y 1 * co x 1 + co y 2 * co x 2
  simp only [X, Y]
  rw [hx2, hy2]
  linear_combination (c ^ 2 * (co x 0 - co x 1) * (co y 0 - co y 1)) * s3_sq +
    (3 * (co x 0 - co x 1) * (co y 0 - co y 1) +
      (co x 0 + co x 1 - 2 * (-co x 0 - co x 1)) * (co y 0 + co y 1 - 2 * (-co y 0 - co y 1))) * c_sq

theorem co_add (x y : H 3) (i : Fin 3) : co (x + y) i = co x i + co y i := rfl
theorem co_smul (r : ℝ) (x : H 3) (i : Fin 3) : co (r • x) i = r * co x i := rfl

noncomputable def L : H 3 →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![X x, Y x]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [X, Y, co_add] <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [X, Y, co_smul] <;> ring

theorem L_inner (x y : H 3) : inner ℝ (L x) (L y) = inner ℝ x y := by
  rw [← inner_id]
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem finrank_H : Module.finrank ℝ (H 3) = 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker (sumFun 3)
  have hr : LinearMap.range (sumFun 3) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    refine ⟨EuclideanSpace.single 0 r, ?_⟩
    simp [sumFun, Fin.sum_univ_three]
  rw [hr, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h
  show Module.finrank ℝ (LinearMap.ker (sumFun 3)) = 2
  omega

noncomputable def φ : H 3 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (L.isometryOfInner L_inner).toLinearIsometryEquiv (by rw [finrank_H, finrank_euclideanSpace_fin])

noncomputable def ψ (x : H 3) : ℝ × ℝ := (X x, Y x)

theorem ψ_mp : MeasurePreserving ψ volume volume := by
  have h := (volume_preserving_finTwoArrow ℝ).comp
    ((PiLp.volume_preserving_ofLp (Fin 2)).comp φ.measurePreserving)
  convert h using 1
  · rfl
  · funext x
    rfl

theorem half_integral : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r = ENNReal.ofReal (1 / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  · exact (continuous_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · exact ae_restrict_of_forall_mem measurableSet_Ioo (fun r hr => hr.1.le)

theorem polar_vol (S : Set (ℝ × ℝ)) (hSm : MeasurableSet S) (I : Set ℝ) (hI : MeasurableSet I)
    (hIsub : I ⊆ Ioo (-π) π)
    (hS : ∀ r t : ℝ, 0 < r → t ∈ Ioo (-π) π → ((r * cos t, r * sin t) ∈ S ↔ r < 1 ∧ t ∈ I)) :
    volume S = ENNReal.ofReal (1 / 2) * volume I := by
  have hsub : Ioo (0 : ℝ) 1 ×ˢ I ⊆ polarCoord.target := by
    rintro ⟨r, t⟩ ⟨hr, ht⟩
    exact ⟨hr.1, hIsub ht⟩
  calc volume S = ∫⁻ p, S.indicator 1 p := (lintegral_indicator_one hSm).symm
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • S.indicator 1 (polarCoord.symm p) :=
        (lintegral_comp_polarCoord_symm _).symm
    _ = ∫⁻ p in polarCoord.target, (Ioo (0 : ℝ) 1 ×ˢ I).indicator (fun p => ENNReal.ofReal p.1) p := by
        apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
        rintro ⟨r, t⟩ ⟨hr, ht⟩
        have hr' : 0 < r := hr
        have key := hS r t hr' ht
        simp only [polarCoord_symm_apply]
        by_cases hm : (r * cos t, r * sin t) ∈ S
        · have h2 := key.mp hm
          rw [indicator_of_mem hm, indicator_of_mem (show (r, t) ∈ Ioo (0 : ℝ) 1 ×ˢ I from ⟨⟨hr', h2.1⟩, h2.2⟩)]
          simp
        · rw [indicator_of_notMem hm, indicator_of_notMem]
          · simp
          · rintro ⟨h1, h2⟩
            exact hm (key.mpr ⟨h1.2, h2⟩)
    _ = ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ I, ENNReal.ofReal p.1 := by
        rw [setLIntegral_indicator (measurableSet_Ioo.prod hI), inter_eq_left.mpr hsub]
    _ = ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ I, ENNReal.ofReal p.1 * (fun _ : ℝ => (1 : ENNReal)) p.2 := by
        simp
    _ = (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r) * ∫⁻ _ in I, (1 : ENNReal) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact lintegral_prod_mul (measurable_id.ennreal_ofReal.aemeasurable) aemeasurable_const
    _ = ENNReal.ofReal (1 / 2) * volume I := by
        rw [half_integral, setLIntegral_one]


noncomputable def t0 : ℝ := arccos (11 / 14)

theorem cos_t0 : cos t0 = 11 / 14 := cos_arccos (by norm_num) (by norm_num)

theorem sin_t0 : sin t0 = 5 * Real.sqrt 3 / 14 := by
  rw [t0, sin_arccos]
  rw [show (1 : ℝ) - (11 / 14) ^ 2 = (5 * Real.sqrt 3 / 14) ^ 2 by
    rw [div_pow (5 * Real.sqrt 3), mul_pow, s3_sq]; norm_num]
  exact Real.sqrt_sq (by positivity)

theorem t0_pos : 0 < t0 := arccos_pos.mpr (by norm_num)

theorem t0_lt : t0 < π / 2 := arccos_lt_pi_div_two.mpr (by norm_num)

def T : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1 ∧ 0 ≤ p.2 ∧ 11 * p.2 ≤ 5 * Real.sqrt 3 * p.1}

def T0 : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}

theorem T_meas : MeasurableSet T := by
  show MeasurableSet ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} ∩ ({p : ℝ × ℝ | 0 ≤ p.2} ∩
    {p : ℝ × ℝ | 11 * p.2 ≤ 5 * Real.sqrt 3 * p.1}))
  exact (measurableSet_lt (by fun_prop) measurable_const).inter
    ((measurableSet_le measurable_const (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop)))

theorem T0_meas : MeasurableSet T0 :=
  (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

theorem rsq (r t : ℝ) : (r * cos t) ^ 2 + (r * sin t) ^ 2 = r ^ 2 := by
  linear_combination r ^ 2 * sin_sq_add_cos_sq t

theorem T_polar (r t : ℝ) (hr : 0 < r) (ht : t ∈ Ioo (-π) π) :
    (r * cos t, r * sin t) ∈ T ↔ r < 1 ∧ t ∈ Icc 0 t0 := by
  simp only [T, mem_setOf_eq, mem_Icc]
  rw [rsq]
  have hsin : 0 ≤ r * sin t ↔ 0 ≤ t := by
    rw [mul_nonneg_iff_of_pos_left hr]
    constructor
    · intro h
      by_contra hneg
      push Not at hneg
      have := sin_neg_of_neg_of_neg_pi_lt hneg ht.1
      linarith
    · intro h
      exact sin_nonneg_of_nonneg_of_le_pi h ht.2.le
  have hkey : 5 * Real.sqrt 3 * (r * cos t) - 11 * (r * sin t) = 14 * r * sin (t0 - t) := by
    rw [sin_sub, sin_t0, cos_t0]; ring
  have hp := pi_pos
  have h0 := t0_pos
  have h1 := t0_lt
  constructor
  · rintro ⟨hb, hs, hw⟩
    have tnn := hsin.mp hs
    refine ⟨by nlinarith, tnn, ?_⟩
    by_contra hgt
    push Not at hgt
    have hs2 : sin (t0 - t) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [ht.2])
    have : 0 ≤ 14 * r * sin (t0 - t) := by rw [← hkey]; linarith
    nlinarith
  · rintro ⟨hb, hz, hle⟩
    refine ⟨by nlinarith, hsin.mpr hz, ?_⟩
    have : 0 ≤ sin (t0 - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have : 0 ≤ 14 * r * sin (t0 - t) := by positivity
    linarith [hkey]

theorem T0_polar (r t : ℝ) (hr : 0 < r) (ht : t ∈ Ioo (-π) π) :
    (r * cos t, r * sin t) ∈ T0 ↔ r < 1 ∧ t ∈ Ioo (-π) π := by
  simp only [T0, mem_setOf_eq]
  rw [rsq]
  constructor
  · intro h; exact ⟨by nlinarith, ht⟩
  · intro h; nlinarith [h.1]

theorem pre_ball : Metric.ball (0 : H 3) 1 = ψ ⁻¹' T0 := by
  ext x
  simp only [Metric.mem_ball, dist_zero_right, mem_preimage, T0, mem_setOf_eq, ψ]
  have h := inner_id x x
  rw [real_inner_self_eq_norm_sq] at h
  have hn := norm_nonneg x
  constructor
  · intro hx; nlinarith
  · intro hx; nlinarith

def a : H 3 := ⟨WithLp.toLp 2 ![1, -1, 0], by
  simp [H, LinearMap.mem_ker, sumFun, Fin.sum_univ_three]⟩

def v : H 3 := ⟨WithLp.toLp 2 ![8, -3, -5], by
  simp [H, LinearMap.mem_ker, sumFun, Fin.sum_univ_three]; norm_num⟩

theorem a_mem : a ∈ Lam 3 := ⟨![1, -1, 0], by
  ext i; fin_cases i <;> simp [a, Fin.sum_univ_three] <;> norm_num⟩

theorem v_mem : v ∈ Lam 3 := ⟨![8, -3, -5], by
  ext i; fin_cases i <;> simp [v, Fin.sum_univ_three] <;> norm_num⟩

theorem det_a (x : H 3) : (detMat 3 (fun _ => a) x).det = co x 0 + co x 1 - 2 * co x 2 := by
  rw [Matrix.det_fin_three]
  simp [detMat, a, co]
  ring

theorem det_v (x : H 3) :
    (detMat 3 (fun _ => v) x).det = -2 * co x 0 + 13 * co x 1 - 11 * co x 2 := by
  rw [Matrix.det_fin_three]
  simp [detMat, v, co]
  ring

def Cone : Set (H 3) := halfSpace 3 (fun _ => a) true ∩ halfSpace 3 (fun _ => v) false

theorem Cone_int : IsIntPolyCone 3 Cone :=
  IsIntPolyCone.inter (IsIntPolyCone.half _ (fun _ => a_mem) true)
    (IsIntPolyCone.half _ (fun _ => v_mem) false)

theorem pre_C : Cone ∩ Metric.ball (0 : H 3) 1 = ψ ⁻¹' T := by
  ext x
  have hb : x ∈ Metric.ball (0 : H 3) 1 ↔ ψ x ∈ T0 := by rw [pre_ball]; rfl
  simp only [Cone, halfSpace, mem_inter_iff, mem_setOf_eq, if_true, Bool.false_eq_true, if_false,
    det_a, det_v, hb, mem_preimage, T, T0, ψ]
  have hc := c_pos
  have hY : Y x = c * (co x 0 + co x 1 - 2 * co x 2) := rfl
  have hk : 5 * Real.sqrt 3 * X x - 11 * Y x =
      -2 * c * (-2 * co x 0 + 13 * co x 1 - 11 * co x 2) := by
    simp only [X, Y]
    linear_combination (5 * c * (co x 0 - co x 1)) * s3_sq
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h3, ?_, ?_⟩
    · rw [hY]; nlinarith
    · nlinarith
  · rintro ⟨h3, h1, h2⟩
    refine ⟨⟨?_, ?_⟩, h3⟩
    · rw [hY] at h1
      by_contra hneg
      push Not at hneg
      nlinarith
    · by_contra hneg
      push Not at hneg
      nlinarith

end P83168

open P83168 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83168.main) := by
  intro h
  obtain ⟨q, hq⟩ := h 3 (by norm_num) Cone Cone_int
  have hsubI : Icc 0 t0 ⊆ Ioo (-π) π := by
    intro t ht
    have := t0_lt
    have := pi_pos
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hvolC : volume (Cone ∩ Metric.ball (0 : OMA.S_mo_83168.H 3) 1) =
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal t0 := by
    rw [pre_C, ψ_mp.measure_preimage T_meas.nullMeasurableSet,
      polar_vol T T_meas (Icc 0 t0) measurableSet_Icc hsubI T_polar, Real.volume_Icc, sub_zero]
  have hvolB : volume (Metric.ball (0 : OMA.S_mo_83168.H 3) 1) =
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * π) := by
    rw [pre_ball, ψ_mp.measure_preimage T0_meas.nullMeasurableSet,
      polar_vol T0 T0_meas (Ioo (-π) π) measurableSet_Ioo subset_rfl T0_polar, Real.volume_Ioo]
    congr 2
    ring
  unfold OMA.S_mo_83168.solidAngle at hq
  rw [hvolC, hvolB, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal t0_pos.le, ENNReal.toReal_ofReal (by positivity)] at hq
  have hp := pi_pos
  have ht : t0 = ((2 * q : ℚ) : ℝ) * π := by
    push_cast
    field_simp at hq
    linarith
  have hn := niven (θ := t0) ⟨2 * q, ht⟩ ⟨11 / 14, by rw [cos_t0]; push_cast; ring⟩
  rw [cos_t0] at hn
  simp only [mem_insert_iff, mem_singleton_iff] at hn
  norm_num at hn
