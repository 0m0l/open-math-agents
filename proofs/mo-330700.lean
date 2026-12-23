import OMAStatements.S_mo_330700
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/- 
Crux. For every finite p : ℝ≥0∞ with 2 < p, there is K > 0 such that for every
C : ℝ≥0, every f : Plane → ℝ and every g : Fin 2 → Plane → ℝ, if f and all
g i belong to Lp(diskMeasure), all IsWeakPartial i f (g i) hold, and
eLpNorm f p diskMeasure ≤ C and ∀ i, eLpNorm (g i) p diskMeasure ≤ C,
then there exists a continuous F : (Metric.closedBall (0 : Plane) 1) → ℝ
with F equal to f diskMeasure-almost everywhere (on the open disk), satisfying
∀ x, ‖F x‖ ≤ K * C and
∀ x y, dist (F x) (F y) ≤ K * C * (dist x y) ^ (1 - 2 / p.toReal).
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff BigOperators BoundedContinuousFunction Convolution

namespace OMA
open S_mo_330700

-- The smooth Morrey estimate comes from averaging along line segments.
private def innerBall : Set Plane := ball 0 (1 / 2)
private noncomputable def innerMeasure : Measure Plane := volume.restrict innerBall

private instance : IsFiniteMeasure innerMeasure := by
  unfold innerMeasure innerBall
  exact isFiniteMeasure_restrict.mpr (measure_ball_lt_top.ne)

private theorem plane_dim : Module.finrank ℝ Plane = 2 := by
  simp [Plane, finrank_euclideanSpace]

private theorem map_affine (a : Plane) {t : ℝ} (ht : 0 < t) :
    Measure.map (fun z : Plane => a + t • z) volume =
      ENNReal.ofReal ((t ^ 2)⁻¹) • (volume : Measure Plane) := by
  have ha : Measurable (fun z : Plane => a + z) := by fun_prop
  have hs : Measurable (fun z : Plane => t • z) := by fun_prop
  rw [show (fun z : Plane => a + t • z) = (fun z => a + z) ∘ (fun z => t • z) from rfl,
    ← Measure.map_map ha hs, Measure.map_addHaar_smul _ ht.ne', plane_dim,
    Measure.map_smul, map_add_left_eq_self, abs_of_nonneg (by positivity : 0 ≤ (t ^ 2)⁻¹)]

private theorem affine_lp {g : Plane → ℝ} (hg : Measurable g)
    (a : Plane) {t : ℝ} (ht : 0 < t) {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    eLpNorm (fun z : Plane => g (a + t • z)) q volume =
      ENNReal.ofReal ((t ^ 2)⁻¹) ^ (1 / q).toReal * eLpNorm g q volume := by
  have hmeas : Measurable (fun z : Plane => a + t • z) := by fun_prop
  change eLpNorm (g ∘ (fun z : Plane => a + t • z)) q volume = _
  rw [← eLpNorm_map_measure hg.aestronglyMeasurable hmeas.aemeasurable,
    map_affine a ht, eLpNorm_smul_measure_of_ne_top hq]
  rfl

private theorem affine_inner_lp {g : Plane → ℝ} (hg : Continuous g)
    {s : Set Plane} (hs : MeasurableSet s) (a : Plane) {t : ℝ} (ht : 0 < t)
    (hsub : ∀ z ∈ innerBall, a + t • z ∈ s)
    {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    eLpNorm (fun z : Plane => g (a + t • z)) q innerMeasure ≤
      ENNReal.ofReal ((t ^ 2)⁻¹) ^ (1 / q).toReal * eLpNorm g q (volume.restrict s) := by
  calc
    _ = eLpNorm (fun z : Plane => s.indicator g (a + t • z)) q innerMeasure := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane))
        (show MeasurableSet innerBall from isOpen_ball.measurableSet)] with z hz
      exact (indicator_of_mem (hsub z hz) g).symm
    _ ≤ eLpNorm (fun z : Plane => s.indicator g (a + t • z)) q volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = _ := by rw [affine_lp (hg.measurable.indicator hs) a ht hq, eLpNorm_indicator_eq_eLpNorm_restrict hs]

private theorem integral_norm_bound {μ : Measure Plane} [IsFiniteMeasure μ]
    {g : Plane → ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hg : AEStronglyMeasurable g μ) {B : ℝ≥0∞} (hB : B < ⊤)
    (hgB : eLpNorm g q μ ≤ B) :
    (∫ z, ‖g z‖ ∂μ) ≤ B.toReal * (μ.real univ) ^ (1 - 1 / q.toReal) := by
  rw [integral_norm_eq_lintegral_enorm hg, ← eLpNorm_one_eq_lintegral_enorm]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hg
  have hfin : μ univ ^ (1 - 1 / q.toReal) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by
      by_cases hqtop : q = ⊤
      · simp [hqtop]
      have hqr : 1 ≤ q.toReal := by exact_mod_cast ENNReal.toReal_mono hqtop hq
      exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < q.toReal)).mpr hqr)) (measure_ne_top μ univ)
  have hle : eLpNorm g 1 μ ≤ B * μ univ ^ (1 - 1 / q.toReal) := by
    simpa using h.trans (mul_le_mul' hgB le_rfl)
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, measureReal_def] using
    ENNReal.toReal_mono (ENNReal.mul_lt_top hB hfin).ne hle

private noncomputable def averagePath (f : Plane → ℝ) (x a : Plane) (r t : ℝ) : ℝ :=
  ∫ z, f (x + t • (a + r • z - x)) ∂innerMeasure

private theorem hasDerivAt_averagePath {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    (x a : Plane) (r t : ℝ) :
    HasDerivAt (averagePath f x a r)
      (∫ z, fderiv ℝ f (x + t • (a + r • z - x)) (a + r • z - x) ∂innerMeasure) t := by
  let F : ℝ → Plane → ℝ := fun v z => f (x + v • (a + r • z - x))
  let G : ℝ → Plane → ℝ := fun v z => fderiv ℝ f (x + v • (a + r • z - x)) (a + r • z - x)
  have hF (v : ℝ) : Continuous (F v) := by unfold F; fun_prop
  have hG : Continuous (Function.uncurry G) := by
    unfold G Function.uncurry
    exact (hf.continuous_fderiv (by norm_num) |>.comp (by fun_prop)).clm_apply (by fun_prop)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod
    (isCompact_closedBall (0 : Plane) (1 / 2))).exists_bound_of_continuousOn hG.continuousOn
  have hi : Integrable (F t) innerMeasure :=
    ((hF t).continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) (1 / 2))).mono_set
      ball_subset_closedBall
  have hder (v : ℝ) (z : Plane) : HasDerivAt (F · z) (G v z) v := by
    have hv : HasDerivAt (fun u : ℝ => x + u • (a + r • z - x)) (a + r • z - x) v := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id v).smul_const (a + r • z - x)).const_add x
    exact (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt v hv
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun v => (hF v).aestronglyMeasurable) hi
    (hG.comp (by fun_prop : Continuous fun z : Plane => (t, z))).aestronglyMeasurable
    ?_ (integrable_const C) (Eventually.of_forall fun z v _ => hder v z)).2
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane))
    (show MeasurableSet innerBall from isOpen_ball.measurableSet)] with z hz v hv
  exact hC (v, z) ⟨ball_subset_closedBall hv, ball_subset_closedBall hz⟩

private theorem pow_variation {F : ℝ → ℝ} (hF : Differentiable ℝ F)
    {C b : ℝ} (hb : 0 < b) (h : ∀ t ∈ Ioo (0 : ℝ) 1, ‖deriv F t‖ ≤ C * t ^ (b - 1)) :
    ‖F 1 - F 0‖ ≤ C / b := by
  let P : ℝ → ℝ := fun t => (C/b) * t^b
  have hP : Continuous P := continuous_const.mul (Real.continuous_rpow_const hb.le)
  have hPd (t : ℝ) (ht : 0 < t) : HasDerivAt P (C * t^(b-1)) t := by
    convert (Real.hasDerivAt_rpow_const (p := b) (Or.inl ht.ne')).const_mul (C/b) using 1 <;> first | rfl | (field_simp [hb.ne'])
  have hmono (sign : ℝ) (hs : sign = 1 ∨ sign = -1) :
      MonotoneOn (fun t => P t + sign * F t) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hP.add (continuous_const.mul hF.continuous)).continuousOn ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hPd t ht.1).add ((hF t).hasDerivAt.const_mul sign)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      change 0 ≤ deriv (P + fun t => sign * F t) t
      rw [((hPd t ht.1).add ((hF t).hasDerivAt.const_mul sign)).deriv]
      have H := h t ht
      rw [Real.norm_eq_abs, abs_le] at H
      rcases hs with rfl | rfl <;> linarith
  have h0 : P 0 = 0 := by simp [P, Real.zero_rpow hb.ne']
  have h1 : P 1 = C / b := by simp [P]
  have M₁ := hmono 1 (Or.inl rfl) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have M₂ := hmono (-1) (Or.inr rfl) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [h0, h1] at M₁ M₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private theorem averagePath_variation {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    {q : ℝ≥0∞} (hq : (2 : ℝ) < q.toReal) (hqtop : q ≠ ⊤)
    {R r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L) {x a : Plane}
    (hx : x ∈ closedBall 0 R)
    (ha : ∀ z ∈ innerBall, a + r • z ∈ closedBall 0 R)
    (hlen : ∀ z ∈ innerBall, ‖a + r • z - x‖ ≤ L)
    {B : ℝ≥0∞} (hB : B < ⊤)
    (hgB : eLpNorm (fun y => ‖fderiv ℝ f y‖) q (volume.restrict (closedBall 0 R)) ≤ B) :
    ‖averagePath f x a r 1 - averagePath f x a r 0‖ ≤
      (L * (r ^ (-(2 / q.toReal))) * B.toReal *
        (innerMeasure.real univ) ^ (1 - 1 / q.toReal)) / (1 - 2 / q.toReal) := by
  have hqpos : 0 < q.toReal := by linarith
  have hqone : 1 ≤ q := by
    have h : (1 : ℝ) ≤ q.toReal := by linarith
    exact (ENNReal.toReal_le_toReal (by simp) hqtop).mp (by simpa using h)
  have hb : 0 < 1 - 2 / q.toReal := sub_pos.mpr ((div_lt_one hqpos).mpr hq)
  refine pow_variation (fun t => (hasDerivAt_averagePath hf x a r t).differentiableAt) hb ?_
  intro t ht
  let shift := (1-t) • x + t • a
  let point (z : Plane) := x + t • (a + r • z - x)
  have heq (z : Plane) : point z = shift + (t*r) • z := by
    dsimp [point, shift]
    module
  have hsub (z : Plane) (hz : z ∈ innerBall) : shift + (t*r) • z ∈ closedBall 0 R := by
    rw [← heq]
    have hz' := (convex_closedBall (0 : Plane) R) hx (ha z hz)
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    convert hz' using 1 <;> dsimp [point] <;> module
  have htr : 0 < t*r := mul_pos ht.1 hr
  let g : Plane → ℝ := fun y => ‖fderiv ℝ f y‖
  have hg : Continuous g := (hf.continuous_fderiv (by norm_num)).norm
  let E : ℝ≥0∞ := ENNReal.ofReal (((t*r) ^ 2)⁻¹) ^ (1/q).toReal
  have hE : E < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hpt : eLpNorm (fun z => g (point z)) q innerMeasure ≤ E * B := by
    simp_rw [heq]
    exact (affine_inner_lp hg isClosed_closedBall.measurableSet shift htr hsub hqtop).trans
      (mul_le_mul' le_rfl hgB)
  have hgi := integral_norm_bound hqone
    (hg.comp (by dsimp [point]; fun_prop)).aestronglyMeasurable (ENNReal.mul_lt_top hE hB) hpt
  have hEreal : E.toReal = t ^ (-(2/q.toReal)) * r ^ (-(2/q.toReal)) := by
    dsimp [E]
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_div, ENNReal.toReal_one,
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_natCast_mul (by positivity), Real.mul_rpow ht.1.le hr.le]
    congr 2 <;> push_cast <;> ring
  have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hp : Continuous point := by dsimp [point]; fun_prop
  have hleg (z : Plane) : 0 ≤ g (point z) := norm_nonneg _
  have h₁ : Integrable (fun z => ‖fderiv ℝ f (point z) (a + r • z - x)‖) innerMeasure :=
    (((hf'.comp hp).clm_apply (by fun_prop)).norm.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Plane) (1/2))).mono_set ball_subset_closedBall
  have h₂ : Integrable (fun z => L * g (point z)) innerMeasure :=
    ((continuous_const.mul (hg.comp hp)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Plane) (1/2))).mono_set ball_subset_closedBall
  rw [(hasDerivAt_averagePath hf x a r t).deriv]
  calc
    _ ≤ ∫ z, ‖fderiv ℝ f (point z) (a + r • z - x)‖ ∂innerMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ z, L * g (point z) ∂innerMeasure := by
      apply integral_mono_ae h₁ h₂
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane))
        (show MeasurableSet innerBall from isOpen_ball.measurableSet)] with z hz
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [mul_comm L]; gcongr; exact hlen z hz)
    _ ≤ L * ((E * B).toReal * (innerMeasure.real univ) ^ (1 - 1 / q.toReal)) := by
      rw [integral_const_mul]
      have hh : ∀ z, ‖g (point z)‖ = g (point z) := fun z => Real.norm_of_nonneg (hleg z)
      change (∫ z, ‖g (point z)‖ ∂innerMeasure) ≤ _ at hgi
      simp_rw [hh] at hgi
      exact mul_le_mul_of_nonneg_left hgi hL
    _ = _ := by
      rw [ENNReal.toReal_mul, hEreal, show 1 - 2/q.toReal - 1 = -(2/q.toReal) by ring]
      ring

private theorem inner_mass_pos : 0 < innerMeasure.real univ := by
  rw [measureReal_def, innerMeasure, Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne'
    measure_ball_lt_top.ne

private theorem averagePath_zero (f : Plane → ℝ) (x a : Plane) (r : ℝ) :
    averagePath f x a r 0 = f x * innerMeasure.real univ := by
  simp [averagePath, mul_comm]

private theorem averagePath_one (f : Plane → ℝ) (x a : Plane) (r : ℝ) :
    averagePath f x a r 1 = ∫ z, f (a + r • z) ∂innerMeasure := by
  simp [averagePath, add_sub_cancel]

private theorem smooth_morrey_oscillation (q : ℝ≥0∞) (hq : (2 : ℝ) < q.toReal)
    (hqtop : q ≠ ⊤) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {R : ℝ}, 1/2 ≤ R → R ≤ 1 →
      ∀ {f : Plane → ℝ}, ContDiff ℝ 1 f →
      ∀ {B : ℝ≥0∞}, B < ⊤ →
        eLpNorm (fun y => ‖fderiv ℝ f y‖) q (volume.restrict (closedBall 0 R)) ≤ B →
        ∀ x ∈ closedBall (0 : Plane) R, ∀ y ∈ closedBall (0 : Plane) R,
          dist (f x) (f y) ≤ K * B.toReal * dist x y ^ (1 - 2 / q.toReal) := by
  let b : ℝ := 1 - 2 / q.toReal
  let m : ℝ := innerMeasure.real univ
  let J : ℝ := m ^ (1 - 1 / q.toReal)
  have hb : 0 < b := sub_pos.mpr ((div_lt_one (by linarith)).mpr hq)
  have hm : 0 < m := inner_mass_pos
  have hJ : 0 < J := Real.rpow_pos_of_pos hm _
  let K : ℝ := 8 * J / b / m / (4:ℝ)^b
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro R hR hR' f hf B hB hg x hx y hy
  by_cases hxy : x = y
  · rw [hxy, dist_self, dist_self]
    positivity
  have hx' : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
  have hy' : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
  let r : ℝ := dist x y / 4
  have hr : 0 < r := div_pos (dist_pos.mpr hxy) (by norm_num)
  have hdist : dist x y = 4*r := by dsimp [r]; ring
  have hr' : r ≤ 1 := by
    have h₂ := dist_triangle_right x y (0 : Plane)
    rw [dist_zero_right, dist_zero_right, hdist] at h₂
    linarith
  let a : Plane := (1-r) • x
  have hz' (z : Plane) (hz : z ∈ innerBall) : ‖z‖ ≤ 1/2 :=
    (mem_ball_zero_iff.mp hz).le
  have ha (z : Plane) (hz : z ∈ innerBall) : a + r • z ∈ closedBall 0 R :=
    (convex_closedBall (0 : Plane) R) hx
      (mem_closedBall_zero_iff.mpr ((hz' z hz).trans hR))
      (sub_nonneg.mpr hr') hr.le (sub_add_cancel 1 r)
  have hlenx (z : Plane) (hz : z ∈ innerBall) : ‖a + r • z - x‖ ≤ 2*r := by
    have heq : a + r • z - x = r • (z - x) := by dsimp [a]; module
    rw [heq, norm_smul, Real.norm_of_nonneg hr.le]
    calc
      _ ≤ r * (‖z‖ + ‖x‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr.le
      _ ≤ 2*r := by nlinarith [hz' z hz]
  have hleny (z : Plane) (hz : z ∈ innerBall) : ‖a + r • z - y‖ ≤ 6*r := by
    calc
      _ ≤ ‖a + r • z - x‖ + ‖x - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 6*r := by rw [← dist_eq_norm x y, hdist]; linarith [hlenx z hz]
  have hvx := averagePath_variation hf hq hqtop hr (by positivity : 0 ≤ 2*r) hx ha hlenx hB hg
  have hvy := averagePath_variation hf hq hqtop hr (by positivity : 0 ≤ 6*r) hy ha hleny hB hg
  rw [averagePath_zero, averagePath_one] at hvx hvy
  have hrpow : r * r ^ (-(2 / q.toReal)) = r ^ b := by
    calc
      _ = r ^ (1 : ℝ) * r ^ (-(2/q.toReal)) := by rw [Real.rpow_one]
      _ = r ^ b := by rw [← Real.rpow_add hr]; rfl
  have hnorm : ‖f x * m - f y * m‖ ≤ (8*r * r ^ (-(2/q.toReal)) * B.toReal * J) / b := by
    let I := ∫ z, f (a + r • z) ∂innerMeasure
    have h₁ : ‖I - f x * m‖ ≤ 2*r * r ^ (-(2/q.toReal)) * B.toReal * J / b := hvx
    have h₂ : ‖I - f y * m‖ ≤ 6*r * r ^ (-(2/q.toReal)) * B.toReal * J / b := hvy
    calc
      _ ≤ ‖f x * m - I‖ + ‖I - f y * m‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖I - f x * m‖ + ‖I - f y * m‖ := by rw [norm_sub_rev (f x * m) I]
      _ ≤ _ := (add_le_add h₁ h₂).trans_eq (by ring)
  have hh : dist (f x) (f y) * m ≤ (8*r * r ^ (-(2/q.toReal)) * B.toReal * J) / b := by
    rwa [← sub_mul, norm_mul, Real.norm_of_nonneg hm.le, ← dist_eq_norm] at hnorm
  apply le_of_mul_le_mul_right _ hm
  calc
    _ ≤ _ := hh
    _ = K * B.toReal * dist x y ^ (1 - 2/q.toReal) * m := by
      change _ = K * B.toReal * dist x y ^ b * m
      rw [mul_assoc 8 r, hrpow, hdist, Real.mul_rpow (by norm_num : 0 ≤ (4:ℝ)) hr.le]
      dsimp [K]
      have h4 : 0 < (4 : ℝ) ^ b := Real.rpow_pos_of_pos (by norm_num) _
      field_simp

private instance : IsFiniteMeasure diskMeasure := by
  exact isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

private noncomputable def basisVec (i : Fin 2) : Plane := EuclideanSpace.single i 1

private noncomputable def partialAt (i : Fin 2) (f : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ f x (basisVec i)

private theorem partial_smooth {f : Plane → ℝ} (h : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (partialAt i f) :=
  (h.contDiff_fderiv_apply (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem partial_compact {f : Plane → ℝ} (h : HasCompactSupport f) (i : Fin 2) :
    HasCompactSupport (partialAt i f) :=
  h.fderiv_apply ℝ _

private theorem weak_of_smooth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    IsWeakPartial i f (partialAt i f) := by
  intro φ hφ hc hsub
  change (∫ x in unitDisk, f x * partialAt i φ x) =
    -(∫ x in unitDisk, partialAt i f x * φ x)
  have h₁ : tsupport (partialAt i φ) ⊆ unitDisk :=
    (tsupport_fderiv_apply_subset ℝ (basisVec i)).trans hsub
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (notMem_subset h₁ hx))),
    setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (notMem_subset hsub hx)))]
  have hfd : Continuous (partialAt i f) := (partial_smooth hf i).continuous
  have hφd : Continuous (partialAt i φ) := (partial_smooth hφ i).continuous
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hfd.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hf.continuous.mul hφd).integrable_of_hasCompactSupport (partial_compact hc i).mul_left)
    ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)

private noncomputable def smoothData (f : Plane → ℝ) : SecondOrderData :=
  { value := f
    firstPartial := fun i => partialAt i f
    secondPartial := fun i j => partialAt j (partialAt i f) }

private theorem smooth_memW2 (p : ℝ≥0∞) {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemW2 p (smoothData f) := by
  have H {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
      MemLp g p diskMeasure :=
    (hg.continuous.memLp_of_hasCompactSupport hgc).mono_measure Measure.restrict_le_self
  exact ⟨⟨H hf hc, fun i =>
    ⟨H (partial_smooth hf i) (partial_compact hc i), weak_of_smooth hf i⟩⟩,
    fun i j => ⟨H (partial_smooth (partial_smooth hf i) j) (partial_compact (partial_compact hc i) j),
      weak_of_smooth (partial_smooth hf i) j⟩⟩

-- At exponent two, rescaling preserves the Hessian bound and separates the gradients.
private noncomputable def cutoff : ContDiffBump (0 : Plane) :=
  ⟨1/2, 1, by norm_num, by norm_num⟩

private noncomputable def seed (x : Plane) : ℝ :=
  cutoff x * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x

private theorem seed_smooth : ContDiff ℝ ∞ seed :=
  cutoff.contDiff.mul (ContinuousLinearMap.contDiff _)

private theorem seed_support : tsupport seed ⊆ closedBall (0 : Plane) 1 :=
  tsupport_mul_subset_left.trans (cutoff.tsupport_eq.le)

private theorem seed_compact : HasCompactSupport seed :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) seed_support

private noncomputable def radius (n : ℕ) : ℝ := (1/4)^(n+1)

private theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private theorem radius_le (n : ℕ) : radius n ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem radius_lt_one (n : ℕ) : radius n < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

private theorem radius_step {n m : ℕ} (hnm : n < m) : radius m ≤ radius n / 4 := by
  have H := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    (show n + 1 + 1 ≤ m + 1 by omega)
  change (1/4 : ℝ) ^ (m+1) ≤ (1/4 : ℝ) ^ (n+1) / 4
  exact H.trans_eq (by rw [pow_succ (1 / 4 : ℝ) (n+1)]; simp [div_eq_mul_inv])

private noncomputable def bumpSeq (n : ℕ) (x : Plane) : ℝ :=
  radius n * seed ((radius n)⁻¹ • x)

private theorem bump_smooth (n : ℕ) : ContDiff ℝ ∞ (bumpSeq n) := by
  unfold bumpSeq
  exact contDiff_const.mul (seed_smooth.comp (by fun_prop))

private theorem bump_support (n : ℕ) : tsupport (bumpSeq n) ⊆ closedBall (0 : Plane) (radius n) := by
  refine closure_minimal ?_ isClosed_closedBall
  intro x hx
  apply mem_closedBall_zero_iff.mpr
  by_contra! H
  have hx' : (radius n)⁻¹ • x ∉ tsupport seed := by
    intro ht
    have hh := mem_closedBall_zero_iff.mp (seed_support ht)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (radius_pos n).le)] at hh
    have := (inv_mul_le_iff₀ (radius_pos n)).mp hh
    linarith
  exact hx (by simp [bumpSeq, image_eq_zero_of_notMem_tsupport hx'])

private theorem bump_compact (n : ℕ) : HasCompactSupport (bumpSeq n) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (bump_support n)

private theorem partial_scale {f : Plane → ℝ} (hf : Differentiable ℝ f)
    (c s : ℝ) (i : Fin 2) (x : Plane) :
    partialAt i (fun z => c * f (s • z)) x = (c*s) * partialAt i f (s • x) := by
  have hs : HasFDerivAt (fun z : Plane => s • z) (s • ContinuousLinearMap.id ℝ Plane) x :=
    (s • ContinuousLinearMap.id ℝ Plane).hasFDerivAt
  have hd := ((hf (s • x)).hasFDerivAt.comp x hs).const_mul c
  change fderiv ℝ (fun z => c * f (s • z)) x (basisVec i) = _
  rw [show fderiv ℝ (fun z => c * f (s • z)) x = _ from hd.fderiv]
  simp [partialAt, smul_eq_mul, mul_assoc]

private theorem bump_partial (n : ℕ) (i : Fin 2) (x : Plane) :
    partialAt i (bumpSeq n) x = partialAt i seed ((radius n)⁻¹ • x) := by
  unfold bumpSeq
  rw [partial_scale (seed_smooth.differentiable (by simp)), mul_inv_cancel₀ (radius_pos n).ne', one_mul]

private theorem bump_partial₂ (n : ℕ) (i j : Fin 2) (x : Plane) :
    partialAt j (partialAt i (bumpSeq n)) x =
      (radius n)⁻¹ * partialAt j (partialAt i seed) ((radius n)⁻¹ • x) := by
  rw [funext (bump_partial n i)]
  simpa using partial_scale ((partial_smooth seed_smooth i).differentiable (by simp)) 1
    (radius n)⁻¹ j x

private theorem lp2_scaled {f : Plane → ℝ} (hf : Measurable f)
    {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x : Plane => f (r⁻¹ • x)) 2 volume =
      ENNReal.ofReal r * eLpNorm f 2 volume := by
  have H := affine_lp hf 0 (inv_pos.mpr hr) (q := 2) (by simp)
  simp only [zero_add, inv_pow, inv_inv, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat] at H
  rwa [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg r) (by norm_num),
    ← Real.rpow_natCast_mul hr.le, Nat.cast_ofNat, show (2:ℝ) * (1/2) = 1 by norm_num,
    Real.rpow_one] at H

private theorem enorm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖r‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Real.norm_of_nonneg hr]

private theorem bump_lp2 (n : ℕ) :
    w2Norm 2 (smoothData (bumpSeq n)) ≤
      eLpNorm seed 2 volume + (∑ i, eLpNorm (partialAt i seed) 2 volume) +
      ∑ i, ∑ j, eLpNorm (partialAt j (partialAt i seed)) 2 volume := by
  have hr := radius_pos n
  have hrad : ENNReal.ofReal (radius n) ≤ 1 := by
    exact ENNReal.ofReal_le_one.mpr (radius_le n)
  have hradinv : ENNReal.ofReal (radius n)⁻¹ * ENNReal.ofReal (radius n) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]
  have hi (i : Fin 2) :
      eLpNorm (partialAt i (bumpSeq n)) 2 volume ≤ eLpNorm (partialAt i seed) 2 volume := by
    rw [funext (bump_partial n i)]
    rw [lp2_scaled (partial_smooth seed_smooth i).continuous.measurable hr]
    exact mul_le_of_le_one_left' hrad
  have hij (i j : Fin 2) :
      eLpNorm (partialAt j (partialAt i (bumpSeq n))) 2 volume ≤
        eLpNorm (partialAt j (partialAt i seed)) 2 volume := by
    rw [funext (bump_partial₂ n i j)]
    change eLpNorm ((radius n)⁻¹ • (fun x => partialAt j (partialAt i seed) ((radius n)⁻¹ • x)))
      2 volume ≤ _
    rw [eLpNorm_const_smul, lp2_scaled (partial_smooth (partial_smooth seed_smooth i) j).continuous.measurable hr,
      enorm_ofReal_of_nonneg (by positivity), ← mul_assoc, hradinv, one_mul]
  have h₀ : eLpNorm (bumpSeq n) 2 volume ≤ eLpNorm seed 2 volume := by
    change eLpNorm (radius n • (fun x => seed ((radius n)⁻¹ • x))) 2 volume ≤ _
    rw [eLpNorm_const_smul, lp2_scaled seed_smooth.continuous.measurable hr, enorm_ofReal_of_nonneg hr.le]
    exact (mul_le_of_le_one_left' hrad).trans (mul_le_of_le_one_left' hrad)
  have H (f : Plane → ℝ) : eLpNorm f 2 diskMeasure ≤ eLpNorm f 2 volume :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  unfold w2Norm
  change eLpNorm (bumpSeq n) 2 diskMeasure + (∑ i, eLpNorm (partialAt i (bumpSeq n)) 2 diskMeasure) +
    ∑ i, ∑ j, eLpNorm (partialAt j (partialAt i (bumpSeq n))) 2 diskMeasure ≤ _
  exact add_le_add
    (add_le_add ((H _).trans h₀)
      (Finset.sum_le_sum fun i _ => (H _).trans (hi i)))
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (H _).trans (hij i j))

private theorem w2Norm_compare {p q : ℝ≥0∞} (hpq : p ≤ q) {u : SecondOrderData} (hu : MemW2 q u) :
    w2Norm p u ≤ w2Norm q u * diskMeasure univ ^ (1/p.toReal - 1/q.toReal) := by
  simp only [w2Norm, add_mul, Finset.sum_mul]
  exact add_le_add (add_le_add (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hu.1.1.1)
      (Finset.sum_le_sum fun i _ => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (hu.1.2 i).1.1))
    (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (hu.2 i j).1.1)

private theorem seed_grad_one {x : Plane} (hx : x ∈ ball (0 : Plane) (1/2)) :
    partialAt 0 seed x = 1 := by
  have heq : seed =ᶠ[𝓝 x] EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
    filter_upwards [cutoff.eventuallyEq_one_of_mem_ball (show x ∈ ball 0 cutoff.rIn from hx)] with y hy
    simp [seed, show cutoff y = 1 from hy]
  unfold partialAt
  rw [heq.fderiv_eq, ContinuousLinearMap.fderiv]
  change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1
  simp [PiLp.single_apply]

private theorem bump_grad_sep {n m : ℕ} (hnm : n < m) :
    ∃ x ∈ unitDisk, partialAt 0 (bumpSeq n) x - partialAt 0 (bumpSeq m) x = 1 := by
  let x : Plane := (radius n / 3) • basisVec 0
  have hp := radius_pos n
  have hbn : ‖basisVec 0‖ = 1 := by simp [basisVec, EuclideanSpace.norm_single]
  have hnx : ‖x‖ = radius n / 3 := by
    dsimp [x]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hbn, mul_one]
  refine ⟨x, mem_ball_zero_iff.mpr (by rw [hnx]; linarith [radius_le n]), ?_⟩
  have hn : ((radius n)⁻¹ • x) ∈ ball (0 : Plane) (1/2) := by
    apply mem_ball_zero_iff.mpr
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), hnx]
    field_simp
    linarith
  have hm : x ∉ tsupport (bumpSeq m) := by
    intro hx
    have h := mem_closedBall_zero_iff.mp (bump_support m hx)
    rw [hnx] at h
    linarith [radius_step hnm]
  rw [bump_partial, seed_grad_one hn, partialAt, fderiv_of_notMem_tsupport _ hm]
  simp

private theorem point_le_essSup {f : Plane → ℝ} (hf : Continuous f) {x : Plane}
    (hx : x ∈ unitDisk) (hfx : f x = 1) :
    1 ≤ eLpNorm f ⊤ diskMeasure := by
  by_contra! ht
  let E := eLpNorm f ⊤ diskMeasure
  have hfin : E ≠ ⊤ := (ht.trans (by simp)).ne
  have hlt : E.toReal < 1 := by
    simpa [E] using (ENNReal.toReal_lt_toReal hfin (by simp)).mpr ht
  have hae : ∀ᵐ z ∂diskMeasure, ‖f z‖ ≤ E.toReal := by
    filter_upwards [ae_le_eLpNormEssSup (μ := diskMeasure) (f := f)] with z hz
    rw [← ofReal_norm] at hz
    simpa using ENNReal.toReal_mono hfin hz
  have hzero : (fun z => max 0 (‖f z‖ - E.toReal)) =ᵐ[diskMeasure] (fun _ => 0) := by
    filter_upwards [hae] with z hz
    exact max_eq_left (sub_nonpos.mpr hz)
  have eqAt := Measure.eqOn_open_of_ae_eq
    (μ := (volume : Measure Plane)) hzero (show IsOpen unitDisk from isOpen_ball)
    (continuous_const.max (hf.norm.sub continuous_const)).continuousOn continuousOn_const hx
  change max 0 (‖f x‖ - E.toReal) = 0 at eqAt
  rw [hfx, norm_one, max_eq_right (by linarith)] at eqAt
  linarith

private theorem negative_embedding {p : ℝ≥0∞} (hp : 1 ≤ p) (hp₂ : p ≤ 2) :
    ¬ HasCompactSobolevEmbedding p := by
  intro H
  let u (n : ℕ) := smoothData (bumpSeq n)
  have hu (q : ℝ≥0∞) (n : ℕ) : MemW2 q (u n) := smooth_memW2 q (bump_smooth n) (bump_compact n)
  let C := eLpNorm seed 2 volume + (∑ i, eLpNorm (partialAt i seed) 2 volume) +
      ∑ i, ∑ j, eLpNorm (partialAt j (partialAt i seed)) 2 volume
  have hMem {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
      eLpNorm f 2 volume < ⊤ := (hf.continuous.memLp_of_hasCompactSupport hc).2
  have hC : C < ⊤ := by
    dsimp only [C]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hMem seed_smooth seed_compact,
      ENNReal.sum_lt_top.mpr fun i _ => hMem (partial_smooth seed_smooth i)
        (partial_compact seed_compact i)⟩,
      ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j _ =>
        hMem (partial_smooth (partial_smooth seed_smooth i) j)
          (partial_compact (partial_compact seed_compact i) j)⟩
  let D := diskMeasure univ ^ (1/p.toReal - 1/(2:ℝ≥0∞).toReal)
  have hD : D < ⊤ := by
    have hp' : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono (ne_of_lt (hp₂.trans_lt (by simp))) hp
    have hp₂' : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by simp) hp₂
    exact ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith)
      (show p.toReal ≤ (2:ℝ≥0∞).toReal by simpa using hp₂'))) (measure_ne_top _ _)
  obtain ⟨v, s, hv, hs, hconv⟩ := H.2 u (hu p)
    ⟨C*D, ENNReal.mul_lt_top hC hD,
      fun n => (w2Norm_compare hp₂ (hu 2 n)).trans (mul_le_mul' (bump_lp2 n) le_rfl)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hconv.eventually_lt_const (by norm_num : (0 : ℝ≥0∞) < 1/2))
  have hN₁ := hN N le_rfl
  have hN₂ := hN (N+1) (Nat.le_succ N)
  let a := partialAt 0 (bumpSeq (s N))
  let b := partialAt 0 (bumpSeq (s (N+1)))
  let c := v.firstPartial 0
  have h₁ : eLpNorm (a-c) ⊤ diskMeasure < 1/2 := by
    apply lt_of_le_of_lt _ hN₁
    exact (Finset.single_le_sum (f := fun i => eLpNorm
      (fun x => (u (s N)).firstPartial i x - v.firstPartial i x) ⊤ diskMeasure)
      (fun _ _ => zero_le) (Finset.mem_univ 0)).trans le_add_self
  have h₂ : eLpNorm (b-c) ⊤ diskMeasure < 1/2 := by
    apply lt_of_le_of_lt _ hN₂
    exact (Finset.single_le_sum (f := fun i => eLpNorm
      (fun x => (u (s (N+1))).firstPartial i x - v.firstPartial i x) ⊤ diskMeasure)
      (fun _ _ => zero_le) (Finset.mem_univ 0)).trans le_add_self
  have ha : Continuous a := (partial_smooth (bump_smooth _) 0).continuous
  have hb : Continuous b := (partial_smooth (bump_smooth _) 0).continuous
  have hc : AEStronglyMeasurable c diskMeasure := (hv.2 0).1.1
  obtain ⟨x, hx, hx'⟩ := bump_grad_sep (hs (Nat.lt_succ_self N))
  have hlower := point_le_essSup (ha.sub hb) hx hx'
  have hupper : eLpNorm (a-b) ⊤ diskMeasure ≤ eLpNorm (a-c) ⊤ diskMeasure + eLpNorm (b-c) ⊤ diskMeasure := by
    rw [show a - b = (a-c)-(b-c) by abel]
    exact eLpNorm_sub_le (ha.aestronglyMeasurable.sub hc) (hb.aestronglyMeasurable.sub hc) (by simp)
  have hadd : eLpNorm (a-c) ⊤ diskMeasure + eLpNorm (b-c) ⊤ diskMeasure < (1/2 : ℝ≥0∞) + 1/2 :=
    ENNReal.add_lt_add h₁ h₂
  have half_add_half : (1/2 : ℝ≥0∞) + 1/2 = 1 := ENNReal.add_halves _
  exact (not_lt_of_ge hlower) (hupper.trans_lt (half_add_half ▸ hadd))

private abbrev ClosedDisk := ↥(closedBall (0 : Plane) 1)

private instance : CompactSpace ClosedDisk :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

private noncomputable def extendDisk (F : ClosedDisk → ℝ) : Plane → ℝ :=
  Function.extend Subtype.val F (fun _ => 0)

private theorem extendDisk_apply (F : ClosedDisk → ℝ) (x : ClosedDisk) :
    extendDisk F x = F x :=
  Subtype.val_injective.extend_apply _ _ _

private theorem extendDisk_memLp {F : ClosedDisk → ℝ} (hF : Continuous F) {C : ℝ}
    (hbound : ∀ x, ‖F x‖ ≤ C) : MemLp (extendDisk F) ⊤ diskMeasure := by
  have hem : MeasurableEmbedding (Subtype.val : ClosedDisk → Plane) :=
    MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  apply memLp_top_of_bound (hem.measurable_extend hF.measurable measurable_const).aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) isOpen_ball.measurableSet] with x hx
  change ‖extendDisk F (⟨x, ball_subset_closedBall hx⟩ : ClosedDisk)‖ ≤ C
  rw [extendDisk_apply]
  exact hbound _

-- Mollification transfers the smooth estimate to the weak derivatives on interior disks.
private noncomputable def kernel (φ : ContDiffBump (0 : Plane)) : Plane → ℝ :=
  φ.normed volume

private noncomputable def mollify (φ : ContDiffBump (0 : Plane)) (f : Plane → ℝ) : Plane → ℝ :=
  kernel φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

private theorem mollify_smooth (φ : ContDiffBump (0 : Plane)) {f : Plane → ℝ}
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (mollify φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf

private theorem mollify_eval (φ : ContDiffBump (0 : Plane)) (f : Plane → ℝ) (x : Plane) :
    mollify φ f x = ∫ y, kernel φ (x-y) * f y := by
  rw [mollify, convolution_eq_swap]
  rfl

private theorem mollify_partial_eval (φ : ContDiffBump (0 : Plane)) {f : Plane → ℝ}
    (hf : LocallyIntegrable f volume) (i : Fin 2) (x : Plane) :
    partialAt i (mollify φ f) x = ∫ y, partialAt i (kernel φ) (x-y) * f y := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hk : ContDiff ℝ 1 (kernel φ) := φ.contDiff_normed
  have hkc : HasCompactSupport (kernel φ) := φ.hasCompactSupport_normed
  unfold partialAt mollify
  change fderiv ℝ (kernel φ ⋆[L, volume] f) x (basisVec i) = _
  rw [← convolution_flip, (hkc.hasFDerivAt_convolution_right L.flip hf hk x).fderiv,
    convolution_precompR_apply L.flip hf (hkc.fderiv ℝ) (hk.continuous_fderiv one_ne_zero),
    convolution_def]
  rfl

private theorem partial_reflect {k : Plane → ℝ} (hk : Differentiable ℝ k)
    (i : Fin 2) (x y : Plane) :
    partialAt i (fun z => k (x-z)) y = -partialAt i k (x-y) := by
  have hxy : HasFDerivAt (fun z : Plane => x-z) (-ContinuousLinearMap.id ℝ Plane) y := by
    simpa using (hasFDerivAt_id y).const_sub x
  unfold partialAt
  have hd : HasFDerivAt (fun z => k (x-z)) _ y := (hk (x-y)).hasFDerivAt.comp y hxy
  rw [hd.fderiv]
  simp

private theorem mollify_weak (φ : ContDiffBump (0 : Plane)) {f g : Plane → ℝ}
    (i : Fin 2) (hweak : IsWeakPartial i f g)
    (hf : LocallyIntegrable (unitDisk.indicator f) volume) {x : Plane}
    (hx : ‖x‖ + φ.rOut < 1) :
    partialAt i (mollify φ (unitDisk.indicator f)) x =
      mollify φ (unitDisk.indicator g) x := by
  let test : Plane → ℝ := fun y => kernel φ (x-y)
  have hk : ContDiff ℝ ∞ (kernel φ) := φ.contDiff_normed
  have hsmooth : ContDiff ℝ ∞ (fun y : Plane => x-y) := contDiff_const.sub contDiff_id
  have ht : ContDiff ℝ ∞ test := hk.comp hsmooth
  have hsupport : tsupport test ⊆ closedBall x φ.rOut := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hy' : x-y ∈ Function.support (kernel φ) := hy
    change x-y ∈ Function.support (φ.normed volume) at hy'
    rw [φ.support_normed_eq] at hy'
    rw [mem_ball_zero_iff, ← dist_eq_norm] at hy'
    exact mem_closedBall.mpr (by rw [dist_comm]; exact hy'.le)
  have htc : HasCompactSupport test :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsupport
  have hsub : tsupport test ⊆ unitDisk := by
    intro y hy
    have hy' := mem_closedBall.mp (hsupport hy)
    have htri := dist_triangle y x (0 : Plane)
    rw [dist_zero_right, dist_zero_right] at htri
    have hsum : dist y x + ‖x‖ < 1 := by linarith
    exact mem_ball_zero_iff.mpr (htri.trans_lt hsum)
  have h := hweak test ht htc hsub
  change (∫ y, f y * partialAt i test y ∂diskMeasure) = -(∫ y, g y * test y ∂diskMeasure) at h
  simp_rw [show ∀ y, partialAt i test y = -partialAt i (kernel φ) (x-y) from
    partial_reflect (hk.differentiable (by simp)) i x, mul_neg, integral_neg, neg_inj] at h
  have hs : MeasurableSet unitDisk := isOpen_ball.measurableSet
  rw [mollify_partial_eval φ hf, mollify_eval]
  let dtest (y : Plane) := partialAt i (kernel φ) (x-y)
  change (∫ y, dtest y * unitDisk.indicator f y) = ∫ y, test y * unitDisk.indicator g y
  rw [show (fun y => dtest y * unitDisk.indicator f y) =
    unitDisk.indicator (fun y => dtest y * f y) from
    funext (fun y => (Set.indicator_mul_right (i := y) unitDisk dtest f).symm),
    show (fun y => test y * unitDisk.indicator g y) =
    unitDisk.indicator (fun y => test y * g y) from
    funext (fun y => (Set.indicator_mul_right (i := y) unitDisk test g).symm),
    integral_indicator hs, integral_indicator hs]
  change (∫ y, dtest y * f y ∂diskMeasure) = (∫ y, test y * g y ∂diskMeasure)
  simpa only [dtest, mul_comm] using h

private theorem fderiv_bound_partials (f : Plane → ℝ) (x : Plane) :
    ‖fderiv ℝ f x‖ ≤ ∑ i, ‖partialAt i f x‖ := by
  let D := fderiv ℝ f x
  apply D.opNorm_le_bound (by positivity)
  intro v
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hv : ∑ i, v i • basisVec i = v := by
    simpa [b, basisVec, EuclideanSpace.basisFun_apply] using b.sum_repr v
  calc
    ‖D v‖ = ‖∑ i, v i • D (basisVec i)‖ := by
      have H := congrArg D hv.symm
      simpa only [map_sum, map_smul] using congrArg norm H
    _ ≤ ∑ i, ‖v i • D (basisVec i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖v‖ * ‖partialAt i f x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]


private theorem mollify_lp_measurable (φ : ContDiffBump (0 : Plane)) {f : Plane → ℝ}
    (hf : Measurable f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    eLpNorm (mollify φ f) p volume ≤ eLpNorm f p volume := by
  let ρ (y : Plane) := ENNReal.ofReal (kernel φ y)
  let μ := (volume : Measure Plane).withDensity ρ
  have hk : Continuous (kernel φ) := φ.continuous_normed
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp hk.measurable
  have inst : IsProbabilityMeasure μ := by
    constructor
    change volume.withDensity ρ univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have H := ofReal_integral_eq_lintegral_ofReal (φ.integrable_normed (μ := volume))
      (Eventually.of_forall φ.nonneg_normed)
    rw [φ.integral_normed, ENNReal.ofReal_one] at H
    exact H.symm
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpReal := ENNReal.toReal_pos hp₀ hp'
  have hpInv : 0 ≤ 1 / p.toReal := by positivity
  have hPow {a b : ℝ≥0∞} (h : a ≤ b ^ (1 / p.toReal)) : a ^ p.toReal ≤ b := by
    have H := ENNReal.rpow_le_rpow h hpReal.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpReal.ne', ENNReal.rpow_one] at H
  have hpoint (x : Plane) : ‖mollify φ f x‖ₑ ^ p.toReal ≤
      ∫⁻ y, ‖f (x-y)‖ₑ ^ p.toReal ∂μ := by
    have heq : mollify φ f x = ∫ y, f (x-y) ∂μ := by
      rw [show μ = volume.withDensity ρ from rfl,
        integral_withDensity_eq_integral_toReal_smul hρ (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        dsimp [ρ]
        rw [ENNReal.toReal_ofReal (show 0 ≤ kernel φ y from φ.nonneg_normed y)]
    rw [heq]
    apply hPow
    apply (enorm_integral_le_lintegral_enorm _).trans
    rw [← eLpNorm_one_eq_lintegral_enorm, ← eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp']
    exact eLpNorm_le_eLpNorm_of_exponent_le hp (hf.comp (by fun_prop)).aestronglyMeasurable
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp']
  apply ENNReal.rpow_le_rpow _ hpInv
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖f (x-y)‖ₑ ^ p.toReal ∂μ := lintegral_mono hpoint
    _ = ∫⁻ y, ∫⁻ x, ‖f (x-y)‖ₑ ^ p.toReal ∂volume ∂μ := by
      apply lintegral_lintegral_swap
      exact ((hf.comp (measurable_fst.sub measurable_snd)).enorm.pow_const _).aemeasurable
    _ = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂volume := by
      have htranslate (y : Plane) : (∫⁻ x, ‖f (x-y)‖ₑ ^ p.toReal ∂volume) =
          ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂volume := by
        let G := fun x => ‖f x‖ₑ ^ p.toReal
        simpa only [sub_eq_add_neg] using lintegral_add_right_eq_self (μ := (volume : Measure Plane)) G (-y)
      simp_rw [htranslate, lintegral_const, measure_univ, mul_one]

private theorem mollify_lp (φ : ContDiffBump (0 : Plane)) {f : Plane → ℝ}
    (hf : AEStronglyMeasurable f volume) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    eLpNorm (mollify φ f) p volume ≤ eLpNorm f p volume := by
  let a := hf.mk f
  have hea : mollify φ f = mollify φ a := by
    funext x
    simp only [mollify_eval]
    apply integral_congr_ae
    filter_upwards [hf.ae_eq_mk] with y hy
    rw [hy]
  rw [hea, eLpNorm_congr_ae hf.ae_eq_mk]
  exact mollify_lp_measurable φ hf.measurable_mk hp hp'

private theorem disk_indicator_integrable {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Plane → ℝ}
    (hf : MemLp f p diskMeasure) : Integrable (unitDisk.indicator f) volume :=
  memLp_one_iff_integrable.mp
    ((memLp_indicator_iff_restrict (show MeasurableSet unitDisk from isOpen_ball.measurableSet)).mpr
      (hf.mono_exponent hp))

private theorem mollify_disk_bound (φ : ContDiffBump (0 : Plane))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : Plane → ℝ}
    (hf : MemLp f p diskMeasure) :
    eLpNorm (mollify φ (unitDisk.indicator f)) p volume ≤ eLpNorm f p diskMeasure := by
  have hs : MeasurableSet unitDisk := isOpen_ball.measurableSet
  have hf' := (memLp_indicator_iff_restrict hs).mpr hf
  exact (mollify_lp φ hf'.1 hp hpt).trans_eq (eLpNorm_indicator_eq_eLpNorm_restrict hs)

private theorem mollify_gradient_bound (φ : ContDiffBump (0 : Plane))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : Plane → ℝ} {g : Fin 2 → Plane → ℝ}
    (hf : MemLp f p diskMeasure) (hg : ∀ i, MemLp (g i) p diskMeasure)
    (hw : ∀ i, IsWeakPartial i f (g i)) {C : ℝ≥0}
    (hC : ∀ i, eLpNorm (g i) p diskMeasure ≤ C) {R : ℝ} (hR : R + φ.rOut < 1) :
    eLpNorm (fun x => ‖fderiv ℝ (mollify φ (unitDisk.indicator f)) x‖)
        p (volume.restrict (closedBall 0 R)) ≤ ((C + C : ℝ≥0) : ℝ≥0∞) := by
  let μ := (volume : Measure Plane).restrict (closedBall 0 R)
  let a (i : Fin 2) := mollify φ (unitDisk.indicator (g i))
  have hfi := (disk_indicator_integrable hp hf).locallyIntegrable
  have ha (i : Fin 2) : Continuous (a i) :=
    (mollify_smooth φ (disk_indicator_integrable hp (hg i)).locallyIntegrable).continuous
  have hpa (i : Fin 2) : eLpNorm (a i) p μ ≤ C :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((mollify_disk_bound φ hp hpt (hg i)).trans (hC i))
  calc
    _ ≤ eLpNorm (fun x => ‖a 0 x‖ + ‖a 1 x‖) p μ := by
      apply eLpNorm_mono_ae_real
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane))
        (show MeasurableSet (closedBall (0 : Plane) R) from isClosed_closedBall.measurableSet)] with x hx
      have hp := (mem_closedBall_zero_iff.mp hx)
      have h := fderiv_bound_partials (mollify φ (unitDisk.indicator f)) x
      rw [Fin.sum_univ_two, mollify_weak φ 0 (hw 0) hfi (by linarith),
        mollify_weak φ 1 (hw 1) hfi (by linarith)] at h
      simpa only [norm_norm, a] using h
    _ ≤ _ := by
      have h := eLpNorm_add_le (p := p) ((ha 0).norm.aestronglyMeasurable (μ := μ))
        ((ha 1).norm.aestronglyMeasurable (μ := μ)) hp
      simp only [eLpNorm_norm] at h
      exact h.trans (by simpa only [ENNReal.coe_add] using add_le_add (hpa 0) (hpa 1))

private theorem sup_from_morrey {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Plane → ℝ} (hf : Continuous f)
    {R : ℝ} (hR : 1/2 ≤ R) (hR' : R ≤ 1) {C : ℝ≥0}
    (hC : eLpNorm f p volume ≤ C) {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (hmod : ∀ x ∈ closedBall (0 : Plane) R, ∀ y ∈ closedBall (0 : Plane) R,
      dist (f x) (f y) ≤ A * dist x y ^ b) :
    ∀ x ∈ closedBall (0 : Plane) R,
      ‖f x‖ ≤ (C : ℝ) * (innerMeasure.real univ) ^ (1 - 1/p.toReal) /
        innerMeasure.real univ + A * 2 ^ b := by
  intro x hx
  let m := innerMeasure.real univ
  have hm : 0 < m := inner_mass_pos
  have hball : innerBall ⊆ closedBall (0 : Plane) R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hR)
  have hpt : ∀ᵐ y ∂innerMeasure, ‖f x‖ ≤ ‖f y‖ + A * 2 ^ b := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane))
      (show MeasurableSet innerBall from isOpen_ball.measurableSet)] with y hy
    have hyR := hball hy
    have hxy : dist x y ≤ 2 := by
      have ht := dist_triangle_right x y (0 : Plane)
      rw [dist_zero_right, dist_zero_right] at ht
      linarith [mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hyR]
    have hnorm := norm_le_norm_sub_add (f x) (f y)
    rw [← dist_eq_norm] at hnorm
    have H := (hmod x hx y hyR).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hxy hb.le) hA)
    linarith
  have hfint : Integrable f innerMeasure := by
    exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) R)).mono_set hball
  have hi := integral_mono_ae (integrable_const (‖f x‖))
    (hfint.norm.add (integrable_const (A * 2 ^ b))) hpt
  simp only [Pi.add_apply] at hi
  rw [integral_add hfint.norm (integrable_const (A * 2 ^ b)),
    integral_const, integral_const] at hi
  have hnorm := integral_norm_bound (μ := innerMeasure) hp hf.aestronglyMeasurable
    (ENNReal.coe_lt_top (r := C)) ((eLpNorm_mono_measure f Measure.restrict_le_self).trans hC)
  apply le_of_mul_le_mul_left _ hm
  change m * ‖f x‖ ≤ _
  have hi' : m * ‖f x‖ ≤ (∫ y, ‖f y‖ ∂innerMeasure) + m * (A * 2 ^ b) := hi
  have hdiv : m * ((C : ℝ) * m ^ (1 - 1 / p.toReal) / m) =
      (C : ℝ) * m ^ (1 - 1 / p.toReal) := by field_simp
  rw [mul_add, hdiv]
  exact hi'.trans (add_le_add_left hnorm _)

private noncomputable def mollifier (n : ℕ) : ContDiffBump (0 : Plane) :=
  ⟨radius n / 2, radius n, div_pos (radius_pos n) (by norm_num), by linarith [radius_pos n]⟩

private theorem mollifier_tendsto : Tendsto (fun n => (mollifier n).rOut) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (1/4 : ℝ) ^ (n+1)) atTop (𝓝 0)
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

private theorem tendsto_mollify_disk {f : Plane → ℝ}
    (hf : LocallyIntegrable (unitDisk.indicator f) volume) :
    ∀ᵐ x ∂(volume : Measure Plane),
      Tendsto (fun n => mollify (mollifier n) (unitDisk.indicator f) x) atTop
        (𝓝 (unitDisk.indicator f x)) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable mollifier_tendsto
    (Eventually.of_forall fun n => by change radius n ≤ (2:ℝ) * (radius n / 2); linarith) hf

private theorem dense_in_closedDisk {T : Set Plane} (hT : Dense T) :
    Dense {x : ClosedDisk | x.val ∈ unitDisk ∧ x.val ∈ T} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hxc : x.val ∈ closure unitDisk := by
    change x.val ∈ closure (ball (0 : Plane) 1)
    rw [closure_ball _ (by norm_num)]
    exact x.property
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hxc ε hε
  have hD : IsOpen unitDisk := isOpen_ball
  obtain ⟨z, hz, hzD, hzx⟩ :=
    hT.exists_mem_open (hD.inter isOpen_ball : IsOpen (unitDisk ∩ ball x.val ε))
      ⟨y, hy, mem_ball.mpr (by simpa only [dist_comm] using hd)⟩
  refine ⟨⟨z, ball_subset_closedBall hzD⟩, ⟨hzD, hz⟩, ?_⟩
  change dist x.val z < ε
  rw [dist_comm]
  exact mem_ball.mp hzx

-- Extend from the dense set of points where the mollifications converge.
private theorem extend_holder {S : Set ClosedDisk} (hS : Dense S) (a : S → ℝ)
    {A D b : ℝ} (hb : 0 < b) (hA : 0 ≤ A)
    (hsup : ∀ x, ‖a x‖ ≤ D)
    (hmod : ∀ x y, dist (a x) (a y) ≤ A * dist x y ^ b) :
    ∃ F : ClosedDisk →ᵇ ℝ, (∀ x : S, F x.val = a x) ∧
      (∀ x, ‖F x‖ ≤ D) ∧ (∀ x y, dist (F x) (F y) ≤ A * dist x y ^ b) := by
  have hcont : Continuous (fun r : ℝ => A * r ^ b) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hb.le))
  have huni : UniformContinuous a := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    have ht : Tendsto (fun r : ℝ => A * r ^ b) (𝓝 0) (𝓝 0) := by
      simpa [ContinuousAt, Real.zero_rpow hb.ne'] using hcont.continuousAt (x := 0)
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (ht.eventually_lt_const hε)
    refine ⟨δ, hδ, fun x y hxy => (hmod x y).trans_lt (hd ?_)⟩
    simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg : 0 ≤ dist x y)] using hxy
  let F := hS.extend a
  have hFc : Continuous F := (hS.uniformContinuous_extend huni).continuous
  have hFa (x : S) : F x.val = a x := hS.extend_of_ind huni x
  have hbound : ∀ x, ‖F x‖ ≤ D := by
    intro x
    have hc : IsClosed {y | ‖F y‖ ≤ D} := isClosed_le hFc.norm continuous_const
    exact closure_minimal (t := {y | ‖F y‖ ≤ D})
      (fun y hy => by change ‖F y‖ ≤ D; rw [hFa ⟨y, hy⟩]; exact hsup _) hc (hS x)
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup F hFc D hbound, hFa, hbound, ?_⟩
  intro x y
  have h_closed : IsClosed {z : ClosedDisk × ClosedDisk |
      dist (F z.1) (F z.2) ≤ A * dist z.1 z.2 ^ b} :=
    isClosed_le ((hFc.comp continuous_fst).dist (hFc.comp continuous_snd))
      (hcont.comp (continuous_fst.dist continuous_snd))
  exact closure_minimal (s := S ×ˢ S) (fun z hz => by
    change dist (F z.1) (F z.2) ≤ _
    rw [hFa ⟨z.1, hz.1⟩, hFa ⟨z.2, hz.2⟩]
    exact hmod _ _) h_closed ((hS.prod hS) (x,y))

private theorem scalar_morrey (p : ℝ≥0∞) (hp : 2 < p) (hptop : p ≠ ⊤) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C : ℝ≥0) (f : Plane → ℝ) (g : Fin 2 → Plane → ℝ),
      MemLp f p diskMeasure → (∀ i, MemLp (g i) p diskMeasure) →
      (∀ i, IsWeakPartial i f (g i)) →
      eLpNorm f p diskMeasure ≤ C → (∀ i, eLpNorm (g i) p diskMeasure ≤ C) →
      ∃ F : ClosedDisk →ᵇ ℝ, extendDisk F =ᵐ[diskMeasure] f ∧
        (∀ x, ‖F x‖ ≤ K * (C : ℝ)) ∧
        (∀ x y, dist (F x) (F y) ≤ K * (C : ℝ) * dist x y ^ (1 - 2/p.toReal)) := by
  have hp' : (2 : ℝ) < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (by simp : (2 : ℝ≥0∞) ≠ ⊤) hptop).mpr hp
  have hp1 : 1 ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp.le
  let b := 1 - 2/p.toReal
  have hb : 0 < b := sub_pos.mpr ((div_lt_one (by linarith)).mpr hp')
  obtain ⟨J, hJ, hosc⟩ := smooth_morrey_oscillation p hp' hptop
  let m := innerMeasure.real univ
  have hm : 0 < m := inner_mass_pos
  let K := m ^ (1 - 1/p.toReal) / m + 2 * J * ((2:ℝ)^b + 1)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro C f g hf hg hw hfB hgB
  let A := 2 * J * (C : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAK : A ≤ K * (C : ℝ) := by
    dsimp only [A, K]
    have t : 0 ≤ m ^ (1 - 1/p.toReal) / m + 2 * J * (2:ℝ)^b := by positivity
    nlinarith [mul_nonneg t C.coe_nonneg]
  let u (n : ℕ) := mollify (mollifier n) (unitDisk.indicator f)
  have hfi := (disk_indicator_integrable hp1 hf).locallyIntegrable
  have hu (n : ℕ) : ContDiff ℝ ∞ (u n) := mollify_smooth _ hfi
  have huB (n : ℕ) : eLpNorm (u n) p volume ≤ C :=
    (mollify_disk_bound _ hp1 hptop hf).trans hfB
  have huosc (R : ℝ) (hR₀ : 1/2 ≤ R) (hR₁ : R < 1) :
      ∀ᶠ n in atTop, ∀ x ∈ closedBall (0 : Plane) R, ∀ y ∈ closedBall (0 : Plane) R,
        dist (u n x) (u n y) ≤ A * dist x y ^ b := by
    filter_upwards [mollifier_tendsto.eventually_lt_const (show 0 < 1 - R by linarith)] with n hn
    have hgrad := mollify_gradient_bound (mollifier n) hp1 hptop hf hg hw hgB
      (show R + (mollifier n).rOut < 1 by linarith)
    have H := hosc hR₀ hR₁.le ((hu n).of_le (by simp)) ENNReal.coe_lt_top hgrad
    intro x hx y hy
    refine (H x hx y hy).trans_eq ?_
    rw [ENNReal.coe_toReal, NNReal.coe_add]
    dsimp only [A, b]
    ring
  have husup (R : ℝ) (hR₀ : 1/2 ≤ R) (hR₁ : R < 1) :
      ∀ᶠ n in atTop, ∀ x ∈ closedBall (0 : Plane) R, ‖u n x‖ ≤ K * (C : ℝ) := by
    filter_upwards [huosc R hR₀ hR₁] with n hn x hx
    refine (sup_from_morrey hp1 (hu n).continuous hR₀ hR₁.le (huB n) hA hb hn x hx).trans ?_
    change (C : ℝ) * m ^ (1 - 1 / p.toReal) / m + A * 2 ^ b ≤ K * (C : ℝ)
    dsimp only [K]
    rw [show (C : ℝ) * m ^ (1 - 1 / p.toReal) / m =
      (C : ℝ) * (m ^ (1 - 1 / p.toReal) / m) by ring]
    dsimp only [A]
    linarith [show 0 ≤ 2 * J * (C : ℝ) by positivity]
  let T : Set Plane := {x | Tendsto (fun n => u n x) atTop (𝓝 (unitDisk.indicator f x))}
  have hT' : ∀ᵐ x ∂(volume : Measure Plane), x ∈ T := tendsto_mollify_disk hfi
  let S : Set ClosedDisk := {x | x.val ∈ unitDisk ∧ x.val ∈ T}
  have hS : Dense S := dense_in_closedDisk (Measure.dense_of_ae hT')
  let a (x : S) := f x.val.val
  have hat (x : S) : Tendsto (fun n => u n x.val.val) atTop (𝓝 (a x)) := by
    have ht := x.property.2
    change Tendsto (fun n => u n x.val.val) atTop (𝓝 (unitDisk.indicator f x.val.val)) at ht
    rw [indicator_of_mem x.property.1] at ht
    exact ht
  have haR (x y : S) : ∃ R : ℝ, 1/2 ≤ R ∧ R < 1 ∧
      x.val.val ∈ closedBall (0 : Plane) R ∧ y.val.val ∈ closedBall (0 : Plane) R := by
    let R := max (1/2) (max ‖x.val.val‖ ‖y.val.val‖)
    refine ⟨R, le_max_left _ _, ?_, ?_, ?_⟩
    · exact max_lt (by norm_num) (max_lt (mem_ball_zero_iff.mp x.property.1)
        (mem_ball_zero_iff.mp y.property.1))
    · exact mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans (le_max_right _ _))
    · exact mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans (le_max_right _ _))
  have hasup (x : S) : ‖a x‖ ≤ K * (C : ℝ) := by
    obtain ⟨R, hR₀, hR₁, hx, _⟩ := haR x x
    exact le_of_tendsto (hat x).norm ((husup R hR₀ hR₁).mono fun _ hn => hn _ hx)
  have hamod (x y : S) : dist (a x) (a y) ≤ A * dist x y ^ b := by
    obtain ⟨R, hR₀, hR₁, hx, hy⟩ := haR x y
    exact le_of_tendsto ((hat x).dist (hat y))
      ((huosc R hR₀ hR₁).mono fun _ hn => hn _ hx _ hy)
  obtain ⟨F, hFa, hFsup, hFmod⟩ := extend_holder hS a hb hA hasup hamod
  refine ⟨F, ?_, hFsup, fun x y => (hFmod x y).trans
    (mul_le_mul_of_nonneg_right hAK (by positivity))⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane))
      (show MeasurableSet unitDisk from isOpen_ball.measurableSet),
    ae_restrict_of_ae (s := unitDisk) hT'] with x hx hTx
  let z : ClosedDisk := ⟨x, ball_subset_closedBall hx⟩
  change extendDisk F z = _
  rw [extendDisk_apply]
  exact hFa ⟨z, hx, hTx⟩

-- Apply Arzelà–Ascoli to the function and its two first derivatives together.
private abbrev Component := Option (Fin 2)

private def component (u : FirstOrderData) : Component → Plane → ℝ
  | none => u.value
  | some i => u.firstPartial i

private def componentGradient (u : SecondOrderData) : Component → Fin 2 → Plane → ℝ
  | none => u.firstPartial
  | some i => u.secondPartial i

private theorem component_data {p : ℝ≥0∞} {u : SecondOrderData} (hu : MemW2 p u)
    (k : Component) :
    MemLp (component u.toFirstOrderData k) p diskMeasure ∧
    ∀ i, MemLp (componentGradient u k i) p diskMeasure ∧
      IsWeakPartial i (component u.toFirstOrderData k) (componentGradient u k i) := by
  cases k with
  | none => exact hu.1
  | some i => exact ⟨(hu.1.2 i).1, hu.2 i⟩

private theorem component_norm_le (p : ℝ≥0∞) (u : SecondOrderData) (k : Component) :
    eLpNorm (component u.toFirstOrderData k) p diskMeasure ≤ w2Norm p u := by
  cases k with
  | none => exact (le_self_add.trans le_self_add)
  | some i =>
    exact (Finset.single_le_sum (f := fun j => eLpNorm (u.firstPartial j) p diskMeasure)
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans (le_add_self.trans le_self_add)

private theorem gradient_norm_le (p : ℝ≥0∞) (u : SecondOrderData) (k : Component) (i : Fin 2) :
    eLpNorm (componentGradient u k i) p diskMeasure ≤ w2Norm p u := by
  cases k with
  | none => exact component_norm_le _ _ (some i)
  | some j =>
    exact (Finset.single_le_sum (f := fun a => eLpNorm (u.secondPartial j a) p diskMeasure)
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans
      ((Finset.single_le_sum (f := fun b => ∑ a, eLpNorm (u.secondPartial b a) p diskMeasure)
        (fun _ _ => zero_le) (Finset.mem_univ j)).trans le_add_self)

private theorem extension_from_norm (p : ℝ≥0∞) {q : ℝ≥0∞} (hpq : p ≤ q)
    (u : SecondOrderData) (hu : MemW2 q u) {C : ℝ≥0∞} (hC : w2Norm q u ≤ C) :
    ∀ k, MemLp (component u.toFirstOrderData k) p diskMeasure ∧
      eLpNorm (component u.toFirstOrderData k) p diskMeasure ≤
        C * (diskMeasure univ) ^ (1/p.toReal - 1/q.toReal) ∧
      ∀ i, MemLp (componentGradient u k i) p diskMeasure ∧
        IsWeakPartial i (component u.toFirstOrderData k) (componentGradient u k i) ∧
        eLpNorm (componentGradient u k i) p diskMeasure ≤
          C * (diskMeasure univ) ^ (1/p.toReal - 1/q.toReal) := by
  intro k
  obtain ⟨hkm, hkgrad⟩ := component_data hu k
  refine ⟨hkm.mono_exponent hpq, (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hkm.1).trans
    (mul_le_mul' ((component_norm_le q u k).trans hC) le_rfl), ?_⟩
  intro i
  exact ⟨(hkgrad i).1.mono_exponent hpq, (hkgrad i).2,
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (hkgrad i).1.1).trans
      (mul_le_mul' ((gradient_norm_le q u k i).trans hC) le_rfl)⟩

private theorem exists_rep {p q : ℝ≥0∞} (hpq : p ≤ q)
    {K : ℝ}
    (hK : ∀ (C : ℝ≥0) (f : Plane → ℝ) (g : Fin 2 → Plane → ℝ),
      MemLp f p diskMeasure → (∀ i, MemLp (g i) p diskMeasure) →
      (∀ i, IsWeakPartial i f (g i)) →
      eLpNorm f p diskMeasure ≤ C → (∀ i, eLpNorm (g i) p diskMeasure ≤ C) →
      ∃ F : ClosedDisk →ᵇ ℝ, extendDisk F =ᵐ[diskMeasure] f ∧
        (∀ x, ‖F x‖ ≤ K * (C : ℝ)) ∧
        (∀ x y, dist (F x) (F y) ≤ K * (C : ℝ) * dist x y ^ (1 - 2/p.toReal)))
    (u : SecondOrderData) (hu : MemW2 q u)
    (C : ℝ≥0∞) (hC : w2Norm q u ≤ C)
    (hfin : C * (diskMeasure univ) ^ (1/p.toReal - 1/q.toReal) < ⊤) :
    ∃ F : Component → ClosedDisk →ᵇ ℝ,
      ∀ k, extendDisk (F k) =ᵐ[diskMeasure] component u.toFirstOrderData k ∧
        (∀ x, ‖F k x‖ ≤ K * (C * (diskMeasure univ) ^ (1/p.toReal - 1/q.toReal)).toReal) ∧
        (∀ x y, dist (F k x) (F k y) ≤
          K * (C * (diskMeasure univ) ^ (1/p.toReal - 1/q.toReal)).toReal *
          dist x y ^ (1 - 2/p.toReal)) := by
  let B := C * (diskMeasure univ) ^ (1/p.toReal - 1/q.toReal)
  have hB : ((B.toNNReal : ℝ≥0) : ℝ≥0∞) = B := ENNReal.coe_toNNReal hfin.ne
  have aux (k : Component) := extension_from_norm p hpq u hu hC k
  choose F hF using fun k =>
    hK B.toNNReal (component u.toFirstOrderData k) (componentGradient u k)
      (aux k).1 (fun i => ((aux k).2.2 i).1) (fun i => ((aux k).2.2 i).2.1)
      (by rw [hB]; exact (aux k).2.1) (fun i => by rw [hB]; exact ((aux k).2.2 i).2.2)
  exact ⟨F, hF⟩

private theorem bound_factor_finite {p q C : ℝ≥0∞} (hpq : p ≤ q) (hp : 0 < p) (hC : C < ⊤) :
    C * (diskMeasure univ) ^ (1/p.toReal - 1/q.toReal) < ⊤ := by
  apply ENNReal.mul_lt_top hC
  apply ENNReal.rpow_lt_top_of_nonneg _ (measure_ne_top _ _)
  by_cases hqtop : q = ⊤
  · simp [hqtop]
  have hptop : p ≠ ⊤ := (hpq.trans_lt (lt_top_iff_ne_top.mpr hqtop)).ne
  have hp' := ENNReal.toReal_pos hp.ne' hptop
  exact sub_nonneg.mpr (one_div_le_one_div_of_le hp' (ENNReal.toReal_mono hqtop hpq))

private theorem w2Norm_finite {p : ℝ≥0∞} {u : SecondOrderData} (hu : MemW2 p u) :
    w2Norm p u < ⊤ := by
  unfold w2Norm
  apply ENNReal.add_lt_top.mpr
  refine ⟨ENNReal.add_lt_top.mpr ⟨hu.1.1.2, ?_⟩, ?_⟩
  · exact ENNReal.sum_lt_top.mpr fun i _ => (hu.1.2 i).1.2
  · exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j _ => (hu.2 i j).1.2

set_option maxHeartbeats 800000 in
private theorem scalar_aa {A : ℝ} (hA : 0 ≤ A) {b : ℝ} (hb : 0 < b)
    (F : ℕ → Component → ClosedDisk →ᵇ ℝ)
    (hbound : ∀ n k x, ‖F n k x‖ ≤ A)
    (hmod : ∀ n k x y, dist (F n k x) (F n k y) ≤ A * dist x y ^ b) :
    ∃ (L : ClosedDisk →ᵇ (Component → ℝ)) (s : ℕ → ℕ), StrictMono s ∧
      ∃ V : ℕ → ClosedDisk →ᵇ (Component → ℝ),
        (∀ n x k, V n x k = F n k x) ∧ Tendsto (V ∘ s) atTop (𝓝 L) := by
  let V (n : ℕ) : ClosedDisk →ᵇ (Component → ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x k => F n k x)
      (continuous_pi fun k => (F n k).continuous) A
      (fun x => (pi_norm_le_iff_of_nonneg hA).mpr (fun k => hbound n k x))
  have hmod' (n : ℕ) (x y : ClosedDisk) :
      dist (V n x) (V n y) ≤ A * dist x y ^ b :=
    (dist_pi_le_iff (by positivity)).mpr fun k => hmod n k x y
  have hclosed : IsCompact (closure (range V)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall 0 A) (isCompact_closedBall _ _)
      (range V) ?_ ?_
    · rintro f x ⟨n, rfl⟩
      apply mem_closedBall_zero_iff.mpr
      exact (pi_norm_le_iff_of_nonneg hA).mpr (fun k => hbound n k x)
    · intro x
      apply Metric.equicontinuousAt_iff_right.mpr
      intro ε hε
      have ht : Tendsto (fun y : ClosedDisk => A * dist x y ^ b) (𝓝 x) (𝓝 0) := by
        have hh : Continuous (fun y : ClosedDisk => A * dist x y ^ b) :=
          continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
            (fun _ => Or.inr hb.le))
        simpa [ContinuousAt, Real.zero_rpow hb.ne'] using hh.continuousAt (x := x)
      filter_upwards [ht.eventually_lt_const hε] with y hy f
      obtain ⟨n, hn⟩ := f.property
      rw [← hn]
      exact (hmod' n x y).trans_lt hy
  obtain ⟨L, _, s, hs, hLs⟩ := hclosed.isSeqCompact
    (fun n => subset_closure (mem_range_self n))
  exact ⟨L, s, hs, V, fun _ _ _ => rfl, hLs⟩

private theorem comp_eval_bound (V L : ClosedDisk →ᵇ (Component → ℝ)) (k : Component) :
    ∀ᵐ x ∂diskMeasure, ‖extendDisk (fun y => V y k) x - extendDisk (fun y => L y k) x‖ ≤ dist V L := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) isOpen_ball.measurableSet] with x hx
  let y : ClosedDisk := ⟨x, ball_subset_closedBall hx⟩
  change ‖extendDisk (fun y => V y k) y - extendDisk (fun y => L y k) y‖ ≤ _
  rw [extendDisk_apply, extendDisk_apply, ← dist_eq_norm]
  exact (dist_le_pi_dist _ _ k).trans (BoundedContinuousFunction.dist_coe_le_dist y)

private theorem integral_mul_tendsto {a : ℕ → Plane → ℝ} {b w : Plane → ℝ}
    (ha : ∀ n, MemLp (a n) ⊤ diskMeasure) (hb : MemLp b ⊤ diskMeasure)
    (hw : Continuous w) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hbound : ∀ n, ∀ᵐ x ∂diskMeasure, ‖a n x - b x‖ ≤ r n) :
    Tendsto (fun n => ∫ x, a n x * w x ∂diskMeasure) atTop (𝓝 (∫ x, b x * w x ∂diskMeasure)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) 1).exists_bound_of_continuousOn hw.continuousOn
  have hwe : ∀ᵐ x ∂diskMeasure, ‖w x‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) isOpen_ball.measurableSet] with x hx
    exact hC x (ball_subset_closedBall hx)
  have hint {f : Plane → ℝ} (hf : MemLp f ⊤ diskMeasure) :
      Integrable (fun x => f x * w x) diskMeasure :=
    (hf.integrable (by simp)).mul_bdd hw.aestronglyMeasurable hwe
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hupper : Tendsto (fun n => r n * C * diskMeasure.real univ) atTop (𝓝 0) := by
    simpa using (hr.mul_const C).mul_const (diskMeasure.real univ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => dist_nonneg) fun n => ?_
  rw [dist_eq_norm, ← integral_sub (hint (ha n)) (hint hb)]
  simp_rw [← sub_mul]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hbound n, hwe] with x hx hxw
  rw [norm_mul]
  exact mul_le_mul hx hxw (norm_nonneg _) (le_trans (norm_nonneg _) hx)

private theorem positive_embedding {q : ℝ≥0∞} (hq : 2 < q) : HasCompactSobolevEmbedding q := by
  obtain ⟨p, hp, hpq⟩ := exists_between hq
  have hptop : p ≠ ⊤ := (hpq.trans_le le_top).ne
  obtain ⟨K, hKpos, hK⟩ := scalar_morrey p hp hptop
  have hp0 : 0 < p := (by norm_num : (0 : ℝ≥0∞) < 2).trans hp
  have hqmem (u : SecondOrderData) (hu : MemW2 q u) :
      ∀ k, MemLp (component u.toFirstOrderData k) ⊤ diskMeasure := by
    let C := w2Norm q u
    obtain ⟨F, hF⟩ := exists_rep hpq.le hK u hu C le_rfl
      (bound_factor_finite hpq.le hp0 (w2Norm_finite hu))
    exact fun k => (memLp_congr_ae (hF k).1).mp (extendDisk_memLp (F k).continuous (hF k).2.1)
  refine ⟨fun u hu => ⟨hqmem u hu none, fun i => ⟨hqmem u hu (some i), (hu.1.2 i).2⟩⟩, ?_⟩
  intro u hu hnorm
  obtain ⟨C, hCfin, hC⟩ := hnorm
  choose F hF using fun n => exists_rep hpq.le hK (u n) (hu n) C (hC n)
    (bound_factor_finite hpq.le hp0 hCfin)
  let A := K * (C * (diskMeasure univ) ^ (1/p.toReal - 1/q.toReal)).toReal
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hp' : 2 < p.toReal := by
    have H := (ENNReal.toReal_lt_toReal (by simp : (2 : ℝ≥0∞) ≠ ⊤) hptop).mpr hp
    simpa using H
  have hb : 0 < 1 - 2 / p.toReal := sub_pos.mpr ((div_lt_one (by linarith)).mpr hp')
  obtain ⟨L, s, hs, V, hV, hL⟩ :=
    scalar_aa hA hb F (fun n k => (hF n k).2.1) (fun n k => (hF n k).2.2)
  let limit (k : Component) : Plane → ℝ := extendDisk (fun x => L x k)
  let v : FirstOrderData := ⟨limit none, fun i => limit (some i)⟩
  let D (n : ℕ) : ℝ := dist (V (s n)) L
  have hD : Tendsto D atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp hL
  have hlim (k : Component) : MemLp (limit k) ⊤ diskMeasure := by
    apply extendDisk_memLp (continuous_pi_iff.mp L.continuous k)
    intro x
    exact (norm_le_pi_norm (L x) k).trans (BoundedContinuousFunction.norm_coe_le_norm L x)
  have hbnd (n : ℕ) (k : Component) :
      ∀ᵐ x ∂diskMeasure,
        ‖component (u (s n)).toFirstOrderData k x - limit k x‖ ≤ D n := by
    have h := comp_eval_bound (V (s n)) L k
    simp_rw [hV] at h
    filter_upwards [h, (hF (s n) k).1] with x hx hx'
    rwa [← hx']
  refine ⟨v, s, ⟨hlim none, fun i => ⟨hlim (some i), ?_⟩⟩, hs, ?_⟩
  · intro φ hφ hc hsub
    have htest : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have ha := integral_mul_tendsto (fun n => hqmem (u (s n)) (hu (s n)) none)
      (hlim none) htest hD (fun n => hbnd n none)
    have hb' := integral_mul_tendsto (fun n => hqmem (u (s n)) (hu (s n)) (some i))
      (hlim (some i)) hφ.continuous hD (fun n => hbnd n (some i))
    exact tendsto_nhds_unique ha (hb'.neg.congr fun n => ((hu (s n)).1.2 i).2 φ hφ hc hsub |>.symm)
  · have hle (n : ℕ) (k : Component) :
        eLpNorm (fun x => component (u (s n)).toFirstOrderData k x - limit k x)
          ⊤ diskMeasure ≤ ENNReal.ofReal (D n) :=
      eLpNormEssSup_le_of_ae_bound (hbnd n k)
    have hd := ENNReal.tendsto_ofReal hD
    have hupp : Tendsto (fun n => ENNReal.ofReal (D n) + (ENNReal.ofReal (D n) + ENNReal.ofReal (D n)))
        atTop (𝓝 0) := by simpa using hd.add (hd.add hd)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
      (fun _ => zero_le) fun n => ?_
    unfold w1InfDistance
    rw [Fin.sum_univ_two]
    exact add_le_add (hle n none) (add_le_add (hle n (some 0)) (hle n (some 1)))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_330700.main := by
  intro p hp
  constructor
  · intro h
    by_contra! hle
    exact OMA.negative_embedding hp hle h
  · exact OMA.positive_embedding
