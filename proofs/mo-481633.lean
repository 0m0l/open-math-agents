import OMAStatements.S_mo_481633

/-!
# Positive-volume collapse for spherical exponential gradients

Source: https://mathoverflow.net/questions/481633
Credit: @lzhzju

In ambient dimension at least three the construction sends a relatively open
spherical cap into a single great circle. It uses the stationary value of
the potential a s − dist(x, y(s))²/2 along a great circle y. The implicit
function theorem gives a smooth branch around p = y(0) for a = π/4. Its
modified Hessian is positive there. A smooth convex approximation to the
maximum with an affine function extends the construction globally.

This is the existence construction from @lzhzju's #185360, adapted to the
statement on main. It gives a different proof from @bigdegenenergy's #215766.
-/

namespace SphericalCollapse

open MeasureTheory Set OMA.S_mo_481633 Filter
open scoped ContDiff ENNReal NNReal Topology

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The distance potential has tangent gradient equal to the spherical logarithm.
For the envelope one uses this lemma after freezing its stationary parameter. -/
theorem exp_of_distance_gradient {d : ℕ} (F : Ambient d → ℝ) (x y : Ambient d)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {r : ℝ} (hr : 0 < r) (hrπ : r < Real.pi) (hcos : inner ℝ y x = Real.cos r)
    (hg : gradient F x = (r / Real.sin r) • y) : transportMap _ F x = y := by
  have hs : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr hrπ
  have ht : sphereGrad d F x = (r / Real.sin r) • (y - Real.cos r • x) := by
    change gradient F x - inner ℝ (gradient F x) x • x = _
    simp [hg, real_inner_smul_left, hcos, smul_sub, smul_smul]
  have hnorm : ‖y - Real.cos r • x‖ = Real.sin r := by
    have hsq : ‖y - Real.cos r • x‖ ^ 2 = (Real.sin r) ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hy, hx, hcos]
      nlinarith [sq_abs (Real.cos r), Real.sin_sq_add_cos_sq r]
    nlinarith [norm_nonneg (y - Real.cos r • x), hs, sq_nonneg (‖y - Real.cos r • x‖ - Real.sin r)]
  have hv : ‖sphereGrad d F x‖ = r := by
    rw [ht, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hs), hnorm]
    field_simp
  rw [transportMap, sphereExp, hv, Real.sinc_of_ne_zero hr.ne', ht, smul_smul]
  have hcancel : Real.sin r / r * (r / Real.sin r) = 1 := by field_simp
  rw [hcancel, one_smul, add_sub_cancel]

theorem distance_profile_derivative {z : ℝ} (hz : -1 < z) (hz' : z < 1) :
    HasDerivAt (fun c : ℝ => -(Real.arccos c ^ 2) / 2)
      (Real.arccos z / Real.sin (Real.arccos z)) z := by
  have h := (((Real.hasDerivAt_arccos hz.ne' hz'.ne).pow 2).neg).div_const 2
  apply h.congr_deriv
  rw [Real.sin_arccos]
  norm_num
  ring

/-- Any bounded piece of a Lipschitz curve is null in dimension above one. -/
theorem curve_image_null {d : ℕ} {n : ℝ} (hn : 1 < n) {c : ℝ → Ambient d}
    {K : ℝ≥0} (hc : LipschitzWith K c) (a b : ℝ) :
    Measure.hausdorffMeasure n (c '' Icc a b) = 0 := by
  have hfin : Measure.hausdorffMeasure 1 (Icc a b) ≠ ⊤ := by
    rw [hausdorffMeasure_real, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hz := (Measure.hausdorffMeasure_zero_or_top hn (Icc a b)).resolve_right hfin
  have h := hc.hausdorffMeasure_image_le (by linarith : 0 ≤ n) (Icc a b)
  rw [hz, mul_zero] at h
  exact le_antisymm h bot_le

noncomputable def circle {d : ℕ} (p e : Ambient d) (s : ℝ) : Ambient d :=
  Real.cos s • p + Real.sin s • e

noncomputable def velocity {d : ℕ} (p e : Ambient d) (s : ℝ) : Ambient d :=
  (-Real.sin s) • p + Real.cos s • e

noncomputable def factor (z : ℝ) : ℝ := Real.arccos z / Real.sin (Real.arccos z)

/-- Minus the partial derivative with respect to the target parameter. -/
noncomputable def station {d : ℕ} (p e : Ambient d) (a : ℝ) (q : Ambient d × ℝ) : ℝ :=
  -(a + factor (inner ℝ (circle p e q.2) q.1) * inner ℝ (velocity p e q.2) q.1)

noncomputable def envelope {d : ℕ} (p e : Ambient d) (a : ℝ) (s : Ambient d → ℝ)
    (x : Ambient d) : ℝ :=
  a * s x + (-(Real.arccos (inner ℝ (circle p e (s x)) x) ^ 2) / 2)

theorem circle_derivative {d : ℕ} (p e : Ambient d) (t : ℝ) :
    HasDerivAt (circle p e) (velocity p e t) t :=
  ((Real.hasDerivAt_cos t).smul_const p).add ((Real.hasDerivAt_sin t).smul_const e)

theorem envelope_gradient {d : ℕ} (p e : Ambient d) (a : ℝ) {s : Ambient d → ℝ}
    {x : Ambient d} (hs : DifferentiableAt ℝ s x)
    (hz : inner ℝ (circle p e (s x)) x ∈ Ioo (-1) 1)
    (hstation : station p e a (x, s x) = 0) :
    gradient (envelope p e a s) x =
      factor (inner ℝ (circle p e (s x)) x) • circle p e (s x) := by
  let D := fderiv ℝ s x
  let c := circle p e (s x)
  let v := velocity p e (s x)
  let z := inner ℝ c x
  have hc := (circle_derivative p e (s x)).hasFDerivAt.comp x hs.hasFDerivAt
  have hi := hc.inner ℝ (hasFDerivAt_id x)
  have hprofile := (distance_profile_derivative hz.1 hz.2).comp_hasFDerivAt
    (f := fun t => inner ℝ (circle p e (s t)) t) x hi
  have hsum := (hs.hasFDerivAt.const_smul a).add hprofile
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient_left, real_inner_smul_left]
  change fderiv ℝ (fun x => a • s x + (-(Real.arccos (inner ℝ (circle p e (s x)) x) ^ 2) / 2)) x w
    = factor z * inner ℝ c w
  rw [show fderiv ℝ (fun x => a • s x + (-(Real.arccos (inner ℝ (circle p e (s x)) x) ^ 2) / 2)) x
    = _ from hsum.fderiv]
  change a * (D w) + factor z * (inner ℝ c w + inner ℝ ((D w) • v) x) = factor z * inner ℝ c w
  rw [real_inner_smul_left]
  have heq : -(a + factor z * inner ℝ v x) = 0 := hstation
  linear_combination -(D w) * heq

theorem inner_circle_base {d : ℕ} {p e : Ambient d} (hp : ‖p‖ = 1)
    (hep : inner ℝ e p = 0) (s : ℝ) : inner ℝ (circle p e s) p = Real.cos s := by
  simp [circle, inner_add_left, real_inner_smul_left, hp, hep]

theorem inner_velocity_base {d : ℕ} {p e : Ambient d} (hp : ‖p‖ = 1)
    (hep : inner ℝ e p = 0) (s : ℝ) : inner ℝ (velocity p e s) p = -Real.sin s := by
  simp [velocity, inner_add_left, real_inner_smul_left, hp, hep]

theorem station_base {d : ℕ} {p e : Ambient d} (hp : ‖p‖ = 1) (hep : inner ℝ e p = 0)
    {s : ℝ} (hs : 0 < s) (hsπ : s < Real.pi) (a : ℝ) : station p e a (p, s) = s - a := by
  simp only [station, inner_circle_base hp hep, inner_velocity_base hp hep, factor,
    Real.arccos_cos hs.le hsπ.le]
  field_simp [ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hs hsπ)]
  ring

theorem factor_smooth {z : ℝ} (hz : -1 < z) (hz' : z < 1) : ContDiffAt ℝ ω factor z := by
  have hac := Real.contDiffAt_arccos (n := ω) hz.ne' hz'.ne
  have hsin := Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hz') (Real.arccos_lt_pi.mpr hz)
  exact hac.div (Real.contDiff_sin.contDiffAt.comp z hac) hsin.ne'

theorem stationary_branch {d : ℕ} {p e : Ambient d} (hp : ‖p‖ = 1) (hep : inner ℝ e p = 0)
    {a : ℝ} (ha : 0 < a) (haπ : a < Real.pi) :
    ∃ s : Ambient d → ℝ, s p = a ∧ ContDiffAt ℝ ω s p ∧
      (∀ᶠ x in 𝓝 p, station p e a (x, s x) = 0) ∧
      ∀ᶠ q in 𝓝 (p, a), station p e a q = 0 ↔ s q.1 = q.2 := by
  let u : Ambient d × ℝ := (p, a)
  have haI : a ∈ Icc 0 Real.pi := ⟨ha.le, haπ.le⟩
  have hzl : -1 < Real.cos a := by
    simpa using Real.strictAntiOn_cos haI (right_mem_Icc.mpr Real.pi_pos.le) haπ
  have hzr : Real.cos a < 1 := by
    simpa using Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) haI ha
  have harg : ContDiffAt ℝ ω (fun q : Ambient d × ℝ => inner ℝ (circle p e q.2) q.1) u := by
    have hc : ContDiffAt ℝ ω (fun q : Ambient d × ℝ => circle p e q.2) u := by
      unfold circle
      fun_prop
    exact hc.inner ℝ contDiffAt_fst
  have hfac : ContDiffAt ℝ ω factor (inner ℝ (circle p e u.2) u.1) := by
    change ContDiffAt ℝ ω factor (inner ℝ (circle p e a) p)
    rw [inner_circle_base hp hep]
    exact factor_smooth hzl hzr
  have hs : ContDiffAt ℝ ω (station p e a) u := by
    have hv : ContDiffAt ℝ ω (fun q : Ambient d × ℝ => velocity p e q.2) u := by
      unfold velocity
      fun_prop
    exact (contDiffAt_const.add ((hfac.comp u harg).mul (hv.inner ℝ contDiffAt_fst))).neg
  have heq : (fun s : ℝ => station p e a (p, s)) =ᶠ[𝓝 a] (fun s => s - a) := by
    filter_upwards [Ioo_mem_nhds ha haπ] with s hs
    exact station_base hp hep hs.1 hs.2 a
  have hder := (hs.differentiableAt (by simp)).hasFDerivAt.comp a
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p a)
  have hstd : HasFDerivAt (fun s : ℝ => station p e a (p, s)) (ContinuousLinearMap.id ℝ ℝ) a :=
    ((hasFDerivAt_id a).sub_const a).congr_of_eventuallyEq heq
  have hi : (fderiv ℝ (station p e a) u ∘L ContinuousLinearMap.inr ℝ (Ambient d) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ ℝ, ?_⟩
    exact hstd.unique hder
  let sol := hs.implicitFunction (by simp) hi
  refine ⟨sol, hs.implicitFunction_apply_self _ _, hs.contDiffAt_implicitFunction _ _, ?_⟩
  have hvalue : station p e a u = 0 := by simpa [u] using station_base hp hep ha haπ a
  constructor
  · simpa only [hvalue] using hs.eventually_apply_implicitFunction (by simp) hi
  · simpa only [hvalue] using hs.eventually_apply_eq_iff_implicitFunction (by simp) hi

theorem circle_unit {d : ℕ} {p e : Ambient d} (hp : ‖p‖ = 1) (he : ‖e‖ = 1)
    (hep : inner ℝ e p = 0) (t : ℝ) : ‖circle p e t‖ = 1 := by
  have hpe : inner ℝ p e = 0 := (real_inner_comm e p).trans hep
  have hsq : ‖circle p e t‖ ^ 2 = 1 := by
    simp only [circle, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hp, he,
      mul_one, sq_abs, real_inner_smul_left, real_inner_smul_right, hpe, mul_zero,
      add_zero]
    linarith [Real.sin_sq_add_cos_sq t]
  nlinarith [norm_nonneg (circle p e t)]

/-- The local potential is analytic on an ambient neighborhood of p, and
its spherical transport on that neighborhood is carried by one great circle. -/
theorem local_envelope {d : ℕ} {p e : Ambient d} (hp : ‖p‖ = 1) (he : ‖e‖ = 1)
    (hep : inner ℝ e p = 0) {a : ℝ} (ha : 0 < a) (haπ : a < Real.pi) :
    ∃ (s U : Ambient d → ℝ), U = envelope p e a s ∧ s p = a ∧ ContDiffAt ℝ ω s p ∧ ContDiffAt ℝ ω U p ∧
      (∀ᶠ q in 𝓝 (p, a), station p e a q = 0 ↔ s q.1 = q.2) ∧
      (∀ᶠ x in 𝓝 p, gradient U x = factor (inner ℝ (circle p e (s x)) x) • circle p e (s x)) ∧
      ∀ᶠ x in 𝓝 p, ‖x‖ = 1 → transportMap _ U x = circle p e (s x) := by
  obtain ⟨s, hsp, hs, hstation, hunique⟩ := stationary_branch hp hep ha haπ
  have hc : ContDiffAt ℝ ω (fun x => circle p e (s x)) p := by unfold circle; fun_prop
  have hz := hc.inner ℝ (contDiffAt_id (x := p))
  have haI : a ∈ Icc 0 Real.pi := ⟨ha.le, haπ.le⟩
  have hbase : inner ℝ (circle p e (s p)) p ∈ Ioo (-1) 1 := by
    rw [hsp, inner_circle_base hp hep]
    constructor
    · simpa using Real.strictAntiOn_cos haI (right_mem_Icc.mpr Real.pi_pos.le) haπ
    · simpa using Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) haI ha
  have hnear : ∀ᶠ x in 𝓝 p, inner ℝ (circle p e (s x)) x ∈ Ioo (-1) 1 :=
    hz.continuousAt (isOpen_Ioo.mem_nhds hbase)
  have hu : ContDiffAt ℝ ω (envelope p e a s) p := by
    have ha' := (Real.contDiffAt_arccos (n := ω) hbase.1.ne' hbase.2.ne).comp
      (f := fun t => inner ℝ (circle p e (s t)) t) p hz
    unfold envelope
    exact (contDiffAt_const.mul hs).add ((ha'.pow 2).neg.div_const 2)
  have hg : ∀ᶠ x in 𝓝 p, gradient (envelope p e a s) x =
      factor (inner ℝ (circle p e (s x)) x) • circle p e (s x) := by
    filter_upwards [hs.eventually (by simp), hnear, hstation] with x hx hz' hst
    exact envelope_gradient p e a (hx.differentiableAt (by simp)) hz' hst
  refine ⟨s, envelope p e a s, rfl, hsp, hs, hu, hunique, hg, ?_⟩
  filter_upwards [hg, hnear] with x hx hz' hunit
  exact exp_of_distance_gradient _ _ _ hunit (circle_unit hp he hep _)
    (Real.arccos_pos.mpr hz'.2) (Real.arccos_lt_pi.mpr hz'.1)
    (Real.cos_arccos hz'.1.le hz'.2.le).symm hx

theorem circle_inner {d : ℕ} {p e : Ambient d} (hp : ‖p‖ = 1) (he : ‖e‖ = 1)
    (hep : inner ℝ e p = 0) (s t : ℝ) :
    inner ℝ (circle p e s) (circle p e t) = Real.cos (s - t) := by
  have hpe : inner ℝ p e = 0 := (real_inner_comm e p).trans hep
  simp [circle, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hp, he, hpe, hep, Real.cos_sub]
  ring

theorem velocity_inner_circle {d : ℕ} {p e : Ambient d} (hp : ‖p‖ = 1) (he : ‖e‖ = 1)
    (hep : inner ℝ e p = 0) (s t : ℝ) :
    inner ℝ (velocity p e s) (circle p e t) = -Real.sin (s - t) := by
  have hpe : inner ℝ p e = 0 := (real_inner_comm e p).trans hep
  simp [circle, velocity, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hp, he, hpe, hep, Real.sin_sub]
  ring

theorem angular_curve_derivative {d : ℕ} (p e : Ambient d) (a l : ℝ) :
    HasDerivAt (fun t : ℝ => circle p e (a + t * l)) (l • velocity p e a) 0 := by
  have hin : HasDerivAt (fun t : ℝ => a + t * l) l 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const l).const_add a
  simpa only [zero_mul, add_zero, Function.comp_def] using
    (circle_derivative p e (a + 0 * l)).scomp 0 hin

/-- The second directional derivative is recovered by differentiating
the gradient against a fixed direction along any curve with that velocity. -/
theorem second_from_curve {d : ℕ} {U : Ambient d → ℝ} {p v : Ambient d}
    {X : ℝ → Ambient d} {q : ℝ} (hU : ContDiffAt ℝ ω U p)
    (hX : HasDerivAt X v 0) (h0 : X 0 = p)
    (hq : HasDerivAt (fun t => inner ℝ (gradient U (X t)) v) q 0) :
    iteratedFDeriv ℝ 2 U p ![v, v] = q := by
  have hd := (hU.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hlin := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v p)
  have hcurve := hlin.comp_hasDerivAt_of_eq 0 hX h0.symm
  have hq' : HasDerivAt (fun t => fderiv ℝ U (X t) v) q 0 := by
    simpa only [inner_gradient_left] using hq
  rw [iteratedFDeriv_two_apply]
  simpa using hcurve.unique hq'

theorem envelope_hessian_at_base {d : ℕ} {p e : Ambient d} (hp : ‖p‖ = 1) (he : ‖e‖ = 1)
    (hep : inner ℝ e p = 0) {a : ℝ} (ha : 0 < a) (haπ : a < Real.pi)
    {s U : Ambient d → ℝ} (hU : ContDiffAt ℝ ω U p)
    (hu : ∀ᶠ q in 𝓝 (p, a), station p e a q = 0 ↔ s q.1 = q.2)
    (hg : ∀ᶠ x in 𝓝 p, gradient U x = factor (inner ℝ (circle p e (s x)) x) • circle p e (s x))
    (v : Ambient d) (hv : inner ℝ p v = 0) :
    iteratedFDeriv ℝ 2 U p ![v, v] =
      (a / Real.sin a) * Real.cos a * inner ℝ e v ^ 2 := by
  let l := inner ℝ e v
  let w := v - l • e
  have hpe : inner ℝ p e = 0 := (real_inner_comm e p).trans hep
  have hpw : inner ℝ p w = 0 := by simp [w, inner_sub_right, real_inner_smul_right, hv, hpe]
  have hew : inner ℝ e w = 0 := by simp [w, l, inner_sub_right, real_inner_smul_right, he]
  have hc_w (t : ℝ) : inner ℝ (circle p e t) w = 0 := by
    simp [circle, inner_add_left, real_inner_smul_left, hpw, hew]
  have hv_w (t : ℝ) : inner ℝ (velocity p e t) w = 0 := by
    simp [velocity, inner_add_left, real_inner_smul_left, hpw, hew]
  let X (t : ℝ) := circle p e (t*l) + t • w
  have hx0 : X 0 = p := by simp [X, circle]
  have hx : HasDerivAt X v 0 := by
    have hc := (angular_curve_derivative p e 0 l).add ((hasDerivAt_id (0 : ℝ)).smul_const w)
    simpa [X, velocity, w, Pi.add_apply] using! hc
  have hct : ContinuousAt (fun t => (X t, a + t*l)) 0 :=
    hx.continuousAt.prodMk (by fun_prop)
  have ht : Tendsto (fun t => (X t, a+t*l)) (𝓝 0) (𝓝 (p,a)) := by
    simpa only [ContinuousAt, hx0, zero_mul, add_zero] using hct
  have hxt : Tendsto X (𝓝 0) (𝓝 p) := by simpa only [ContinuousAt, hx0] using hx.continuousAt
  have hcq (t : ℝ) : inner ℝ (circle p e (a+t*l)) (X t) = Real.cos a := by
    simp [X, inner_add_right, real_inner_smul_right, hc_w, circle_inner hp he hep]
  have hvq (t : ℝ) : inner ℝ (velocity p e (a+t*l)) (X t) = -Real.sin a := by
    simp [X, inner_add_right, real_inner_smul_right, hv_w, velocity_inner_circle hp he hep]
  have hstat (t : ℝ) : station p e a (X t, a+t*l) = 0 := by
    simp only [station, hcq, hvq, factor, Real.arccos_cos ha.le haπ.le]
    field_simp [ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ha haπ)]
    ring
  have hgrad : (fun t => gradient U (X t)) =ᶠ[𝓝 0]
      (fun t => factor (Real.cos a) • circle p e (a + t*l)) := by
    filter_upwards [ht hu, hxt hg] with t ht' hg'
    have hs : s (X t) = a+t*l := ht'.mp (hstat t)
    change gradient U (X t) = factor (inner ℝ (circle p e (s (X t))) (X t)) • circle p e (s (X t)) at hg'
    simpa only [hs, hcq] using hg'
  have hvel := ((angular_curve_derivative p e a l).const_smul (factor (Real.cos a))).congr_of_eventuallyEq hgrad
  have hinner := hvel.inner ℝ (hasDerivAt_const (0 : ℝ) v)
  apply second_from_curve hU hx hx0
  apply hinner.congr_deriv
  simp [velocity, inner_add_left, real_inner_smul_left, factor, Real.arccos_cos ha.le haπ.le, hv, l]
  ring

noncomputable def angle : ℝ := Real.pi / 4

theorem angle_pos : 0 < angle := by unfold angle; linarith [Real.pi_pos]
theorem angle_lt_one : angle < 1 := by unfold angle; linarith [Real.pi_lt_four]
theorem angle_lt_pi : angle < Real.pi := by unfold angle; linarith [Real.pi_pos]

theorem angle_coefficient : angle / Real.sin angle * Real.cos angle = angle := by
  have hcs : Real.cos angle = Real.sin angle := by simp [angle, Real.cos_pi_div_four, Real.sin_pi_div_four]
  rw [hcs]
  exact div_mul_cancel₀ _ (Real.sin_pos_of_pos_of_lt_pi angle_pos angle_lt_pi).ne'

noncomputable def quadraticForm {d : ℕ} (F : Ambient d → ℝ) (x v : Ambient d) : ℝ :=
  (1 - inner ℝ (gradient F x) x) * ‖v‖ ^ 2 + iteratedFDeriv ℝ 2 F x ![v, v]

theorem local_data {d : ℕ} {p e : Ambient d} (hp : ‖p‖ = 1) (he : ‖e‖ = 1)
    (hep : inner ℝ e p = 0) :
    ∃ (s U : Ambient d → ℝ), U = envelope p e angle s ∧ s p = angle ∧ ContDiffAt ℝ ω s p ∧ ContDiffAt ℝ ω U p ∧
      gradient U p = angle • p + angle • e ∧
      (∀ v, inner ℝ p v = 0 →
        quadraticForm U p v = (1-angle) * ‖v‖^2 + angle * inner ℝ e v ^ 2) ∧
      ∀ᶠ x in 𝓝 p, ‖x‖ = 1 → transportMap _ U x = circle p e (s x) := by
  obtain ⟨s, U, hdef, hsp, hs, hU, huniq, hgrad, himage⟩ :=
    local_envelope hp he hep angle_pos angle_lt_pi
  have hcos := inner_circle_base hp hep angle
  have hg := hgrad.self_of_nhds
  have hsine := Real.sin_pos_of_pos_of_lt_pi angle_pos angle_lt_pi
  have hg' : gradient U p = angle • p + angle • e := by
    rw [hsp, hcos, factor, Real.arccos_cos angle_pos.le angle_lt_pi.le,
      circle, smul_add, smul_smul, smul_smul, angle_coefficient, div_mul_cancel₀ _ hsine.ne'] at hg
    exact hg
  refine ⟨s, U, hdef, hsp, hs, hU, hg', ?_, himage⟩
  intro v hv
  have hh := envelope_hessian_at_base hp he hep angle_pos angle_lt_pi hU huniq hgrad v hv
  simp [quadraticForm, hh, angle_coefficient, hg', inner_add_left, real_inner_smul_left, hp, hep]

theorem quadraticForm_pos_at_base {d : ℕ} {p e : Ambient d} {U : Ambient d → ℝ}
    (hform : ∀ v, inner ℝ p v = 0 →
      quadraticForm U p v = (1-angle) * ‖v‖^2 + angle * inner ℝ e v ^ 2)
    {v : Ambient d} (hv : inner ℝ p v = 0) (hn : v ≠ 0) : 0 < quadraticForm U p v := by
  rw [hform v hv]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr angle_lt_one) (sq_pos_of_pos (norm_pos_iff.mpr hn)))
    (mul_nonneg angle_pos.le (sq_nonneg _))

theorem quadraticForm_fderiv {d : ℕ} (U : Ambient d → ℝ) (x v : Ambient d) :
    quadraticForm U x v =
      (1 - fderiv ℝ U x x) * ‖v‖^2 + fderiv ℝ (fderiv ℝ U) x v v := by
  rw [quadraticForm, inner_gradient_left, iteratedFDeriv_two_apply]
  rfl

theorem radial_continuousAt {d : ℕ} {U : Ambient d → ℝ} {p : Ambient d}
    (hU : ContDiffAt ℝ ω U p) (v : Ambient d) :
    ContinuousAt (fun q : Ambient d × Ambient d => fderiv ℝ U q.1 q.1) (p,v) := by
  have h : ContinuousAt (fun q : Ambient d × Ambient d => fderiv ℝ U q.1) (p,v) :=
    (hU.continuousAt_fderiv (by simp)).comp continuousAt_fst
  exact h.clm_apply continuousAt_fst

theorem second_continuousAt {d : ℕ} {U : Ambient d → ℝ} {p : Ambient d}
    (hU : ContDiffAt ℝ ω U p) (v : Ambient d) :
    ContinuousAt (fun q : Ambient d × Ambient d => fderiv ℝ (fderiv ℝ U) q.1 q.2 q.2) (p,v) := by
  have hf : ContinuousAt (fderiv ℝ (fderiv ℝ U)) p :=
    (hU.fderiv_right (m := 1) (by simp)).continuousAt_fderiv (by simp)
  have h : ContinuousAt (fun q : Ambient d × Ambient d => fderiv ℝ (fderiv ℝ U) q.1) (p,v) :=
    hf.comp continuousAt_fst
  have he : ContinuousAt (fun q : Ambient d × Ambient d => fderiv ℝ (fderiv ℝ U) q.1 q.2) (p,v) :=
    h.clm_apply continuousAt_snd
  exact he.clm_apply continuousAt_snd

theorem quadraticForm_continuousAt {d : ℕ} {U : Ambient d → ℝ} {p : Ambient d}
    (hU : ContDiffAt ℝ ω U p) (v : Ambient d) :
    ContinuousAt (fun q : Ambient d × Ambient d => quadraticForm U q.1 q.2) (p, v) := by
  have hnorm : ContinuousAt (fun q : Ambient d × Ambient d => ‖q.2‖ ^ 2) (p,v) :=
    continuousAt_snd.norm.pow 2
  simp only [quadraticForm_fderiv]
  exact ((continuousAt_const.sub (radial_continuousAt hU v)).mul hnorm).add (second_continuousAt hU v)

theorem quadraticForm_smul {d : ℕ} (U : Ambient d → ℝ) (x v : Ambient d) (c : ℝ) :
    quadraticForm U x (c • v) = c ^ 2 * quadraticForm U x v := by
  simp [quadraticForm, iteratedFDeriv_two_apply, norm_smul, Real.norm_eq_abs, mul_pow, smul_eq_mul]
  ring

/-- Tangential positivity at the base is open uniformly in tangent direction. -/
theorem positive_nearby {d : ℕ} {U : Ambient d → ℝ} {p : Ambient d}
    (hU : ContDiffAt ℝ ω U p)
    (hpos : ∀ v, inner ℝ p v = 0 → v ≠ 0 → 0 < quadraticForm U p v) :
    ∀ᶠ x in 𝓝 p, ∀ v : Ambient d, inner ℝ x v = 0 → v ≠ 0 → 0 < quadraticForm U x v := by
  let A : Set (Ambient d × Ambient d) := {q | inner ℝ q.1 q.2 ≠ 0 ∨ 0 < quadraticForm U q.1 q.2}
  let S := Metric.sphere (0 : Ambient d) 1
  have hsubset : ({p} : Set (Ambient d)) ×ˢ S ⊆ interior A := by
    rintro ⟨x,v⟩ ⟨hx, hv⟩
    have hxp : x = p := hx
    subst x
    have hnv : ‖v‖ = 1 := by simpa [S] using hv
    rw [mem_interior_iff_mem_nhds]
    by_cases hd : inner ℝ p v = 0
    · have hu := hpos v hd (fun h => by simp [h] at hnv)
      filter_upwards [(quadraticForm_continuousAt hU v).eventually (lt_mem_nhds hu)] with q hq
      exact Or.inr hq
    · have hc : ContinuousAt (fun q : Ambient d × Ambient d => inner ℝ q.1 q.2) (p,v) :=
        continuousAt_fst.inner continuousAt_snd
      filter_upwards [hc.eventually_ne hd] with q hq
      exact Or.inl hq
  obtain ⟨O, V, hO, _, hpo, hSV, hsub⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0 : Ambient d) 1) isOpen_interior hsubset
  filter_upwards [hO.mem_nhds (hpo (mem_singleton p))] with x hx
  intro v hv hn
  let u := ‖v‖⁻¹ • v
  have hunit : u ∈ S := by
    simp [S, u, norm_smul, norm_ne_zero_iff.mpr hn]
  have huo := interior_subset (hsub (show (x,u) ∈ O ×ˢ V from ⟨hx, hSV hunit⟩))
  have huv : inner ℝ x u = 0 := by simp [u, real_inner_smul_right, hv]
  have hqu : 0 < quadraticForm U x u := huo.resolve_left (not_not_intro huv)
  rw [show u = ‖v‖⁻¹ • v from rfl, quadraticForm_smul] at hqu
  exact pos_of_mul_pos_right hqu (sq_nonneg _)

theorem plane_coordinates {d : ℕ} {p e x : Ambient d} (hp : ‖p‖ = 1) (he : ‖e‖ = 1)
    (hep : inner ℝ e p = 0) (hx : ‖x‖ = 1) :
    inner ℝ p x ^ 2 + inner ℝ e x ^ 2 ≤ 1 := by
  have hpe : inner ℝ p e = 0 := (real_inner_comm e p).trans hep
  have hrem := sq_nonneg ‖x - inner ℝ p x • p - inner ℝ e x • e‖
  simp only [norm_sub_sq_real, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
    real_inner_comm x e, real_inner_comm x p, hpe, mul_zero, sub_zero, hx, he, hp,
    norm_smul, Real.norm_eq_abs, mul_one, sq_abs] at hrem
  rw [real_inner_comm p x, real_inner_comm e x] at hrem
  nlinarith

noncomputable def tilt : ℝ := (1 - angle) / 2

theorem tilt_pos : 0 < tilt := by unfold tilt; linarith [angle_lt_one]

noncomputable def background {d : ℕ} (p e : Ambient d) (x : Ambient d) : ℝ :=
  angle ^ 2 / 2 + angle * inner ℝ e x + tilt * (1 - inner ℝ p x)

theorem sine_gap {t : ℝ} (ht : t < Real.pi / 2) (hsmall : angle * t ≤ tilt / 2) :
    angle * (t - Real.sin t) ≤ tilt / 2 * (1 - Real.cos t) := by
  have h0 : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one _)
  rcases lt_or_ge t 0 with hn | hn
  · exact (mul_nonpos_of_nonneg_of_nonpos angle_pos.le (sub_nonpos.mpr (Real.lt_sin hn).le)).trans
      (mul_nonneg (by linarith [tilt_pos]) h0)
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht⟩
  have hbound : t * Real.cos t ≤ Real.sin t := (le_div_iff₀ hcos).mp
    (by simpa [Real.tan_eq_sin_div_cos] using Real.le_tan hn ht)
  calc
    _ ≤ (angle * t) * (1 - Real.cos t) := by nlinarith [mul_nonneg angle_pos.le (sub_nonneg.mpr hbound)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall h0

theorem envelope_upper {d : ℕ} {p e x : Ambient d} {s : Ambient d → ℝ}
    (hp : ‖p‖ = 1) (he : ‖e‖ = 1) (hep : inner ℝ e p = 0) (hx : ‖x‖ = 1)
    (hcos : 0 ≤ Real.cos (s x))
    (hδ : s x - Real.arcsin (inner ℝ e x) ∈ Icc 0 Real.pi) :
    envelope p e angle s x ≤ angle * Real.arcsin (inner ℝ e x) + angle ^ 2 / 2 := by
  let h := Real.arcsin (inner ℝ e x)
  have hxy := plane_coordinates hp he hep hx
  have heabs : |inner ℝ e x| ≤ 1 := by simpa [he, hx] using abs_real_inner_le_norm e x
  have hsin : Real.sin h = inner ℝ e x := Real.sin_arcsin (abs_le.mp heabs).1 (abs_le.mp heabs).2
  have hpx : inner ℝ p x ≤ Real.cos h := by
    have ha := Real.cos_arcsin (inner ℝ e x)
    have hrad : 0 ≤ 1 - inner ℝ e x ^ 2 := by nlinarith [sq_nonneg (inner ℝ p x)]
    have hs := Real.sq_sqrt hrad
    rw [show Real.cos h = _ from ha]
    nlinarith [Real.sqrt_nonneg (1 - inner ℝ e x ^ 2)]
  have hge : inner ℝ (circle p e (s x)) x ≤ Real.cos (s x - h) := by
    simp only [circle, inner_add_left, real_inner_smul_left, Real.cos_sub, hsin]
    linarith [mul_le_mul_of_nonneg_left hpx hcos]
  have hdist : s x - h ≤ Real.arccos (inner ℝ (circle p e (s x)) x) := by
    have hδ' : s x - h ∈ Icc 0 Real.pi := hδ
    calc
      _ = Real.arccos (Real.cos (s x-h)) := (Real.arccos_cos hδ'.1 hδ'.2).symm
      _ ≤ _ := Real.arccos_le_arccos hge
  have hsq := sq_le_sq' (by linarith [Real.arccos_nonneg (inner ℝ (circle p e (s x)) x), hδ.1] :
    -Real.arccos (inner ℝ (circle p e (s x)) x) ≤ s x - h) hdist
  change angle * s x + -(Real.arccos (inner ℝ (circle p e (s x)) x) ^ 2) / 2 ≤ angle * h + angle ^ 2 / 2
  nlinarith [sq_nonneg (s x - h - angle)]


theorem envelope_gap_near {d : ℕ} {p e : Ambient d} {s : Ambient d → ℝ}
    (hp : ‖p‖ = 1) (he : ‖e‖ = 1) (hep : inner ℝ e p = 0)
    (hs : ContinuousAt s p) (hsp : s p = angle) :
    ∀ᶠ x in 𝓝 p, ‖x‖ = 1 →
      tilt / 4 * ‖x-p‖^2 ≤ background p e x - envelope p e angle s x := by
  let θ (x : Ambient d) := Real.arcsin (inner ℝ e x)
  have hθ : ContinuousAt θ p := Real.continuous_arcsin.continuousAt.comp
    (show ContinuousAt (fun x : Ambient d => inner ℝ e x) p from continuousAt_const.inner continuousAt_id)
  have hθp : θ p = 0 := by simp [θ, hep]
  have ha : 0 < Real.cos (s p) := by
    rw [hsp]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, angle_pos], by unfold angle; linarith [Real.pi_pos]⟩
  have hcos := (Real.continuous_cos.continuousAt.comp hs).eventually (lt_mem_nhds ha)
  have hdel : s p - θ p ∈ Ioo (0 : ℝ) Real.pi := by rw [hsp,hθp,sub_zero]; exact ⟨angle_pos, angle_lt_pi⟩
  have hd := (hs.sub hθ).eventually (isOpen_Ioo.mem_nhds hdel)
  have hπ : θ p < Real.pi/2 := by rw [hθp]; linarith [Real.pi_pos]
  have hsmall : angle * θ p < tilt/2 := by rw [hθp,mul_zero]; linarith [tilt_pos]
  have hc : ContinuousAt (fun x => angle * θ x) p := continuousAt_const.mul hθ
  filter_upwards [hcos, hd, hθ.eventually (gt_mem_nhds hπ), hc.eventually (gt_mem_nhds hsmall)] with x hcx hdx hπx hax
  intro hx
  have hu := envelope_upper hp he hep hx hcx.le ⟨hdx.1.le,hdx.2.le⟩
  have hsine := sine_gap hπx hax.le
  have heabs : |inner ℝ e x| ≤ 1 := by simpa [he, hx] using abs_real_inner_le_norm e x
  have hsin : Real.sin (θ x) = inner ℝ e x := Real.sin_arcsin (abs_le.mp heabs).1 (abs_le.mp heabs).2
  have hproj := plane_coordinates hp he hep hx
  have hrad : 0 ≤ 1-inner ℝ e x^2 := by nlinarith [sq_nonneg (inner ℝ p x)]
  have hpx : inner ℝ p x ≤ Real.cos (θ x) := by
    rw [show Real.cos (θ x) = _ from Real.cos_arcsin (inner ℝ e x)]
    nlinarith [Real.sq_sqrt hrad, Real.sqrt_nonneg (1-inner ℝ e x^2)]
  have hsq : ‖x-p‖^2 = 2*(1-inner ℝ p x) := by
    rw [norm_sub_sq_real, real_inner_comm x p, hp,hx]
    ring
  change envelope p e angle s x ≤ angle * θ x + angle ^ 2 / 2 at hu
  rw [hsin] at hsine
  rw [background, hsq]
  nlinarith [mul_nonneg tilt_pos.le (sub_nonneg.mpr hpx)]

theorem background_affine {d : ℕ} (p e : Ambient d) :
    background p e = fun x => (angle^2/2+tilt) + inner ℝ (angle • e - tilt • p) x := by
  funext x
  simp only [background, inner_sub_left, real_inner_smul_left]
  ring

theorem background_smooth {d : ℕ} (p e : Ambient d) : ContDiff ℝ ∞ (background p e) := by
  rw [background_affine]
  exact contDiff_const.add ((innerSL ℝ (angle • e - tilt • p)).contDiff)

theorem background_first {d : ℕ} (p e : Ambient d) :
    fderiv ℝ (background p e) = fun _ => innerSL ℝ (angle • e - tilt • p) := by
  funext x
  rw [background_affine]
  exact (((innerSL ℝ (angle • e - tilt • p)).hasFDerivAt).const_add (angle^2/2+tilt)).fderiv

theorem background_pos {d : ℕ} {p e x : Ambient d} (hp : ‖p‖ = 1) (he : ‖e‖ = 1)
    (hx : ‖x‖ = 1) {v : Ambient d} (hv : v ≠ 0) : 0 < quadraticForm (background p e) x v := by
  have hc : ‖angle • e-tilt • p‖ ≤ angle+tilt := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos angle_pos, abs_of_pos tilt_pos, hp, he]
      using norm_sub_le (angle • e) (tilt • p)
  have hnorm : angle + tilt < 1 := by unfold tilt; linarith [angle_lt_one]
  have hr : inner ℝ (angle • e-tilt • p) x < 1 := by
    have := real_inner_le_norm (angle • e-tilt • p) x
    rw [hx, mul_one] at this
    exact (this.trans hc).trans_lt hnorm
  rw [quadraticForm_fderiv, background_first]
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, add_zero, innerSL_apply_apply]
  exact mul_pos (sub_pos.mpr hr) (sq_pos_of_pos (norm_pos_iff.mpr hv))

end SphericalCollapse

open SphericalCollapse

namespace SphericalMeasure

open MeasureTheory Set Filter Submodule OMA.S_mo_481633
open scoped Topology InnerProductSpace ENNReal NNReal

/-- Orthogonal projection of a spherical cap covers a tangent ball. -/
theorem cap_pos {n : ℕ} (p : Ambient (n+1)) (hp : ‖p‖ = 1) {S : Set (Ambient (n+1))}
    (hS : S ∈ 𝓝 p) :
    0 < Measure.hausdorffMeasure (n : ℝ) (S ∩ {x | ‖x‖ = 1}) := by
  let K := (ℝ ∙ p)ᗮ
  let : Fact (Module.finrank ℝ (Ambient (n+1)) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  have hdim : Module.finrank ℝ K = n := finrank_orthogonal_span_singleton hp0
  let lift (v : K) : Ambient (n+1) := Real.sqrt (1 - ‖v‖ ^ 2) • p + v
  have hzero : lift 0 = p := by simp [lift]
  have hcont : ContinuousAt lift 0 := by unfold lift; fun_prop
  have hopen : (fun v : K => lift v) ⁻¹' S ∩ Metric.ball 0 1 ∈ 𝓝 (0 : K) := by
    apply inter_mem _ (Metric.ball_mem_nhds _ zero_lt_one)
    exact hcont (hzero ▸ hS)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hopen
  have hproject (v : K) : K.orthogonalProjectionOnto (lift v) = v := by
    have horth : p ∈ Kᗮ := (ℝ ∙ p).le_orthogonal_orthogonal (mem_span_singleton_self p)
    simp [lift, map_add, map_smul, K.orthogonalProjectionOnto_apply_of_mem_orthogonal horth,
      K.orthogonalProjectionOnto_mem_subspace_eq_self v]
  have hunit (v : K) (hv : ‖v‖ < 1) : ‖lift v‖ = 1 := by
    have hinner : inner ℝ p (v : Ambient (n+1)) = 0 := mem_orthogonal_singleton_iff_inner_right.mp v.prop
    have hrad : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v, mul_nonneg (sub_nonneg.mpr hv.le) (by positivity : 0 ≤ 1+‖v‖)]
    have hsq : ‖lift v‖ ^ 2 = 1 := by
      simp only [lift, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hp, mul_one, sq_abs,
        Real.sq_sqrt hrad, real_inner_smul_left, hinner, mul_zero, add_zero]
      change 1 - ‖v‖ ^ 2 + ‖v‖ ^ 2 = 1
      ring
    nlinarith [norm_nonneg (lift v)]
  have hball : Metric.ball (0 : K) r ⊆ K.orthogonalProjectionOnto '' (S ∩ {x | ‖x‖ = 1}) := by
    intro v hv
    obtain ⟨hov, hsmall⟩ := hsub hv
    exact ⟨lift v, ⟨hov, hunit v (by simpa using hsmall)⟩, hproject v⟩
  have hpos : 0 < Measure.hausdorffMeasure (n : ℝ) (Metric.ball (0 : K) r) := by
    have h : 0 < Measure.hausdorffMeasure (↑(Module.finrank ℝ K) : ℝ) (Metric.ball (0 : K) r) :=
      Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self hr⟩
    simpa only [hdim] using h
  have hbound := K.lipschitzWith_orthogonalProjectionOnto.hausdorffMeasure_image_le
    (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) (S ∩ {x | ‖x‖ = 1})
  exact lt_of_lt_of_le hpos ((measure_mono hball).trans (by simpa using hbound))

end SphericalMeasure

namespace SphericalSmoothing

open MeasureTheory Set Filter OMA.S_mo_481633
open scoped ContDiff Topology Interval

noncomputable def ramp (ε t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, Real.smoothTransition (y/ε)

theorem ramp_derivative (ε t : ℝ) :
    HasDerivAt (ramp ε) (Real.smoothTransition (t/ε)) t := by
  have hc : Continuous (fun y : ℝ => Real.smoothTransition (y/ε)) :=
    Real.smoothTransition.continuous.comp (continuous_id.div_const ε)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem deriv_ramp (ε : ℝ) : deriv (ramp ε) = fun t => Real.smoothTransition (t/ε) :=
  funext fun t => (ramp_derivative ε t).deriv

theorem ramp_smooth (ε : ℝ) : ContDiff ℝ ∞ (ramp ε) := by
  rw [contDiff_infty_iff_deriv, deriv_ramp]
  exact ⟨fun t => (ramp_derivative ε t).differentiableAt,
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)⟩

theorem ramp_convex {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ deriv (deriv (ramp ε)) t := by
  rw [deriv_ramp]
  exact (Real.smoothTransition.monotone.comp
    (show Monotone (fun y : ℝ => y/ε) from fun _ _ h => div_le_div_of_nonneg_right h hε.le)).deriv_nonneg

theorem ramp_zero {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ 0) : ramp ε t = 0 := by
  unfold ramp
  calc
    _ = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_ge ht] at hy
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hy.2 hε.le)
    _ = 0 := by simp

theorem ramp_linear {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) :
    ramp ε t = t + (ramp ε ε - ε) := by
  have hc : Continuous (fun y : ℝ => Real.smoothTransition (y/ε)) :=
    Real.smoothTransition.continuous.comp (continuous_id.div_const ε)
  have hseg : (∫ y in ε..t, Real.smoothTransition (y/ε)) = t-ε := by
    calc
      _ = ∫ _ in ε..t, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le ht] at hy
        exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).mpr (by simpa using hy.1))
      _ = _ := by simp
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable 0 ε)
    (hc.intervalIntegrable ε t)
  change ramp ε ε + _ = ramp ε t at h
  rw [hseg] at h
  linarith

noncomputable def mixture {d : ℕ} (φ : ℝ → ℝ) (U B : Ambient d → ℝ) (x : Ambient d) : ℝ :=
  B x + φ (U x - B x)

theorem mixture_first {d : ℕ} {φ : ℝ → ℝ} {U B : Ambient d → ℝ} {x : Ambient d}
    (hU : DifferentiableAt ℝ U x) (hB : DifferentiableAt ℝ B x)
    (hφ : DifferentiableAt ℝ φ (U x - B x)) (v : Ambient d) :
    fderiv ℝ (mixture φ U B) x v =
      fderiv ℝ B x v + deriv φ (U x-B x) * (fderiv ℝ U x v - fderiv ℝ B x v) := by
  have h := hB.hasFDerivAt.add (hφ.hasDerivAt.comp_hasFDerivAt x (hU.hasFDerivAt.sub hB.hasFDerivAt))
  rw [(show fderiv ℝ (mixture φ U B) x = _ from h.fderiv)]
  rfl

theorem line_derivative {d : ℕ} (x v : Ambient d) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x

theorem second_line {d : ℕ} {U : Ambient d → ℝ} {x : Ambient d} (hU : ContDiffAt ℝ 2 U x)
    (v : Ambient d) :
    HasDerivAt (fun t : ℝ => fderiv ℝ U (x+t•v) v)
      (iteratedFDeriv ℝ 2 U x ![v,v]) 0 := by
  have hd := (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hh := he.comp_hasDerivAt_of_eq 0 (line_derivative x v) (by simp)
  simpa [iteratedFDeriv_two_apply, Function.comp_def] using! hh

theorem mixture_second {d : ℕ} {φ : ℝ → ℝ} {U B : Ambient d → ℝ} {x : Ambient d}
    (hU : ContDiffAt ℝ 2 U x) (hB : ContDiffAt ℝ 2 B x) (hφ : ContDiff ℝ ∞ φ) (v : Ambient d) :
    iteratedFDeriv ℝ 2 (mixture φ U B) x ![v,v] =
      iteratedFDeriv ℝ 2 B x ![v,v] +
      deriv φ (U x - B x) * (iteratedFDeriv ℝ 2 U x ![v,v] - iteratedFDeriv ℝ 2 B x ![v,v]) +
      deriv (deriv φ) (U x - B x) * (fderiv ℝ U x v - fderiv ℝ B x v)^2 := by
  let X (t : ℝ) := x + t • v
  have hzero : X 0 = x := by simp [X]
  have hXt : Tendsto X (𝓝 0) (𝓝 x) := by
    simpa only [ContinuousAt, ← hzero] using (show ContinuousAt X 0 from (line_derivative x v).continuousAt)
  have hu := hU.differentiableAt (by simp)
  have hb := hB.differentiableAt (by simp)
  have hD : HasDerivAt (fun t => U (X t)-B (X t)) (fderiv ℝ U x v - fderiv ℝ B x v) 0 := by
    exact (hu.hasFDerivAt.sub hb.hasFDerivAt).comp_hasDerivAt_of_eq 0 (line_derivative x v) hzero.symm
  have hDφ := (contDiff_infty_iff_deriv.mp hφ).2.differentiable (by simp)
  have hcomp := (hDφ (U x-B x)).hasDerivAt.scomp_of_eq 0 hD (by simp [X])
  have hrhs := (second_line hB v).add (hcomp.mul ((second_line hU v).sub (second_line hB v)))
  have hM : ContDiffAt ℝ 2 (mixture φ U B) x :=
    hB.add ((hφ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffAt.comp x (hU.sub hB))
  have hev : (fun t : ℝ => fderiv ℝ (mixture φ U B) (X t) v) =ᶠ[𝓝 0]
      (fun t => fderiv ℝ B (X t) v + deriv φ (U (X t)-B (X t)) *
        (fderiv ℝ U (X t) v - fderiv ℝ B (X t) v)) := by
    filter_upwards [hXt (hU.eventually (by simp)), hXt (hB.eventually (by simp))] with t hu' hb'
    change ContDiffAt ℝ 2 U (X t) at hu'
    change ContDiffAt ℝ 2 B (X t) at hb'
    exact mixture_first (hu'.differentiableAt (by simp)) (hb'.differentiableAt (by simp))
      (hφ.differentiable (by simp) _) v
  have h := (second_line hM v).unique (hrhs.congr_of_eventuallyEq hev)
  simp only [Pi.sub_apply, Function.comp_apply, hzero, zero_smul, add_zero, smul_eq_mul] at h
  rw [h]
  ring

end SphericalSmoothing

namespace SphericalGlue

open OMA.S_mo_481633 SphericalCollapse SphericalSmoothing Set Filter
open scoped ContDiff Topology

theorem form_congr {d : ℕ} {F G : Ambient d → ℝ} {x : Ambient d} (h : F =ᶠ[𝓝 x] G) (v : Ambient d) :
    quadraticForm F x v = quadraticForm G x v := by
  simp only [quadraticForm, h.gradient_eq, (h.iteratedFDeriv ℝ 2).self_of_nhds]

theorem form_sub_const {d : ℕ} (F : Ambient d → ℝ) (c : ℝ) (x v : Ambient d) :
    quadraticForm (fun x => F x-c) x v = quadraticForm F x v := by
  have hd : fderiv ℝ (fun x => F x-c) = fderiv ℝ F := funext fun z => fderiv_sub_const c
  simp only [quadraticForm_fderiv,hd]

theorem form_mixture {d : ℕ} {U B : Ambient d → ℝ} {x : Ambient d} {ε : ℝ} (hε : 0 < ε)
    (hU : ContDiffAt ℝ 2 U x) (hB : ContDiffAt ℝ 2 B x) (v : Ambient d)
    (hu : 0 < quadraticForm U x v) (hb : 0 < quadraticForm B x v) :
    0 < quadraticForm (mixture (ramp ε) U B) x v := by
  let z := U x-B x
  let a := deriv (ramp ε) z
  have ha : 0 ≤ a := by rw [show a = _ from (ramp_derivative ε z).deriv]; exact Real.smoothTransition.nonneg _
  have hle : a ≤ 1 := by rw [show a = _ from (ramp_derivative ε z).deriv]; exact Real.smoothTransition.le_one _
  have heq : quadraticForm (mixture (ramp ε) U B) x v =
      (1-a)*quadraticForm B x v + a*quadraticForm U x v +
      deriv (deriv (ramp ε)) z * (fderiv ℝ U x v-fderiv ℝ B x v)^2 := by
    simp only [quadraticForm,inner_gradient_left]
    rw [mixture_first (hU.differentiableAt (by simp)) (hB.differentiableAt (by simp))
      (ramp_derivative ε z).differentiableAt, mixture_second hU hB (ramp_smooth ε)]
    dsimp [z,a]
    ring
  rw [heq]
  apply add_pos_of_pos_of_nonneg _ (mul_nonneg (ramp_convex hε z) (sq_nonneg _))
  rcases lt_or_eq_of_le hle with ht | ht
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) hb) (mul_nonneg ha hu.le)
  · simpa [ht] using hu

def positiveHessian {d : ℕ} (F : Ambient d → ℝ) : Prop :=
  ∀ x : Ambient d, ‖x‖ = 1 → ∀ v : Ambient d, inner ℝ x v = 0 → v ≠ 0 →
    0 < quadraticForm F x v

theorem local_global {d : ℕ} {p e : Ambient d} (hp : ‖p‖ = 1) (he : ‖e‖ = 1) (hep : inner ℝ e p = 0) :
    ∃ (F s : Ambient d → ℝ), ContDiff ℝ ∞ F ∧ positiveHessian F ∧ s p = angle ∧ ContinuousAt s p ∧
      ∀ᶠ x in 𝓝 p, ‖x‖ = 1 → transportMap _ F x = circle p e (s x) := by
  obtain ⟨s,U,hdef,hsp,hs,hU,hgrad,hform,himage⟩ := local_data hp he hep
  have hpos := positive_nearby hU (fun v hv hn => quadraticForm_pos_at_base hform hv hn)
  have hgap : ∀ᶠ x in 𝓝 p, ‖x‖ = 1 → tilt/4*‖x-p‖^2 ≤ background p e x - U x := by
    rw [hdef]
    exact envelope_gap_near hp he hep hs.continuousAt hsp
  let A := {x : Ambient d | ContDiffAt ℝ ω U x ∧
    (∀ v, inner ℝ x v = 0 → v ≠ 0 → 0 < quadraticForm U x v) ∧
    (‖x‖ = 1 → tilt/4*‖x-p‖^2 ≤ background p e x-U x)}
  have hA : A ∈ 𝓝 p := (hU.eventually (by simp)).and (hpos.and hgap)
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hA
  let r := R/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrad : 2*r < R := by dsimp [r]; linarith
  let δ := tilt*r^2/8
  let ε := δ/2
  have hδ : 0 < δ := by dsimp [δ]; exact div_pos (mul_pos tilt_pos (sq_pos_of_pos hr)) (by norm_num)
  have hε : 0 < ε := by dsimp [ε]; linarith
  let χ : ContDiffBump p := ⟨r,2*r,hr,by linarith⟩
  let B (x : Ambient d) := background p e x-δ
  let F (x : Ambient d) := B x + χ x * ramp ε (U x-B x)
  have hB : ContDiff ℝ ∞ B := (background_smooth p e).sub contDiff_const
  have hb (x v : Ambient d) (hx : ‖x‖ = 1) (hv : v ≠ 0) : 0 < quadraticForm B x v := by
    change 0 < quadraticForm (fun y => background p e y-δ) x v
    rw [form_sub_const]
    exact background_pos hp he hx hv
  have hout (x : Ambient d) (hx : 2*r < dist x p) : F =ᶠ[𝓝 x] B := by
    have hc : ContinuousAt (fun y : Ambient d => dist y p) x := continuousAt_id.dist continuousAt_const
    filter_upwards [hc.eventually (lt_mem_nhds hx)] with y hy
    change B y + χ y * ramp ε (U y-B y) = B y
    rw [χ.zero_of_le_dist (show χ.rOut ≤ dist y p from le_of_lt hy),zero_mul,add_zero]
  have hin (x : Ambient d) (hx : dist x p < r) : F =ᶠ[𝓝 x] mixture (ramp ε) U B := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (show x ∈ Metric.ball p χ.rIn from hx)] with y hy
    change χ y = 1 at hy
    simp [F,mixture,hy]
  have hsmooth : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : 2*r < dist x p
    · exact hB.contDiffAt.congr_of_eventuallyEq (hout x hx)
    have hm : x ∈ A := hsub (show dist x p < R from (le_of_not_gt hx).trans_lt hrad)
    have hh : ContDiffAt ℝ ∞ U x := hm.1.of_le le_top
    exact hB.contDiffAt.add (χ.contDiffAt.mul ((ramp_smooth ε).contDiffAt.comp x (hh.sub hB.contDiffAt)))
  have hglobal : positiveHessian F := by
    intro x hx v hperp hv
    by_cases hfar : 2*r < dist x p
    · rw [form_congr (hout x hfar)]
      exact hb x v hx hv
    have hlocal : x ∈ A := hsub (show dist x p < R from (le_of_not_gt hfar).trans_lt hrad)
    by_cases hinner : dist x p < r
    · rw [form_congr (hin x hinner)]
      exact form_mixture hε (hlocal.1.of_le le_top)
        ((hB.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffAt) v
        (hlocal.2.1 v hperp hv) (hb x v hx hv)
    have hge : r ≤ ‖x-p‖ := by simpa [dist_eq_norm] using (le_of_not_gt hinner)
    have hbound : tilt*r^2/8 < tilt/4*‖x-p‖^2 := by
      have hsq := sq_le_sq' (by linarith : -‖x-p‖ ≤ r) hge
      nlinarith [mul_nonneg tilt_pos.le (sub_nonneg.mpr hsq), mul_pos tilt_pos (sq_pos_of_pos hr)]
    have hneg : U x - B x < 0 := by
      have hgain := hlocal.2.2 hx
      dsimp [B,δ]
      linarith
    have hcont : ContinuousAt (fun x => U x-B x) x := hlocal.1.continuousAt.sub hB.continuous.continuousAt
    have hg : F =ᶠ[𝓝 x] B := by
      filter_upwards [hcont.eventually (gt_mem_nhds hneg)] with y hy
      change U y-B y < 0 at hy
      simp only [F,ramp_zero hε hy.le,mul_zero,add_zero]
    rw [form_congr hg]
    exact hb x v hx hv
  have hval : U p = background p e p := by
    rw [hdef]
    simp only [envelope,hsp,inner_circle_base hp hep,Real.arccos_cos angle_pos.le angle_lt_pi.le,
      background,hep,real_inner_self_eq_norm_sq,hp]
    ring
  have hgap0 : ε < U p-B p := by dsimp [B,ε]; rw [hval]; linarith
  have hcont : ContinuousAt (fun x => U x-B x) p := hU.continuousAt.sub hB.continuous.continuousAt
  let C := ramp ε ε-ε
  have hnear : F =ᶠ[𝓝 p] fun x => U x+C := by
    filter_upwards [hin p (by simpa using hr),hcont.eventually (lt_mem_nhds hgap0)] with y hy hy'
    change ε < U y-B y at hy'
    rw [hy,mixture,ramp_linear hε hy'.le]
    dsimp [C]
    ring
  refine ⟨F,s,hsmooth,hglobal,hsp,hs.continuousAt,?_⟩
  filter_upwards [eventually_eventually_nhds.2 hnear,himage] with x heq him hx
  have heq' : F =ᶠ[𝓝 x] fun y => U y+C := heq
  have hder : fderiv ℝ F x = fderiv ℝ U x := heq'.fderiv_eq.trans (fderiv_add_const C)
  have hg : gradient F x = gradient U x := by simp only [gradient,hder]
  have hg' : eucGrad d F x = eucGrad d U x := hg
  simpa only [transportMap, sphereGrad, hg'] using him hx

end SphericalGlue

namespace SphericalCollapse

open MeasureTheory Set Filter OMA.S_mo_481633
open scoped Topology NNReal

theorem circle_lipschitz {d : ℕ} {p e : Ambient d} (hp : ‖p‖ = 1) (he : ‖e‖ = 1)
    (hep : inner ℝ e p = 0) : LipschitzWith 1 (circle p e) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (circle_derivative p e t).differentiableAt)
  intro t
  rw [(circle_derivative p e t).deriv]
  have h : velocity p e t = circle e (-p) t := by simp [velocity,circle,add_comm]
  rw [h]
  exact_mod_cast (circle_unit he (by simp [hp]) (by simp [real_inner_comm e p,hep]) t).le

end SphericalCollapse

open OMA.S_mo_481633 SphericalGlue MeasureTheory Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_481633.main := by
  intro d hd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let p : Ambient (n+3) := EuclideanSpace.single 0 1
  let e : Ambient (n+3) := EuclideanSpace.single 1 1
  have hp : ‖p‖ = 1 := by simp [p]
  have he : ‖e‖ = 1 := by simp [e]
  have hep : inner ℝ e p = 0 := by simp [e,p,EuclideanSpace.inner_single_left]
  obtain ⟨F,s,hF,hpos,hsp,hs,htrans⟩ := local_global hp he hep
  let a := angle-1
  let b := angle+1
  have hab : s p ∈ Ioo a b := by rw [hsp]; constructor <;> dsimp [a,b] <;> linarith
  let O := {x : Ambient (n+3) | s x ∈ Ioo a b ∧ (‖x‖ = 1 → transportMap _ F x = circle p e (s x))}
  have hO : O ∈ 𝓝 p := (hs.eventually (isOpen_Ioo.mem_nhds hab)).and htrans
  let S := O ∩ {x | ‖x‖ = 1}
  have dim : (↑(n+3 : ℕ) : ℝ) - 1 = ↑(n+2 : ℕ) := by push_cast; ring
  refine ⟨F, S, hF, ?_, ?_, ?_, ?_⟩
  · intro x hx v hv hv0
    have hx' : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    have hq := hpos x hx' v hv hv0
    change 0 < ‖v‖ ^ 2 + iteratedFDeriv ℝ 2 F x ![v,v] -
      inner ℝ (gradient F x) x * ‖v‖ ^ 2
    unfold quadraticForm at hq
    linarith
  · intro x hx
    simpa [Metric.mem_sphere] using (show ‖x‖ = 1 from hx.2)
  · rw [dim]
    exact SphericalMeasure.cap_pos (n := n+2) p hp hO
  · have hsub : transportMap _ F '' S ⊆ circle p e '' Icc a b := by
      rintro y ⟨x,hx,rfl⟩
      have ho : x ∈ O := hx.1
      exact ⟨s x, ⟨ho.1.1.le,ho.1.2.le⟩, (ho.2 hx.2).symm⟩
    apply measure_mono_null hsub
    exact curve_image_null (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
      (circle_lipschitz hp he hep) a b
