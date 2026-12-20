import OMAStatements.S_mo_509162

namespace OMA.S_mo_509162
namespace Proof
open MeasureTheory Set Filter
open scoped ContDiff Interval Topology ENNReal

private def axis (a b t : ℝ) : Point := (t,a,b)
private def other (p : Point) : ℝ := p.2.1 * p.2.2
private noncomputable def rad (e : ℝ) (p : Point) : ℝ := sqRadius p ^ e

private theorem radius_pos {p : Point} (hp : p ≠ 0) : 0 < sqRadius p := by
  rcases p with ⟨x,y,z⟩
  simp only [sqRadius]
  by_contra! h
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  exact hp (by simp [hx, hy, hz])

private theorem rad_smooth (e : ℝ) {p : Point} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (rad e) p := by
  have h : ContDiff ℝ ∞ sqRadius := by unfold sqRadius; fun_prop
  exact (Real.contDiffAt_rpow_const_of_ne (p := e) (radius_pos hp).ne').comp p h.contDiffAt

private theorem rad_deriv (e : ℝ) {p : Point} (hp : p ≠ 0) :
    HasDerivAt (fun t => rad e (axis p.2.1 p.2.2 t))
      (e * rad (e - 1) p * (2 * p.1)) p.1 := by
  have h := (((hasDerivAt_id p.1).pow 2).add_const (p.2.1 ^ 2)).add_const (p.2.2 ^ 2)
  have he := (Real.hasDerivAt_rpow_const (p := e) (Or.inl (radius_pos hp).ne')).comp p.1 h
  simpa [id, axis, rad, sqRadius, Function.comp_def] using he

private theorem poly_deriv (p : Point) :
    HasDerivAt (fun t => poly (axis p.2.1 p.2.2 t)) (other p) p.1 := by
  simpa [poly, other, axis, id] using ((hasDerivAt_id p.1).mul_const p.2.1).mul_const p.2.2

private theorem dx_formula (p : Point) :
    dx f p = other p * rad (-(7:ℝ)/2) p - 7 * p.1 * poly p * rad (-(9:ℝ)/2) p := by
  by_cases hp : p = 0
  · subst p
    have h : (fun t => f (t,0,0)) = (fun _ : ℝ => 0) := by
      funext t
      simp [f, poly]
    simp [dx, other, poly, h]
  · have h := ((poly_deriv p).mul (rad_deriv (-(7:ℝ)/2) hp)).deriv
    change dx f p = _ at h
    rw [h]
    simp only [axis, Prod.eta]
    ring_nf

private theorem dxx_formula (p : Point) :
    dx (dx f) p = -21 * poly p * rad (-(9:ℝ)/2) p +
      63 * p.1^2 * poly p * rad (-(11:ℝ)/2) p := by
  by_cases hp : p = 0
  · subst p
    have h : (fun t => dx f (t,0,0)) = (fun _ : ℝ => 0) := by
      funext t
      simp [dx_formula, other, poly]
    change deriv (fun t => dx f (t,0,0)) 0 = _
    rw [h]
    simp [poly]
  · have h := ((rad_deriv (-(7:ℝ)/2) hp).const_mul (other p)).sub
        (((((hasDerivAt_id p.1).const_mul 7).mul (poly_deriv p))).mul
          (rad_deriv (-(9:ℝ)/2) hp))
    have he : (fun t => dx f (axis p.2.1 p.2.2 t)) =
        (fun t => other p * rad (-(7:ℝ)/2) (axis p.2.1 p.2.2 t) -
          (7 * t * poly (axis p.2.1 p.2.2 t)) * rad (-(9:ℝ)/2) (axis p.2.1 p.2.2 t)) := by
      funext t
      exact dx_formula _
    change deriv (fun t => dx f (axis p.2.1 p.2.2 t)) p.1 = _
    have hd := h.deriv
    change deriv (fun t => other p * rad (-(7:ℝ)/2) (axis p.2.1 p.2.2 t) -
      (7 * t * poly (axis p.2.1 p.2.2 t)) * rad (-(9:ℝ)/2) (axis p.2.1 p.2.2 t)) p.1 = _ at hd
    rw [he, hd]
    simp only [id, axis, Prod.eta, Pi.mul_apply]
    unfold other poly
    ring_nf

private theorem rad_step (e : ℝ) {p : Point} (hp : p ≠ 0) :
    rad e p = sqRadius p * rad (e - 1) p := by
  unfold rad
  conv_lhs => rw [show e = 1 + (e - 1) by ring, Real.rpow_add (radius_pos hp), Real.rpow_one]

private theorem poly_turn (p : Point) : poly (turn p) = poly p := by simp [turn, poly]; ring

private theorem rad_turn (e : ℝ) (p : Point) : rad e (turn p) = rad e p := by
  unfold rad
  congr 1
  simp [sqRadius, turn]
  ring

private theorem turn_zero_iff (p : Point) : turn p = 0 ↔ p = 0 := by
  rcases p with ⟨x,y,z⟩
  simp [turn, and_left_comm, and_comm]

private theorem f_turn (p : Point) : f (turn p) = f p := by
  change poly (turn p) * rad _ (turn p) = poly p * rad _ p
  rw [poly_turn, rad_turn]

private theorem dy_turn {u : Point → ℝ} (h : ∀ p, u (turn p) = u p) (p : Point) :
    dy u p = dx u (turn p) := by
  unfold dy dx
  congr 1
  funext t
  exact (h _).symm

private theorem dz_turn {u : Point → ℝ} (h : ∀ p, u (turn p) = u p) (p : Point) :
    dz u p = dx u (turn (turn p)) := by
  unfold dz dx
  congr 1
  funext t
  exact ((h (turn _)).trans (h _)).symm

private theorem smooth_coords {u : Point → ℝ} {p : Point} (h : ContDiffAt ℝ ∞ u p) :
    CoordinateDifferentiableAt u p := by
  unfold CoordinateDifferentiableAt
  have hx : ContDiff ℝ ∞ (fun t : ℝ => (t,p.2.1,p.2.2)) := by fun_prop
  have hy : ContDiff ℝ ∞ (fun t : ℝ => (p.1,t,p.2.2)) := by fun_prop
  have hz : ContDiff ℝ ∞ (fun t : ℝ => (p.1,p.2.1,t)) := by fun_prop
  exact ⟨(h.comp p.1 hx.contDiffAt).differentiableAt (by decide),
    (h.comp p.2.1 hy.contDiffAt).differentiableAt (by decide),
    (h.comp p.2.2 hz.contDiffAt).differentiableAt (by decide)⟩

private theorem dx_smooth {p : Point} (hp : p ≠ 0) : ContDiffAt ℝ ∞ (dx f) p := by
  rw [show dx f = _ from funext dx_formula]
  have h1 := rad_smooth (-(7:ℝ)/2) hp
  have h2 := rad_smooth (-(9:ℝ)/2) hp
  unfold other poly
  fun_prop

private theorem coordinates (p : Point) :
    CoordinateDifferentiableAt f p ∧ CoordinateDifferentiableAt (dx f) p ∧
    CoordinateDifferentiableAt (dy f) p ∧ CoordinateDifferentiableAt (dz f) p ∧
    pointwiseLaplacian f p = 0 := by
  have ht : ContDiff ℝ ∞ turn := by unfold turn; fun_prop
  have hy : dy f = dx f ∘ turn := funext (dy_turn f_turn)
  have hz : dz f = dx f ∘ (turn ∘ turn) := funext (dz_turn f_turn)
  have hyy (q : Point) : dy (dy f) q = dx (dx f) (turn q) := by rw [hy]; rfl
  have hzz (q : Point) : dz (dz f) q = dx (dx f) (turn (turn q)) := by rw [hz]; rfl
  by_cases hp : p = 0
  · subst p
    rw [hy, hz]
    have h (u : Point → ℝ) (hx : ∀ t : ℝ, u (t,0,0) = 0)
        (hy : ∀ t : ℝ, u (0,t,0) = 0) (hz : ∀ t : ℝ, u (0,0,t) = 0) :
        CoordinateDifferentiableAt u 0 := by
      change DifferentiableAt ℝ (fun t => u (t,0,0)) 0 ∧
        DifferentiableAt ℝ (fun t => u (0,t,0)) 0 ∧
        DifferentiableAt ℝ (fun t => u (0,0,t)) 0
      rw [funext hx, funext hy, funext hz]
      exact ⟨differentiableAt_const 0, differentiableAt_const 0, differentiableAt_const 0⟩
    refine ⟨h _ ?_ ?_ ?_, h _ ?_ ?_ ?_, h _ ?_ ?_ ?_, h _ ?_ ?_ ?_, ?_⟩ <;>
      try (intro t; simp [Function.comp_def, f, dx_formula, turn, other, poly])
    rw [pointwiseLaplacian, hyy, hzz]
    simp [dxx_formula, poly, turn]
  · have hpoly : ContDiff ℝ ∞ poly := by unfold poly; fun_prop
    have hf : ContDiffAt ℝ ∞ f p := hpoly.contDiffAt.mul (rad_smooth _ hp)
    have htp := fun q => (turn_zero_iff q).not.mpr
    refine ⟨smooth_coords hf, smooth_coords (dx_smooth hp), ?_, ?_, ?_⟩
    · rw [hy]
      exact smooth_coords ((dx_smooth (htp p hp)).comp p ht.contDiffAt)
    · rw [hz]
      exact smooth_coords ((dx_smooth (htp _ (htp p hp))).comp p (ht.comp ht).contDiffAt)
    rw [pointwiseLaplacian, hyy, hzz]
    simp only [dxx_formula, poly_turn, rad_turn]
    rw [rad_step (-(9:ℝ)/2) hp]
    simp only [turn, sqRadius]
    ring_nf

private theorem current_deriv (p : Point) :
    dx currentX p = 3 * poly p ^ 2 * rad (-(9:ℝ)/2) p -
      9 * p.1 ^ 2 * poly p ^ 2 * rad (-(11:ℝ)/2) p := by
  by_cases hp : p = 0
  · subst p
    have h : (fun t => currentX (t,0,0)) = (fun _ : ℝ => 0) := by
      funext t
      simp [currentX, poly]
    simp [dx, h, poly]
  · have h := (((hasDerivAt_id p.1).mul ((poly_deriv p).pow 2)).mul
          (rad_deriv (-(9:ℝ)/2) hp)).deriv
    change dx currentX p = _ at h
    rw [h]
    simp only [axis, Prod.eta, id, Pi.mul_apply, Pi.pow_apply]
    unfold other poly
    ring_nf

private theorem current_div (p : Point) : dx currentX p + dy currentY p + dz currentZ p = 0 := by
  change dx currentX p + dx currentX (turn p) + dx currentX (turn (turn p)) = 0
  simp only [current_deriv, poly_turn, rad_turn]
  by_cases hp : p = 0
  · simp [hp, poly, turn]
  · rw [rad_step (-(9:ℝ)/2) hp]
    simp only [turn, sqRadius]
    ring_nf

private theorem greenX (p : Point) : -7 * currentX p = poly p * dx f p - f p * dx poly p := by
  rw [dx_formula, show dx poly p = other p from (poly_deriv p).deriv]
  change -7 * (p.1 * poly p ^ 2 * rad (-(9:ℝ)/2) p) =
    poly p * (other p * rad (-(7:ℝ)/2) p - 7 * p.1 * poly p * rad (-(9:ℝ)/2) p) -
    (poly p * rad (-(7:ℝ)/2) p) * other p
  ring

private theorem green (p : Point) :
    -7 * currentX p = poly p * dx f p - f p * dx poly p ∧
    -7 * currentY p = poly p * dy f p - f p * dy poly p ∧
    -7 * currentZ p = poly p * dz f p - f p * dz poly p := by
  refine ⟨greenX p, ?_, ?_⟩
  · rw [dy_turn f_turn, dy_turn poly_turn]
    simpa only [currentY, poly_turn, f_turn] using greenX (turn p)
  · rw [dz_turn f_turn, dz_turn poly_turn]
    simpa only [currentZ, poly_turn, f_turn] using greenX (turn (turn p))

private theorem current_smooth {p : Point} (hp : p ≠ 0) : ContDiffAt ℝ ∞ (currentX) p := by
  change ContDiffAt ℝ ∞ (fun q : Point => q.1 * poly q ^ 2 * rad (-(9:ℝ)/2) q) p
  have hr := rad_smooth (-(9:ℝ)/2) hp
  unfold poly
  fun_prop

private theorem fiber_smooth (a b : ℝ) : ContDiff ℝ 1 (fun t => currentX (t,a,b)) := by
  by_cases ha : a = 0
  · simpa [ha, currentX, poly] using (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0:ℝ)))
  by_cases hb : b = 0
  · simpa [hb, currentX, poly] using (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0:ℝ)))
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have hp : (t,a,b) ≠ (0 : Point) := by
    intro he
    exact ha (congrArg (fun p : Point => p.2.1) he)
  have hc : ContDiff ℝ ∞ (axis a b) := by unfold axis; fun_prop
  exact ((current_smooth hp).comp t hc.contDiffAt).of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))

private theorem inner_integrable (a b : ℝ) :
    IntervalIntegrable (fun t => dx currentX (t,a,b)) volume (-1) 1 :=
  ((fiber_smooth a b).continuous_deriv (by rfl)).intervalIntegrable _ _

private theorem inner_eq (a b : ℝ) :
    (∫ t in (-1:ℝ)..1, dx currentX (t,a,b)) = flux a b :=
  intervalIntegral.integral_deriv_eq_sub
    (fun t _ => ((fiber_smooth a b).differentiable (by decide)) t) (inner_integrable a b)

private theorem fibers (a b : ℝ) :
    ContDiff ℝ 1 (fun t => currentX (t,a,b)) ∧
    (∫ t in (-1:ℝ)..1, dx currentX (t,a,b)) = flux a b ∧
    (∫ t in (-1:ℝ)..1, dy currentY (b,t,a)) = flux a b ∧
    (∫ t in (-1:ℝ)..1, dz currentZ (a,b,t)) = flux a b :=
  ⟨fiber_smooth a b, inner_eq a b, inner_eq a b, inner_eq a b⟩

private theorem flux_formula (a b : ℝ) :
    flux a b = 2 * (a*b)^2 * (1+a^2+b^2) ^ (-(9:ℝ)/2) := by
  unfold flux currentX poly sqRadius
  norm_num
  ring

private theorem flux_cont : Continuous (fun p : ℝ × ℝ => flux p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  simp only [flux_formula]
  have h : Continuous (fun q : ℝ × ℝ => 1 + q.1^2 + q.2^2) := by fun_prop
  have hp : (1 + p.1^2 + p.2^2 : ℝ) ≠ 0 := by positivity
  have hr := (Real.contDiffAt_rpow_const_of_ne (p := -(9:ℝ)/2) (n := 0) hp).continuousAt
  have hh : ContinuousAt ((fun x : ℝ => x ^ (-(9:ℝ)/2)) ∘ (fun q : ℝ × ℝ => 1 + q.1^2 + q.2^2)) p :=
    ContinuousAt.comp (g := fun x : ℝ => x ^ (-(9:ℝ)/2))
      (f := fun q : ℝ × ℝ => 1 + q.1^2 + q.2^2) hr h.continuousAt
  exact (by fun_prop : ContinuousAt (fun q : ℝ × ℝ => 2 * (q.1*q.2)^2) p).mul
    hh

private theorem flux_nonneg (a b : ℝ) : 0 ≤ flux a b := by rw [flux_formula]; positivity

private theorem flux_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : 0 < flux a b := by
  rw [flux_formula]
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero ha hb)))
    (Real.rpow_pos_of_pos (by positivity) _)

private noncomputable def middle (b : ℝ) : ℝ := ∫ a in (-1:ℝ)..1, flux a b

private theorem middle_cont : Continuous middle := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact flux_cont.comp continuous_swap

private theorem middle_nonneg (b : ℝ) : 0 ≤ middle b :=
  intervalIntegral.integral_nonneg (by norm_num) (fun a _ => flux_nonneg a b)

private theorem flux_total_pos : 0 < ∫ b in (-1:ℝ)..1, middle b := by
  apply intervalIntegral.integral_pos (by norm_num) middle_cont.continuousOn
    (fun b _ => middle_nonneg b)
  refine ⟨1, by norm_num, ?_⟩
  apply intervalIntegral.integral_pos (by norm_num)
    (flux_cont.comp (by fun_prop : Continuous fun a : ℝ => (a, (1:ℝ)))).continuousOn
    (fun a _ => flux_nonneg a 1)
  exact ⟨1, by norm_num, flux_pos one_ne_zero one_ne_zero⟩

private theorem current_iterable : Iterable (fun t a b => dx currentX (t,a,b)) := by
  refine ⟨inner_integrable, ?_, ?_⟩
  · intro b
    simp_rw [inner_eq]
    exact (flux_cont.comp (by fun_prop : Continuous fun a : ℝ => (a,b))).intervalIntegrable _ _
  · simp_rw [inner_eq]
    exact middle_cont.intervalIntegrable _ _

private theorem no_fubini (D : Submodule ℝ (Point → ℝ)) (J : D →ₗ[ℝ] ℝ)
    (hx : dx currentX ∈ D) (hy : dy currentY ∈ D) (hz : dz currentZ ∈ D) :
    ¬ CyclicFubini D J := by
  intro h
  let x : D := ⟨_, hx⟩
  let y : D := ⟨_, hy⟩
  let z : D := ⟨_, hz⟩
  let I := ∫ b in (-1:ℝ)..1, middle b
  have hI : iteratedX (dx currentX) = I := by
    unfold iteratedX I middle
    simp_rw [inner_eq]
  have hxI : J x = I := (h.1 x current_iterable).trans hI
  have hyI : J y = I := (h.2.1 y current_iterable).trans hI
  have hzI : J z = I := (h.2.2 z current_iterable).trans hI
  have hs : x + y + z = 0 := Subtype.ext (funext current_div)
  have hsJ := congrArg J hs
  rw [map_add, map_add, map_zero, hxI, hyI, hzI] at hsJ
  linarith [flux_total_pos]

private def cube (t : ℝ) : Set Point :=
  Icc t (2*t) ×ˢ (Icc t (2*t) ×ˢ Icc t (2*t))

private theorem cube_meas (t : ℝ) : MeasurableSet (cube t) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

private theorem cube_vol {t : ℝ} (ht : 0 < t) : (volume : Measure Point) (cube t) = ENNReal.ofReal (t^3) := by
  unfold cube
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.prod_prod,
    Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
  simp only [Real.volume_Icc, show 2*t-t = t by ring]
  rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul ht.le]
  congr 1
  ring

private theorem cube_subset {t r : ℝ} (ht : 0 < t) (htr : 2*t < r) :
    cube t ⊆ Metric.ball (0 : Point) r := by
  intro p hp
  rcases hp with ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hz,hz'⟩⟩
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def]
  simp only [Real.norm_eq_abs, abs_of_nonneg (ht.le.trans hx),
    abs_of_nonneg (ht.le.trans hy), abs_of_nonneg (ht.le.trans hz), max_lt_iff]
  exact ⟨hx'.trans_lt htr, hy'.trans_lt htr, hz'.trans_lt htr⟩

private theorem cube_lower {t : ℝ} (ht : 0 < t) {p : Point} (hp : p ∈ cube t) :
    t^3 * ((4*t)^7)⁻¹ ≤ |f p| := by
  rcases hp with ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hz,hz'⟩⟩
  have hx0 := ht.le.trans hx
  have hy0 := ht.le.trans hy
  have hz0 := ht.le.trans hz
  have hpoly : t^3 ≤ poly p := by
    unfold poly
    rw [pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul hx hy ht.le hx0) hz ht.le (mul_nonneg hx0 hy0)
  have hr : sqRadius p ≤ (4*t)^2 := by
    have h1 := pow_le_pow_left₀ hx0 hx' 2
    have h2 := pow_le_pow_left₀ hy0 hy' 2
    have h3 := pow_le_pow_left₀ hz0 hz' 2
    unfold sqRadius
    nlinarith
  have hp0 : p ≠ 0 := by
    intro he
    exact (ht.trans_le hx).ne' (congrArg Prod.fst he)
  have hrad := Real.rpow_le_rpow_of_nonpos (radius_pos hp0)
    hr (show -(7:ℝ)/2 ≤ 0 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 4*t),
    show (↑(2:ℕ) : ℝ) * (-(7:ℝ)/2) = ((-7:ℤ):ℝ) by norm_num,
    Real.rpow_intCast] at hrad
  have hrad' : ((4*t)^7)⁻¹ ≤ sqRadius p ^ (-(7:ℝ)/2) := by
    simpa using hrad
  exact (mul_le_mul hpoly hrad' (by positivity) ((by positivity : 0 ≤ t^3).trans hpoly)).trans
    (le_abs_self (f p))

private theorem not_integrable {r : ℝ} (hr : 0 < r) :
    ¬ IntegrableOn f (Metric.ball (0 : Point) r) := by
  intro hf
  let U := Metric.ball (0 : Point) r
  let M := ∫ p in U, |f p|
  have hM : 0 ≤ M := integral_nonneg (fun _ => abs_nonneg _)
  let t := min (r/4) (1/(16384*(M+1)))
  have ht : 0 < t := by dsimp [t]; positivity
  have htr : 2*t < r := by
    have := min_le_left (r/4) (1/(16384*(M+1)))
    dsimp [t]
    linarith
  have hsub := cube_subset ht htr
  have hVol := cube_vol ht
  have habs : IntegrableOn (fun p => |f p|) U := hf.abs
  let c := t^3 * ((4*t)^7)⁻¹
  have hc : IntegrableOn (fun _ : Point => c) (cube t) :=
    integrableOn_const (by rw [hVol]; exact ENNReal.ofReal_lt_top.ne)
  have hle : (∫ p in cube t, c) ≤ ∫ p in cube t, |f p| :=
    setIntegral_mono_on hc (habs.mono_set hsub) (cube_meas t) (fun _ hp => cube_lower ht hp)
  have hle' : (∫ p in cube t, |f p|) ≤ M :=
    integral_mono_measure (Measure.restrict_mono hsub le_rfl)
      (ae_of_all _ (fun _ => abs_nonneg _)) habs
  have he : (∫ p in cube t, c) = 1/(16384*t) := by
    rw [setIntegral_const, Measure.real, hVol, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    dsimp [c]
    field_simp
    <;> ring
  have hlarge : M < 1/(16384*t) := by
    have hm : 0 < M+1 := by linarith
    have ht' : t ≤ 1/(16384*(M+1)) := min_le_right _ _
    have hh := (le_div_iff₀ (show 0 < 16384*(M+1) by positivity)).mp ht'
    apply (lt_div_iff₀ (by positivity : 0 < 16384*t)).mpr
    nlinarith
  exact hlarge.not_ge (he ▸ hle.trans hle')

private theorem f_measurable : Measurable f := by
  have hpoly : ContDiff ℝ ∞ poly := by unfold poly; fun_prop
  have h : ContinuousOn f ({0}ᶜ : Set Point) := fun p hp =>
    (hpoly.contDiffAt.mul (rad_smooth _ (by simpa using hp))).continuousAt.continuousWithinAt
  have hm := h.measurable_piecewise (g := fun _ => (0:ℝ)) continuous_const.continuousOn
    (measurableSet_singleton (0 : Point)).compl
  have he : ({0}ᶜ : Set Point).piecewise f (fun _ => (0:ℝ)) = f := by
    funext p
    by_cases hp : p = 0 <;> simp [hp, f, poly]
  exact he ▸ hm

private theorem f_discontinuous : ¬ ContinuousAt f (0,0,0) := by
  intro h
  have he : ∀ᶠ p in 𝓝 (0 : Point), ‖f p‖ < 1 := by
    have h0 : f (0 : Point) = 0 := by simp [f, poly]
    have hb : ∀ᶠ q in 𝓝 (f (0 : Point)), q ∈ Metric.ball (0:ℝ) 1 :=
      Metric.isOpen_ball.mem_nhds (by rw [h0]; exact Metric.mem_ball_self zero_lt_one)
    change ContinuousAt f (0 : Point) at h
    simpa only [Metric.mem_ball, dist_zero_right] using h.eventually hb
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp he
  apply not_integrable hr
  apply IntegrableOn.of_bound measure_ball_lt_top f_measurable.aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hp
  exact (hsub hp).le

private theorem deriv_local {u v : Point → ℝ} {S : Set Point} (hS : IsOpen S)
    (huv : EqOn u v S) {p : Point} (hp : p ∈ S)
    {g : ℝ → Point} {t : ℝ} (hg : Continuous g) (ht : g t = p) :
    deriv (fun s => u (g s)) t = deriv (fun s => v (g s)) t := by
  apply Filter.EventuallyEq.deriv_eq
  have ht' : t ∈ g ⁻¹' S := by simpa [ht] using hp
  filter_upwards [(hS.preimage hg).mem_nhds ht'] with s hs
  exact huv hs

private theorem lap_local {u v : Point → ℝ} {S : Set Point} (hS : IsOpen S)
    (h : EqOn u v S) : EqOn (pointwiseLaplacian u) (pointwiseLaplacian v) S := by
  have hx {a b : Point → ℝ} (hab : EqOn a b S) : EqOn (dx a) (dx b) S := by
    intro p hp
    exact deriv_local hS hab hp (g := fun t => (t,p.2.1,p.2.2)) (by fun_prop) (by simp)
  have hy {a b : Point → ℝ} (hab : EqOn a b S) : EqOn (dy a) (dy b) S := by
    intro p hp
    exact deriv_local hS hab hp (g := fun t => (p.1,t,p.2.2)) (by fun_prop) (by simp)
  have hz {a b : Point → ℝ} (hab : EqOn a b S) : EqOn (dz a) (dz b) S := by
    intro p hp
    exact deriv_local hS hab hp (g := fun t => (p.1,p.2.1,t)) (by fun_prop) (by simp)
  intro p hp
  simp only [pointwiseLaplacian, hx (hx h) hp, hy (hy h) hp, hz (hz h) hp]

private noncomputable def quadratic (p : Point) : ℝ := p.1^2 / 2

private theorem quadratic_lap (p : Point) : pointwiseLaplacian quadratic p = 1 := by
  have hx : dx quadratic = fun q => q.1 := by
    funext q
    have h := (((hasDerivAt_id q.1).pow 2).div_const 2).deriv
    simpa [dx, quadratic, id] using h
  have hy : dy quadratic = 0 := by funext q; simp [dy, quadratic]
  have hz : dz quadratic = 0 := by funext q; simp [dz, quadratic]
  rw [pointwiseLaplacian, hx, hy, hz]
  simp [dx, dy, dz]

private theorem pairings (r : ℝ) (hr : 0 < r) :
    let U := Metric.ball (0 : Point) r
    ¬ IntegrableOn f U ∧
    (∃ φ, TestFunctionIn U φ ∧ ¬ IntegrableOn (fun p => f p * φ p) U) ∧
    (∃ ψ, TestFunctionIn U ψ ∧
      ¬ IntegrableOn (fun p => f p * pointwiseLaplacian ψ p) U) := by
  let b : ContDiffBump (0 : Point) :=
    ⟨r/4, r/2, by positivity, by linarith⟩
  let U := Metric.ball (0 : Point) r
  let V := Metric.ball (0 : Point) b.rIn
  have hV : V ⊆ U := Metric.ball_subset_ball (by dsimp [b]; linarith)
  have hB : tsupport (b : Point → ℝ) ⊆ U := by
    rw [b.tsupport_eq]
    exact Metric.closedBall_subset_ball (by dsimp [b]; linarith)
  have hone (p : Point) (hp : p ∈ V) : b p = 1 :=
    b.one_of_mem_closedBall (Metric.ball_subset_closedBall hp)
  have hnon (w : Point → ℝ) (hw : ∀ p ∈ V, w p = 1) :
      ¬ IntegrableOn (fun p => f p * w p) U := by
    intro hi
    apply not_integrable b.rIn_pos
    refine (integrableOn_congr_fun (s := V) ?_ Metric.isOpen_ball.measurableSet).mp (hi.mono_set hV)
    intro p hp
    simp [hw p hp]
  let ψ : Point → ℝ := quadratic * b
  have hψ : EqOn ψ quadratic V := by
    intro p hp
    change quadratic p * b p = quadratic p
    rw [hone p hp, mul_one]
  refine ⟨not_integrable hr, ⟨b, ⟨b.contDiff, b.hasCompactSupport, hB⟩, hnon _ hone⟩,
    ⟨ψ, ⟨?_, b.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans hB⟩, hnon _ ?_⟩⟩
  · have hq : ContDiff ℝ ∞ quadratic := by unfold quadratic; fun_prop
    exact hq.mul b.contDiff
  · intro p hp
    exact (lap_local Metric.isOpen_ball hψ hp).trans (quadratic_lap p)

end Proof
end OMA.S_mo_509162

open OMA.S_mo_509162.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_509162.main :=
  ⟨coordinates, f_discontinuous, pairings, green, current_div, fibers, no_fubini⟩
