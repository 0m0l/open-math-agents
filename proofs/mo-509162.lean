import OMAStatements.S_mo_509162

open OMA.S_mo_509162
open MeasureTheory Set Filter
open scoped ContDiff Interval Topology

namespace OMA.P_mo_509162

theorem dr (a b t : ℝ) :
    HasDerivAt (fun x => sqRadius (x,a,b)) (2*t) t := by
  simpa [sqRadius, id] using (((hasDerivAt_id t).pow 2).add_const (a^2)).add_const (b^2)

theorem rp {a b t : ℝ} (h : sqRadius (t,a,b) ≠ 0) (e : ℝ) :
    HasDerivAt (fun x => sqRadius (x,a,b)^e) (2*t*e*sqRadius (t,a,b)^(e-1)) t :=
  (dr a b t).rpow_const (Or.inl h)

theorem rad0 {p : Point} (h : sqRadius p = 0) : p = 0 := by
  rcases p with ⟨x,y,z⟩
  simp only [sqRadius] at h
  have hx : x = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg z]
  have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  simp [hx,hy,hz]

theorem rad_pos {p : Point} (h : p ≠ 0) : 0 < sqRadius p :=
  lt_of_le_of_ne (by unfold sqRadius; positivity) (Ne.symm (h ∘ rad0))

theorem shift {p : Point} (h : p ≠ 0) (e : ℝ) :
    sqRadius p ^ (e + 1) = sqRadius p ^ e * sqRadius p := by
  rw [Real.rpow_add (rad_pos h), Real.rpow_one]

theorem dpoly (a b t : ℝ) : HasDerivAt (fun x => poly (x,a,b)) (a*b) t := by
  simpa [poly, id] using ((hasDerivAt_id t).mul_const a).mul_const b

theorem df (a b t : ℝ) : HasDerivAt (fun x => f (x,a,b))
    (a*b*sqRadius (t,a,b)^(-(7:ℝ)/2)-7*t*poly (t,a,b)*sqRadius (t,a,b)^(-(9:ℝ)/2)) t := by
  by_cases h : sqRadius (t,a,b) = 0
  · have h0 := rad0 h
    have ha : a = 0 := congrArg (fun p : Point => p.2.1) h0
    simpa [ha, f, poly] using (hasDerivAt_const t (0:ℝ))
  · convert (dpoly a b t).mul (rp h (-(7:ℝ)/2)) using 1 <;>
      first | rfl | (norm_num [neg_div] <;> ring)

theorem fturn (p : Point) : f (turn p) = f p := by
  have h : sqRadius (turn p) = sqRadius p := by unfold sqRadius turn; ring
  rw [f, f, h]
  congr 1
  unfold poly turn
  ring

theorem dyrot (u : Point → ℝ) (p : Point) : dy u p = dx (fun q => u (turn (turn q))) (turn p) := rfl
theorem dzrot (u : Point → ℝ) (p : Point) : dz u p = dx (fun q => u (turn q)) (turn (turn p)) := rfl

theorem dfy (p : Point) : dy f p = dx f (turn p) := by simp only [dyrot, fturn]
theorem dfz (p : Point) : dz f p = dx f (turn (turn p)) := by simp only [dzrot, fturn]

theorem dfx_formula (p : Point) :
    dx f p = p.2.1*p.2.2*sqRadius p^(-(7:ℝ)/2)-7*p.1*poly p*sqRadius p^(-(9:ℝ)/2) :=
  (df p.2.1 p.2.2 p.1).deriv

theorem firstDiff (p : Point) : CoordinateDifferentiableAt f p := by
  exact ⟨(df p.2.1 p.2.2 p.1).differentiableAt,
    ((df p.2.2 p.1 p.2.1).congr_of_eventuallyEq (Eventually.of_forall fun x => (fturn (p.1,x,p.2.2)).symm)).differentiableAt,
    ((df p.1 p.2.1 p.2.2).congr_of_eventuallyEq (Eventually.of_forall fun x => fturn (x,p.1,p.2.1))).differentiableAt⟩

theorem dfdiff (p : Point) : CoordinateDifferentiableAt (dx f) p := by
  by_cases h : p = 0
  · subst p
    unfold CoordinateDifferentiableAt
    simp [dfx_formula, poly, differentiableAt_const]
  · have hq : sqRadius p ≠ 0 := (rad_pos h).ne'
    have hs : DifferentiableAt ℝ sqRadius p := by unfold sqRadius; fun_prop
    have hp : DifferentiableAt ℝ poly p := by unfold poly; fun_prop
    have h7 := hs.rpow_const (p := -(7:ℝ)/2) (Or.inl hq)
    have h9 := hs.rpow_const (p := -(9:ℝ)/2) (Or.inl hq)
    have hd : DifferentiableAt ℝ (dx f) p := by
      simp only [show dx f = _ from funext dfx_formula]
      fun_prop
    have hx : DifferentiableAt ℝ (fun t : ℝ => (t,p.2.1,p.2.2)) p.1 := by fun_prop
    have hy : DifferentiableAt ℝ (fun t : ℝ => (p.1,t,p.2.2)) p.2.1 := by fun_prop
    have hz : DifferentiableAt ℝ (fun t : ℝ => (p.1,p.2.1,t)) p.2.2 := by fun_prop
    exact ⟨DifferentiableAt.comp p.1 (g := dx f) hd hx,
      DifferentiableAt.comp p.2.1 (g := dx f) hd hy, DifferentiableAt.comp p.2.2 (g := dx f) hd hz⟩

theorem ddfx (p : Point) :
    dx (dx f) p = -21*poly p*sqRadius p^(-(9:ℝ)/2) +
      63*p.1^2*poly p*sqRadius p^(-(11:ℝ)/2) := by
  rcases p with ⟨t,a,b⟩
  change deriv (fun x => dx f (x,a,b)) t = _
  simp only [dfx_formula]
  by_cases h : sqRadius (t,a,b) = 0
  · have ha : a = 0 := congrArg (fun p : Point => p.2.1) (rad0 h)
    simp [ha, poly]
  · have H := (((hasDerivAt_const t (a*b)).mul (rp h (-(7:ℝ)/2))).sub
      ((((hasDerivAt_id t).const_mul 7).mul (dpoly a b t)).mul (rp h (-(9:ℝ)/2)))).deriv
    simp only [id] at H
    norm_num at H
    simp only [neg_div]
    refine H.trans ?_
    simp only [poly]
    ring

theorem lap (p : Point) : pointwiseLaplacian f p = 0 := by
  have ht : ∀ q : Point, poly (turn q) = poly q := by intro q; unfold poly turn; ring
  have hr : ∀ q : Point, sqRadius (turn q) = sqRadius q := by intro q; unfold sqRadius turn; ring
  unfold pointwiseLaplacian
  rw [dyrot, dzrot]
  simp only [dfy, dfz]
  change dx (dx f) p + dx (dx f) (turn p) + dx (dx f) (turn (turn p)) = 0
  simp only [ddfx, ht, hr]
  by_cases h : p = 0
  · simp [h, poly, turn]
  · have H : sqRadius p^(-(9:ℝ)/2) = sqRadius p^(-(11:ℝ)/2)*sqRadius p := by
      convert shift h (-(11:ℝ)/2) using 2 <;> norm_num
    rw [H]
    unfold turn sqRadius
    ring

theorem green (p : Point) :
    -7*currentX p = poly p*dx f p-f p*dx poly p := by
  rw [dfx_formula, f, currentX, show dx poly p = p.2.1*p.2.2 from
    (dpoly p.2.1 p.2.2 p.1).deriv]
  ring

theorem dcur (a b t : ℝ) :
    HasDerivAt (fun x => currentX (x,a,b))
      (3*(t*a*b)^2*sqRadius (t,a,b)^(-(9:ℝ)/2) -
        9*t^2*(t*a*b)^2*sqRadius (t,a,b)^(-(11:ℝ)/2)) t := by
  by_cases h : sqRadius (t,a,b) = 0
  · have ha : a = 0 := congrArg (fun p : Point => p.2.1) (rad0 h)
    simpa [ha, currentX, poly] using (hasDerivAt_const t (0:ℝ))
  · convert (((hasDerivAt_id t).mul ((dpoly a b t).pow 2)).mul (rp h (-(9:ℝ)/2))) using 1 <;>
      first | rfl | (norm_num [poly, id, neg_div] <;> ring)

theorem divzero (p : Point) : dx currentX p + dy currentY p + dz currentZ p = 0 := by
  rw [dyrot, dzrot]
  change dx currentX p + dx currentX (turn p) + dx currentX (turn (turn p)) = 0
  have H (q : Point) : dx currentX q = 3*poly q^2*sqRadius q^(-(9:ℝ)/2) -
      9*q.1^2*poly q^2*sqRadius q^(-(11:ℝ)/2) := (dcur q.2.1 q.2.2 q.1).deriv
  have ht (q : Point) : poly (turn q) = poly q := by unfold poly turn; ring
  have hr (q : Point) : sqRadius (turn q) = sqRadius q := by unfold sqRadius turn; ring
  simp only [H,ht,hr]
  by_cases h : p = 0
  · simp [h,poly,turn]
  · have hh : sqRadius p^(-(9:ℝ)/2) = sqRadius p^(-(11:ℝ)/2)*sqRadius p := by
      convert shift h (-(11:ℝ)/2) using 2 <;> norm_num
    rw [hh]
    unfold turn sqRadius
    ring

theorem slice (a b : ℝ) : ContDiff ℝ 1 (fun t => currentX (t,a,b)) := by
  by_cases ha : a = 0
  · simpa only [ha, currentX, poly, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0)] using
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0:ℝ)))
  by_cases hb : b = 0
  · simpa only [hb, currentX, poly, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0)] using
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0:ℝ)))
  have hq : ContDiff ℝ 1 (fun t => sqRadius (t,a,b)) := by unfold sqRadius; fun_prop
  have hp : ContDiff ℝ 1 (fun t => poly (t,a,b)) := by unfold poly; fun_prop
  have hr : ContDiff ℝ 1 (fun t => sqRadius (t,a,b)^(-(9:ℝ)/2)) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    exact hq.contDiffAt.rpow_const_of_ne fun h => ha (congrArg (fun p : Point => p.2.1) (rad0 h))
  unfold currentX
  fun_prop

theorem ftc (a b : ℝ) :
    (∫ t in (-1:ℝ)..1, dx currentX (t,a,b)) = flux a b :=
  intervalIntegral.integral_deriv_eq_sub (fun x _ => (slice a b).differentiable (by norm_num) x)
    (((slice a b).continuous_deriv (by norm_num)).intervalIntegrable _ _)

theorem fluxForm (a b : ℝ) :
    flux a b = 2*(a*b)^2*(1+a^2+b^2)^(-(9:ℝ)/2) := by
  unfold flux currentX poly sqRadius
  norm_num
  ring

theorem fluxCont : Continuous (Function.uncurry flux) := by
  have hp : Continuous (fun p : ℝ × ℝ => 1+p.1^2+p.2^2) := by fun_prop
  have hr : Continuous (fun p : ℝ × ℝ => (1+p.1^2+p.2^2)^(-(9:ℝ)/2)) :=
    hp.rpow_const fun p => Or.inl (by positivity)
  change Continuous (fun p : ℝ × ℝ => flux p.1 p.2)
  simp only [fluxForm]
  fun_prop

theorem fluxIntegralCont : Continuous (fun b => ∫ a in (-1:ℝ)..1, flux a b) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun b a => flux a b) (fluxCont.comp (show Continuous (fun p : ℝ × ℝ => (p.2,p.1)) by fun_prop)) _ _

theorem iterable : Iterable (fun t a b => dx currentX (t,a,b)) := by
  refine ⟨fun a b => ((slice a b).continuous_deriv (by norm_num)).intervalIntegrable _ _, ?_, ?_⟩
  · intro b
    simp_rw [ftc]
    exact (fluxCont.comp (show Continuous (fun a : ℝ => (a,b)) by fun_prop)).intervalIntegrable _ _
  · simp_rw [ftc]
    exact fluxIntegralCont.intervalIntegrable _ _

theorem flux_nonneg (a b : ℝ) : 0 ≤ flux a b := by rw [fluxForm]; positivity

theorem flux_pos : 0 < (∫ b in (-1:ℝ)..1, ∫ a in (-1:ℝ)..1, flux a b) := by
  apply intervalIntegral.integral_pos (by norm_num) fluxIntegralCont.continuousOn
  · exact fun b _ => intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun a => flux_nonneg a b)
  · refine ⟨1, right_mem_Icc.mpr (by norm_num), ?_⟩
    apply intervalIntegral.integral_pos (by norm_num)
      (fluxCont.comp (show Continuous (fun a : ℝ => (a,(1:ℝ))) by fun_prop)).continuousOn
    · exact fun a _ => flux_nonneg a 1
    · refine ⟨1, right_mem_Icc.mpr (by norm_num), ?_⟩
      change 0 < flux 1 1
      rw [fluxForm]
      positivity

theorem noCyclic (D : Submodule ℝ (Point → ℝ)) (J : D →ₗ[ℝ] ℝ)
    (hx : dx currentX ∈ D) (hy : dy currentY ∈ D) (hz : dz currentZ ∈ D) :
    ¬ CyclicFubini D J := by
  rintro ⟨hX,hY,hZ⟩
  let x : D := ⟨_,hx⟩
  let y : D := ⟨_,hy⟩
  let z : D := ⟨_,hz⟩
  have hsum : x+y+z = 0 := Subtype.ext (funext divzero)
  have h1 := hX x iterable
  have h2 := hY y iterable
  have h3 := hZ z iterable
  change J x = iteratedX (dx currentX) at h1
  change J y = iteratedX (dx currentX) at h2
  change J z = iteratedX (dx currentX) at h3
  have hp := flux_pos
  have H := congrArg J hsum
  rw [map_add, map_add, map_zero, h1,h2,h3] at H
  unfold iteratedX at H
  simp_rw [ftc] at H
  linarith

end OMA.P_mo_509162

namespace OMA.P_mo_509162

theorem cubeLower {t : ℝ} (ht : 0 < t) {p : Point}
    (hp : p ∈ Icc t (2*t) ×ˢ (Icc t (2*t) ×ˢ Icc t (2*t))) :
    1 / (4^7*t^4) ≤ f p := by
  rcases hp with ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hz,hz'⟩⟩
  have hxp := ht.trans_le hx
  have hyp := ht.trans_le hy
  have hzp := ht.trans_le hz
  have hq : 0 < sqRadius p := by unfold sqRadius; positivity
  have hq' : sqRadius p ≤ (4*t)^2 := by
    unfold sqRadius
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 2*t+p.1 by linarith),
      mul_nonneg (sub_nonneg.mpr hy') (show 0 ≤ 2*t+p.2.1 by linarith),
      mul_nonneg (sub_nonneg.mpr hz') (show 0 ≤ 2*t+p.2.2 by linarith)]
  have hr := Real.rpow_le_rpow_of_nonpos hq hq' (show -(7:ℝ)/2 ≤ 0 by norm_num)
  have he : ((4*t)^2)^(-(7:ℝ)/2) = ((4*t)^7)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 4*t)]
    norm_num
    <;> rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [he] at hr
  have hab : t*t ≤ p.1*p.2.1 := mul_le_mul hx hy ht.le (ht.le.trans hx)
  have hp' : t^3 ≤ poly p := by
    rw [pow_succ, pow_two, poly]
    exact mul_le_mul hab hz ht.le (by positivity)
  have H := mul_le_mul hp' hr (by positivity) (by unfold poly; positivity)
  calc
    _ = t^3 * ((4*t)^7)⁻¹ := by field_simp [ht.ne'] <;> ring
    _ ≤ f p := H

theorem cubeBall {t r : ℝ} (ht : 0 < t) (hb : 2*t < r) :
    Icc t (2*t) ×ˢ (Icc t (2*t) ×ˢ Icc t (2*t)) ⊆ Metric.ball (0 : Point) r := by
  rintro p ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hz,hz'⟩⟩
  change dist p (0:Point) < r
  simp only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero, max_lt_iff,
    abs_of_pos (ht.trans_le hx), abs_of_pos (ht.trans_le hy), abs_of_pos (ht.trans_le hz)]
  exact ⟨hx'.trans_lt hb, hy'.trans_lt hb, hz'.trans_lt hb⟩

theorem noInt (r : ℝ) (hr : 0 < r) : ¬ IntegrableOn f (Metric.ball (0:Point) r) := by
  intro h
  let U := Metric.ball (0:Point) r
  let B := ∫ p in U, ‖f p‖
  let t := min (r/4) (1/(4^7*(|B|+1)))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htr : 2*t < r := by have T : t ≤ r / 4 := min_le_left _ _; linarith
  have htB : t ≤ 1/(4^7*(|B|+1)) := min_le_right _ _
  let C := Icc t (2*t) ×ˢ (Icc t (2*t) ×ˢ Icc t (2*t))
  have hC : C ⊆ U := cubeBall ht htr
  have hmeas : MeasurableSet C := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hvol : volume C = ENNReal.ofReal (t^3) := by
    simp only [C, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    rw [show 2*t-t=t by ring, ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul ht.le]
    congr 1
    ring
  have hn : IntegrableOn (fun p => ‖f p‖) U := h.norm
  have hlo := setIntegral_ge_of_const_le_real hmeas
    (show volume C ≠ ⊤ by rw [hvol]; exact ENNReal.ofReal_ne_top)
    (fun p hp => (cubeLower ht hp).trans (le_abs_self (f p))) (hn.mono_set hC)
  have hhi : (∫ p in C, ‖f p‖) ≤ B :=
    setIntegral_mono_set hn (Eventually.of_forall fun p => norm_nonneg _) hC.eventuallyLE
  rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)] at hlo
  have H : 1 / (4^7*t) ≤ B := by
    calc
      _ = (1 / (4^7*t^4)) * t^3 := by field_simp <;> ring
      _ ≤ B := hlo.trans hhi
  have H' : |B| + 1 ≤ 1 / (4^7*t) := by
    apply (le_div_iff₀ (by positivity)).2
    have T := (le_div_iff₀ (show 0 < 4^7*(|B|+1) by positivity)).1 htB
    linarith only [show (|B|+1)*(4^7*t) = t*(4^7*(|B|+1)) by ring, T]
  linarith [le_abs_self B]

theorem noCont : ¬ ContinuousAt f (0,0,0) := by
  intro h
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousAt_iff.mp h 1 zero_lt_one
  let t := min (δ/4) (1/16)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have htδ : 2*t < δ := by have := min_le_left (δ/4) (1/16); linarith
  have ht' : t ≤ 1/16 := min_le_right _ _
  have hp : (t,t,t) ∈ Icc t (2*t) ×ˢ (Icc t (2*t) ×ˢ Icc t (2*t)) :=
    ⟨⟨le_rfl,by linarith⟩,⟨le_rfl,by linarith⟩,⟨le_rfl,by linarith⟩⟩
  have H := hb (cubeBall ht htδ hp)
  simp only [Real.dist_eq, f, poly, Prod.fst_zero, Prod.snd_zero] at H
  have H' : f (t,t,t) < 1 := by
    apply (le_abs_self _).trans_lt
    simpa [f,poly] using H
  have H'' := (div_le_iff₀ (show 0 < 4^7*t^4 by positivity)).1
    ((cubeLower ht hp).trans H'.le)
  have K := pow_le_pow_left₀ ht.le ht' 4
  norm_num at K H''
  nlinarith

theorem localNoInt {g : Point → ℝ} {c r : ℝ} (hc : c ≠ 0) (hr : 0 < r)
    (hg : g =ᶠ[𝓝 (0:Point)] fun _ => c) :
    ¬ IntegrableOn (fun p => f p*g p) (Metric.ball (0:Point) r) := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hg
  let s := min δ r
  have hs : 0 < s := lt_min hδ hr
  intro H
  have H' := H.mono_set (Metric.ball_subset_ball (min_le_right δ r))
  have H'' : IntegrableOn (fun p => f p*c) (Metric.ball (0:Point) s) :=
    H'.congr_fun (fun p hp => by
      have he : g p = c := hball (Metric.ball_subset_ball (min_le_left δ r) hp)
      simp only [he]) Metric.isOpen_ball.measurableSet
  exact noInt s hs (by simpa [IntegrableOn, mul_assoc, hc] using H''.mul_const c⁻¹)

theorem localDeriv {u v : Point → ℝ} {p : Point} (h : u =ᶠ[𝓝 p] v) :
    dx u p = dx v p ∧ dy u p = dy v p ∧ dz u p = dz v p := by
  have hx : Tendsto (fun t : ℝ => (t,p.2.1,p.2.2)) (𝓝 p.1) (𝓝 p) :=
    (show Continuous (fun t : ℝ => (t,p.2.1,p.2.2)) by fun_prop).continuousAt
  have hy : Tendsto (fun t : ℝ => (p.1,t,p.2.2)) (𝓝 p.2.1) (𝓝 p) :=
    (show Continuous (fun t : ℝ => (p.1,t,p.2.2)) by fun_prop).continuousAt
  have hz : Tendsto (fun t : ℝ => (p.1,p.2.1,t)) (𝓝 p.2.2) (𝓝 p) :=
    (show Continuous (fun t : ℝ => (p.1,p.2.1,t)) by fun_prop).continuousAt
  exact ⟨(h.comp_tendsto hx).deriv_eq, (h.comp_tendsto hy).deriv_eq,
    (h.comp_tendsto hz).deriv_eq⟩

theorem localLap {u v : Point → ℝ} {p : Point} (h : u =ᶠ[𝓝 p] v) :
    pointwiseLaplacian u =ᶠ[𝓝 p] pointwiseLaplacian v := by
  have H := eventually_eventually_nhds.mpr h
  have hx : dx u =ᶠ[𝓝 p] dx v := H.mono fun q hq => (localDeriv hq).1
  have hy : dy u =ᶠ[𝓝 p] dy v := H.mono fun q hq => (localDeriv hq).2.1
  have hz : dz u =ᶠ[𝓝 p] dz v := H.mono fun q hq => (localDeriv hq).2.2
  exact (eventually_eventually_nhds.mpr hx).mp ((eventually_eventually_nhds.mpr hy).mp
    ((eventually_eventually_nhds.mpr hz).mono fun q hz' hy' hx' => by
      unfold pointwiseLaplacian
      rw [(localDeriv hx').1, (localDeriv hy').2.1, (localDeriv hz').2.2]))

theorem tests (r : ℝ) (hr : 0 < r) :
    (∃ φ, TestFunctionIn (Metric.ball (0:Point) r) φ ∧
      ¬ IntegrableOn (fun p => f p*φ p) (Metric.ball (0:Point) r)) ∧
    (∃ ψ, TestFunctionIn (Metric.ball (0:Point) r) ψ ∧
      ¬ IntegrableOn (fun p => f p*pointwiseLaplacian ψ p) (Metric.ball (0:Point) r)) := by
  let b : ContDiffBump (0:Point) := ⟨r/4,r/2,by positivity,by linarith⟩
  have hb : tsupport (b : Point → ℝ) ⊆ Metric.ball (0:Point) r := by
    rw [b.tsupport_eq]
    exact Metric.closedBall_subset_ball (by dsimp [b]; linarith)
  have he : (b : Point → ℝ) =ᶠ[𝓝 (0:Point)] fun _ => 1 := b.eventuallyEq_one
  let k : Point → ℝ := fun p => p.1^2
  let ψ : Point → ℝ := b * k
  have hk : ContDiff ℝ ∞ k := by unfold k; fun_prop
  have hψ : ψ =ᶠ[𝓝 (0:Point)] k := he.mono fun p hp => by
    change b p = 1 at hp
    simp [ψ, hp]
  have hl : pointwiseLaplacian k = fun _ => 2 := by
    funext p
    have hx : dx k = fun q => 2*q.1 := by
      funext q
      simpa [dx,k,id] using ((hasDerivAt_id q.1).pow 2).deriv
    have hy : dy k = 0 := by funext q; simp [dy,k]
    have hz : dz k = 0 := by funext q; simp [dz,k]
    unfold pointwiseLaplacian
    rw [hx,hy,hz]
    simp [dx,dy,dz,deriv_const_mul_field]
  exact ⟨⟨b, ⟨b.contDiff,b.hasCompactSupport,hb⟩, localNoInt one_ne_zero hr he⟩,
    ⟨ψ, ⟨b.contDiff.mul hk,b.hasCompactSupport.mul_right,tsupport_mul_subset_left.trans hb⟩,
      localNoInt (by norm_num) hr (hl ▸ localLap hψ)⟩⟩

theorem polyTurn (p : Point) : poly (turn p) = poly p := by unfold poly turn; ring

theorem coordTurn (u : Point → ℝ) (p : Point) :
    CoordinateDifferentiableAt u (turn p) →
      CoordinateDifferentiableAt (fun q => u (turn q)) p :=
  fun ⟨a,b,c⟩ => ⟨c,a,b⟩

end OMA.P_mo_509162

open OMA.P_mo_509162

theorem OMA.solution : type_of% @OMA.S_mo_509162.main := by
  refine ⟨?_, noCont, ?_, ?_, divzero, ?_, noCyclic⟩
  · intro p
    refine ⟨firstDiff p, dfdiff p, ?_, ?_, lap p⟩
    · rw [show dy f = _ from funext dfy]
      exact coordTurn _ _ (dfdiff _)
    · rw [show dz f = _ from funext dfz]
      exact coordTurn _ _ (coordTurn _ _ (dfdiff _))
  · intro r hr
    exact ⟨noInt r hr, tests r hr⟩
  · intro p
    refine ⟨green p, ?_, ?_⟩
    · simpa only [polyTurn,fturn,dfy,dyrot,currentY] using green (turn p)
    · simpa only [polyTurn,fturn,dfz,dzrot,currentZ] using green (turn (turn p))
  · intro a b
    exact ⟨slice a b, ftc a b, ftc a b, ftc a b⟩
