import OMAStatements.S_mo_265852
import Mathlib

open OMA.S_mo_265852 MeasureTheory Filter Set Metric
open scoped ContDiff Topology Interval

namespace OMA

-- Integrate over a fixed compact interval, differentiating the parameter
-- under the integral. A compact cylinder supplies the local uniform bound.
private theorem intDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : Plane × ℝ → E) (h : ContDiff ℝ ∞ F) :
    ∃ D : Plane × ℝ → Plane →L[ℝ] E, ContDiff ℝ ∞ D ∧
      ∀ p : Plane, HasFDerivAt (fun q : Plane => ∫ t in (0 : ℝ)..1, F (q,t))
        (∫ t in (0 : ℝ)..1, D (p,t)) p := by
  let D := fun z : Plane × ℝ => (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ Plane ℝ)
  have hd : ContDiff ℝ ∞ D :=
    (h.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
  refine ⟨D, hd, fun p => ?_⟩
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p 1).prod
    (isCompact_uIcc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hd.continuous.continuousOn
  have hc (q : Plane) : Continuous (fun t => F (q,t)) :=
    h.continuous.comp (continuous_const.prodMk continuous_id)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun q t => F (q,t)) (F' := fun q t => D (q,t)) (bound := fun _ => C)
    (closedBall_mem_nhds p zero_lt_one)
    (Eventually.of_forall fun q => (hc q).aestronglyMeasurable)
    ((hc p).intervalIntegrable _ _)
    (hd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun t ht q hq => hC (q,t) ⟨hq, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (Eventually.of_forall fun t _ q _ => ?_)
  exact ((h.differentiable (by simp)) (q,t)).hasFDerivAt.comp q
    ((hasFDerivAt_id q).prodMk (hasFDerivAt_const (𝕜 := ℝ) t q))

private theorem smoothInt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : Plane × ℝ → E) (h : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : Plane => ∫ t in (0 : ℝ)..1, F (p,t)) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing E with
  | zero =>
    obtain ⟨D, _, diff⟩ := intDeriv F h
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun p => (diff p).continuousAt
  | succ n ih =>
    obtain ⟨D, hd, diff⟩ := intDeriv F h
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    exact ⟨_, ih D hd, diff⟩

private abbrev Sm (f : Coeff) := ContDiff ℝ ∞ f

private theorem sx {f : Coeff} (h : Sm f) : Sm (dx f) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem sy {f : Coeff} (h : Sm f) : Sm (dy f) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem dif {f : Coeff} (h : Sm f) : Differentiable ℝ f :=
  h.differentiable (by simp)

private theorem xline {f : Coeff} (h : Sm f) (x y : ℝ) :
    HasDerivAt (fun t => f (t,y)) (dx f (x,y)) x :=
  (dif h (x,y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))

private theorem yline {f : Coeff} (h : Sm f) (x y : ℝ) :
    HasDerivAt (fun t => f (x,t)) (dy f (x,y)) y :=
  (dif h (x,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))

private theorem mixed {f : Coeff} (h : Sm f) : dx (dy f) = dy (dx f) := by
  funext p
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  unfold dx dy
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using h.contDiffAt.isSymmSndFDerivAt (x := p)
    (by simp [minSmoothness]; exact WithTop.coe_le_coe.mpr le_top) (1,0) (0,1)

private theorem subX {f g : Coeff} (hf : Sm f) (hg : Sm g) :
    dx (f - g) = dx f - dx g := by
  funext p
  simp only [dx, fderiv_sub (dif hf p) (dif hg p)]
  rfl

private theorem subY {f g : Coeff} (hf : Sm f) (hg : Sm g) :
    dy (f - g) = dy f - dy g := by
  funext p
  simp only [dy, fderiv_sub (dif hf p) (dif hg p)]
  rfl

private theorem addX {f g : Coeff} (hf : Sm f) (hg : Sm g) :
    dx (f + g) = dx f + dx g := by
  funext p
  simp only [dx, fderiv_add (dif hf p) (dif hg p)]
  rfl

private theorem addY {f g : Coeff} (hf : Sm f) (hg : Sm g) :
    dy (f + g) = dy f + dy g := by
  funext p
  simp only [dy, fderiv_add (dif hf p) (dif hg p)]
  rfl

private noncomputable def ix (f : Coeff) : Coeff :=
  fun p => ∫ t in (0 : ℝ)..p.1, f (t,p.2)

private noncomputable def iy (f : Coeff) : Coeff :=
  fun p => ∫ t in (0 : ℝ)..p.2, f (p.1,t)

private theorem primX {f : Coeff} (h : Sm f) : Sm (ix f) ∧ dx (ix f) = f := by
  have hi : Sm (ix f) := by
    have he : ix f = fun p : Plane => p.1 • ∫ t in (0 : ℝ)..1, f (p.1*t,p.2) := by
      funext p
      rw [intervalIntegral.smul_integral_comp_mul_left (fun t => f (t,p.2))]
      simp [ix]
    rw [he]
    exact contDiff_fst.smul (smoothInt (fun z => f (z.1.1*z.2,z.1.2))
      (h.comp (by fun_prop)))
  refine ⟨hi, ?_⟩
  funext ⟨x,y⟩
  have hc : Continuous (fun t => f (t,y)) :=
    h.continuous.comp (continuous_id.prodMk continuous_const)
  exact (xline hi x y).unique (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 x) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)

private theorem primY {f : Coeff} (h : Sm f) : Sm (iy f) ∧ dy (iy f) = f := by
  have hi : Sm (iy f) := by
    have he : iy f = fun p : Plane => p.2 • ∫ t in (0 : ℝ)..1, f (p.1,p.2*t) := by
      funext p
      rw [intervalIntegral.smul_integral_comp_mul_left (fun t => f (p.1,t))]
      simp [iy]
    rw [he]
    exact contDiff_snd.smul (smoothInt (fun z => f (z.1.1,z.1.2*z.2))
      (h.comp (by fun_prop)))
  refine ⟨hi, ?_⟩
  funext ⟨x,y⟩
  have hc : Continuous (fun t => f (x,t)) :=
    h.continuous.comp (continuous_const.prodMk continuous_id)
  exact (yline hi x y).unique (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 y) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)

private theorem flatX {f : Coeff} (hf : Sm f) (hx : dx f = 0) (x y : ℝ) :
    f (x,y) = f (0,y) :=
  is_const_of_deriv_eq_zero (f := fun t => f (t,y))
    (fun t => (xline hf t y).differentiableAt)
    (fun t => (xline hf t y).deriv.trans (congrFun hx (t,y))) x 0

private theorem flat {f : Coeff} (hf : Sm f) (hx : dx f = 0) (hy : dy f = 0) :
    f = fun _ => f (0,0) := by
  funext ⟨x,y⟩
  rw [flatX hf hx x y]
  exact is_const_of_deriv_eq_zero (f := fun t => f (0,t))
    (fun t => (yline hf 0 t).differentiableAt)
    (fun t => (yline hf 0 t).deriv.trans (congrFun hy (0,t))) y 0

-- Solve for a gradient by integrating horizontally, then correcting vertically.
private theorem gradient {u v : Coeff} (hu : Sm u) (hv : Sm v) (hc : dx v = dy u) :
    ∃ f, Sm f ∧ dx f = u ∧ dy f = v := by
  obtain ⟨hi,hi'⟩ := primX hu
  let r := v - dy (ix u)
  have hr : Sm r := hv.sub (sy hi)
  have he : dx r = 0 := by
    unfold r
    rw [subX hv (sy hi), mixed hi, hi', hc, sub_self]
  obtain ⟨hj,hj'⟩ := primY hr
  have hzero : dx (iy r) = 0 := by
    funext ⟨x,y⟩
    apply (xline hj x y).unique
    have e : (fun t => iy r (t,y)) = fun _ => iy r (0,y) := by
      funext t
      simp only [iy, flatX hr he t]
    rw [e]
    exact hasDerivAt_const _ _
  refine ⟨ix u + iy r, hi.add hj, ?_, ?_⟩
  · rw [addX hi hj, hi', hzero, add_zero]
  · rw [addY hi hj, hj', show r = v - dy (ix u) from rfl]
    abel

-- The missing Hessian entry h = f_yy must satisfy h_x = v_y and h_y = v_x - u_y.
private theorem exactOne {u v : Coeff} (hu : Sm u) (hv : Sm v) :
    degreeTwo u v = 0 ↔ ∃ f, Sm f ∧ A f = u ∧ B f = v := by
  unfold degreeTwo A B
  rw [sub_eq_zero]
  constructor
  · intro he
    have hc : dx (dx v - dy u) = dy (dy v) := by
      rw [subX (sx hv) (sy hu), ← he]
      abel
    obtain ⟨h,hh,hx,hy⟩ := gradient (sy hv) (show Sm (dx v - dy u) from (sx hv).sub (sy hu)) hc
    have h1 : dx v = dy (u+h) := by
      rw [addY hu hh, hy]
      abel
    obtain ⟨s,hs,hsx,hsy⟩ := gradient (show Sm (u+h) from hu.add hh) hv h1
    obtain ⟨t,ht,htx,hty⟩ := gradient hv hh hx
    obtain ⟨f,hf,hfx,hfy⟩ := gradient hs ht (htx.trans hsy.symm)
    exact ⟨f,hf,by rw [hfx, hfy, hsx, hty, add_sub_cancel_right], by rw [hfy, htx]⟩
  · rintro ⟨f,hf,rfl,rfl⟩
    rw [subY (sx (sx hf)) (sy (sy hf)), subX (sy (sx (sx hf))) (sy (sy (sy hf))),
      ← mixed (sx hf), ← mixed hf, mixed (sy (sy hf)), mixed (sy hf)]

private theorem exactTwo {w : Coeff} (hw : Sm w) :
    ∃ u v, Sm u ∧ Sm v ∧ degreeTwo u v = w := by
  obtain ⟨hs,hsx⟩ := primX (show Sm (-w) from hw.neg)
  obtain ⟨ht,hty⟩ := primY hs
  refine ⟨iy (ix (-w)), 0, ht, contDiff_const, ?_⟩
  have hdx0 : dx 0 = 0 := by
    funext p
    change fderiv ℝ (fun _ : Plane => (0 : ℂ)) p (1, 0) = 0
    simp
  have hdy0 : dy 0 = 0 := by
    funext p
    change fderiv ℝ (fun _ : Plane => (0 : ℂ)) p (0, 1) = 0
    simp
  have z : A 0 = 0 := by
    funext p
    show dx (dx 0) p - dy (dy 0) p = 0
    rw [hdx0, hdy0, hdx0, hdy0]
    simp
  rw [degreeTwo, z, B, hty, hsx, zero_sub, neg_neg]

private noncomputable def poly (a b c d : ℂ) : Coeff :=
  fun p => a + b * p.1 + c * p.2 + d * ((p.1 : ℂ)^2 + (p.2 : ℂ)^2)

private theorem polyData (a b c d : ℂ) :
    Sm (poly a b c d) ∧
    dx (poly a b c d) = (fun p => b + 2*d*p.1) ∧
    dy (poly a b c d) = (fun p => c + 2*d*p.2) ∧
    dx (dx (poly a b c d)) = (fun _ => 2*d) ∧
    dy (dy (poly a b c d)) = (fun _ => 2*d) ∧
    dx (dy (poly a b c d)) = 0 := by
  have hp : Sm (poly a b c d) := by
    unfold Sm poly
    change ContDiff ℝ ∞ (fun p : Plane => a + b * Complex.ofRealCLM p.1 +
      c * Complex.ofRealCLM p.2 + d * ((Complex.ofRealCLM p.1)^2 + (Complex.ofRealCLM p.2)^2))
    fun_prop
  have lin (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have hx : dx (poly a b c d) = fun p => b + 2*d*p.1 := by
    funext ⟨x,y⟩
    have ht := (((hasDerivAt_const x a).add ((lin x).const_mul b)).add
      (hasDerivAt_const x (c*y))).add
      ((((lin x).pow 2).add (hasDerivAt_const x ((y : ℂ)^2))).const_mul d)
    exact ((xline hp x y).unique ht).trans (by norm_num; ring)
  have hy : dy (poly a b c d) = fun p => c + 2*d*p.2 := by
    funext ⟨x,y⟩
    have ht := ((hasDerivAt_const y (a+b*x)).add ((lin y).const_mul c)).add
      (((hasDerivAt_const y ((x : ℂ)^2)).add ((lin y).pow 2)).const_mul d)
    exact ((yline hp x y).unique ht).trans (by norm_num; ring)
  refine ⟨hp,hx,hy,?_,?_,?_⟩
  · funext ⟨x,y⟩
    have ht := xline (sx hp) x y
    rw [hx] at ht ⊢
    exact (ht.unique ((hasDerivAt_const x b).add ((lin x).const_mul (2*d)))).trans (by simp)
  · funext ⟨x,y⟩
    have ht := yline (sy hp) x y
    rw [hy] at ht ⊢
    exact (ht.unique ((hasDerivAt_const y c).add ((lin y).const_mul (2*d)))).trans (by simp)
  · funext ⟨x,y⟩
    have ht := xline (sy hp) x y
    rw [hy] at ht ⊢
    exact ht.unique (hasDerivAt_const x (c + 2*d*y))

private theorem kernel {f : Coeff} (hf : Sm f) :
    A f = 0 ∧ B f = 0 ↔ ∃ a b c d : ℂ, ∀ x y : ℝ,
      f (x,y) = a + b * x + c * y + d * ((x : ℂ)^2 + (y : ℂ)^2) := by
  unfold A B
  rw [sub_eq_zero]
  constructor
  · rintro ⟨he,hxy⟩
    have hyx := (mixed hf).symm.trans hxy
    have hz : dx (0 : Coeff) = 0 := by funext p; simp [dx]
    have hw : dy (0 : Coeff) = 0 := by funext p; simp [dy]
    have hc := flat (sx (sx hf))
      (by rw [he, mixed (sy hf), hxy, hw])
      (by rw [← mixed (sx hf), hyx, hz])
    let d := dx (dx f) (0,0) / 2
    let b := dx f (0,0)
    let c := dy f (0,0)
    let q := poly 0 b c d
    obtain ⟨hq,qx,qy,qxx,qyy,qxy⟩ := polyData 0 b c d
    have hxx : dx (dx f) = dx (dx q) := by
      rw [show dx (dx q) = _ from qxx]
      exact hc.trans (by funext p; dsimp [d]; ring)
    have hyy : dy (dy f) = dy (dy q) :=
      he.symm.trans (hxx.trans (qxx.trans qyy.symm))
    have gx : dx f - dx q = 0 := by
      have hg := flat (show Sm (dx f - dx q) from (sx hf).sub (sx hq))
        (by rw [subX (sx hf) (sx hq), hxx, sub_self])
        (by rw [subY (sx hf) (sx hq), hyx, ← mixed hq, qxy, sub_self])
      rw [hg]
      funext p
      simp [q, qx, b]
    have gy : dy f - dy q = 0 := by
      have hg := flat (show Sm (dy f - dy q) from (sy hf).sub (sy hq))
        (by rw [subX (sy hf) (sy hq), hxy, qxy, sub_self])
        (by rw [subY (sy hf) (sy hq), hyy, sub_self])
      rw [hg]
      funext p
      simp [q, qy, c]
    have hg := flat (show Sm (f - q) from hf.sub hq)
      ((subX hf hq).trans gx) ((subY hf hq).trans gy)
    refine ⟨(f-q) (0,0), b, c, d, fun x y => ?_⟩
    have ht := congrFun hg (x,y)
    change f (x,y) - q (x,y) = (f-q) (0,0) at ht
    rw [← ht]
    dsimp [q, poly]
    ring
  · rintro ⟨a,b,c,d,h⟩
    have he : f = poly a b c d := by funext ⟨x,y⟩; exact h x y
    obtain ⟨_,_,_,hxx,hyy,hxy⟩ := polyData a b c d
    rw [he]
    exact ⟨hxx.trans hyy.symm, hxy⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_265852.main :=
  ⟨fun _ _ hu hv => OMA.exactOne hu hv, fun _ hw => OMA.exactTwo hw, fun _ hf => OMA.kernel hf⟩
