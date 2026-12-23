import OMAStatements.S_mo_469342
import Mathlib

/-!
# A circle-valued homotopy minimum with a square-root gradient
Source: https://mathoverflow.net/questions/469342
Credit: @Cameron-Lyons

Use the planar hodograph with potential sqrt(s²+t²) (s²-t²), then
globalize by slit tori. For the planar background see Iwaniec and
Manfredi, Regularity of p-harmonic functions on the plane, and Lindqvist,
Notes on the p-Laplace equation, §7. The conjugate coordinate gives
a particularly simple metric on the compact source. Off the two
branch points its area factor cancels the weight in the weak equation.

The two pieces of the argument have different conclusions. Great
circles give weak solutions for every round sphere. The length bound
also gives homotopy-class minimality for the circle target.
-/

namespace OMA.S_mo_469342

open Filter Set Function MeasureTheory Real
open scoped Topology BigOperators Real ContDiff

noncomputable section

/-! ## The direction map is a bijection -/

lemma slope_bij : Bijective slopeMap := by
  constructor
  · intro x y h
    unfold slopeMap at h
    have k := (div_eq_div_iff (by positivity : (3:ℝ)+x^2 ≠ 0)
      (by positivity : (3:ℝ)+y^2 ≠ 0)).mp h
    have p : 0 < 3 + 5*(x^2+y^2) + 4*(x+y)^2 + 3*x^2*y^2 := by positivity
    have e : (x-y)*(3 + 5*(x^2+y^2) + 4*(x+y)^2 + 3*x^2*y^2) = 0 := by
      linear_combination -k
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right p.ne')
  · intro y
    have hc : Continuous slopeMap := by
      unfold slopeMap
      exact Continuous.div (by fun_prop) (by fun_prop) (by intro t; positivity)
    have hp : 0 ≤ 3*|y| := by positivity
    have hm : slopeMap (3*|y|) ≤ -|y| := by
      unfold slopeMap
      rw [div_le_iff₀ (by positivity)]
      nlinarith [show 0 ≤ |y|^3 by positivity]
    have hn : slopeMap (-(3*|y|)) = -slopeMap (3*|y|) := by
      unfold slopeMap
      rw [neg_sq]
      ring
    obtain ⟨z, -, hz⟩ := intermediate_value_Icc' (neg_le_self hp) hc.continuousOn
      (show y ∈ Icc (slopeMap (3*|y|)) (slopeMap (-(3*|y|))) from
        ⟨hm.trans (neg_abs_le _), (le_abs_self _).trans (by linarith)⟩)
    exact ⟨z,hz⟩

/-! ## Differentials in polar parameters -/

lemma chartDeriv (r b : ℝ) :
    dr X r b = 2*r*cos b*(1+2*cos b^2) ∧
    dr Y r b = -2*r*sin b*(1+2*sin b^2) ∧
    dr U r b = 6*r^2*(cos b^2-sin b^2) ∧
    dr V r b = -8*r^7*cos b*sin b ∧
    db X r b = -r^2*sin b*(1+6*cos b^2) ∧
    db Y r b = -r^2*cos b*(1+6*sin b^2) ∧
    db U r b = -8*r^3*sin b*cos b ∧
    db V r b = -r^8*(cos b^2-sin b^2) := by
  have h := hasDerivAt_id' r
  have c := hasDerivAt_cos b
  have s := hasDerivAt_sin b
  unfold dr db X Y U V
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · convert! (((h.pow 2).mul_const _).mul_const _).deriv using 1
    ring
  · convert! ((((h.pow 2).neg).mul_const _).mul_const _).deriv using 1
    ring
  · convert! (((h.pow 3).const_mul 2).mul_const _).deriv using 1
    ring
  · convert! ((((h.pow 8).neg).mul_const _).mul_const _).deriv using 1
    ring
  · convert! ((c.const_mul (r^2)).mul (((c.pow 2).const_mul 2).const_add 1)).deriv using 1
    simp only [Pi.pow_apply]
    ring
  · convert! ((s.const_mul (-r^2)).mul (((s.pow 2).const_mul 2).const_add 1)).deriv using 1
    simp only [Pi.pow_apply]
    ring
  · convert! (((c.pow 2).sub (s.pow 2)).const_mul (2*r^3)).deriv using 1
    ring
  · convert! ((c.const_mul (-r^8)).mul s).deriv using 1
    ring

/-! ## The orthogonal pair and the nonvanishing Jacobian -/

lemma atlas {r : ℝ} (hr : 0 < r) (b : ℝ) : transition r b := by
  obtain ⟨rx,ry,ru,rv,bx,by',bu,bv⟩ := chartDeriv r b
  have h := sin_sq_add_cos_sq b
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [rx,ry,bx,by']
    have pos : 0 < cos b ^ 2 * (1+2*cos b^2) * (1+6*sin b^2) +
        sin b ^ 2 * (1+2*sin b^2) * (1+6*cos b^2) := by
      by_cases e : cos b = 0
      · have : sin b ≠ 0 := by intro hs; simp [hs,e] at h
        positivity
      · positivity
    apply lt_of_eq_of_lt _ (mul_neg_of_neg_of_pos (show -2*r^3 < 0 by
      exact mul_neg_of_neg_of_pos (by norm_num) (by positivity)) pos)
    ring
  · intro d hd
    rcases (show d = dr ∨ d = db by simpa using hd) with rfl | rfl
    · rw [rx,ry,ru,rv]
      constructor
      · linear_combination 4*r^2*(sin b^2-cos b^2)*h
      · linear_combination 4*r^7*cos b*sin b*h
    · rw [bx,by',bu,bv]
      constructor
      · linear_combination 6*r^3*sin b*cos b*h
      · ring
  · unfold X Y
    have q (z : ℝ) : r^4*z^2 ≤ (r^2*z*(1+2*z^2))^2 := by
      nlinarith [show 0 ≤ r^4*z^4 by positivity,show 0 ≤ r^4*z^6 by positivity]
    linear_combination q (cos b) + q (sin b) - r^4*h
  · unfold U
    rw [abs_le]
    constructor
    · nlinarith [congrArg (fun z => r^3*z) h,show 0 ≤ r^3*cos b^2 by positivity]
    · nlinarith [congrArg (fun z => r^3*z) h,show 0 ≤ r^3*sin b^2 by positivity]
  · linear_combination r^2*h

/-! ## An ellipse through every punctured point -/

def P (q : ℝ × ℝ) (t : ℝ) := q.1^2*t^6 + 16*q.2^2*t^16

lemma coord_ne {q : ℝ × ℝ} (h : q ≠ (0,0)) : q.1 ≠ 0 ∨ q.2 ≠ 0 :=
  or_iff_not_imp_left.mpr (fun e f => h (Prod.ext (not_not.mp e) f))

lemma P_incr {q : ℝ × ℝ} (hq : q ≠ (0,0)) : StrictMonoOn (P q) (Ioi 0) := by
  intro a ha b _ hab
  have ha' := (mem_Ioi.mp ha).le
  have h := pow_lt_pow_left₀ hab ha' (by decide : 6 ≠ (0:ℕ))
  have k := pow_lt_pow_left₀ hab ha' (by decide : 16 ≠ (0:ℕ))
  unfold P
  rcases coord_ne hq with u | v
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (by positivity))
      (mul_le_mul_of_nonneg_left k.le (by positivity))
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (by positivity))
      (mul_lt_mul_of_pos_left k (by positivity))

lemma root_exists {q : ℝ × ℝ} (hq : q ≠ (0,0)) : ∃ t > 0, P q t = 4 := by
  have ht : Tendsto (P q) atTop atTop := by
    unfold P
    rcases coord_ne hq with u | v
    · exact tendsto_atTop_mono (fun x => le_add_of_nonneg_right (by positivity))
        ((tendsto_pow_atTop (by decide : 6 ≠ (0:ℕ))).const_mul_atTop (by positivity))
    · exact tendsto_atTop_mono (fun x => le_add_of_nonneg_left (by positivity))
        ((tendsto_pow_atTop (by decide : 16 ≠ (0:ℕ))).const_mul_atTop (by positivity))
  have hc : Continuous (P q) := by unfold P; fun_prop
  exact intermediate_value_Ioi (a:=0) hc.continuousOn ht (show (4:ℝ) ∈ Ioi (P q 0) by norm_num [P])

def root (q : ℝ × ℝ) := if h : q ≠ (0,0) then (root_exists h).choose else 0

lemma root_spec {q : ℝ × ℝ} (h : q ≠ (0,0)) : 0 < root q ∧ P q (root q) = 4 := by
  rw [root, dif_pos h]
  exact (root_exists h).choose_spec

lemma root_eq {q : ℝ × ℝ} {t : ℝ} (ht : 0 < t) (h : P q t = 4) : root q = t := by
  have hq : q ≠ (0,0) := by rintro rfl; norm_num [P] at h
  have e := root_spec hq
  exact (P_incr hq).injOn e.1 ht (e.2.trans h.symm)

/-! ## Invertibility in the radial variable -/

lemma inv_scalar {f : ℝ →L[ℝ] ℝ} (h : 0 < f 1) : f.IsInvertible := by
  have e (x : ℝ) : f x = x * f 1 := by simpa using f.map_smul x 1
  have i : Injective f := by
    intro x y he
    rw [e x, e y] at he
    exact mul_right_cancel₀ h.ne' he
  have s : Surjective f := fun x => ⟨x / f 1, by rw [e,div_mul_cancel₀ _ h.ne']⟩
  exact ⟨ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.mpr i)
    (LinearMap.range_eq_top.mpr s),rfl⟩

lemma P_inv {q : ℝ × ℝ} (hq : q ≠ (0,0)) {t : ℝ} (ht : 0 < t) :
    (fderiv ℝ (uncurry P) (q,t) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
  apply inv_scalar
  have hc : DifferentiableAt ℝ (uncurry P) (q,t) := by unfold uncurry P; fun_prop
  have k := hc.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t q).prodMk (hasDerivAt_id' t))
  have e : HasDerivAt (P q) (q.1^2*(6*t^5)+16*q.2^2*(16*t^15)) t := by
    convert! (((hasDerivAt_id' t).pow 6).const_mul (q.1^2)).add
      (((hasDerivAt_id' t).pow 16).const_mul (16*q.2^2)) using 1
    ring
  change 0 < fderiv ℝ (uncurry P) (q,t) (0,1)
  rw [k.unique e]
  rcases coord_ne hq with h | h <;> positivity

/-! ## A smooth positive cutoff on the punctured plane -/

lemma root_smooth {q : ℝ × ℝ} (hq : q ≠ (0,0)) : ContDiffAt ℝ ∞ root q := by
  obtain ⟨ht,he⟩ := root_spec hq
  have c : ContDiffAt ℝ ∞ (uncurry P) (q, root q) := by unfold uncurry P; fun_prop
  have n : (∞ : ℕ∞ω) ≠ 0 := by simp
  have m := P_inv hq ht
  have hs := c.contDiffAt_implicitFunction n m
  refine hs.congr_of_eventuallyEq ?_
  have hp : 0 < c.implicitFunction n m q := (c.implicitFunction_apply_self n m).symm ▸ ht
  filter_upwards [c.eventually_apply_implicitFunction n m,
    hs.continuousAt.eventually (lt_mem_nhds hp)] with x hx k
  exact root_eq k (hx.trans he)

def cut : ContDiffBump (0:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

def coeff (q : ℝ × ℝ) :=
  let r := (root q)⁻¹
  (1 - cut r) + cut r * r

lemma coeff_reg {q : ℝ × ℝ} (hq : q ≠ (0,0)) :
    ContDiffAt ℝ ∞ coeff q ∧ 0 < coeff q := by
  have hr := (root_spec hq).1
  constructor
  · have hi := (root_smooth hq).inv hr.ne'
    have hc : ContDiff ℝ ∞ (fun t : ℝ => cut t) := cut.contDiff
    have hs := hc.contDiffAt.comp q hi
    exact (contDiffAt_const.sub hs).add (hs.mul hi)
  · dsimp [coeff]
    by_cases h : cut (root q)⁻¹ = 0
    · simp [h]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr cut.le_one)
      (mul_pos (lt_of_le_of_ne cut.nonneg (Ne.symm h)) (inv_pos.mpr hr))

/-! ## The weight is the exact radius near the center -/

lemma coeff_outer (q : ℝ × ℝ) (h : 1 ≤ |q.1| ∨ 1 ≤ |q.2|) : coeff q = 1 := by
  have hq : q ≠ (0,0) := by rintro rfl; norm_num at h
  obtain ⟨hr,he⟩ := root_spec hq
  have lo : 4 ≤ P q 2 := by
    unfold P
    rcases h with u | v
    · nlinarith [sq_nonneg q.2,sq_abs q.1]
    · nlinarith [sq_nonneg q.1,sq_abs q.2]
  have hr2 : root q ≤ 2 := by
    by_contra! e
    have k := P_incr hq (show (2:ℝ) ∈ Ioi 0 by norm_num) hr e
    exact (not_lt.mpr (he.le.trans lo)) k
  have hcut : cut (root q)⁻¹ = 0 := by
    apply cut.zero_of_le_dist
    rw [Real.dist_eq,sub_zero,abs_of_pos (inv_pos.mpr hr)]
    change 1/2 ≤ (root q)⁻¹
    exact one_div_le_one_div_of_le hr hr2 |>.trans_eq (one_div _)
  simp [coeff,hcut]

lemma ellipse {r : ℝ} (hr : 0 < r) (b : ℝ) :
    root (U r b, V r b) = r⁻¹ := by
  apply root_eq (inv_pos.mpr hr)
  dsimp [P,U,V]
  field_simp
  linear_combination 4*(sin b^2+cos b^2+1) * sin_sq_add_cos_sq b

lemma coeff_patch : patch coeff := by
  refine ⟨fun _ h => coeff_reg h, coeff_outer, ?_⟩
  intro r hr b
  have e : cut r = 1 := by
    apply cut.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq,sub_zero,abs_of_pos hr.1]
    exact hr.2.le
  simp [coeff,ellipse hr.1,e]

/-! ## Lifting a torus coordinate -/

lemma unit_arg {x y : ℝ} (h : x^2+y^2=1) : ∃ b, cos b = x ∧ sin b = y := by
  have c := cos_arccos (x:=x) (by nlinarith [sq_nonneg y]) (by nlinarith [sq_nonneg y])
  have s : sin (arccos x) = |y| := by
    rw [sin_arccos, show 1-x^2 = y^2 by linarith, sqrt_sq_eq_abs]
  rcases le_total 0 y with e | e
  · exact ⟨arccos x,c,s.trans (abs_of_nonneg e)⟩
  · exact ⟨-arccos x,by rw [cos_neg,c],by rw [sin_neg,s,abs_of_nonpos e,neg_neg]⟩

lemma covers_ellipse (u v : ℝ) (h : (u,v) ≠ (0,0)) :
    ∃ r > 0, ∃ b, U r b = u ∧ V r b = v := by
  obtain ⟨ht,he⟩ := root_spec h
  let t := root (u,v)
  have e : (u*t^3/2)^2 + (-2*v*t^8)^2 = 1 := by
    change u^2*t^6 + 16*v^2*t^16 = 4 at he
    linear_combination he / 4
  obtain ⟨b,c,s⟩ := unit_arg e
  have a := cos_two_mul' (b/2)
  have d := sin_two_mul (b/2)
  rw [show 2*(b/2) = b by ring, c] at a
  rw [show 2*(b/2) = b by ring, s] at d
  change 0 < t at ht
  refine ⟨t⁻¹,inv_pos.mpr ht,b/2,?_,?_⟩
  · rw [U,←a]
    field_simp
  · unfold V
    field_simp
    linear_combination d / 2

/-! ## Lifting a flat coordinate -/

lemma slope_param {b : ℝ} (r : ℝ) (hr : 0 < r) (h : cos b ≠ 0) :
    slopeMap (sin b/cos b) = Y r b / X r b := by
  have e := sin_sq_add_cos_sq b
  have h₁ : 1 + 2*cos b^2 = 3*cos b^2+sin b^2 := by linarith
  have h₂ : 1 + 2*sin b^2 = cos b^2+3*sin b^2 := by linarith
  rw [slopeMap,Y,X,h₁,h₂]
  field_simp

lemma vertical {y : ℝ} (hy : 0 < y) : ∃ r > 0, ∃ b, X r b = 0 ∧ Y r b = y := by
  refine ⟨√(y/3),by positivity,-(π/2),?_,?_⟩
  · simp [X]
  · rw [Y,sin_neg,sin_pi_div_two,sq_sqrt (by positivity)]
    ring

lemma covers_flat (x y : ℝ) (h : (x,y) ≠ (0,0)) :
    ∃ r > 0, ∃ b, X r b = x ∧ Y r b = y := by
  by_cases e : x = 0
  · subst x
    have n : y ≠ 0 := by rintro rfl; exact h rfl
    rcases lt_or_gt_of_ne n with l | l
    · obtain ⟨r,hr,b,bx,by'⟩ := vertical (neg_pos.mpr l)
      refine ⟨r,hr,-b,by simpa [X] using bx,?_⟩
      rw [Y,sin_neg,neg_sq]
      unfold Y at by'
      linarith
    · exact vertical l
  obtain ⟨s,hs⟩ := slope_bij.2 (y/x)
  let d := √(x^2+(x*s)^2)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨b,c,a⟩ := unit_arg (x:=x/d) (y:=x*s/d) (by
    rw [div_pow,div_pow,←add_div]
    unfold d
    rw [sq_sqrt (by positivity)]
    exact div_self (by positivity))
  have hn : cos b ≠ 0 := by rw [c]; exact div_ne_zero e hd.ne'
  let r := √(d/(1+2*cos b^2))
  have hr : 0 < r := by unfold r; positivity
  have hx : X r b = x := by
    unfold X r
    rw [sq_sqrt (by positivity),c]
    field_simp
  have k := slope_param r hr hn
  rw [hx,show sin b/cos b = s by rw [c,a]; field_simp,hs] at k
  exact ⟨r,hr,b,hx,(div_left_inj' e).mp k.symm⟩

/-! ## Uniqueness in the flat chart -/

lemma dir_sq {r t b a : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hx : X r b = X t a) (hy : Y r b = Y t a) :
    cos b^2 = cos a^2 ∧ sin b^2 = sin a^2 := by
  have f (z u : ℝ) (hz : 0 < z) : X z u = 0 ↔ cos u = 0 := by
    simp [X,hz.ne', show 1 + 2*cos u^2 ≠ 0 by positivity]
  have g : cos b = 0 ↔ cos a = 0 := by rw [←f r b hr,←f t a ht,hx]
  have eq : sin b*cos a = sin a*cos b := by
    by_cases k : cos b = 0
    · simp [k,g.mp k]
    apply (div_eq_div_iff k (mt g.mpr k)).mp
    apply slope_bij.1
    rw [slope_param r hr k,slope_param t ht (mt g.mpr k),hx,hy]
  have e : cos b^2 = cos a^2 := by
    linear_combination cos b^2 * sin_sq_add_cos_sq a * (-1) +
      cos a^2 * sin_sq_add_cos_sq b - (sin b*cos a+sin a*cos b)*eq
  exact ⟨e,by linarith [sin_sq_add_cos_sq a,sin_sq_add_cos_sq b]⟩

lemma unique_flat {r t b a : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hx : X r b = X t a) (hy : Y r b = Y t a) :
    r = t ∧ cos b = cos a ∧ sin b = sin a := by
  obtain ⟨k,j⟩ := dir_sq hr ht hx hy
  rw [X,X,k] at hx
  rw [Y,Y,j] at hy
  have e := mul_right_cancel₀ (show 1+2*cos a^2 ≠ 0 by positivity) hx
  have l := mul_right_cancel₀ (show 1+2*sin a^2 ≠ 0 by positivity) hy
  have z : r^4 = t^4 := by
    linear_combination -(r^4)*sin_sq_add_cos_sq b+t^4*sin_sq_add_cos_sq a +
      (r^2*cos b+t^2*cos a)*e + (-r^2*sin b-t^2*sin a)*l
  have rt : r = t := by
    by_contra n
    rcases lt_or_gt_of_ne n with v|v
    · exact (pow_lt_pow_left₀ v hr.le (by decide : 4 ≠ (0:ℕ))).ne z
    · exact (pow_lt_pow_left₀ v ht.le (by decide : 4 ≠ (0:ℕ))).ne z.symm
  subst t
  exact ⟨rfl,mul_left_cancel₀ (by positivity) e,mul_left_cancel₀ (neg_ne_zero.mpr (by positivity)) l⟩

/-! ## Differential of the coordinate map -/

abbrev Plane := ℝ × ℝ
def chart (p : Plane) : Plane := (X p.1 p.2, Y p.1 p.2)

lemma chart_cd : ContDiff ℝ ∞ chart := by unfold chart X Y; fun_prop

lemma partial1 {f : ℝ → ℝ → ℝ} {r b : ℝ} (h : DifferentiableAt ℝ (uncurry f) (r,b)) :
    fderiv ℝ (uncurry f) (r,b) (1,0) = dr f r b :=
  (h.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r b))).deriv.symm

lemma partial2 {f : ℝ → ℝ → ℝ} {r b : ℝ} (h : DifferentiableAt ℝ (uncurry f) (r,b)) :
    fderiv ℝ (uncurry f) (r,b) (0,1) = db f r b :=
  (h.hasFDerivAt.comp_hasDerivAt b ((hasDerivAt_const b r).prodMk (hasDerivAt_id' b))).deriv.symm

lemma on_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane →L[ℝ] E) (q : Plane) :
    f q = q.1 • f (1,0) + q.2 • f (0,1) := by
  rw [←f.map_smul,←f.map_smul,←map_add]
  simp [Prod.smul_mk]

lemma chart_parts (r b : ℝ) :
    fderiv ℝ chart (r,b) (1,0) = (dr X r b,dr Y r b) ∧
    fderiv ℝ chart (r,b) (0,1) = (db X r b,db Y r b) := by
  have x : DifferentiableAt ℝ (uncurry X) (r,b) := by unfold uncurry X; fun_prop
  have y : DifferentiableAt ℝ (uncurry Y) (r,b) := by unfold uncurry Y; fun_prop
  have e := (x.hasFDerivAt.prodMk y.hasFDerivAt).fderiv
  change fderiv ℝ chart (r,b) = _ at e
  rw [e,ContinuousLinearMap.prod_apply,ContinuousLinearMap.prod_apply,partial1 x,partial1 y,partial2 x,partial2 y]
  exact ⟨rfl,rfl⟩

/-! ## Local invertibility and a globally defined phase -/

lemma chart_inv {r : ℝ} (hr : 0 < r) (b : ℝ) :
    ∃ e : Plane ≃L[ℝ] Plane, HasFDerivAt chart (e : Plane →L[ℝ] Plane) (r,b) := by
  let f := fderiv ℝ chart (r,b)
  have i : f.toLinearMap.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨m,n⟩ h
    change fderiv ℝ chart (r,b) (m,n) = (0,0) at h
    rw [on_two,(chart_parts r b).1,(chart_parts r b).2] at h
    simp only [Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk,Prod.mk.injEq] at h
    have d := (atlas hr b).1.ne
    apply Prod.ext
    · apply mul_right_cancel₀ d
      change m*_ = 0*_
      linear_combination db Y r b*h.1 - db X r b*h.2
    · apply mul_right_cancel₀ d
      change n*_ = 0*_
      linear_combination dr X r b*h.2 - dr Y r b*h.1
  have j := LinearMap.range_eq_top.mpr
    (LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp i))
  exact ⟨ContinuousLinearEquiv.ofBijective f i j,(chart_cd.differentiable (by simp) _).hasFDerivAt⟩

lemma chart_nz {r : ℝ} (hr : 0 < r) (b : ℝ) : chart (r,b) ≠ 0 := by
  intro h
  change (X r b,Y r b) = (0,0) at h
  have e := (atlas hr b).2.2.1
  rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2] at e
  linarith [show 0 < r^4 by positivity]

lemma exists_lift : ∃ f : Plane → ℝ, f 0 = 0 ∧ ∀ r > 0, ∀ b, f (chart (r,b)) = U r b := by
  suffices ∀ z : Plane, ∃ y : ℝ, (z = 0 → y = 0) ∧
      ∀ r > 0, ∀ b, chart (r,b) = z → y = U r b by
    choose f hf using this
    exact ⟨f,(hf 0).1 rfl,fun _ hr b => (hf _).2 _ hr b rfl⟩
  rintro ⟨x,y⟩
  by_cases h : (x,y) = (0,0)
  · refine ⟨0,fun _ => rfl,fun _ hr b e => ?_⟩
    exact (chart_nz hr b (e.trans h)).elim
  obtain ⟨r,hr,b,hx,hy⟩ := covers_flat x y h
  refine ⟨U r b,fun k => (h k).elim,fun t ht a e => ?_⟩
  change (X t a,Y t a) = (x,y) at e
  obtain ⟨rfl,c,s⟩ := unique_flat hr ht (hx.trans (Prod.mk.inj e).1.symm)
    (hy.trans (Prod.mk.inj e).2.symm)
  rw [U,U,c,s]

/-! ## The Cartesian gradient -/

def phase : Plane → ℝ := exists_lift.choose

lemma phase_zero : phase 0 = 0 := exists_lift.choose_spec.1

lemma phase_eq {r : ℝ} (hr : 0 < r) (b : ℝ) : phase (chart (r,b)) = U r b :=
  exists_lift.choose_spec.2 r hr b

lemma phase_cd {r : ℝ} (hr : 0 < r) (b : ℝ) : ContDiffAt ℝ ∞ phase (chart (r,b)) := by
  obtain ⟨e,d⟩ := chart_inv hr b
  have c := chart_cd.contDiffAt (x:=(r,b))
  have n : (∞ : ℕ∞ω) ≠ 0 := by simp
  let g := c.localInverse d n
  have a : ContDiffAt ℝ ∞ g (chart (r,b)) := c.to_localInverse d n
  have h : ∀ᶠ z in 𝓝 (chart (r,b)), chart (g z) = z :=
    (c.hasStrictFDerivAt' d n).eventually_right_inverse
  have t : 0 < (g (chart (r,b))).1 := by
    unfold g
    rw [c.localInverse_apply_image d n]
    exact hr
  have u : ContDiff ℝ ∞ (uncurry U) := by unfold uncurry U; fun_prop
  refine (u.contDiffAt.comp _ a).congr_of_eventuallyEq ?_
  filter_upwards [h,a.continuousAt.fst.eventually (lt_mem_nhds t)] with x hx k
  exact (congrArg phase hx.symm).trans (phase_eq k (g x).2)

lemma phase_diff {r : ℝ} (hr : 0 < r) (b : ℝ) (q : Plane) :
    fderiv ℝ phase (chart (r,b)) q = r * (cos b * q.1 + sin b * q.2) := by
  have c := (phase_cd hr b).differentiableAt (by simp)
  have h : phase ∘ chart =ᶠ[𝓝 (r,b)] uncurry U := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hr)] with p hp
    exact phase_eq hp p.2
  have k := ((c.hasFDerivAt.comp (r,b)
    (chart_cd.differentiable (by simp) _).hasFDerivAt).congr_of_eventuallyEq h.symm).fderiv
  have du : DifferentiableAt ℝ (uncurry U) (r,b) := by unfold uncurry U; fun_prop
  obtain ⟨e,de⟩ := chart_inv hr b
  obtain ⟨w,rfl⟩ := e.surjective q
  change fderiv ℝ phase _ ((e : Plane →L[ℝ] Plane) w) = _
  have ee : e w = fderiv ℝ chart (r,b) w := by rw [de.fderiv]; rfl
  have r1 := ((atlas hr b).2.1 dr (by simp)).1
  have r2 := ((atlas hr b).2.1 db (by simp)).1
  rw [←de.fderiv,ee,←ContinuousLinearMap.comp_apply,←k,on_two,partial1 du,partial2 du,
    on_two (fderiv ℝ chart _),(chart_parts r b).1,(chart_parts r b).2,r1,r2]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

/-! ## Extension through the critical point -/

lemma chart_surj {z : Plane} (h : z ≠ 0) : ∃ r > 0, ∃ b, z = chart (r,b) := by
  obtain ⟨r,hr,b,hx,hy⟩ := covers_flat z.1 z.2 h
  exact ⟨r,hr,b,Prod.ext hx.symm hy.symm⟩

lemma radiusBound {r : ℝ} (hr : 0 < r) (b : ℝ) :
    r^2 ≤ 2*‖chart (r,b)‖ ∧ r ≤ √(2*‖chart (r,b)‖) := by
  have d := (atlas hr b).2.2.1
  let z := chart (r,b)
  have p : X r b ^ 2 ≤ ‖z‖^2 := by
    simpa [z,chart] using pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) 2
  have q : Y r b ^ 2 ≤ ‖z‖^2 := by
    simpa [z,chart] using pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2
  have k : r^2 ≤ 2*‖z‖ := by nlinarith [norm_nonneg z]
  exact ⟨k,Real.le_sqrt_of_sq_le k⟩

lemma flat_zero : HasFDerivAt phase (0 : Plane →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_tendsto]
  simp only [phase_zero,sub_zero,zero_apply]
  have h : Continuous (fun z : Plane => 4*√(2*‖z‖)) := by fun_prop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h.tendsto 0 : Tendsto (fun z : Plane => 4*√(2*‖z‖)) (𝓝 0) (𝓝 0))
    (fun z => by dsimp; positivity) ?_
  intro z
  by_cases e : z = 0
  · simp [e]
  obtain ⟨r,hr,b,rfl⟩ := chart_surj e
  dsimp
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr e), phase_eq hr]
  obtain ⟨hp,hq⟩ := radiusBound hr b
  apply (atlas hr b).2.2.2.1.trans
  nlinarith [mul_le_mul hp hq hr.le (show 0 ≤ 2*‖chart (r,b)‖ by positivity)]

/-! ## No twice continuously differentiable lift along the axis -/

lemma no_second :
    ¬ ∃ f : ℝ → ℝ, ContDiffAt ℝ 2 f 0 ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), f (X r 0) = U r 0 := by
  rintro ⟨f,hf,he⟩
  let g := fun r : ℝ => 3*r^2
  have hg (r : ℝ) : HasDerivAt g (6*r) r := by
    convert! ((hasDerivAt_id' r).pow 2).const_mul 3 using 1
    ring
  have g0 : g 0 = 0 := by simp [g]
  have eq : ∀ᶠ r in 𝓝[>] (0 : ℝ), f (g r) = 2*r^3 := by
    filter_upwards [he] with r h
    norm_num [X,U] at h
    simpa [g,mul_comm] using h
  have ht : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa only [g0] using ((hg 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have key : ∀ᶠ r in 𝓝[>] (0 : ℝ), deriv f (g r) = r := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr eq, self_mem_nhdsWithin,
      ht.eventually (hf.eventually (by simp))] with r er pr cr
    have hr : 0 < r := pr
    rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hr)] at er
    have a := (cr.differentiableAt (by simp)).hasDerivAt.comp r (hg r)
    have b : HasDerivAt (f ∘ g) (6*r^2) r := by
      apply HasDerivAt.congr_of_eventuallyEq _ er
      convert! ((hasDerivAt_id' r).pow 3).const_mul 2 using 1
      ring
    apply mul_right_cancel₀ (show 6*r ≠ 0 by positivity)
    linarith [a.unique b]
  have hd : ContDiffAt ℝ 1 (deriv f) (g 0) := by
    rw [g0]
    exact hf.derivWithin (by norm_num)
  have k := (hd.differentiableAt one_ne_zero).hasDerivAt.comp 0 (hg 0)
  have key2 : (deriv f ∘ g) =ᶠ[𝓝[>] (0 : ℝ)] id := key
  have h0 : deriv f (g 0) = 0 := tendsto_nhds_unique
    (k.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
    ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' key2.symm)
  have h := k.hasDerivWithinAt (s:=Ioi 0)
  have j := h.congr_of_eventuallyEq (f₁:=fun x => x) key2.symm h0.symm
  have a := j.derivWithin (uniqueDiffWithinAt_Ioi 0)
  rw [((hasDerivAt_id' 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0))] at a
  norm_num at a

/-! ## Sharp differentiability of the actual phase -/

lemma phase_bound (z : Plane) : ‖fderiv ℝ phase z‖ ≤ 2*√(2*‖z‖) := by
  by_cases e : z = 0
  · simp [e,flat_zero.fderiv]
  obtain ⟨r,hr,b,rfl⟩ := chart_surj e
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro q
  rw [phase_diff hr b q,Real.norm_eq_abs,abs_mul,abs_of_pos hr]
  have l : |cos b * q.1| ≤ ‖q‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one b)).trans (norm_fst_le q)
  have j : |sin b * q.2| ≤ ‖q‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one b)).trans (norm_snd_le q)
  have k := mul_le_mul (radiusBound hr b).2
    ((abs_add_le _ _).trans (add_le_add l j)) (abs_nonneg _) (sqrt_nonneg _)
  linarith

lemma phase_good : ContDiff ℝ 1 phase := by
  rw [contDiff_one_iff_fderiv]
  constructor
  · intro z
    by_cases e : z = 0
    · rw [e]; exact flat_zero.differentiableAt
    obtain ⟨r,hr,b,rfl⟩ := chart_surj e
    exact (phase_cd hr b).differentiableAt (by simp)
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases e : z = 0
    · subst z
      rw [ContinuousAt,flat_zero.fderiv,tendsto_zero_iff_norm_tendsto_zero]
      apply squeeze_zero (fun z => norm_nonneg _) phase_bound
      have h : Continuous (fun z : Plane => 2*√(2*‖z‖)) := by fun_prop
      simpa using h.tendsto 0
    obtain ⟨r,hr,b,rfl⟩ := chart_surj e
    exact (phase_cd hr b).continuousAt_fderiv (by simp)

lemma phase_bad : ¬ ContDiffAt ℝ 2 phase 0 := by
  intro h
  apply no_second
  refine ⟨fun x => phase (x,0),h.comp 0 (f:=fun x : ℝ => (x,(0:ℝ))) (by fun_prop),?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  have k := phase_eq (r:=r) hr 0
  simpa only [chart,Y,sin_zero,mul_zero,zero_mul] using k

/-! ## The two sheets and the torus metric -/

lemma double_cover {r t : ℝ} (hr : 0 < r) (ht : 0 < t) {b a : ℝ}
    (hu : U r b = U t a) (hv : V r b = V t a) :
    r = t ∧ cos (2*b) = cos (2*a) ∧ sin (2*b) = sin (2*a) := by
  have e := ellipse hr b
  rw [hu,hv,ellipse ht a,inv_inj] at e
  subst t
  refine ⟨rfl,?_,?_⟩
  · rw [cos_two_mul',cos_two_mul']
    exact mul_left_cancel₀ (by positivity : 2*r^3 ≠ 0) hu
  · rw [sin_two_mul,sin_two_mul]
    unfold V at hv
    apply mul_left_cancel₀ (show r^8 ≠ 0 by positivity)
    linear_combination -2*hv

def wt (p : Plane) := coeff (p.1-1,p.2) * coeff (p.1+1,p.2)

lemma wt_reg (p : Plane) (h₁ : p ≠ (1,0)) (h₂ : p ≠ (-1,0)) :
    ContDiffAt ℝ ∞ wt p ∧ 0 < wt p := by
  have n : (p.1-1,p.2) ≠ ((0:ℝ),0) := by
    intro e
    exact h₁ (Prod.ext (sub_eq_zero.mp (Prod.mk.inj e).1) (Prod.mk.inj e).2)
  have m : (p.1+1,p.2) ≠ ((0:ℝ),0) := by
    intro e
    exact h₂ (Prod.ext (eq_neg_of_add_eq_zero_left (Prod.mk.inj e).1) (Prod.mk.inj e).2)
  obtain ⟨c,d⟩ := coeff_reg n
  obtain ⟨u,v⟩ := coeff_reg m
  refine ⟨?_,mul_pos d v⟩
  exact (c.comp p (f:=fun x : Plane => (x.1-1,x.2)) (by fun_prop)).mul
    (u.comp p (f:=fun x : Plane => (x.1+1,x.2)) (by fun_prop))

lemma wt_out (p : Plane) (h : 2 ≤ |p.1| ∨ 1 ≤ |p.2|) : wt p = 1 := by
  unfold wt
  rw [coeff_outer,coeff_outer,one_mul] <;> simp only <;>
    rcases h with l|l
  all_goals first | exact Or.inr l | (left; grind)

/-! ## The metric becomes Euclidean at both branches -/

lemma wt_patch (r : ℝ) (hr : r ∈ Ioo (0:ℝ) (1/4)) (b : ℝ) :
    wt (1+U r b,V r b) = r ∧ wt (-1+U r b,V r b) = r := by
  have hin := coeff_patch.2.2 r hr b
  have hb := (atlas hr.1 b).2.2.2.1
  have hpow := pow_lt_pow_left₀ hr.2 hr.1.le (by decide : 3 ≠ (0:ℕ))
  have h₁ : coeff (1+U r b+1,V r b) = 1 := by
    apply coeff_outer
    left
    dsimp
    exact le_trans (by linarith [(abs_le.mp hb).1] : (1:ℝ) ≤ 1+U r b+1) (le_abs_self _)
  have h₂ : coeff (-1+U r b-1,V r b) = 1 := by
    apply coeff_outer
    left
    dsimp
    exact le_trans (by linarith [(abs_le.mp hb).2] : (1:ℝ) ≤ -(-1+U r b-1)) (neg_le_abs _)
  dsimp [wt]
  rw [show 1+U r b-1 = U r b by ring,show -1+U r b+1 = U r b by ring,
    h₁,h₂,hin,mul_one,one_mul]
  trivial

lemma metric (r : ℝ) (b : ℝ) (m n : ℝ) :
    (r*(cos b*m+sin b*n))^2 + r^2*(-sin b*m+cos b*n)^2 = r^2*(m^2+n^2) := by
  linear_combination r^2*(m^2+n^2)*sin_sq_add_cos_sq b

/-! ## The weak round sphere equation -/

lemma eigenloop {f : ℝ → ℝ} (hc : Continuous f)
    (he : ∀ u, HasDerivAt (deriv f) (-f u) u)
    (hp : deriv f (-π) = deriv f π) : weakLoop f := by
  intro h hh ep
  have h' : ContDiff ℝ 1 h := hh
  have b := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a:=-π) (b:=π) (u:=deriv f) (u':=fun x => -f x)
    (v:=h) (v':=deriv h) (fun x _ => he x)
    (fun x _ => (h'.differentiable one_ne_zero x).hasDerivAt) (hc.neg.intervalIntegrable _ _)
    ((hh.continuous_deriv le_rfl).intervalIntegrable _ _)
  simpa [ep,hp,neg_mul,intervalIntegral.integral_neg] using b

lemma weak_cos : weakLoop cos := by
  apply eigenloop continuous_cos
  · intro u
    rw [show deriv cos = -sin by ext x; exact Real.deriv_cos]
    exact (hasDerivAt_sin u).neg
  · simp [Real.deriv_cos]

lemma weak_sin : weakLoop sin := by
  apply eigenloop continuous_sin
  · intro u
    simpa [Real.deriv_sin] using hasDerivAt_cos u
  · simp [Real.deriv_sin]

/-! ## Homotopy minimality by the lengths of loops -/

lemma tangent (w s t : ℝ) : 7*s-6 ≤ density w s t := by
  let z := √(s^2+w^10*t^2)
  have h : s ≤ z := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
  have hz := Real.sqrt_nonneg (s^2 + w^10*t^2)
  have e := one_add_mul_le_pow (show -2 ≤ z-1 by dsimp [z]; linarith) 7
  rw [add_sub_cancel] at e
  change 7*s-6 ≤ z^7
  norm_num at e
  linarith

lemma least : minimizing := by
  intro w s t hi hj hk
  have m := intervalIntegral.integral_mono_on (neg_le_self pi_pos.le)
    ((hi.const_mul 7).sub (intervalIntegrable_const (c:=(6:ℝ)))) hj
    (fun u _ => tangent (w u) (s u) (t u))
  rw [intervalIntegral.integral_sub (hi.const_mul 7) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,smul_eq_mul] at m
  have h (x : ℝ) : density x 1 0 = 1 := by simp [density]
  simp only [h,intervalIntegral.integral_const,smul_eq_mul]
  linarith

end

end OMA.S_mo_469342

open OMA.S_mo_469342

theorem OMA.solution : type_of% @OMA.S_mo_469342.main := by
  refine ⟨⟨coeff,coeff_patch,wt_reg,wt_out,wt_patch⟩,slope_bij,?_,?_,
    no_second,weak_cos,weak_sin,least⟩
  · exact ⟨covers_flat,covers_ellipse,fun _ hr _ ht _ _ => unique_flat hr ht,
      fun _ hr _ ht _ _ => double_cover hr ht,fun _ hr b => atlas hr b,metric⟩
  · exact ⟨phase,phase_zero,phase_good,phase_bad,
      fun _ hr b => ⟨phase_eq hr b,phase_diff hr b⟩⟩
