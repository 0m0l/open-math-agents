import OMAStatements.S_mo_439770

namespace Mellin439770

open Complex MeasureTheory Set Filter Metric
open OMA.S_mo_439770
open scoped Topology Interval ENNReal

private noncomputable def rad (w : ℂ) (r : ℝ) := Complex.sqrt (w^2 + (r:ℂ)^2)

private lemma rad_sq (w : ℂ) (r : ℝ) : rad w r ^ 2 = w^2+(r:ℂ)^2 := by
  simp [rad,Complex.sqrt]

private lemma radical_slit {w : ℂ} (hw : 0 < w.re) (r : ℝ) :
    w^2+(r:ℂ)^2 ∈ slitPlane := by
  by_cases hi : w.im = 0
  · left
    simp [pow_two,mul_re,hi]
    nlinarith [sq_pos_of_pos hw,sq_nonneg r]
  · right
    simpa [pow_two,mul_im,mul_comm w.im w.re,← two_mul] using (mul_ne_zero two_ne_zero (mul_ne_zero hw.ne' hi))

private lemma rad_re {w : ℂ} (hw : 0 < w.re) (r : ℝ) : 0 < (rad w r).re := by
  rw [rad,Complex.sqrt,cpow_inv_two_re,Real.sqrt_pos]
  rcases radical_slit hw r with hr | hi
  · linarith [norm_nonneg (w^2+(r:ℂ)^2)]
  · linarith [Complex.abs_re_lt_norm.mpr hi,neg_le_abs (w^2+(r:ℂ)^2).re]

private lemma ne_re {w : ℂ} (hw : 0 < w.re) : w ≠ 0 := fun h => by simp [h] at hw

private lemma shift_re (w : ℂ) (t : ℝ) : (w+I*t).re = w.re := by simp
private lemma den_nz {w : ℂ} (hw : 0 < w.re) (t : ℝ) : w+I*t ≠ 0 := ne_re (by simpa using hw)

private lemma geom (q : ℂ) (hq : ‖q‖ < 1) :
    Real.circleAverage (fun p : ℂ => (1-q*p)⁻¹) 0 1 = 1 := by
  have hn (p : ℂ) (hp : ‖p‖ ≤ 1) : 1-q*p ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    have h := congrArg norm e
    rw [norm_one,norm_mul] at h
    nlinarith [mul_le_mul_of_nonneg_left hp (norm_nonneg q)]
  have H : DiffContOnCl ℂ (fun p : ℂ => (1-q*p)⁻¹) (ball 0 |(1:ℝ)|) := by
    apply DifferentiableOn.diffContOnCl
    intro p hp
    have hp' := closure_minimal ball_subset_closedBall isClosed_closedBall hp
    have hh := hn p (by simpa [mem_closedBall,dist_zero_right] using hp')
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := assumption)
  simpa using H.circleAverage

private lemma coeff {w : ℂ} (hw : 0 < w.re) (r : ℝ) :
    ‖-I*(r:ℂ)/(w+rad w r)‖ < 1 := by
  let s := rad w r
  have hs : 0 < s.re := rad_re hw r
  have sqs : s^2 = w^2+(r:ℂ)^2 := rad_sq _ _
  have hi := congrArg Complex.im sqs
  simp [pow_two,mul_im] at hi
  have hd : 0 ≤ w.im*s.im := by
    by_cases h : 0 ≤ w.im
    · have : 0 ≤ s.im := by nlinarith [mul_nonneg hw.le h]
      positivity
    · have : s.im ≤ 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hw.le (le_of_not_ge h)]
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) this
  have h1 : (r:ℂ)^2 = s^2-w^2 := by rw [sqs]; ring
  have h2 := norm_sub_le (s^2) (w^2)
  rw [← h1,norm_pow,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs] at h2
  have h3 : ‖w+s‖^2 = ‖w‖^2+‖s‖^2+2*(w.re*s.re + w.im*s.im) := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,normSq_add]
    simp [mul_re]
  change ‖-I*(r:ℂ)/(w+s)‖ < 1
  rw [norm_div,norm_mul,norm_neg,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have hn := norm_pos_iff.mpr (ne_re (show 0 < (w+s).re by simpa using add_pos hw hs))
  apply (div_lt_one hn).mpr
  nlinarith [mul_pos hw hs,abs_nonneg r]

private lemma angle (w : ℂ) (hw : 0 < w.re) (r : ℝ) :
    avg (fun t => (w+I*(r*Real.cos t : ℝ))⁻¹) = (rad w r)⁻¹ := by
  let s := rad w r
  let q := -I*(r:ℂ)/(w+s)
  let f := fun p : ℂ => (1-q*p)⁻¹
  have hq : ‖q‖ < 1 := coeff hw r
  have hs : s ≠ 0 := ne_re (rad_re hw r)
  have hw' : w+s ≠ 0 := ne_re (by simpa using add_pos hw (rad_re hw r))
  have hh (p : ℂ) (hp : ‖p‖=1) : 1-q*p ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have H := congrArg norm he
    simp [norm_mul,hp] at H
    exact hq.ne H.symm
  have sqs : s^2 = w^2+(r:ℂ)^2 := rad_sq _ _
  have hq₂ : q^2*(w+s) = w-s := by
    dsimp [q]
    field_simp
    linear_combination (norm := ring_nf) sqs + (r:ℂ)^2*(I_sq)
  have hq₁ : q*(w+s) = -I*r := by simp [q,hw']
  have ident (p : ℂ) (hp : ‖p‖=1) :
      (w+I*(r*p.re : ℝ))⁻¹ = s⁻¹*(f p+f p⁻¹-1) := by
    have hp₀ : p ≠ 0 := fun e => by simp [e] at hp
    have hp' : ‖p⁻¹‖=1 := by simp [hp]
    have H : p⁻¹ = (starRingEnd ℂ) p := by
      rw [Complex.inv_def,Complex.normSq_eq_norm_sq,hp]; simp
    have recp : 2*(p.re:ℂ) = p+p⁻¹ := by rw [H,Complex.add_conj]; push_cast; ring
    have den : w+I*(r*p.re : ℝ) = ((w+s)/2)*(1-q*p)*(1-q*p⁻¹) := by
      push_cast
      rw [show (p.re:ℂ) = (p+p⁻¹)/2 by linear_combination recp / 2]
      field_simp
      linear_combination (norm := ring_nf) p^2*hq₁ + hq₁ - p*hq₂
    have aux (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
        (a⁻¹+b⁻¹-1)*(a*b) = a+b-a*b := by field_simp; ring
    have fac : (f p+f p⁻¹-1)*((1-q*p)*(1-q*p⁻¹)) = 1-q^2 := by
      dsimp [f]
      rw [aux _ _ (hh p hp) (hh _ hp')]
      field_simp
      ring
    have ss : ((w+s)/2)*(1-q^2)=s := by linear_combination -hq₂/2
    apply mul_right_cancel₀ (den_nz hw (r*p.re))
    rw [inv_mul_cancel₀ (den_nz hw _)]
    conv_rhs => rw [den]
    calc 1 = s⁻¹ * s := (inv_mul_cancel₀ hs).symm
         _ = s⁻¹ * (((w+s)/2) * ((f p+f p⁻¹-1)*((1-q*p)*(1-q*p⁻¹)))) := by rw [fac,ss]
         _ = _ := by ring
  have cf : ContinuousOn f (sphere 0 |(1:ℝ)|) := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).inv₀
      (hh p (by simpa [mem_sphere] using hp))
  have ci : ContinuousOn (fun p : ℂ => f p⁻¹) (sphere 0 |(1:ℝ)|) := by
    apply cf.comp
    · apply continuousOn_inv₀.mono
      intro p hp he
      have hp' : ‖p‖=1 := by simpa [mem_sphere] using hp
      have he' : p=0 := he
      simp [he'] at hp'
    · intro p hp
      simpa [mem_sphere,norm_inv] using congrArg Inv.inv (show ‖p‖=1 by simpa [mem_sphere] using hp)
  have cf' : CircleIntegrable f 0 1 := (show ContinuousOn f (sphere 0 1) by simpa using cf).circleIntegrable (by norm_num)
  have ci' : CircleIntegrable (fun p : ℂ => f p⁻¹) 0 1 := (show ContinuousOn (fun p : ℂ => f p⁻¹) (sphere 0 1) by simpa using ci).circleIntegrable (by norm_num)
  have hc : Real.circleAverage (fun p : ℂ => (w+I*(r*p.re : ℝ))⁻¹) 0 1 = s⁻¹ := by
    calc _ = Real.circleAverage (fun p : ℂ => s⁻¹ • (f p+f p⁻¹-1)) 0 1 :=
              Real.circleAverage_congr_sphere (fun p hp => ident p (by simpa [mem_sphere] using hp))
         _ = _ := by
           rw [Real.circleAverage_fun_smul,Real.circleAverage_fun_sub
             (show CircleIntegrable (fun p : ℂ => f p+f p⁻¹) 0 1 from cf'.add ci') (circleIntegrable_const (1:ℂ) 0 1),
             Real.circleAverage_fun_add cf' ci',
             Real.circleAverage_zero_one_congr_inv,Real.circleAverage_const]
           change s⁻¹*(Real.circleAverage f 0 1+Real.circleAverage f 0 1-1)=s⁻¹
           rw [show Real.circleAverage f 0 1=1 from geom q hq]
           ring
  simpa [avg,Real.circleAverage,circleMap_zero,Complex.exp_mul_I] using hc

private lemma avg_congr {f g : ℝ → ℂ} (h : ∀ t, f t = g t) : avg f = avg g :=
  congrArg avg (funext h)

private lemma avg_mul (c : ℂ) (f : ℝ → ℂ) : avg (fun t => c*f t) = c*avg f := by
  simp [avg,intervalIntegral.integral_const_mul,Complex.real_smul]; ring

private lemma avg_shift (f : ℝ → ℂ) (hf : Function.Periodic f (2*Real.pi)) (d : ℝ) :
    avg (fun t => f (t-d)) = avg f := by
  unfold avg
  congr 1
  rw [intervalIntegral.integral_comp_sub_right]
  convert hf.intervalIntegral_add_eq (-d) 0 using 2 <;> ring

private lemma avg_angle_shift (w : ℂ) (hw : 0<w.re) (r d : ℝ) :
    avg (fun t => (w+I*(r*Real.cos (t-d) : ℝ))⁻¹) = (rad w r)⁻¹ := by
  rw [avg_shift (fun t => (w+I*(r*Real.cos t : ℝ))⁻¹) (fun t => by simp [Real.cos_add_two_pi])]
  exact angle w hw r

private noncomputable def point (a x u : ℝ) : ℂ :=
  ↑(a+x*Real.cos u) + ↑(x*Real.sin u)*I

private lemma proj (a x u v : ℝ) :
    ‖point a x u‖*Real.cos (v-(point a x u).arg) = a*Real.cos v+x*Real.cos (v-u) := by
  rw [Real.cos_sub,Real.cos_sub]
  have H := Complex.norm_mul_cos_arg (point a x u)
  have J := Complex.norm_mul_sin_arg (point a x u)
  have H' : (point a x u).re = a+x*Real.cos u := by simp only [point,add_re,mul_I_re,ofReal_re,ofReal_im,neg_zero,add_zero]
  have J' : (point a x u).im = x*Real.sin u := by simp only [point,add_im,mul_I_im,ofReal_re,ofReal_im,zero_add]
  rw [H'] at H
  rw [J'] at J
  linear_combination Real.cos v * H + Real.sin v * J

private lemma norm_point (a x u : ℝ) :
    ‖point a x u‖^2 = (a+x)^2-2*a*x*(1-Real.cos u) := by
  rw [Complex.sq_norm,point,normSq_add_mul_I]
  linear_combination x^2*(Real.sin_sq_add_cos_sq u)

private lemma avg_swap (F : ℝ → ℝ → ℂ) (h : Continuous F.uncurry) :
    avg (fun u => avg (F u)) = avg (fun v => avg (fun u => F u v)) := by
  have hi : IntegrableOn F.uncurry (uIoc 0 (2*Real.pi) ×ˢ uIoc 0 (2*Real.pi)) := by
    apply (h.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    exact Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc
  simp only [avg,intervalIntegral.integral_smul]
  rw [intervalIntegral_intervalIntegral_swap hi]

private lemma angular (a x : ℝ) (z : ℂ) (hz : 0<z.re) :
    avg (fun u => (rad z ‖point a x u‖)⁻¹) =
      avg (fun v => (rad (z+I*(a*Real.cos v : ℝ)) x)⁻¹) := by
  let F := fun u v : ℝ => (z+I*(a*Real.cos v+x*Real.cos (v-u) : ℝ))⁻¹
  have cont : Continuous F.uncurry := by
    change Continuous (fun p : ℝ × ℝ => (z+I*(a*Real.cos p.2+x*Real.cos (p.2-p.1) : ℝ))⁻¹)
    apply Continuous.inv₀ (by fun_prop)
    exact fun _ => den_nz hz _
  calc _ = avg (fun u => avg (F u)) := by
             apply avg_congr
             intro u
             rw [← avg_angle_shift z hz ‖point a x u‖ (point a x u).arg]
             apply avg_congr
             intro v
             rw [proj]
       _ = _ := (avg_swap F cont).trans (avg_congr fun v => by
             rw [← avg_angle_shift (z+I*(a*Real.cos v : ℝ)) (by simpa using hz) x v]
             apply avg_congr
             intro u
             have hh : Real.cos (v-u)=Real.cos (u-v) := by rw [← Real.cos_neg (v-u),neg_sub]
             simp only [F,hh,ofReal_add,mul_add,add_assoc])

private lemma log_ratio {A B : ℂ} (ha : A ≠ 0) (hb : B ≠ 0)
    (hl : -Real.pi < A.arg-B.arg) (hu : A.arg-B.arg ≤ Real.pi) :
    log (A/B) = log A - log B := by
  have H : exp (log A-log B) = A/B := by rw [exp_sub,exp_log ha,exp_log hb]
  rw [← H,log_exp] <;> simpa only [sub_im,log_im]

private lemma sqrt_ratio (w : ℂ) (hw : 0 < w.re) (p q : ℝ) :
    Complex.sqrt ((w^2+(p:ℂ)^2)/(w^2+(q:ℂ)^2)) = rad w p / rad w q := by
  let A := w^2+(p:ℂ)^2
  let B := w^2+(q:ℂ)^2
  have sa : A ∈ slitPlane := radical_slit hw _
  have sb : B ∈ slitPlane := radical_slit hw _
  have ai : A.im = B.im := by simp [A,B,pow_two,mul_im]
  have aπ : A.arg < Real.pi := arg_lt_pi_iff.mpr (sa.imp le_of_lt id)
  have bπ : B.arg < Real.pi := arg_lt_pi_iff.mpr (sb.imp le_of_lt id)
  have bound : -Real.pi < A.arg-B.arg ∧ A.arg-B.arg ≤ Real.pi := by
    by_cases h : 0 ≤ A.im
    · have h₁ := arg_nonneg_iff.mpr h
      have h₂ := arg_nonneg_iff.mpr (ai ▸ h)
      constructor <;> linarith
    · have h₁ := arg_neg_iff.mpr (lt_of_not_ge h)
      have h₂ := arg_neg_iff.mpr (ai ▸ lt_of_not_ge h)
      constructor <;> linarith [neg_pi_lt_arg A,neg_pi_lt_arg B]
  change Complex.sqrt (A/B) = Complex.sqrt A / Complex.sqrt B
  rw [sqrt_eq_exp (div_ne_zero (slitPlane_ne_zero sa) (slitPlane_ne_zero sb)),
    sqrt_eq_exp (slitPlane_ne_zero sa),sqrt_eq_exp (slitPlane_ne_zero sb),
    log_ratio (slitPlane_ne_zero sa) (slitPlane_ne_zero sb) bound.1 bound.2,sub_div,exp_sub]

private lemma elliptic (a x : ℝ) (ha : 0<a) (hx : 0<x) (z : ℂ) (hz : 0<z.re) :
    (rad z (a+x))⁻¹ * ellipticK (2*(Real.sqrt (a*x):ℂ)/rad z (a+x)) =
    (Real.pi/2:ℂ)*avg (fun t => (rad (z+I*(a*Real.cos t : ℝ)) x)⁻¹) := by
  let D := rad z (a+x)
  have Dn : D ≠ 0 := ne_re (rad_re hz _)
  have Ds : D^2 = z^2+((a+x:ℝ):ℂ)^2 := rad_sq _ _
  have hs : (Real.sqrt (a*x):ℂ)^2 = (a:ℂ)*x := by exact_mod_cast Real.sq_sqrt (mul_pos ha hx).le
  rw [← angular a x z hz,ellipticK]
  change D⁻¹ * ((Real.pi/2:ℂ)*_) = _
  rw [← mul_assoc,mul_comm D⁻¹, mul_assoc]
  congr 1
  rw [← avg_mul]
  apply avg_congr
  intro t
  have H : 1 - (2*(Real.sqrt (a*x):ℂ)/D)^2*(1-Real.cos t)/2 =
      (z^2+(‖point a x t‖:ℂ)^2)/(z^2+((a+x:ℝ):ℂ)^2) := by
    rw [← Ds,div_pow,mul_pow,hs,← ofReal_pow,norm_point]
    push_cast
    field_simp
    push_cast at Ds
    linear_combination Ds
  rw [H,sqrt_ratio z hz]
  change D⁻¹ * (rad z ‖point a x t‖ / D)⁻¹ = _
  rw [inv_div,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ Dn,one_mul]

private noncomputable def K (α w : ℂ) (x : ℝ) := (x:ℂ)^(α-1)/rad w x
private noncomputable def major (α : ℂ) (R x : ℝ) := if x ≤ R then x^(α.re-1) else x^(α.re-2)

private lemma major_int {α : ℂ} (ha : 0<α.re) (hb : α.re<1) {R : ℝ} (hR : 0<R) :
    IntegrableOn (major α R) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi hR.le,integrableOn_union]
  constructor
  · have H : IntervalIntegrable (fun x : ℝ => x^(α.re-1)) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact H.1.congr_fun (fun x hx => by simp [major,hx.2]) measurableSet_Ioc
  · exact (integrableOn_Ioi_rpow_of_lt (by linarith : α.re-2 < -1) hR).congr_fun
      (fun x hx => by simp [major,(show R<x from hx).not_ge]) measurableSet_Ioi

private lemma rad_norm (w : ℂ) (x : ℝ) :
    ‖rad w x‖^2 = ‖w+I*x‖ * ‖w-I*x‖ := by
  rw [← norm_pow,rad_sq,← norm_mul]
  congr 1
  linear_combination (norm := ring_nf) (x:ℂ)^2*I_sq

private lemma rad_lower (w : ℂ) (hw : 0 < w.re) (x : ℝ) : w.re ≤ ‖rad w x‖ := by
  have h1 := Complex.re_le_norm (w+I*x)
  have h2 := Complex.re_le_norm (w-I*x)
  simp only [add_re,sub_re,I_mul_re,ofReal_im,neg_zero,add_zero,sub_zero] at h1 h2
  nlinarith [rad_norm w x,mul_le_mul h1 h2 hw.le (norm_nonneg _),norm_nonneg (rad w x)]

private lemma rad_tail (w : ℂ) {x : ℝ} (hx : 0 < x) (hw : ‖w‖ ≤ x/2) : x/2 ≤ ‖rad w x‖ := by
  have h₁ := norm_sub_norm_le (I*(x:ℂ)) (-w)
  have h₂ := norm_sub_norm_le (I*(x:ℂ)) w
  simp only [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,
    norm_neg,sub_neg_eq_add,add_comm (I*_ : ℂ) w,norm_sub_rev (I*_ : ℂ) w] at h₁ h₂
  have hh₁ : x/2 ≤ ‖w+I*x‖ := by linarith
  have hh₂ : x/2 ≤ ‖w-I*x‖ := by linarith
  nlinarith [rad_norm w x,mul_le_mul hh₁ hh₂ (by positivity) (norm_nonneg _),norm_nonneg (rad w x)]

private lemma bound_K (α w : ℂ) {x k R : ℝ} (hx : 0<x) (hk : 0<k)
    (hw : k ≤ w.re) (hR : ‖w‖ ≤ R/2) :
    ‖K α w x‖ ≤ (k⁻¹+2)*major α R x := by
  have hk' := hw.trans (rad_lower w (hk.trans_le hw) x)
  have hp := Real.rpow_pos_of_pos hx (α.re-1)
  rw [K,norm_div,norm_cpow_eq_rpow_re_of_pos hx,sub_re,one_re]
  by_cases he : x ≤ R
  · rw [major,if_pos he]
    have hh := div_le_div_of_nonneg_left hp.le hk hk'
    calc _ ≤ x^(α.re-1)/k := hh
         _ ≤ _ := by rw [div_eq_mul_inv]; nlinarith
  · rw [major,if_neg he,show α.re-2=α.re-1-1 by ring,Real.rpow_sub_one hx.ne' (α.re-1)]
    have hh := rad_tail w hx (by linarith [lt_of_not_ge he])
    calc _ ≤ x^(α.re-1)/(x/2) := div_le_div_of_nonneg_left hp.le (by positivity) hh
         _ = 2*(x^(α.re-1)/x) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [inv_pos.mpr hk]) (by positivity)

private lemma cont_rad {w : ℂ} (hw : 0 < w.re) (x : ℝ) :
    ContinuousAt (fun y : ℝ => rad w y) x := by
  change ContinuousAt (Complex.sqrt ∘ (fun y : ℝ => w^2+(y:ℂ)^2)) x
  apply ContinuousAt.comp (g := Complex.sqrt)
  · exact Complex.continuousAt_sqrt ((radical_slit hw x).imp le_of_lt id)
  · fun_prop

private lemma meas_K (α : ℂ) {w : ℂ} (hw : 0 < w.re) :
    AEStronglyMeasurable (K α w) (volume.restrict (Ioi 0)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.div _ (cont_rad hw x) (ne_re (rad_re hw x))
  apply ContinuousAt.cpow (by fun_prop) continuousAt_const
  exact Or.inl hx

private lemma int_K {α w : ℂ} (ha : 0<α.re) (hb : α.re<1) (hw : 0<w.re) :
    IntegrableOn (K α w) (Ioi 0) := by
  let R := 2*(‖w‖+1)
  apply ((major_int ha hb (show 0<R by dsimp [R]; positivity)).const_mul (w.re⁻¹+2)).mono'
    (meas_K α hw)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  exact bound_K α w hx hw le_rfl (by dsimp [R]; linarith)

private noncomputable def Kder (α w : ℂ) (x : ℝ) := -(w/rad w x^2)*K α w x

private lemma has_Kder (α : ℂ) {w : ℂ} (hw : 0<w.re) (x : ℝ) :
    HasDerivAt (fun v => K α v x) (Kder α w x) w := by
  let f := fun v : ℂ => rad v x
  have hf : DifferentiableAt ℂ f w :=
    (Complex.differentiableAt_sqrt (radical_slit hw x)).comp w (by fun_prop)
  have hn : f w ≠ 0 := ne_re (rad_re hw x)
  have sqd := hf.hasDerivAt.pow 2
  have eqf : f ^ 2 = fun v => v^2+(x:ℂ)^2 := funext fun v => rad_sq _ _
  rw [eqf] at sqd
  have hd := sqd.unique (((hasDerivAt_id w).pow 2).add_const ((x:ℂ)^2))
  simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,id_eq,mul_one] at hd
  apply ((hasDerivAt_const w ((x:ℂ)^(α-1))).div hf.hasDerivAt hn).congr_deriv
  change (0*f w-(x:ℂ)^(α-1)*deriv f w)/(f w)^2 = -(w/(f w)^2)*((x:ℂ)^(α-1)/f w)
  field_simp
  linear_combination -(x:ℂ)^(α-1)*hd/2

private lemma diff_mellin {α w : ℂ} (ha : 0<α.re) (hb : α.re<1) (hw : 0<w.re) :
    DifferentiableAt ℂ (fun v => ∫ x in Ioi 0, K α v x) w := by
  let k := w.re/2
  let R := 2*(‖w‖+1)
  have hk : 0<k := half_pos hw
  have hR : 0<R := by dsimp [R]; positivity
  let U : Set ℂ := {v | k < v.re ∧ ‖v‖ < R/2}
  have hopen : IsOpen U := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hU : ∀ᶠ v in 𝓝 w, v ∈ U := hopen.mem_nhds (show w ∈ U by change w.re/2 < w.re ∧ ‖w‖ < 2*(‖w‖+1)/2; constructor <;> linarith)
  have meas' : AEStronglyMeasurable (Kder α w) (volume.restrict (Ioi 0)) := by
    apply AEStronglyMeasurable.mul _ (meas_K α hw)
    apply Continuous.aestronglyMeasurable
    apply Continuous.neg
    apply Continuous.div continuous_const
    · exact (continuous_iff_continuousAt.mpr (cont_rad hw)).pow 2
    · exact fun x => pow_ne_zero _ (ne_re (rad_re hw x))
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K α) (F' := Kder α) hU
    (hU.mono fun v hv => meas_K α (hk.trans hv.1)) (int_K ha hb hw) meas' ?_
    (((major_int ha hb hR).const_mul (k⁻¹+2)).const_mul (R/k^2))
    (ae_of_all _ fun x v hv => has_Kder α (hk.trans hv.1) x)).2.differentiableAt
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  intro v hv
  have hn := hv.1.le.trans (rad_lower v (hk.trans hv.1) x)
  rw [Kder,norm_mul,norm_neg,norm_div,norm_pow]
  apply mul_le_mul _ (bound_K α v hx hk hv.1.le hv.2.le) (norm_nonneg _) (by positivity)
  apply div_le_div₀ hR.le (by linarith [hv.2]) (sq_pos_of_pos hk)
  exact pow_le_pow_left₀ hk.le hn 2

private noncomputable def betaC (α : ℂ) := Gamma (α/2)*Gamma ((1-α)/2)/(2*(Real.sqrt Real.pi:ℂ))

private lemma base (α : ℂ) (ha : 0<α.re) (hb : α.re<1) :
    ∫ x in Ioi 0, K α 1 x = betaC α := by
  let T := fun x : ℝ => x^2/(1+x^2)
  let jac := fun x : ℝ => 2*x/(1+x^2)^2
  let u := α/2
  let v := (1-α)/2
  let g := fun t : ℝ => (t:ℂ)^(u-1)*(1-(t:ℂ))^(v-1)
  have ht (x : ℝ) : HasDerivAt T (jac x) x := by
    have h := (hasDerivAt_id x).pow 2
    apply (h.div (h.const_add 1) (by dsimp; positivity)).congr_deriv
    simp [jac]; ring
  have him : T '' Ioi 0 = Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hx' : 0<x := hx
      dsimp [T]
      exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
    · rintro ⟨h₁,h₂⟩
      refine ⟨Real.sqrt (y/(1-y)),Real.sqrt_pos.mpr (div_pos h₁ (by linarith)),?_⟩
      dsimp [T]
      rw [Real.sq_sqrt (div_pos h₁ (by linarith)).le]
      field_simp
      ring
  have hmono : MonotoneOn T (Ioi 0) := by
    intro x hx y hy hxy
    dsimp [T]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [pow_le_pow_left₀ (show 0≤x from hx.le) hxy 2]
  have eval₁ (x : ℝ) (hx : 0<x) : jac x • g (T x) = 2*K α 1 x := by
    let B := 1+x^2
    have hB : 0<B := by dsimp [B]; positivity
    let X := (x:ℂ)
    let Y := (B:ℂ)
    have Xn : X ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have Yn : Y ≠ 0 := ofReal_ne_zero.mpr hB.ne'
    have h₁ : 1-(T x:ℂ) = ((1/B:ℝ):ℂ) := by
      have hh : 1-T x=1/B := by dsimp [T,B]; field_simp; ring
      exact_mod_cast hh
    have powX : ((x^2:ℝ):ℂ)^(u-1) = X^(2*(u-1)) := by
      rw [ofReal_pow]
      apply (Complex.cpow_ofNat_mul' _ _ _).symm <;>
        simp [X,arg_ofReal_of_nonneg hx.le,Real.pi_pos,Real.pi_pos.le]
    have hu : X * X^(2*(u-1)) = X^(α-1) := by
      conv_lhs => lhs; rw [← cpow_one X]
      rw [← cpow_add _ _ Xn]
      congr 1; dsimp [u]; ring
    have hv : Y^2 * Y^(u-1) * Y^(v-1) = rad 1 x := by
      change _ = (1^2+(x:ℂ)^2)^(2⁻¹:ℂ)
      have hy : 1^2+(x:ℂ)^2=Y := by simp [Y,B]
      rw [hy,← cpow_ofNat Y 2,← cpow_add _ _ Yn,← cpow_add _ _ Yn]
      congr 1; dsimp [u,v]; ring
    change (jac x:ℂ)*((T x:ℂ)^(u-1)*(1-(T x:ℂ))^(v-1)) = 2*(X^(α-1)/rad 1 x)
    rw [h₁,show T x=x^2/B from rfl,ofReal_div (x^2) B,div_cpow_ofReal_nonneg (sq_nonneg x) hB.le,
      ofReal_div 1 B,div_cpow_ofReal_nonneg zero_le_one hB.le,powX]
    simp only [ofReal_one,one_cpow]
    change (jac x:ℂ)*((X^(2*(u-1))/Y^(u-1))*(1/Y^(v-1))) = _
    have j : (jac x:ℂ) = 2*X/Y^2 := by simp [jac,X,Y,B]
    rw [j,← hv,← hu]
    ring
  have eq := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun x _ => (ht x).hasDerivWithinAt) hmono g
  rw [him] at eq
  have eq' : betaIntegral u v = 2*∫ x in Ioi 0, K α 1 x := by
    rw [Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    change (∫ t in Ioo 0 1, g t) = _
    rw [eq,← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi eval₁
  have G := Complex.betaIntegral_eq_Gamma_mul_div u v (by simpa [u] using ha)
    (by dsimp [v]; simp; linarith)
  have sum : u+v=(1/2:ℂ) := by dsimp [u,v]; ring
  have special : Gamma (1/2:ℂ) = (Real.sqrt Real.pi:ℂ) := by
    simpa only [one_div,ofReal_inv,ofReal_ofNat] using
      (Complex.Gamma_ofReal (1/2)).trans (congrArg Complex.ofReal Real.Gamma_one_half_eq)
  rw [sum,special,eq'] at G
  change _ = Gamma u*Gamma v/(2*(Real.sqrt Real.pi:ℂ))
  linear_combination G/2

private lemma real_scale (α : ℂ) (ha : 0<α.re) (hb : α.re<1) {b : ℝ} (h : 0<b) :
    ∫ x in Ioi 0, K α b x = (b:ℂ)^(α-1)*betaC α := by
  have rh (x : ℝ) : rad b (b*x) = (b:ℂ)*rad 1 x := by
    have eq : (rad b (b*x))^2 = ((b:ℂ)*rad 1 x)^2 := by
      rw [mul_pow,rad_sq,rad_sq]; push_cast; ring
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp eq).resolve_right
    intro hn
    have hh := congrArg Complex.re hn
    simp only [neg_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at hh
    linarith [rad_re (show 0<(b:ℂ).re from h) (b*x),mul_pos h (rad_re (by norm_num : 0<(1:ℂ).re) x)]
  have hl := integral_comp_mul_left_Ioi' (K α b) 0 h
  rw [mul_zero] at hl
  rw [← hl,← base α ha hb,← integral_const_mul,← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [K,rh,Complex.real_smul,ofReal_mul,mul_cpow_ofReal_nonneg h.le (show 0≤x from hx.le)]
  field_simp [ofReal_ne_zero.mpr h.ne',ne_re (rad_re (by norm_num : 0<(1:ℂ).re) x)]

private lemma mellin {α w : ℂ} (ha : 0<α.re) (hb : α.re<1) (hw : 0<w.re) :
    ∫ x in Ioi 0, K α w x = w^(α-1)*betaC α := by
  let U := {z : ℂ | 0<z.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hL : AnalyticOnNhd ℂ (fun z => ∫ x in Ioi 0, K α z x) U :=
    (show DifferentiableOn ℂ _ U from fun _ hz => (diff_mellin ha hb hz).differentiableWithinAt).analyticOnNhd ho
  have hR : AnalyticOnNhd ℂ (fun z : ℂ => z^(α-1)*betaC α) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    exact (((Complex.hasStrictDerivAt_cpow_const (Or.inl hz) (c := α-1)).hasDerivAt.differentiableAt.mul_const _).differentiableWithinAt)
  have freq : ∃ᶠ z in 𝓝[≠] (1:ℂ), (∫ x in Ioi 0, K α z x)=z^(α-1)*betaC α := by
    have hlim : Tendsto (fun y : ℝ => (y:ℂ)) (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · exact_mod_cast continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y (hy : 1<y)
        simpa using hy.ne'
    apply hlim.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with y (hy : 1<y)
    exact real_scale α ha hb (zero_lt_one.trans hy)
  exact hL.eqOn_of_preconnected_of_frequently_eq hR (convex_halfSpace_re_gt 0).isPreconnected
    (show (1:ℂ)∈U by simp [U]) freq hw

private lemma phase {A B : ℂ} (ha : 0<A.re) (hb : 0<B.re) (e : ℂ) :
    A^e = B^e*(A/B)^e := by
  have h₁ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have h₂ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  rw [cpow_def_of_ne_zero (ne_re ha),cpow_def_of_ne_zero (ne_re hb),
    cpow_def_of_ne_zero (div_ne_zero (ne_re ha) (ne_re hb)),← exp_add,
    log_ratio (ne_re ha) (ne_re hb) (by linarith) (by linarith)]
  congr 1; ring

private lemma finish (a : ℝ) (z α : ℂ) (ha : 0<a) (hz : 0<z.re) (hα : 0<α.re) (hβ : α.re<1) :
    let D := fun x : ℝ => rad z (a+x)
    let F := fun x : ℝ => (x:ℂ)^(α-1)/D x * ellipticK (2*(Real.sqrt (a*x):ℂ)/D x)
    IntegrableOn F (Ioi 0) ∧
    ∫ x in Ioi 0, F x = (Real.sqrt Real.pi:ℂ)/4 * Gamma (α/2) * Gamma ((1-α)/2) *
      (rad z a)^(α-1)*legendreP (-α) (z/rad z a) (I*a/rad z a) := by
  dsimp only
  let w := fun t : ℝ => z+I*(a*Real.cos t : ℝ)
  let μt := volume.restrict (Ioc 0 (2*Real.pi))
  let μx := volume.restrict (Ioi (0:ℝ))
  let H := fun t x : ℝ => K α (w t) x
  let R := 2*(‖z‖+a+1)
  have hR : 0<R := by dsimp [R]; positivity
  have hc : 0 ≤ 2*Real.pi := by positivity
  have hw (t) : (w t).re = z.re := shift_re _ _
  have hw' (t) : 0<(w t).re := (hw t).symm ▸ hz
  have hn (t) : ‖w t‖ ≤ R/2 := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos ha]
    dsimp [R]
    nlinarith [Real.abs_cos_le_one t,mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) ha.le]
  have mH : AEStronglyMeasurable H.uncurry (μt.prod μx) := by
    change AEStronglyMeasurable (fun p : ℝ × ℝ => (p.2:ℂ)^(α-1) /
      ((w p.1)^2+(p.2:ℂ)^2)^(2⁻¹:ℂ)) _
    apply Measurable.aestronglyMeasurable
    dsimp only [w]
    apply Measurable.div
    · exact (Complex.measurable_ofReal.comp measurable_snd).pow measurable_const
    · apply Measurable.pow _ measurable_const
      fun_prop
  have hi : Integrable H.uncurry (μt.prod μx) := by
    apply (((major_int hα hβ hR).const_mul (z.re⁻¹+2)).comp_snd μt).mono' mH
    have he : ∀ᵐ p ∂μt.prod μx, p.2 ∈ Ioi (0:ℝ) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume) measurableSet_Ioi)
    filter_upwards [he] with p hp
    exact bound_K α (w p.1) hp hz (hw _).ge (hn _)
  have hI : IntegrableOn (fun x => avg (fun t => H t x)) (Ioi 0) := by
    simp only [avg,intervalIntegral.integral_of_le hc]
    exact hi.integral_prod_right.smul ((2*Real.pi)⁻¹)
  have swap : (∫ x in Ioi 0, avg (fun t => H t x)) = avg (fun t => ∫ x in Ioi 0, H t x) := by
    simp only [avg,intervalIntegral.integral_of_le hc,integral_smul]
    exact congrArg (fun c : ℂ => (2*Real.pi)⁻¹ • c) (integral_integral_swap hi).symm
  let F := fun x : ℝ => (x:ℂ)^(α-1)/rad z (a+x)*ellipticK (2*(Real.sqrt (a*x):ℂ)/rad z (a+x))
  have eqF (x : ℝ) (hx : 0<x) : F x = (Real.pi/2:ℂ)*avg (fun t => H t x) := by
    unfold F
    rw [div_eq_mul_inv,mul_assoc,elliptic a x ha hx z hz]
    unfold H K
    simp_rw [div_eq_mul_inv,avg_mul]
    ring
  change IntegrableOn F (Ioi 0) ∧ _
  refine ⟨IntegrableOn.congr_fun (hI.const_mul (Real.pi/2:ℂ)) (fun x hx => (eqF x hx).symm) measurableSet_Ioi,?_⟩
  have pv : avg (fun t => (w t)^(α-1)) = (rad z a)^(α-1)*legendreP (-α) (z/rad z a) (I*a/rad z a) := by
    rw [legendreP,← avg_mul]
    apply avg_congr; intro t
    rw [neg_neg,phase (hw' t) (rad_re hz a) (α-1)]
    congr 2
    dsimp [w]
    push_cast
    ring
  have kconst : (Real.pi/2:ℂ)*betaC α =
      (Real.sqrt Real.pi:ℂ)/4*Gamma (α/2)*Gamma ((1-α)/2) := by
    have Hs : (Real.sqrt Real.pi:ℂ)^2=Real.pi := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
    rw [← Hs,betaC]
    field_simp [ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne']
    ring
  calc (∫ x in Ioi 0, F x) = ∫ x in Ioi 0, (Real.pi/2:ℂ)*avg (fun t => H t x) :=
          setIntegral_congr_fun measurableSet_Ioi eqF
       _ = (Real.pi/2:ℂ)*avg (fun t => betaC α*(w t)^(α-1)) := by
         rw [integral_const_mul,swap]
         congr 1
         apply avg_congr; intro t
         exact (mellin hα hβ (hw' t)).trans (mul_comm _ _)
       _ = _ := by rw [avg_mul,pv,← mul_assoc,kconst]; ring


end Mellin439770

theorem OMA.solution : type_of% @OMA.S_mo_439770.main := by
  intro a z α ha hz hα hβ
  simpa only [Mellin439770.rad,Complex.ofReal_add,add_comm (z^2)] using Mellin439770.finish a z α ha hz hα hβ

