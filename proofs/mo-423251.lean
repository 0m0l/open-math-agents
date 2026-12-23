import OMAStatements.S_mo_423251
import Mathlib

open MeasureTheory Filter Set OMA.S_mo_423251

noncomputable section

namespace OMA_Helpers

private def T (d x : ℝ) := (Real.sqrt (1 + d - x^2))⁻¹

private lemma T_deriv {d x : ℝ} (hr : 0 < 1 + d - x^2) :
    HasDerivAt (T d) (x * T d x ^ 3) x := by
  have hs := Real.sqrt_pos.2 hr
  have hu := (((hasDerivAt_id' x).pow 2).const_sub (1+d)).sqrt hr.ne'
  unfold T
  apply (hu.inv hs.ne').congr_deriv
  simp only [Pi.pow_apply]
  field_simp
  ring

private def f (d x : ℝ) := x^3 * T d x
private def g (d x : ℝ) := 3*x^2*T d x + x^4*T d x^3
private def j (d x : ℝ) := 6*x*T d x + 7*x^3*T d x^3 + 3*x^5*T d x^5
private def k (d x : ℝ) :=
  6*T d x + 27*x^2*T d x^3 + 36*x^4*T d x^5 + 15*x^6*T d x^7

private lemma jets {d x : ℝ} (hr : 0 < 1 + d - x^2) :
    HasDerivAt (f d) (g d x) x ∧ HasDerivAt (g d) (j d x) x ∧
    HasDerivAt (j d) (k d x) x := by
  have ht := T_deriv hr
  have hx := hasDerivAt_id' x
  unfold f g j k
  refine ⟨?_, ?_, ?_⟩
  · apply ((hx.pow 3).mul ht).congr_deriv
    simp only [Pi.pow_apply]
    ring
  · apply ((((hx.pow 2).const_mul 3).mul ht).add
      ((hx.pow 4).mul (ht.pow 3))).congr_deriv
    simp only [Pi.pow_apply]
    ring
  · apply (((((hx.const_mul 6).mul ht).add
      (((hx.pow 3).const_mul 7).mul (ht.pow 3))).add
      (((hx.pow 5).const_mul 3).mul (ht.pow 5)))).congr_deriv
    simp only [Pi.pow_apply]
    ring

-- The correction terms cancel the derivatives of u in the derivative of F.
private def F (d H : ℝ) (u : ℝ → ℝ) (x : ℝ) :=
  f d x * (H * deriv u x ^ 2 + (1-x^2)*u x^2) -
  H * g d x * u x * deriv u x + H/2 * j d x * u x^2

private lemma F_deriv {d H x : ℝ} {u : ℝ → ℝ}
    (hu : HasDerivAt u (deriv u x) x)
    (hv : HasDerivAt (deriv u) (deriv (deriv u) x) x)
    (eq : -H * deriv (deriv u) x + (x^2-1)*u x = 0)
    (hr : 0 < 1 + d - x^2) :
    HasDerivAt (F d H u)
      ((2*(1-x^2)*g d x - 2*x*f d x + H/2*k d x)*u x^2) x := by
  obtain ⟨hf, hg, hj⟩ := jets hr
  have he := ((hv.pow 2).const_mul H).add
    ((((hasDerivAt_id' x).pow 2).const_sub 1).mul (hu.pow 2))
  unfold F
  apply ((((hf.mul he).sub ((((hg.const_mul H).mul hu).mul hv))).add
    ((hj.const_mul (H/2)).mul (hu.pow 2)))).congr_deriv
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
  linear_combination (g d x * u x - 2 * f d x * deriv u x) * eq

-- The negative contribution from the shift d absorbs the highest powers of T.
private lemma coeff {d H x : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2)
    (hH : 0 ≤ H) (hsmall : 100*H ≤ d^3) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    2*(1-x^2)*g d x - 2*x*f d x + H/2*k d x ≤ 40 := by
  have hx2 : x^2 ≤ 1 := by nlinarith
  have hr : 0 < 1+d-x^2 := by linarith
  let t := T d x
  have ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hr)
  have he : (1+d-x^2)*t^2 = 1 := by
    unfold t T
    rw [inv_pow, Real.sq_sqrt hr.le, mul_inv_cancel₀ hr.ne']
  have ht2 : d*t^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (sq_nonneg t)]
  have ht1 : d*t ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left ht2 hd.le, sq_nonneg (d*t-1)]
  have hq : (1-x^2)*t ≤ 2 := by
    have hh : ((1+d-x^2)*t)^2 ≤ 2 := by
      nlinarith only [congrArg (fun z => (1+d-x^2)*z) he,
        show 1+d-x^2 ≤ 2 by nlinarith]
    nlinarith [sq_nonneg ((1+d-x^2)*t-1), mul_pos hd ht]
  have h1 : H*t ≤ 1 := by
    have : H ≤ d := by nlinarith [mul_le_mul_of_nonneg_left (show d^2 ≤ 1 by nlinarith) hd.le]
    exact (mul_le_mul_of_nonneg_right this ht.le).trans ht1
  have h3 : H*t^3 ≤ 1 := by
    calc
      _ ≤ d^3*t^3 := by gcongr; linarith
      _ = (d*t)^3 := by ring
      _ ≤ 1 := pow_le_one₀ (by positivity) ht1
  have h5 : 100*H*t^2 ≤ d := by
    calc
      _ ≤ d^2*t^2 := by gcongr; nlinarith [mul_nonneg (sq_nonneg d) (show 0 ≤ 1-d by linarith)]
      _ = d*(d*t^2) := by ring
      _ ≤ d := mul_le_of_le_one_right hd.le ht2
  have h7 : 100*H*t^4 ≤ d := by
    calc
      _ ≤ d^3*t^4 := by gcongr
      _ = d*(d*t^2)^2 := by ring
      _ ≤ d := mul_le_of_le_one_right hd.le (pow_le_one₀ (by positivity) ht2)
  unfold f g k
  change 2*(1-x^2)*(3*x^2*t + x^4*t^3) - 2*x*(x^3*t) +
    H/2*(6*t+27*x^2*t^3+36*x^4*t^5+15*x^6*t^7) ≤ 40
  have hq' := mul_le_mul_of_nonneg_left hq (sq_nonneg x)
  have h3' := mul_le_mul_of_nonneg_left h3 (sq_nonneg x)
  have h5' := mul_le_mul_of_nonneg_right h5 (show 0 ≤ x^4*t^3 by positivity)
  have h7' := mul_le_mul_of_nonneg_right h7 (show 0 ≤ x^6*t^3 by positivity)
  have h6 := mul_le_mul_of_nonneg_right hx2 (show 0 ≤ d*x^4*t^3 by positivity)
  linarith only [hq', hx2, h1, h3', h5', h7', h6,
    show 0 ≤ d*x^4*t^3 by positivity, congrArg (fun z => x^4*t*z) he]

private lemma decrease {a b : ℝ} {w : ℝ → ℝ} (hab : a ≤ b)
    (hw : ∀ x ∈ Icc a b, ∃ z, HasDerivAt w z x ∧ z ≤ 0) : w b ≤ w a := by
  have ha : AntitoneOn w (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · intro x hx
      obtain ⟨_, hz, _⟩ := hw x hx
      exact hz.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_, hz, _⟩ := hw x (interior_subset hx)
      exact hz.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_, hz, hle⟩ := hw x (interior_subset hx)
      rw [hz.deriv]
      exact hle
  exact ha (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private lemma norm_formula {u : ℝ → ℝ} (hu : Continuous u) (μ : Measure ℝ) :
    lpNorm u 2 μ = Real.sqrt (∫ x, u x^2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hu.aestronglyMeasurable, Real.sqrt_eq_rpow]
  norm_num [Real.norm_eq_abs, Real.rpow_two, sq_abs, one_div]

private lemma regular {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ) :
    HasDerivAt u (deriv u x) x ∧
    HasDerivAt (deriv u) (deriv (deriv u) x) x := by
  have hv : ContDiff ℝ 1 (deriv u) := hu.deriv' (n := 1)
  exact ⟨(hu.differentiable (by norm_num) x).hasDerivAt,
    (hv.differentiable one_ne_zero x).hasDerivAt⟩

private lemma F_bound {n : ℕ} {u : ℝ → ℝ} (hu : normalizedSolution n u)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (hs : 100*h n^2 ≤ d^3) :
    F d (h n^2) u (1-d) ≤ 40 := by
  obtain ⟨hc, hm, hn, he⟩ := hu
  have hi := hm.integrable_sq
  have ht : (∫ x, u x^2) = 1 := by
    rw [norm_formula hc.continuous] at hn
    rw [← Real.sq_sqrt (integral_nonneg (μ := volume) (f := fun x => u x^2)
      (fun x => sq_nonneg _)), hn, one_pow]
  let w := fun x => F d (h n^2) u x - 40 * ∫ t in (0:ℝ)..x, u t^2
  have ha : 0 ≤ 1-d := by linarith
  have hw : w (1-d) ≤ w 0 := by
    apply decrease ha
    intro x hx
    have hx' : x ≤ 1 := by linarith [hx.2]
    have hr : 0 < 1+d-x^2 := by nlinarith [hx.1]
    have hf := F_deriv (regular hc x).1 (regular hc x).2 (he x) hr
    have hc' : Continuous (fun t => u t^2) := hc.continuous.pow 2
    have hI := intervalIntegral.integral_hasDerivAt_right
      (hc'.intervalIntegrable 0 x) hc'.aestronglyMeasurable.stronglyMeasurableAtFilter hc'.continuousAt
    refine ⟨_, hf.sub (hI.const_mul 40), ?_⟩
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right
      (coeff hd hd' (sq_nonneg _) hs hx.1 hx') (sq_nonneg _))
  have hz : w 0 = 0 := by simp [w, F, f, g, j]
  rw [hz] at hw
  change F d (h n^2) u (1-d) - 40 * (∫ t in (0:ℝ)..1-d, u t^2) ≤ 0 at hw
  rw [intervalIntegral.integral_of_le ha] at hw
  have hle : (∫ t in Ioc (0:ℝ) (1-d), u t^2) ≤ 1 :=
    (setIntegral_le_integral hi (ae_of_all _ (fun x => sq_nonneg _))).trans_eq ht
  linarith

private def G (d H : ℝ) (u : ℝ → ℝ) (x : ℝ) := H * deriv u x ^ 2 + d * u x^2

private lemma coercive {d H x : ℝ} (u : ℝ → ℝ) (hx : 0 ≤ x)
    (hH : 0 ≤ H) (hq : d ≤ 1 - x^2) (hd : 0 < d) :
    f d x * G d H u x ≤ 4 * F d H u x := by
  let t := T d x
  have ht : 0 ≤ t := by unfold t T; positivity
  let v := deriv u x
  let y := u x
  have hp : 0 ≤ H*x*t*((4/3)*((3+x^2*t^2)*y - 3/2*x*v)^2 +
      (6*x^2*t^2 + 14/3*x^4*t^4)*y^2) := by positivity
  have hq' : 0 ≤ x^3*t*(4*(1-x^2)-d)*y^2 := by
    have : 0 ≤ 4*(1-x^2)-d := by linarith
    positivity
  unfold G F f g j
  unfold v y t at *
  linarith only [hp, hq']

private lemma initial {n : ℕ} {u : ℝ → ℝ} (hu : normalizedSolution n u)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (hs : 100*h n^2 ≤ d^3) :
    G d (h n^2) u (1-d) ≤ 2560 * Real.sqrt d := by
  have ha : 1/2 ≤ 1-d := by linarith
  have hq : d ≤ 1-(1-d)^2 := by nlinarith
  have hf := coercive u (by linarith : 0 ≤ 1-d) (sq_nonneg (h n)) hq hd
  have hle : f d (1-d)*G d (h n^2) u (1-d) ≤ 160 := by
    linarith [F_bound hu hd hd' hs]
  have hr : 0 < 1+d-(1-d)^2 := by linarith
  have hsqrt : Real.sqrt (1+d-(1-d)^2) ≤ 2*Real.sqrt d := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hd.le]⟩
  have hf' : 1 ≤ 16*Real.sqrt d * f d (1-d) := by
    unfold f T
    rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hr)]
    have hp : (1/2:ℝ)^3 ≤ (1-d)^3 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg d)]
  have hg : 0 ≤ G d (h n^2) u (1-d) := by unfold G; positivity
  linarith only [mul_le_mul_of_nonneg_right hf' hg,
    mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg d)]

-- On the turning interval the logarithmic growth rate of G is bounded by B/d.
private lemma growth {d H B x y v : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2)
    (hx : 1-d ≤ x) (hx' : x ≤ 1+d) (hB : 16 ≤ B) (hs : d^3 ≤ B*H) :
    2*(x^2-1+d)*y*v ≤ B/d * (H*v^2 + d*y^2) := by
  have ha : |x^2-1+d| ≤ 4*d := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (x-1)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 1+d+x by linarith)]
  have he : 2*(x^2-1+d)*y*v ≤ 8*d*|y| * |v| := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have : 2*|x^2-1+d| ≤ 8*d := by linarith
    gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  apply (mul_le_mul_of_nonneg_right he hd.le).trans
  have hh := mul_nonneg hd.le (sq_nonneg (d*|v|-4*|y|))
  simp only [sub_sq, mul_pow, sq_abs] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right hs (sq_nonneg v),
    mul_le_mul_of_nonneg_right hB (show 0 ≤ d*y^2 by positivity)]

-- The integrating factor ranges from exp (2*B) down to one.
private lemma propagate {n : ℕ} {u : ℝ → ℝ} (hu : normalizedSolution n u)
    {d B x : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2)
    (hs : 100*h n^2 ≤ d^3) (hB : 16 ≤ B) (hs' : d^3 ≤ B*h n^2)
    (hx : 1-d ≤ x) (hx' : x ≤ 1+d) :
    d * u x^2 ≤ Real.exp (2*B) * (2560 * Real.sqrt d) := by
  let w := fun t => Real.exp ((1+d-t)*(B/d)) * G d (h n^2) u t
  have hw : w x ≤ w (1-d) := by
    apply decrease hx
    intro t ht
    obtain ⟨hy, hv⟩ := regular hu.1 t
    have hg : HasDerivAt (G d (h n^2) u) (2*(t^2-1+d)*u t*deriv u t) t := by
      unfold G
      apply (((hv.pow 2).const_mul (h n^2)).add ((hy.pow 2).const_mul d)).congr_deriv
      linear_combination -2 * deriv u t * hu.2.2.2 t
    have he := (((hasDerivAt_id' t).const_sub (1+d)).mul_const (B/d)).exp
    refine ⟨_, he.mul hg, ?_⟩
    have hh := growth (y := u t) (v := deriv u t) hd hd' ht.1 (ht.2.trans hx') hB hs'
    unfold G
    linarith only [mul_le_mul_of_nonneg_left hh (Real.exp_pos ((1+d-t)*(B/d))).le]
  have hw' : 1 ≤ Real.exp ((1+d-x)*(B/d)) := by
    apply Real.one_le_exp
    exact mul_nonneg (sub_nonneg.mpr hx') (div_nonneg (by linarith) hd.le)
  have he : (1+d-(1-d))*(B/d) = 2*B := by field_simp; ring
  unfold w at hw
  rw [he] at hw
  calc
    _ ≤ G d (h n^2) u x := le_add_of_nonneg_left (by positivity)
    _ ≤ _ := le_mul_of_one_le_left (by unfold G; positivity) hw'
    _ ≤ _ := hw
    _ ≤ _ := mul_le_mul_of_nonneg_left (initial hu hd hd' hs) (Real.exp_pos _).le

private lemma local_bound {n : ℕ} {u : ℝ → ℝ} (hu : normalizedSolution n u)
    {d B ε : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2)
    (hs : 100*h n^2 ≤ d^3) (hB : 16 ≤ B) (hs' : d^3 ≤ B*h n^2)
    (he : 0 < ε) (hed : ε ≤ d) :
    lpNorm u 2 (volume.restrict {x : ℝ | |x - 1| < ε}) ≤
      Real.sqrt (2 * (Real.exp (2*B) * 2560)) * ε ^ (1 / 4 : ℝ) := by
  let M := Real.exp (2*B) * 2560
  have he' := Real.sqrt_pos.mpr he
  have hd0 := Real.sqrt_pos.mpr hd
  have hset : {x : ℝ | |x - 1| < ε} = Ioo (1-ε) (1+ε) := by
    ext x
    simp only [mem_ofPred_eq, abs_lt, mem_Ioo]
    constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith
  have hi : (∫ x in Ioo (1-ε) (1+ε), u x^2) ≤
      ∫ _ in Ioo (1-ε) (1+ε), M / Real.sqrt ε := by
    refine setIntegral_mono_on hu.2.1.integrable_sq.integrableOn
      (integrableOn_const (by rw [Real.volume_Ioo]; finiteness)) measurableSet_Ioo ?_
    intro x hx
    have hh := propagate hu hd hd' hs hB hs' (x := x)
      (by linarith [hx.1]) (by linarith [hx.2])
    rw [le_div_iff₀ he']
    apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hed) (sq_nonneg (u x))).trans
    apply le_of_mul_le_mul_right _ hd0
    rw [mul_assoc, ← sq, Real.sq_sqrt hd.le]
    unfold M
    linarith only [hh]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul] at hi
  have hval : (1+ε-(1-ε)) * (M / Real.sqrt ε) = 2*M * Real.sqrt ε := by
    rw [← mul_div_assoc, div_eq_iff he'.ne']
    nlinarith only [congrArg (fun z => 2*M*z) (Real.sq_sqrt he.le)]
  rw [hval] at hi
  rw [hset, norm_formula hu.1.continuous, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast he.le,
    show (1/4:ℝ) * ((2:ℕ):ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
  exact hi

private lemma scale_small (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * h n ^ (2/3 : ℝ) ≤ 1/2 := by
  have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop (by norm_num)
      tendsto_natCast_atTop_atTop)
  have hh : Tendsto h atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ht)
  have hp := hh.rpow_const_nhds_zero (show (0:ℝ) < 2/3 by norm_num)
  have ha := hp.const_mul A
  rw [mul_zero] at ha
  exact ha.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_423251.main := by
  intro C hC
  let A := C + 5
  let B := A^3
  have ha : 5 ≤ A := by unfold A; linarith
  have hA : 0 < A := by linarith
  have hB : 100 ≤ B := by
    have hh : (5:ℝ)^3 ≤ A^3 := by gcongr
    unfold B
    linarith
  refine ⟨Real.sqrt (2 * (Real.exp (2*B) * 2560)), by positivity, ?_⟩
  filter_upwards [scale_small A] with n hn
  intro u hu ε he he'
  have hh : 0 < h n := by unfold h; positivity
  let d := A * h n ^ (2/3 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hcube : d^3 = B * h n^2 := by
    unfold d B
    rw [mul_pow, ← Real.rpow_mul_natCast hh.le,
      show (2/3:ℝ) * ((3:ℕ):ℝ) = 2 by norm_num, Real.rpow_two]
  have hs : 100*h n^2 ≤ d^3 := by
    rw [hcube]
    exact mul_le_mul_of_nonneg_right hB (sq_nonneg _)
  apply local_bound hu hd hn hs (show 16 ≤ B by linarith) hcube.le he
  exact he'.trans (mul_le_mul_of_nonneg_right (show C ≤ A by unfold A; linarith)
    (by positivity))

end
