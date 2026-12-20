import OMAStatements.S_mo_513379

-- Problem mo-513379
-- Credit: @damred

/-!
# A ray obstruction to separation in polynomial dynamics

Question: https://mathoverflow.net/questions/513379
Formal statement by Sudharsan Rajendiran.

The answer is negative, even if the required count is weakened to k² - 2k.
See `PeriodTwo.exclusion` for an explicit (very nonoptimal) threshold.

Write R = P ∘ P - id, D = k². After discarding O(k) exceptional roots of R,
choose a remaining root of largest modulus and rescale it to 1. Interpolating
P at separated roots with bounded images controls R'(1). Moving a small
distance inwards from 1 then makes R exponentially small: almost all factors
shrink, and packing bounds the total cost from the ones that do not.

From that starting region go out along an almost horizontal ray. Choose
the slope to avoid the O(k) critical values of id + R and to control the
exceptional roots. The logarithmic derivative H = R'/R has large real part
along this ray and no one root contributes too much. Where |R'| crosses 1,
the function R'(z + w/H(z))/R'(z) is close to exp(w) in logarithmic
coordinates. A maximum modulus argument forces R' to take the value -1
nearby, giving a critical value of id + R too close to the chosen ray.

The proof uses all D roots indexed with multiplicities. Only the selected
ones must be separated. The real parameter n satisfies k = n^4.

A separate disproof by @Halldon (#263753) was located after developing this
argument. Both use the critical values of the second iterate; here we find
one near a prescribed ray rather than count attracting points of a translate.
No proof code is imported from that submission.
-/

open Polynomial Filter Asymptotics Finset
open scoped BigOperators

namespace PeriodTwo

/-! ## A logarithmic covering lemma -/

noncomputable section

set_option maxHeartbeats 800000 in
/-- A logarithm of a function close to exp on the disk must hit every
value in the smaller disk. -/
lemma cover {g : ℂ → ℂ} (hg : ∀ w, ‖w‖ ≤ 10 → DifferentiableAt ℂ g w)
    (h0 : g 0 = 0) (hb : ∀ w, ‖w‖ ≤ 10 → ‖g w - w‖ ≤ 1)
    {a : ℂ} (ha : ‖a‖ ≤ 4) : ∃ w, ‖w‖ ≤ 10 ∧ g w = a := by
  by_contra! hn
  let j : ℂ → ℂ := fun w => (g w - a)⁻¹
  have hd : DiffContOnCl ℂ j (Metric.ball 0 10) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (10:ℝ) ≠ 0)]
    intro w hw
    have hw' : ‖w‖ ≤ 10 := by simpa [Metric.mem_closedBall] using hw
    exact (((hg w hw').sub_const a).inv (sub_ne_zero.mpr (hn w hw'))).differentiableWithinAt
  obtain ⟨w, hw, hj⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    Metric.isBounded_ball ⟨0, Metric.mem_ball_self (by norm_num)⟩ hd
  rw [frontier_ball _ (by norm_num : (10:ℝ) ≠ 0)] at hw
  have he : ‖w‖ = 10 := by simpa [Metric.mem_sphere] using hw
  have hc := hj (subset_closure (Metric.mem_ball_self (x:=(0:ℂ)) (by norm_num : (0:ℝ) < 10)))
  change ‖(g 0 - a)⁻¹‖ ≤ ‖(g w - a)⁻¹‖ at hc
  have hz : a ≠ 0 := by simpa [h0, ne_comm] using hn 0 (by simp)
  rw [h0,zero_sub,norm_inv,norm_neg,norm_inv] at hc
  have he' : 0 < ‖g w - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hn w he.le))
  have hs := (inv_le_inv₀ (norm_pos_iff.mpr hz) he').mp hc
  linarith [norm_sub_norm_le w (g w), norm_sub_rev w (g w), hb w he.le,
    norm_sub_norm_le (g w) a]

variable {ι : Type} (s : Finset ι) (b : ι → ℂ)

def slope (w : ℂ) := ∑ i ∈ s, b i / (1 + b i*w)

def phase (w : ℂ) := (∑ i ∈ s, Complex.log (1 + b i*w)) + Complex.log (slope s b w)

set_option maxHeartbeats 800000 in
lemma near_one {z : ℂ} (h : ‖z - 1‖ ≤ 1/2) :
    z ∈ Complex.slitPlane ∧ z ≠ 0 := by
  have hu := (Complex.abs_re_le_norm (z-1)).trans h
  rw [Complex.sub_re,Complex.one_re] at hu
  have hx : 0 < z.re := by linarith [(abs_le.mp hu).1]
  exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inl hx), fun e => by simp [e] at hx⟩

variable (hb : ∑ i ∈ s, b i = 1)
    (hs : ∑ i ∈ s, ‖b i‖^2 ≤ 1/10000)

include hs in
set_option maxHeartbeats 800000 in
lemma small_arg {w : ℂ} (hw : ‖w‖ ≤ 10) {i : ι} (hi : i ∈ s) : ‖b i*w‖ ≤ 1/2 := by
  have h1 : ‖b i‖^2 ≤ 1/10000 :=
    (single_le_sum (f:=fun j => ‖b j‖^2) (fun _ _ => sq_nonneg _) hi).trans hs
  rw [norm_mul]
  nlinarith [norm_nonneg (b i),norm_nonneg w]

include hs hb in
set_option maxHeartbeats 800000 in
lemma near_slope {w : ℂ} (hw : ‖w‖ ≤ 10) : ‖slope s b w - 1‖ ≤ 1/100 := by
  have hh : slope s b w - 1 = ∑ i ∈ s, (b i/(1+b i*w) - b i) := by
    rw [sum_sub_distrib,hb];rfl
  rw [hh]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ i ∈ s, 20 * ‖b i‖^2 := by
      apply sum_le_sum
      intro i hi
      have ha := small_arg s b hs hw hi
      have hm : 1/2 ≤ ‖1 + b i*w‖ := by
        have hu := norm_sub_norm_le (1:ℂ) (-(b i*w))
        rw [sub_neg_eq_add,norm_one,norm_neg] at hu
        linarith
      have hn : 1 + b i*w ≠ 0 := norm_pos_iff.mp (by linarith)
      rw [show b i/(1+b i*w) - b i = -(b i^2*w)/(1+b i*w) by field_simp;ring,
        norm_div,norm_neg,norm_mul,norm_pow,div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg ‖b i‖),
        mul_le_mul_of_nonneg_left hm (sq_nonneg ‖b i‖)]
    _ ≤ _ := by rw [← mul_sum]; linarith

include hs hb in
set_option maxHeartbeats 800000 in
lemma phase_close {w : ℂ} (hw : ‖w‖ ≤ 10) : ‖phase s b w - w‖ ≤ 1 := by
  have h₁ : ‖∑ i ∈ s, (Complex.log (1 + b i*w) - b i*w)‖ ≤ 1/100 := by
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ i ∈ s, 100 * ‖b i‖^2 := by
        apply sum_le_sum
        intro i hi
        have h := small_arg s b hs hw hi
        apply le_trans (Complex.norm_log_one_add_sub_self_le (by linarith : ‖b i*w‖ < 1))
        have hi' : (1-‖b i*w‖)⁻¹ ≤ 2 := by
          apply (inv_le_iff_one_le_mul₀ (by linarith)).mpr; linarith
        have hm := mul_le_mul_of_nonneg_left hi' (sq_nonneg ‖b i*w‖)
        rw [norm_mul, mul_pow] at hm ⊢
        have hw' : ‖w‖^2 ≤ 100 := by nlinarith [norm_nonneg w]
        nlinarith [mul_le_mul_of_nonneg_left hw' (sq_nonneg ‖b i‖)]
      _ ≤ _ := by rw [← mul_sum]; linarith
  have hh := near_slope s b hb hs hw
  have h₂ := Complex.norm_log_one_add_half_le_self (by linarith : ‖slope s b w - 1‖ ≤ 1/2)
  rw [add_sub_cancel] at h₂
  rw [sum_sub_distrib,←sum_mul,hb,one_mul] at h₁
  unfold phase
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans (by linarith)

include hs hb in
set_option maxHeartbeats 800000 in
lemma phase_diff {w : ℂ} (hw : ‖w‖ ≤ 10) : DifferentiableAt ℂ (phase s b) w := by
  have h₁ : ∀ i ∈ s, 1+b i*w ∈ Complex.slitPlane ∧ 1+b i*w ≠ 0 :=
    fun i hi => near_one (by simpa using small_arg s b hs hw hi)
  apply DifferentiableAt.add
  · apply DifferentiableAt.fun_sum
    intro i hi
    exact DifferentiableAt.clog (by fun_prop) (h₁ i hi).1
  · apply DifferentiableAt.clog
    · apply DifferentiableAt.fun_sum
      intro i hi
      exact DifferentiableAt.div (by fun_prop) (by fun_prop) (h₁ i hi).2
    · exact (near_one (by linarith [near_slope s b hb hs hw] : ‖slope s b w - 1‖ ≤ 1/2)).1

include hs hb in
set_option maxHeartbeats 800000 in
lemma critical_phase {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ w : ℂ, ‖w‖ ≤ 10 ∧ (∏ i ∈ s, (1+b i*w)) * slope s b w = u := by
  have h0 : phase s b 0 = 0 := by simp [phase,slope,hb]
  have hc : ‖Complex.log u‖ ≤ 4 := by
    apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
    rw [Complex.log_re,Complex.log_im,hu,Real.log_one,abs_zero,zero_add]
    exact (Complex.abs_arg_le_pi _).trans Real.pi_lt_four.le
  obtain ⟨w,hw,e⟩ := cover (fun w h => phase_diff s b hb hs h) h0
    (fun w h => phase_close s b hb hs h) hc
  refine ⟨w,hw,?_⟩
  have hn : slope s b w ≠ 0 := (near_one (by
    linarith [near_slope s b hb hs hw] : ‖slope s b w - 1‖ ≤ 1/2)).2
  have eq := congrArg Complex.exp e
  unfold phase at eq
  rw [Complex.exp_add,Complex.exp_sum,Complex.exp_log hn,
    Complex.exp_log (norm_pos_iff.mp (by linarith : 0 < ‖u‖))] at eq
  convert eq using 2
  apply prod_congr rfl
  intro i hi
  exact (Complex.exp_log (near_one (by simpa using small_arg s b hs hw hi) :
    1+b i*w ∈ Complex.slitPlane ∧ 1+b i*w ≠ 0).2).symm

end

/-! ## Locating a critical value near a point where the derivative has norm one -/

noncomputable section

variable {ι : Type} (s : Finset ι) (a : ι → ℂ)

def logarithmic (z : ℂ) := ∑ i ∈ s, (z - a i)⁻¹

def factored (R : ℂ[X]) := ∃ c : ℂ, R = C c * ∏ i ∈ s, (X - C (a i))

variable {R : ℂ[X]} (hp : factored s a R)

include hp in
set_option maxHeartbeats 800000 in
lemma factored_derivative {z : ℂ} (hz : ∀ i ∈ s, z - a i ≠ 0) :
    R.derivative.eval z = R.eval z * logarithmic s a z := by
  classical
  obtain ⟨c,rfl⟩ := hp
  simp only [derivative_C_mul,derivative_prod_finset,derivative_X_sub_C,mul_one,
    eval_mul,eval_C,eval_finsetSum,eval_prod,eval_sub,eval_X,logarithmic]
  rw [mul_assoc, mul_sum (a := ∏ i ∈ s, (z - a i))]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [←s.prod_erase_mul _ hi,mul_inv_cancel_right₀ (hz i hi)]

include hp in
set_option maxHeartbeats 800000 in
lemma factored_shift {z H : ℂ} (hz : ∀ i ∈ s, z - a i ≠ 0)
    (hH : H ≠ 0) (h : H = logarithmic s a z) (w : ℂ)
    (hs : ∀ i ∈ s, 1 + ((z-a i)⁻¹/H)*w ≠ 0) :
    R.derivative.eval (z+w/H) =
      R.derivative.eval z *
        ((∏ i ∈ s, (1+((z-a i)⁻¹/H)*w)) * slope s (fun i => (z-a i)⁻¹/H) w) ∧
      R.derivative.eval (z+w/H) =
        R.eval (z+w/H) * (H * slope s (fun i => (z-a i)⁻¹/H) w) := by
  have he : ∀ i ∈ s, z+w/H-a i = (z-a i) * (1+((z-a i)⁻¹/H)*w) := by
    intro i hi
    have hn := hz i hi
    field_simp
    ring
  have hn : ∀ i ∈ s, z+w/H-a i ≠ 0 :=
    fun i hi => (he i hi).symm ▸ mul_ne_zero (hz i hi) (hs i hi)
  have hl : logarithmic s a (z+w/H) = H * slope s (fun i => (z-a i)⁻¹/H) w := by
    unfold logarithmic slope
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [he i hi, mul_inv, mul_div_assoc', mul_div_cancel₀ _ hH]
    simp only [div_eq_mul_inv]
  have hv : R.eval (z+w/H) = R.eval z * ∏ i ∈ s, (1+((z-a i)⁻¹/H)*w) := by
    obtain ⟨c,ec⟩ := hp
    simp only [ec,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
    rw [mul_assoc,← prod_mul_distrib]
    exact congrArg (c * ·) (prod_congr rfl he)
  rw [factored_derivative s a hp hn,hl,factored_derivative s a hp hz,← h]
  exact ⟨by rw [hv];ring, rfl⟩

/- At a regular crossing of the level |R'|=1 there is a critical
value of the polynomial id + R within 12 logarithmic length units. -/
include hp in
set_option maxHeartbeats 800000 in
lemma critical_near {z : ℂ} (hz : ∀ i ∈ s, z - a i ≠ 0)
    (he : ‖R.derivative.eval z‖ = 1)
    (hH : logarithmic s a z ≠ 0)
    (hs : ∑ i ∈ s, ‖(z-a i)⁻¹ / logarithmic s a z‖^2 ≤ 1/10000) :
    ∃ q, R.derivative.eval q = -1 ∧
      ‖q + R.eval q - z‖ * ‖logarithmic s a z‖ ≤ 12 := by
  let H := logarithmic s a z
  let b := fun i => (z-a i)⁻¹/H
  have hb : ∑ i ∈ s, b i = 1 := by
    dsimp [b]
    rw [←sum_div]
    exact div_self hH
  let d := R.derivative.eval z
  have hd : d ≠ 0 := norm_pos_iff.mp (by change 0 < ‖R.derivative.eval z‖; linarith)
  obtain ⟨w,hw,ew⟩ := critical_phase s b hb hs (u:=(-1)/d) (by simp [d,he])
  let q := z+w/H
  have hne : ∀ i ∈ s, 1 + b i * w ≠ 0 := by
    intro i hi
    apply (near_one _).2
    simpa using small_arg s b hs hw hi
  obtain ⟨hq,hq'⟩ := factored_shift s a hp hz (show H ≠ 0 from hH) rfl w hne
  have hn : R.derivative.eval q = -1 := by
    change R.derivative.eval q = d * ((∏ i ∈ s, (1+b i*w)) * slope s b w) at hq
    rwa [ew, mul_div_cancel₀ _ hd] at hq
  have hl : 1/2 ≤ ‖slope s b w‖ := by
    have h₁ := norm_sub_norm_le (1:ℂ) (slope s b w)
    rw [norm_one, norm_sub_rev] at h₁
    linarith [near_slope s b hb hs hw]
  have hl' : ‖R.eval q‖ * ‖H‖ ≤ 2 := by
    change R.derivative.eval q = R.eval q * (H * slope s b w) at hq'
    have hh := congrArg norm hq'
    rw [hn,norm_neg,norm_one,norm_mul,norm_mul,← mul_assoc] at hh
    nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg (norm_nonneg (R.eval q)) (norm_nonneg H))]
  refine ⟨q,hn,?_⟩
  rw [add_sub_right_comm,show q-z=w/H by dsimp [q]; abel]
  apply le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg H))
  rw [add_mul,norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hH)]
  linarith

end

/-! ## From a derivative crossing to a contradiction -/

noncomputable section

def ray (h y t : ℝ) : ℂ := ⟨1-h+t,y*(1+t)⟩

def influence (u : ℝ) (z x : ℂ) : ℂ := (u : ℂ) * (z-x)⁻¹

set_option maxHeartbeats 800000 in
lemma influence_norm {u : ℝ} (hu : 0 ≤ u) (z x : ℂ) :
    ‖influence u z x‖ = u / ‖z-x‖ := by
  simp [influence, Real.norm_eq_abs,abs_of_nonneg hu,div_eq_mul_inv]

structure Bounds {ι : Type} (s : Finset ι) (a : ι → ℂ) (D u : ℝ) (z : ℂ) : Prop where
  nz : ∀ i ∈ s, z - a i ≠ 0
  point : ∀ i ∈ s, ‖influence u z (a i)‖ ≤ D/10^24
  total : ∑ i ∈ s, ‖influence u z (a i)‖ ≤ 10^8 * D
  low : D / 100 ≤ ∑ i ∈ s, (influence u z (a i)).re

variable {ι : Type} {s : Finset ι} {a : ι → ℂ} {D u : ℝ} {z : ℂ}

set_option maxHeartbeats 800000 in
lemma Bounds.window (h : Bounds s a D u z) (hu : 0 ≤ u) :
    D/100 ≤ u * ‖logarithmic s a z‖ ∧ u * ‖logarithmic s a z‖ ≤ 10^8*D := by
  have he : u * ‖logarithmic s a z‖ = ‖∑ i ∈ s, influence u z (a i)‖ := by
    simp [influence,←mul_sum,logarithmic, Real.norm_eq_abs,abs_of_nonneg hu]
  rw [he]
  exact ⟨h.low.trans (by rw [←Complex.re_sum]; exact Complex.re_le_norm _),
    (norm_sum_le _ _).trans h.total⟩

set_option maxHeartbeats 800000 in
lemma Bounds.square (h : Bounds s a D u z) (hu : 0 < u) (hD : 0 < D) :
    ∑ i ∈ s, ‖(z-a i)⁻¹ / logarithmic s a z‖^2 ≤ 1/10000 := by
  have hl := (h.window hu.le).1
  have hn : 0 < u * ‖logarithmic s a z‖ := by linarith
  have hb : ∑ i ∈ s, ‖influence u z (a i)‖^2 ≤ (D/10^24) * (10^8*D) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h.total (by positivity : 0 ≤ D/10^24))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h.point i hi) (norm_nonneg _)
  have hh : ∀ i, ‖(z-a i)⁻¹ / logarithmic s a z‖ =
      ‖influence u z (a i)‖ / (u * ‖logarithmic s a z‖) := by
    intro i
    rw [norm_div,influence,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hu, mul_div_mul_left _ _ hu.ne']
  simp_rw [hh, div_pow]
  rw [← sum_div,div_le_iff₀ (by positivity)]
  exact hb.trans (by nlinarith [sq_le_sq₀ (by positivity) hn.le |>.mpr hl])

set_option maxHeartbeats 800000 in
lemma ray_conflict {R : ℂ[X]} (hp : factored s a R)
    (hd : 1 < R.natDegree) (hD : 0 < D) (h y : ℝ)
    (hw : ∀ t, 0 ≤ t → Bounds s a D (1+t) (ray h y t))
    (initial : ‖R.eval (ray h y 0)‖ * (10^8*D) ≤ 1)
    (avoid : ∀ t, 0 ≤ t → ∀ q, R.derivative.eval q = -1 →
      1200*(1+t) < ‖q+R.eval q-ray h y t‖ * D) : False := by
  have h0 := hw 0 le_rfl
  have hu := (h0.window (by norm_num)).2
  rw [add_zero,one_mul] at hu
  have he : ‖R.derivative.eval (ray h y 0)‖ ≤ 1 := by
    rw [factored_derivative s a hp h0.nz, norm_mul]
    exact (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans initial
  have hc : Tendsto (fun t : ℝ => ‖ray h y t‖) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+h)] with t ht
    apply le_trans _ (Complex.re_le_norm (ray h y t))
    simp only [ray]; linarith
  have hd' : 0 < R.derivative.degree := by
    apply natDegree_pos_iff_degree_pos.mp
    rw [natDegree_derivative]
    omega
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop 0).and
    ((R.derivative.tendsto_norm_atTop hd' hc).eventually (eventually_ge_atTop 1))).exists
  have hcont : Continuous (fun t : ℝ => ‖R.derivative.eval (ray h y t)‖) := by
    apply Continuous.norm
    have er : ray h y = fun t => ((1-h+t:ℝ):ℂ) + ((y*(1+t):ℝ):ℂ) * Complex.I := by
      funext t; apply Complex.ext <;> simp [ray]
    rw [er]
    exact R.derivative.continuous.comp (by fun_prop)
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc hb hcont.continuousOn
    (show 1 ∈ Set.Icc _ _ from ⟨he,hb'⟩)
  have hh := hw t ht.1
  have ht' : 0 < 1+t := by linarith [ht.1]
  have hl := (hh.window ht'.le).1
  have hl' : logarithmic s a (ray h y t) ≠ 0 := by
    intro eq; rw [eq,norm_zero,mul_zero] at hl; linarith
  obtain ⟨q,hq,hq'⟩ := critical_near s a hp hh.nz e hl' (hh.square ht' hD)
  have ha := avoid t ht.1 q hq
  nlinarith [mul_le_mul_of_nonneg_left hl (norm_nonneg (q+R.eval q-ray h y t)),
    mul_le_mul_of_nonneg_left hq' ht'.le]

end

/-! ## A grid packing estimate -/

noncomputable section

def cells (x r : ℝ) := Finset.Icc ⌊x-r⌋ ⌊x+r⌋

set_option maxHeartbeats 800000 in
lemma cells_mem {x y r : ℝ} (h : |y-x| ≤ r) : ⌊y⌋ ∈ cells x r := by
  rw [abs_le] at h
  exact mem_Icc.mpr ⟨Int.floor_mono (by linarith),Int.floor_mono (by linarith)⟩

set_option maxHeartbeats 800000 in
lemma cells_card (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((cells x r).card : ℝ) ≤ 2*r+2 := by
  have hm : ⌊x-r⌋ ≤ ⌊x+r⌋ := Int.floor_mono (by linarith)
  unfold cells
  rw [Int.card_Icc]
  have h : (0:ℤ) ≤ ⌊x+r⌋ + 1 - ⌊x-r⌋ := by omega
  rw [←Int.cast_natCast (R:=ℝ), Int.toNat_of_nonneg h]
  push_cast
  linarith [Int.floor_le (x+r), Int.lt_floor_add_one (x-r)]

set_option maxHeartbeats 800000 in
lemma floor_close {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : |x-y| < 1 := by
  have hx := Int.floor_le x
  have hy := Int.lt_floor_add_one x
  rw [h] at hx hy
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le y,Int.lt_floor_add_one y]

variable {ι : Type} {s : Finset ι} {a : ι → ℂ} {k : ℝ}

def Spaced (s : Finset ι) (a : ι → ℂ) (k : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ (1000*k) * ‖a i - a j‖

set_option maxHeartbeats 800000 in
lemma Spaced.mono {u : Finset ι} (h : Spaced s a k) (hs : u ⊆ s) : Spaced u a k :=
  fun i hi j hj => h i (hs hi) j (hs hj)

set_option maxHeartbeats 800000 in
lemma packing (hk : 0 < k) (h : Spaced s a k) (z : ℂ) {r : ℝ}
    (hr : 1 ≤ 2000*k*r) (hb : ∀ i ∈ s, ‖z-a i‖ ≤ r) :
    (s.card : ℝ) ≤ (20000*k*r)^2 := by
  have hr' : 0 < r := by
    by_contra! hn
    nlinarith
  let M := 4000*k
  let T := cells 0 (M*r)
  let f : ι → ℤ × ℤ := fun i => (⌊M*(z-a i).re⌋, ⌊M*(z-a i).im⌋)
  have hm : 0 < M := by unfold M; positivity
  have inc : Set.MapsTo f (s : Set ι) ((T ×ˢ T : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    intro i hi
    apply mem_product.mpr
    constructor
    · apply cells_mem
      rw [sub_zero,abs_mul,abs_of_pos hm]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hb i hi)) hm.le
    · apply cells_mem
      rw [sub_zero,abs_mul,abs_of_pos hm]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hb i hi)) hm.le
  have inj : Set.InjOn f (s : Set ι) := by
    intro i hi j hj he
    by_contra ne
    have hx := floor_close (congrArg Prod.fst he)
    have hy := floor_close (congrArg Prod.snd he)
    change |M*(z-a i).re-M*(z-a j).re| < 1 at hx
    change |M*(z-a i).im-M*(z-a j).im| < 1 at hy
    rw [←mul_sub,←Complex.sub_re, sub_sub_sub_cancel_left, abs_mul,abs_of_pos hm] at hx
    rw [←mul_sub,←Complex.sub_im, sub_sub_sub_cancel_left, abs_mul,abs_of_pos hm] at hy
    have hu := mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im (a j-a i)) hm.le
    rw [norm_sub_rev, mul_add] at hu
    have h' := h i hi j hj ne
    unfold M at hx hy hu
    linarith
  have hn := card_le_card_of_injOn f inc inj
  rw [card_product] at hn
  have hu : (T.card : ℝ) ≤ 20000*k*r := by
    have hh := cells_card 0 (show 0 ≤ M*r by positivity)
    unfold M at hh
    unfold T M
    linarith
  calc
    _ ≤ (T.card:ℝ)*T.card := by exact_mod_cast hn
    _ ≤ _ := by rw [sq];gcongr

end

/-! ## Reciprocal sums for separated point sets -/

noncomputable section

variable {ι : Type} {s : Finset ι} {a : ι → ℂ} {k : ℝ}

set_option maxHeartbeats 800000 in
lemma one_fewer {n m : ℝ} (hm : 0 ≤ m) (he : m + 1 = n) :
    1 ≤ 2 * Real.sqrt n * (Real.sqrt n - Real.sqrt m) := by
  have hn : 0 ≤ n := by linarith
  nlinarith [Real.sq_sqrt hn,Real.sq_sqrt hm,sq_nonneg (Real.sqrt n-Real.sqrt m)]

set_option maxHeartbeats 800000 in
lemma reciprocal (hk : 0 < k) (h : Spaced s a k) (z : ℂ)
    (hb : ∀ i ∈ s, 1 ≤ 2000*k*‖z-a i‖) :
    ∑ i ∈ s, ‖z-a i‖⁻¹ ≤ 40000*k*Real.sqrt s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,hmax⟩ := s.exists_max_image (fun i => ‖z-a i‖) hs
      have h₁ := ih (s.erase i) (erase_ssubset hi) (h.mono (erase_subset _ _)) (fun j hj =>
        hb j (mem_of_mem_erase hj))
      have hm : (s.erase i).card + (1:ℝ) = s.card := by
        exact_mod_cast card_erase_add_one hi
      have hh := one_fewer (by positivity) hm
      have hn : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
      have hr : 0 < ‖z-a i‖ := by
        by_contra! hv
        nlinarith [hb i hi,norm_nonneg (z-a i)]
      have h₂ := Real.sqrt_le_iff.mpr
        ⟨by positivity,packing hk h z (hb i hi) hmax⟩
      have h₃ : ‖z-a i‖⁻¹ * Real.sqrt s.card ≤ 20000*k := by
        rw [inv_mul_le_iff₀ hr,mul_comm]
        exact h₂
      rw [←sum_erase_add _ _ hi]
      apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hn)).mp
      linarith [mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg (s.card:ℝ)),
        mul_le_mul_of_nonneg_right hh (show 0 ≤ 20000*k by positivity)]
    · simp [not_nonempty_iff_eq_empty.mp hs]

set_option maxHeartbeats 800000 in
lemma close_unique (hk : 0 < k) (h : Spaced s a k) (z : ℂ)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (h₁ : 2000*k*‖z-a i‖ < 1) (h₂ : 2000*k*‖z-a j‖ < 1) : i = j := by
  by_contra hn
  have hu := norm_sub_le_norm_sub_add_norm_sub (a i) z (a j)
  rw [norm_sub_rev (a i) z] at hu
  linarith [h i hi j hj hn,mul_le_mul_of_nonneg_left hu hk.le]

set_option maxHeartbeats 800000 in
lemma reciprocal_total (hk : 0 < k) (h : Spaced s a k) (z : ℂ)
    {U : ℝ} (hu : 0 ≤ U) (hb : ∀ i ∈ s, ‖z-a i‖⁻¹ ≤ U) :
    ∑ i ∈ s, ‖z-a i‖⁻¹ ≤ 40000*k*Real.sqrt s.card + U := by
  classical
  by_cases hn : ∀ i ∈ s, 1 ≤ 2000*k*‖z-a i‖
  · linarith [reciprocal hk h z hn]
  push Not at hn
  obtain ⟨i,hi,hi'⟩ := hn
  have h' : ∀ j ∈ s.erase i, 1 ≤ 2000*k*‖z-a j‖ := by
    intro j hj
    by_contra! hj'
    exact (mem_erase.mp hj).1 (close_unique hk h z (mem_of_mem_erase hj) hi hj' hi')
  rw [←sum_erase_add _ _ hi]
  refine add_le_add ((reciprocal hk (h.mono (erase_subset i s)) z h').trans ?_) (hb i hi)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.sqrt_le_sqrt (by exact_mod_cast card_le_card (erase_subset i s))

set_option maxHeartbeats 800000 in
lemma harmonic_bound (hk : 0 < k) (h : Spaced s a k) {z : ℂ}
    {U u M : ℝ} (hu : 0 < u) (hU : 0 ≤ U) (hM : 0 ≤ M)
    (hcard : (s.card:ℝ) ≤ M^2) (hb : ∀ i ∈ s, ‖influence u z (a i)‖ ≤ U) :
    ∑ i ∈ s, ‖influence u z (a i)‖ ≤ u*(40000*k*M) + U := by
  have hh : ∀ i ∈ s, ‖z-a i‖⁻¹ ≤ U/u := by
    intro i hi
    rw [le_div_iff₀ hu,mul_comm,←div_eq_mul_inv,←influence_norm hu.le]
    exact hb i hi
  simp_rw [influence_norm hu.le, div_eq_mul_inv]
  rw [←mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left
    (reciprocal_total hk h z (div_nonneg hU hu.le) hh) hu.le)
  rw [mul_add,mul_div_cancel₀ _ hu.ne']
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hM,hcard⟩) (by positivity)) hu.le) _

end

/-! ## Outward rays and projection to slope space -/

noncomputable section

set_option maxHeartbeats 800000 in
lemma disk_re {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖1-x‖^2 ≤ 2*(1-x.re) := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub]
  simp only [map_one,one_mul,Complex.conj_re,Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg x]

set_option maxHeartbeats 800000 in
lemma ray_lower {x : ℂ} {h r t y : ℝ} (hx : ‖x‖ ≤ 1)
    (hd : r ≤ ‖1-x‖) (hr : 0 < r) (hh : 0 < h)
    (hs : 8*h ≤ r^2) (hy : |y| ≤ h) (ht : 0 ≤ t) :
    1/16 ≤ (influence (1+t) (ray h y t) x).re := by
  have ha := disk_re hx
  have hrx := Complex.abs_re_le_norm x
  have him : x.im ^ 2 ≤ 2*(1-x.re) := by
    have him := Complex.sq_norm_sub_sq_re (1-x)
    rw [Complex.sub_im,Complex.one_im,zero_sub,neg_sq] at him
    nlinarith [sq_nonneg (1-x).re]
  set s := 1-h+t-x.re
  have h₁ : 4*h ≤ 1-x.re := by nlinarith
  have h₂ : h ≤ 1 := by linarith [(abs_le.mp (hrx.trans hx)).1]
  have hs₀ : 0 < s := by unfold s;linarith
  have hs₁ : s ≤ 2*(1+t) := by
    unfold s;linarith [(abs_le.mp (hrx.trans hx)).1]
  have hs₂ : 3*h+t ≤ s := by unfold s;linarith
  have hs₃ : 3*(1-x.re) ≤ 4*s := by unfold s;linarith
  have hm : (y*(1+t))^2 ≤ 2*h+2*t^2 := by
    rw [mul_pow]
    have he : y^2 ≤ h^2 := sq_le_sq.mpr (hy.trans (le_abs_self _))
    have hb : y^2 ≤ h := by nlinarith
    have ht' : y^2*t^2 ≤ t^2 := by nlinarith [mul_le_mul_of_nonneg_right (hb.trans h₂) (sq_nonneg t)]
    nlinarith [sq_nonneg (y-y*t)]
  have hu : ‖ray h y t-x‖^2 ≤ 16*(1+t)*s := by
    have he := Complex.sq_norm_sub_sq_re (ray h y t-x)
    rw [Complex.sub_re,Complex.sub_im] at he
    change ‖ray h y t-x‖^2 - s^2 = (y*(1+t)-x.im)^2 at he
    nlinarith [sq_nonneg (y*(1+t)+x.im), mul_le_mul_of_nonneg_right hs₁ hs₀.le,
      mul_le_mul_of_nonneg_left hs₂ ht]
  have hp : ray h y t-x ≠ 0 := by
    intro e
    have hu := congrArg Complex.re e
    rw [Complex.sub_re,Complex.zero_re] at hu
    exact hs₀.ne' hu
  rw [influence,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.inv_re,Complex.sub_re,Complex.normSq_eq_norm_sq,
    ←mul_div_assoc, le_div_iff₀ (by positivity)]
  change 1/16*‖ray h y t-x‖^2 ≤ (1+t)*s
  linarith

set_option maxHeartbeats 800000 in
lemma far_influence {x : ℂ} {h t y : ℝ} (hx : ‖x‖ ≤ 1)
    (hh : h ≤ 1/2) (ht : 1 ≤ t) :
    ‖influence (1+t) (ray h y t) x‖ ≤ 4 := by
  have he : t-h ≤ ‖ray h y t-x‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp only [ray,Complex.sub_re]
    linarith [Complex.re_le_norm x]
  rw [influence_norm (by linarith), div_le_iff₀ (by linarith)]
  linarith

def project (h : ℝ) (x : ℂ) : ℝ := x.im / max 1 (x.re+h)

set_option maxHeartbeats 800000 in
lemma projection {x : ℂ} {h y t : ℝ} (ht : 0 ≤ t) (hy : |y| ≤ 1)
    (hd : ‖ray h y t-x‖ ≤ (1+t)/2) :
    |y - project h x| * (1+t) ≤ 4*‖ray h y t-x‖ := by
  let M := max 1 (x.re+h)
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hx := Complex.abs_re_le_norm (ray h y t-x)
  rw [Complex.sub_re] at hx
  have hi := Complex.abs_im_le_norm (ray h y t-x)
  rw [Complex.sub_im] at hi
  change |1-h+t-x.re| ≤ ‖ray h y t-x‖ at hx
  change |y*(1+t)-x.im| ≤ ‖ray h y t-x‖ at hi
  have hu : |M-(1+t)| ≤ ‖ray h y t-x‖ := by
    rcases abs_le.mp hx with ⟨hx₁,hx₂⟩
    unfold M
    rw [abs_le]
    constructor
    · linarith [le_max_right (1:ℝ) (x.re+h)]
    · rw [sub_le_iff_le_add]
      exact max_le (by linarith [norm_nonneg (ray h y t-x)]) (by linarith)
  have hv : |y*M - x.im| ≤ 2*‖ray h y t-x‖ := by
    rw [show y*M-x.im = y*(M-(1+t)) + (y*(1+t)-x.im) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul]
    linarith [mul_le_mul hy hu (abs_nonneg _) zero_le_one]
  have he : 1+t ≤ 2*M := by linarith [(abs_le.mp hu).1]
  have hs : |y - project h x| * M = |y*M-x.im| := by
    rw [←abs_of_pos hm,←abs_mul,sub_mul]
    simp [project,M,abs_of_pos hm,div_mul_cancel₀ _ hm.ne']
  linarith [mul_le_mul_of_nonneg_left he (abs_nonneg (y-project h x))]

end

/-! ## Separating the ray from the roots -/

noncomputable section

set_option maxHeartbeats 800000 in
lemma projected_distance {x : ℂ} {h y t d : ℝ} (ht : 0 ≤ t) (hy : |y| ≤ 1)
    (hd : d ≤ 1/2) (he : 4*d < |y-project h x|) :
    d*(1+t) < ‖ray h y t-x‖ := by
  by_contra! hn
  have ha : ‖ray h y t-x‖ ≤ (1+t)/2 := by nlinarith
  nlinarith [projection ht hy ha, mul_lt_mul_of_pos_right he (show 0 < 1+t by linarith)]

set_option maxHeartbeats 800000 in
lemma ray_upper {x : ℂ} {h y t d : ℝ} (ht : 0 ≤ t) (hd : 0 < d)
    (he : d*(1+t) < ‖ray h y t-x‖) :
    ray h y t-x ≠ 0 ∧ ‖influence (1+t) (ray h y t) x‖ ≤ d⁻¹ := by
  have hp : 0 < ‖ray h y t-x‖ := by nlinarith
  refine ⟨norm_pos_iff.mp hp,?_⟩
  rw [influence_norm (by linarith),div_le_iff₀ hp,le_inv_mul_iff₀ hd]
  exact he.le

set_option maxHeartbeats 800000 in
lemma only_near {x : ℂ} {h y t : ℝ} (ht : 0 ≤ t) (hh : 0 < h)
    (hy : |y| ≤ h) (hu : h ≤ 1/10) (hx : ‖x‖ ≤ 1)
    (he : ‖ray h y t-x‖ ≤ h*(1+t)) : ‖1-x‖ ≤ 10*h := by
  have h₁ := (Complex.re_le_norm _).trans he
  rw [Complex.sub_re] at h₁
  change 1-h+t-x.re ≤ _ at h₁
  have h₂ : t ≤ 3*h := by nlinarith [Complex.re_le_norm x]
  have h₃ : ‖1-ray h y t‖ ≤ 6*h := by
    apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,ray,
      zero_sub,abs_neg,abs_mul,abs_of_nonneg (show 0 ≤ 1+t by linarith)]
    have hv : |1-(1-h+t)| ≤ 3*h := abs_le.mpr ⟨by linarith,by linarith⟩
    nlinarith
  nlinarith [norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (ray h y t) x]

set_option maxHeartbeats 800000 in
lemma regular_ray {x : ℂ} {h y t D : ℝ} (ht : 0 ≤ t) (hh : 0 < h)
    (hy : |y| ≤ h) (hu : h ≤ 1/10) (hx : ‖x‖ ≤ 1) (hD : 0 < D)
    (hD' : 10^24/D ≤ h) (ha : ‖1-x‖ ≤ 10*h → 4*(10^24/D) < |y-project h x|) :
    ray h y t-x ≠ 0 ∧ ‖influence (1+t) (ray h y t) x‖ ≤ D/10^24 := by
  rw [←inv_div]
  apply ray_upper ht (by positivity)
  by_cases he : ‖ray h y t-x‖ ≤ h*(1+t)
  · exact projected_distance ht (by linarith) (by linarith) (ha (only_near ht hh hy hu hx he))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hD' (by linarith)) (lt_of_not_ge he)

set_option maxHeartbeats 800000 in
lemma irregular_ray {x : ℂ} {h y t n : ℝ} (ht : 0 ≤ t) (hy : |y| ≤ 1)
    (hn : 1 ≤ n) (he : 1/n < |y-project h x|) :
    ray h y t-x ≠ 0 ∧ ‖influence (1+t) (ray h y t) x‖ ≤ 4*n := by
  have hn' : 0 < n := by linarith
  have hu : 1/(4*n) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have ha := projected_distance ht hy hu (by
    rw [show 4*(1/(4*n))=1/n by field_simp]
    exact he)
  simpa using ray_upper ht (by positivity : 0 < 1/(4*n)) ha

end

/-! ## Lower bounds on the real part along a ray -/

noncomputable section

variable {ι : Type} {s : Finset ι} {a : ι → ℂ}
    {k D h y t r : ℝ}

set_option maxHeartbeats 800000 in
lemma group_cost (hk : 0 < k) (hD : 0 < D) (ha : Spaced s a k)
    (hx : ∀ i ∈ s, ‖a i‖ ≤ 1) (hh : h ≤ 1/2) (ht : 0 ≤ t)
    (hb : ∀ i ∈ s, ‖influence (1+t) (ray h y t) (a i)‖ ≤ D/10^24)
    {M : ℝ} (hM : 0 ≤ M) (hc : (s.card:ℝ) ≤ M^2) :
    ∑ i ∈ s, ‖influence (1+t) (ray h y t) (a i)‖ ≤
      80000*k*M + 4*M^2 + D/10^24 := by
  rcases le_total t 1 with hu|hu
  · have he := harmonic_bound hk ha (show 0 < 1+t by linarith)
      (by positivity : 0 ≤ D/10^24) hM hc hb
    linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ 40000*k*M by positivity),sq_nonneg M]
  have he := sum_le_card_nsmul s (fun i => ‖influence (1+t) (ray h y t) (a i)‖) 4
    (fun i hi => far_influence (hx i hi) hh hu)
  rw [nsmul_eq_mul] at he
  nlinarith

set_option maxHeartbeats 800000 in
lemma good_lower (hk : 0 < k) (hD : D = k^2) (hsize : D/2 ≤ s.card)
    (ha : Spaced s a k) (hx : ∀ i ∈ s, ‖a i‖ ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 1/10^20) (hkr : 1 ≤ 2000*k*r)
    (hh : 0 < h) (hh' : 8*h ≤ r^2) (hy : |y| ≤ h) (ht : 0 ≤ t)
    (hb : ∀ i ∈ s, ‖influence (1+t) (ray h y t) (a i)‖ ≤ D/10^24) :
    D/50 ≤ ∑ i ∈ s, (influence (1+t) (ray h y t) (a i)).re := by
  classical
  let B := s.filter fun i => ‖1-a i‖ ≤ r
  let V := fun i => influence (1+t) (ray h y t) (a i)
  have hpos : 0 < D := by rw [hD];positivity
  have h₁ : B ⊆ s := filter_subset _ _
  have hc := packing hk (ha.mono h₁) 1 hkr (fun i hi => (mem_filter.mp hi).2)
  have hM : 20000*k*r ≤ k/10^15 := by nlinarith
  have hc' : (B.card:ℝ) ≤ (k/10^15)^2 := hc.trans (by gcongr)
  have hsmall : (B.card:ℝ) ≤ D/1000 := by nlinarith
  have hu := group_cost hk hpos (ha.mono h₁) (fun i hi => hx i (h₁ hi))
    (by nlinarith : h ≤ 1/2) ht (fun i hi => hb i (h₁ hi)) (by positivity) hc'
  have he : ∑ i ∈ B, ‖V i‖ ≤ D/1000 := hu.trans (by nlinarith)
  have hl : ∑ i ∈ s, (1/16 : ℝ) ≤
      ∑ i ∈ s, ((V i).re + if i ∈ B then ‖V i‖+1/16 else 0) := by
    apply sum_le_sum
    intro i hi
    split_ifs with hi'
    · linarith [neg_le_abs (V i).re,Complex.abs_re_le_norm (V i)]
    rw [add_zero]
    have hd : r ≤ ‖1-a i‖ := le_of_not_ge (fun e => hi' (mem_filter.mpr ⟨hi,e⟩))
    exact ray_lower (hx i hi) hd hr hh hh' hy ht
  have hB : s.filter (· ∈ B) = B := by
    ext i; simp [and_iff_right_of_imp (show i ∈ B → i ∈ s from @h₁ i)]
  rw [sum_add_distrib,←sum_filter,hB,sum_add_distrib,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hl
  change D/50 ≤ ∑ i ∈ s, (V i).re
  linarith

end

/-! ## Counting forbidden slopes -/

noncomputable section

def sample (W D : ℝ) (j : ℕ) : ℝ := j * W / D

def crowded {ι : Type} (s : Finset ι) (b : ι → ℝ) (r y : ℝ) : Finset ι :=
  s.filter fun i => |y-b i| ≤ r

set_option maxHeartbeats 800000 in
lemma sample_bound (N : ℕ) {D W r : ℝ} (x : ℝ) (hW : 0 < W)
    (hD : 0 < D) (hr : 0 ≤ r) :
    (((range N).filter fun j => |sample W D j-x| ≤ r).card : ℝ) ≤
      2*(r*D/W)+2 := by
  let S := (range N).filter fun j => |sample W D j-x| ≤ r
  let T := cells (x*D/W) (r*D/W)
  have inc : Set.MapsTo (fun j : ℕ => (j:ℤ)) (S : Set ℕ) (T : Set ℤ) := by
    intro j hj
    have hu : |sample W D j-x| ≤ r := (mem_filter.mp hj).2
    change (j:ℤ) ∈ T
    rw [← Int.floor_natCast (R:=ℝ)]
    apply cells_mem
    rw [show (j:ℝ) - x*D/W = (sample W D j-x)*D/W by
      unfold sample;field_simp,abs_div,abs_mul,abs_of_pos hD,abs_of_pos hW]
    gcongr
  have he := card_le_card_of_injOn _ inc (fun i _ j _ hij => Int.ofNat_injective hij)
  exact le_trans (by exact_mod_cast he) (cells_card _ (by positivity))

set_option maxHeartbeats 800000 in
lemma crowded_sum {ι : Type} (s : Finset ι) (b : ι → ℝ) (N : ℕ) {D W r : ℝ}
    (hW : 0 < W) (hD : 0 < D) (hr : 0 ≤ r) :
    ∑ j ∈ range N, ((crowded s b r (sample W D j)).card:ℝ) ≤
      s.card * (2*(r*D/W)+2) := by
  have he : ∀ y, ((crowded s b r y).card:ℝ) = ∑ i ∈ s,
      (if |y-b i| ≤ r then (1:ℝ) else 0) := by
    intro y; simp [crowded]
  simp_rw [he]
  rw [sum_comm]
  have hh := sum_le_card_nsmul s
    (fun i => ∑ j ∈ range N, if |sample W D j-b i| ≤ r then (1:ℝ) else 0)
    (2*(r*D/W)+2) (fun i _ => by
      simpa [←sum_filter] using sample_bound N (b i) hW hD hr)
  rwa [nsmul_eq_mul] at hh

set_option maxHeartbeats 800000 in
lemma absent {ι : Type} {s : Finset ι} {b : ι → ℝ} {y r : ℝ}
    (h : ((crowded s b r y).card:ℝ) < 1) :
    ∀ i ∈ s, r < |y-b i| := by
  intro i hi
  by_contra! hn
  have hh : 1 ≤ (crowded s b r y).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  linarith [show (1:ℝ) ≤ (crowded s b r y).card by exact_mod_cast hh]

set_option maxHeartbeats 800000 in
lemma select {ι κ : Type} (a b : Finset ι) (v : Finset κ)
    (f : ι → ℝ) (g : κ → ℝ) {W X Y Z M D : ℝ} {N : ℕ}
    (hW : 0 < W) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hM : 0 < M)
    (hn : (N:ℝ) = D) (hD : 0 < D)
    (ha : a.card*(2*(X*D/W)+2) ≤ D/8)
    (hb : b.card*(2*(Y*D/W)+2) ≤ D/8)
    (hv : v.card*(2*(Y*D/W)+2) ≤ D/8)
    (hc : b.card*(2*(Z*D/W)+2) ≤ D/8*M) :
    ∃ y : ℝ, |y| ≤ W ∧ (∀ i ∈ a, X < |y-f i|) ∧ (∀ i ∈ b, Y < |y-f i|) ∧
      (∀ i ∈ v, Y < |y-g i|) ∧ ((crowded b f Z y).card:ℝ) ≤ M := by
  let cost (y : ℝ) := ((crowded a f X y).card:ℝ) + ((crowded b f Y y).card:ℝ) +
    ((crowded v g Y y).card:ℝ) + (crowded b f Z y).card/M
  have hlow : ∑ j ∈ range N, cost (sample W D j) < D := by
    dsimp [cost]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←sum_div]
    have h₁ := (crowded_sum a f N hW hD hX).trans ha
    have h₂ := (crowded_sum b f N hW hD hY).trans hb
    have h₃ := (crowded_sum v g N hW hD hY).trans hv
    have h₄ := (div_le_iff₀ hM).mpr ((crowded_sum b f N hW hD hZ).trans hc)
    linarith
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ range N, cost (sample W D j) < 1 := by
    by_contra! hn'
    have hu := sum_le_sum hn'
    rw [sum_const,nsmul_eq_mul,card_range,mul_one,hn] at hu
    linarith
  let y := sample W D j
  change cost y < 1 at hj'
  have h₁ : (0:ℝ) ≤ (crowded a f X y).card := by positivity
  have h₂ : (0:ℝ) ≤ (crowded b f Y y).card := by positivity
  have h₃ : (0:ℝ) ≤ (crowded v g Y y).card := by positivity
  have h₄ : (0:ℝ) ≤ (crowded b f Z y).card/M := by positivity
  unfold cost at hj'
  refine ⟨y,?_,absent (by linarith),absent (by linarith),absent (by linarith),?_⟩
  · have hx : (j:ℝ) < D := by rw [←hn];exact_mod_cast mem_range.mp hj
    unfold y sample
    rw [abs_of_nonneg (by positivity),div_le_iff₀ hD,mul_comm]
    gcongr
  · have he : ((crowded b f Z y).card:ℝ)/M ≤ 1 := by linarith
    exact (div_le_one hM).mp he

end

/-! ## Choosing a slope -/

noncomputable section

/- The parameter n is the positive real fourth root of the degree. Keeping the powers separate avoids any logarithmic
exceptional-set losses. -/
def H0 : ℝ := 1/10^100
def R0 : ℝ := 1/10^30
def W0 : ℝ := 1/10^112

set_option maxHeartbeats 800000 in
lemma n_bounds {n : ℝ} (hn : 10^180 ≤ n) : 1 ≤ n ∧ 0 < n ∧ 10^180 ≤ n^4 ∧ 10^180 ≤ n^8 := by
  have ha : 1 ≤ n := by linarith
  exact ⟨ha,by linarith,hn.trans (le_self_pow₀ ha (by decide)),
    hn.trans (le_self_pow₀ ha (by decide))⟩

set_option maxHeartbeats 800000 in
lemma small_near {n m : ℝ} (hn : 10^180 ≤ n) (hm : m ≤ 20*n^4) :
    m*(2*(1/n^5*n^8/W0)+2) ≤ n^8/8 := by
  obtain ⟨ha,hp,_,_⟩ := n_bounds hn
  have h₁ : 1/n^5*n^8 = n^3 := by field_simp
  rw [h₁]
  have hw : 0 < W0 := by norm_num [W0]
  apply le_trans (mul_le_mul_of_nonneg_right hm (by positivity))
  unfold W0
  have hh : 1 ≤ n^3 := one_le_pow₀ ha
  have hu := mul_le_mul_of_nonneg_right hn (show 0 ≤ n^7 by positivity)
  have ht := mul_le_mul_of_nonneg_right hh (show 0 ≤ n^4 by positivity)
  linarith

set_option maxHeartbeats 800000 in
lemma small_mid {n m : ℝ} (hn : 10^180 ≤ n) (hm : m ≤ 20*n^4) :
    m*(2*(1/n^3*n^8/W0)+2) ≤ n^8/8*n^2 := by
  obtain ⟨ha,hp,_,_⟩ := n_bounds hn
  have h₁ : 1/n^3*n^8 = n^5 := by field_simp
  rw [h₁]
  have hw : 0 < W0 := by norm_num [W0]
  apply le_trans (mul_le_mul_of_nonneg_right hm (by positivity))
  unfold W0
  have hh : 1 ≤ n^5 := one_le_pow₀ ha
  have hu := mul_le_mul_of_nonneg_right hn (show 0 ≤ n^9 by positivity)
  have ht := mul_le_mul_of_nonneg_right hh (show 0 ≤ n^4 by positivity)
  linarith

set_option maxHeartbeats 800000 in
lemma small_local {n m : ℝ} (hn : 10^180 ≤ n)
    (hm : m ≤ (20000*n^4*(10*H0))^2) :
    m*(2*(4*(10^24/n^8)*n^8/W0)+2) ≤ n^8/8 := by
  obtain ⟨ha,hp,_,_⟩ := n_bounds hn
  rw [mul_assoc 4 _ (n^8),div_mul_cancel₀ _ (by positivity)]
  unfold W0 H0 at *
  apply le_trans (mul_le_mul_of_nonneg_right hm (by positivity))
  linarith [show 0 < n^8 by positivity]

set_option maxHeartbeats 800000 in
lemma pick_slope {ι : Type} {a : ι → ℂ} {good bad : Finset ι}
    {v : Finset ℂ} {n : ℝ} (hn : 10^180 ≤ n)
    (hN : ∃ N : ℕ, (N:ℝ) = n^8)
    (hg : Spaced good a (n^4)) (hb : (bad.card:ℝ) ≤ 20*n^4)
    (hv : (v.card:ℝ) ≤ 20*n^4) :
    ∃ y : ℝ, |y| ≤ W0 ∧
      (∀ i ∈ good, ‖1-a i‖ ≤ 10*H0 → 4*(10^24/n^8) < |y-project H0 (a i)|) ∧
      (∀ i ∈ bad, 1/n^5 < |y-project H0 (a i)|) ∧
      (∀ x ∈ v, 1/n^5 < |y-project H0 x|) ∧
      ((crowded bad (fun i => project H0 (a i)) (1/n^3) y).card:ℝ) ≤ n^2 := by
  obtain ⟨N,hN⟩ := hN
  obtain ⟨ha,hp,h₄,h₈⟩ := n_bounds hn
  let localG := good.filter (fun i => ‖1-a i‖ ≤ 10*H0)
  have hc : (localG.card:ℝ) ≤ (20000*n^4*(10*H0))^2 :=
    packing (by positivity) (hg.mono (filter_subset _ _)) 1
      (by unfold H0;linarith) (fun i hi => (mem_filter.mp hi).2)
  obtain ⟨y,hy,hxl,hb',hv',hm⟩ := select localG bad v
    (fun i => project H0 (a i)) (project H0) (by norm_num [W0] : 0 < W0)
    (by positivity) (by positivity) (by positivity) (by positivity) hN
    (by positivity) (small_local hn hc) (small_near hn hb) (small_near hn hv) (small_mid hn hb)
  exact ⟨y,hy,fun i hi hd => hxl i (mem_filter.mpr ⟨hi,hd⟩),hb',hv',hm⟩

end

/-! ## Uniform logarithmic derivative estimates -/

noncomputable section

variable {ι : Type} {n y t : ℝ} {s g b : Finset ι} {a : ι → ℂ}

set_option maxHeartbeats 800000 in
lemma n_ineq (hn : 10^180 ≤ n) :
    4*n^5 ≤ n^8/10^24 ∧ 84*n^7 ≤ n^8/1000 ∧
    10^24/n^8 ≤ H0 ∧ 1 ≤ 2000*n^4*R0 ∧ 1 ≤ n^5 ∧ 1 ≤ n^3 := by
  obtain ⟨ha,hp,h₄,h₈⟩ := n_bounds hn
  refine ⟨?_,?_,?_,?_,one_le_pow₀ ha,one_le_pow₀ ha⟩
  · have h₃ := hn.trans (le_self_pow₀ ha (show 3 ≠ 0 by decide))
    linarith [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ n^5 by positivity),
      show 0 < n^5 by positivity]
  · linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ n^7 by positivity),
      show 0 < n^7 by positivity]
  · unfold H0
    rw [div_le_iff₀ (by positivity)]
    linarith
  · unfold R0; linarith

set_option maxHeartbeats 800000 in
lemma scalar_cost (s : Finset ι) (V : ι → ℂ) {M : ℝ}
    (h : ∀ i ∈ s, ‖V i‖ ≤ M) :
    ∑ i ∈ s, ‖V i‖ ≤ s.card*M := by
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul s (fun i => ‖V i‖) M h

set_option maxHeartbeats 800000 in
lemma bad_cost (hn : 10^180 ≤ n) (hy : |y| ≤ 1) (ht : 0 ≤ t)
    (hb : (b.card:ℝ) ≤ 20*n^4)
    (ha : ∀ i ∈ b, 1/n^5 < |y-project H0 (a i)|)
    (hc : ((crowded b (fun i => project H0 (a i)) (1/n^3) y).card:ℝ) ≤ n^2) :
    ∑ i ∈ b, ‖influence (1+t) (ray H0 y t) (a i)‖ ≤ n^8/1000 := by
  classical
  obtain ⟨_,hu,_,_,h₅,h₃⟩ := n_ineq hn
  have hp := (n_bounds hn).2.1
  let B := crowded b (fun i => project H0 (a i)) (1/n^3) y
  let V := fun i => influence (1+t) (ray H0 y t) (a i)
  have hB : B ⊆ b := filter_subset _ _
  have h₁ := scalar_cost B V (fun i hi => (irregular_ray ht hy h₅ (ha i (hB hi))).2)
  have h₂ : ∀ i ∈ b \ B, ‖V i‖ ≤ 4*n^3 := by
    intro i hi
    rcases mem_sdiff.mp hi with ⟨hi,hni⟩
    have hv : 1/n^3 < |y-project H0 (a i)| := by
      by_contra! he
      exact hni (mem_filter.mpr ⟨hi,he⟩)
    exact (irregular_ray ht hy h₃ hv).2
  have hc' : ((b \ B).card:ℝ) ≤ 20*n^4 :=
    le_trans (by exact_mod_cast card_le_card (sdiff_subset (s:=b) (t:=B))) hb
  change ∑ i ∈ b, ‖V i‖ ≤ _
  rw [←sum_sdiff hB]
  apply le_trans (add_le_add (scalar_cost _ _ h₂) h₁)
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right hc' (by positivity))
    (mul_le_mul_of_nonneg_right hc (by positivity)))
  linarith

set_option maxHeartbeats 800000 in
lemma all_bounds [DecidableEq ι] (hn : 10^180 ≤ n) (ht : 0 ≤ t)
    (hD : (s.card:ℝ) = n^8) (hg : g ⊆ s) (hsmall : ((s \ g).card:ℝ) ≤ 20*n^4)
    (hspace : Spaced g a (n^4)) (hunit : ∀ i ∈ g, ‖a i‖ ≤ 1)
    (hy : |y| ≤ W0)
    (hreg : ∀ i ∈ g, ‖1-a i‖ ≤ 10*H0 → 4*(10^24/n^8) < |y-project H0 (a i)|)
    (hirr : ∀ i ∈ s \ g, 1/n^5 < |y-project H0 (a i)|)
    (hc : ((crowded (s \ g) (fun i => project H0 (a i)) (1/n^3) y).card:ℝ) ≤ n^2) :
    Bounds s a (n^8) (1+t) (ray H0 y t) := by
  obtain ⟨_,hp,h₄,h₈⟩ := n_bounds hn
  obtain ⟨hm,_,hd,hkr,h₅,_⟩ := n_ineq hn
  have hY := hy.trans (show W0 ≤ H0 by norm_num [W0,H0])
  have hY' := hY.trans (show H0 ≤ 1 by norm_num [H0])
  let z := ray H0 y t
  let V := fun i => influence (1+t) z (a i)
  have hP : ∀ i ∈ s, z-a i ≠ 0 ∧ ‖V i‖ ≤ n^8/10^24 := by
    intro i hi
    by_cases he : i ∈ g
    · exact regular_ray ht (by norm_num [H0]) hY (by norm_num [H0]) (hunit i he)
        (by positivity) hd (hreg i he)
    have hq := irregular_ray ht hY' h₅ (hirr i (mem_sdiff.mpr ⟨hi,he⟩))
    exact ⟨hq.1,hq.2.trans hm⟩
  have hpt := fun i hi => (hP i (hg hi)).2
  have hb := bad_cost hn hY' ht hsmall hirr hc
  change ∑ i ∈ s \ g, ‖V i‖ ≤ _ at hb
  have cg : (g.card:ℝ) ≤ (n^4)^2 := by
    rw [←pow_mul]
    exact le_trans (by exact_mod_cast card_le_card hg) hD.le
  have cl : n^8/2 ≤ (g.card:ℝ) := by
    have hcs : ((s \ g).card:ℝ) + g.card = s.card := by exact_mod_cast card_sdiff_add_card_eq_card hg
    nlinarith [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ n^4 by positivity)]
  refine ⟨fun i hi => (hP i hi).1,fun i hi => (hP i hi).2,?_,?_⟩
  · have hq := group_cost (by positivity) (by positivity) hspace hunit
      (by norm_num [H0] : H0 ≤ 1/2) ht hpt (by positivity) cg
    change ∑ i ∈ g, ‖V i‖ ≤ _ at hq
    change ∑ i ∈ s, ‖V i‖ ≤ _
    rw [←sum_sdiff hg]
    linarith [show 0 < n^8 by positivity]
  · have hq := good_lower (by positivity) (by ring : n^8 = (n^4)^2) cl hspace hunit
      (by norm_num [R0]) (by norm_num [R0]) hkr (by norm_num [H0])
      (by norm_num [H0,R0]) hY ht hpt
    have hl : ∑ i ∈ s \ g, -(V i).re ≤ ∑ i ∈ s \ g, ‖V i‖ :=
      sum_le_sum fun i _ => (neg_le_abs (V i).re).trans (Complex.abs_re_le_norm _)
    rw [sum_neg_distrib] at hl
    change _ ≤ ∑ i ∈ g, (V i).re at hq
    change _ ≤ ∑ i ∈ s, (V i).re
    rw [←sum_sdiff hg]
    linarith [show 0 < n^8 by positivity]

end

/-! ## Cost of individual factors on the inward step -/

noncomputable section

set_option maxHeartbeats 800000 in
lemma shift_size {y : ℝ} (hy : |y| ≤ W0) : ‖ray H0 y 0 - 1‖ ≤ 2*H0 := by
  apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
  rw [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  simp only [ray,sub_zero,add_zero,mul_one,sub_right_comm (1:ℝ) H0,sub_self,
    zero_sub,abs_neg,abs_of_pos (show 0 < H0 by norm_num [H0])]
  linarith [show W0 ≤ H0 by norm_num [W0,H0]]

set_option maxHeartbeats 800000 in
lemma radial_shrink {x : ℂ} (hx : ‖x‖ ≤ 1) (hd : R0 ≤ ‖1-x‖) :
    ‖((1-H0:ℝ):ℂ)-x‖ ≤ (1-H0/4)*‖1-x‖ := by
  have hu : 0 < H0 := by norm_num [H0]
  have hv : H0 ≤ 1 := by norm_num [H0]
  have hr : 0 < R0 := by norm_num [R0]
  have hh : 8*H0 ≤ R0^2 := by norm_num [H0,R0]
  have hk : 8*H0 ≤ ‖1-x‖^2 := hh.trans (by gcongr)
  have h₁ := Complex.sq_norm_sub_sq_re (((1-H0:ℝ):ℂ)-x)
  have h₂ := Complex.sq_norm_sub_sq_re (1-x)
  rw [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im] at h₁
  rw [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im] at h₂
  have hs : ‖((1-H0:ℝ):ℂ)-x‖^2 ≤ (1-H0/2)*‖1-x‖^2 := by
    linarith [mul_le_mul_of_nonneg_left (disk_re hx) hu.le,
      mul_le_mul_of_nonneg_left hk hu.le,sq_nonneg H0]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp
  rw [mul_pow]
  exact hs.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg H0]) (sq_nonneg _))

set_option maxHeartbeats 800000 in
lemma near_start {x : ℂ} {y : ℝ} (hy : |y| ≤ W0) :
    ‖ray H0 y 0 - x‖ ≤ ‖1-x‖ + 2*H0 := by
  linarith [norm_sub_le_norm_sub_add_norm_sub (ray H0 y 0) 1 x,shift_size hy]

set_option maxHeartbeats 800000 in
lemma distant_start {x : ℂ} {y : ℝ} (hy : |y| ≤ W0) (hx : ‖x‖ ≤ 1) (hd : R0 ≤ ‖1-x‖) :
    ‖ray H0 y 0 - x‖ ≤ (1-H0/4)*‖1-x‖ + W0 := by
  have hu : ‖ray H0 y 0-((1-H0:ℝ):ℂ)‖ ≤ W0 := by
    apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
    simpa [ray] using hy
  linarith [norm_sub_le_norm_sub_add_norm_sub (ray H0 y 0) ((1-H0:ℝ):ℂ) x,
    radial_shrink hx hd]

set_option maxHeartbeats 800000 in
lemma power_cost {n : ℝ} (hn : 1 ≤ n) (q : ℕ) (hq : q ≠ 0) :
    1+n^q ≤ Real.exp (q*n) := by
  rw [Real.exp_nat_mul]
  apply le_trans _ (pow_le_pow_left₀ (show 0 ≤ n+1 by linarith)
    (Real.add_one_le_exp n) q)
  have hv : 0 ≤ n := by linarith
  -- Induction avoids any estimate of binomial coefficients.
  induction q with
  | zero => contradiction
  | succ q ih =>
    by_cases he : q = 0
    · subst q; simp [add_comm]
    specialize ih he
    rw [pow_succ,pow_succ]
    have hsl : 1 ≤ (n+1)^q := one_le_pow₀ (by linarith)
    linarith [mul_le_mul_of_nonneg_right ih hv]

set_option maxHeartbeats 800000 in
lemma unit_start {x : ℂ} {y : ℝ} (hy : |y| ≤ W0) (hx : ‖x‖ ≤ 1) (hn : 0 < ‖1-x‖) :
    ‖ray H0 y 0-x‖ ≤ ‖1-x‖ * Real.exp
      (-(H0/4) + W0*‖1-x‖⁻¹ +
        if ‖1-x‖ ≤ R0 then 3*H0*‖1-x‖⁻¹ else 0) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hn.le)
  have hp : 0 < H0 := by norm_num [H0]
  have hw : 0 < W0 := by norm_num [W0]
  split_ifs with hd
  · have hu : ‖1-x‖ ≤ 1 := hd.trans (by norm_num [R0])
    have hc := near_start (x:=x) hy
    rw [show ‖1-x‖*(-(H0/4) + W0*‖1-x‖⁻¹ + 3*H0*‖1-x‖⁻¹+1) =
      ‖1-x‖+3*H0 + W0 - ‖1-x‖*(H0/4) by field_simp;ring]
    nlinarith
  · have hc := distant_start hy hx (le_of_not_ge hd)
    rw [show ‖1-x‖*(-(H0/4) + W0*‖1-x‖⁻¹ + 0+1) =
      (1-H0/4)*‖1-x‖+W0 by field_simp;ring]
    exact hc

set_option maxHeartbeats 800000 in
lemma irregular_start {x : ℂ} {y n : ℝ} (hy : |y| ≤ W0) (hn : 1 ≤ n)
    (hb : 1 ≤ n^12 * ‖1-x‖) :
    ‖ray H0 y 0-x‖ ≤ ‖1-x‖ * Real.exp (12*n) := by
  have hh : 1+n^12 ≤ Real.exp (12*n) := by simpa using power_cost hn 12 (by decide)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  linarith [near_start (x:=x) hy,show 2*H0 ≤ 1 by norm_num [H0]]

end

/-! ## The value at the beginning of the ray -/

noncomputable section

variable {ι : Type} {s : Finset ι} {a : ι → ℂ} {n y : ℝ}

def fee (d : ℝ) := -(H0/4) + W0*d⁻¹ + if d ≤ R0 then 3*H0*d⁻¹ else 0

set_option maxHeartbeats 800000 in
lemma paid (hn : 10^180 ≤ n) (hspace : Spaced s a (n^4))
    (hs : n^8/2 ≤ s.card) (hc : (s.card:ℝ) ≤ n^8)
    (hmin : ∀ i ∈ s, 1 ≤ 2000*n^4*‖1-a i‖) :
    ∑ i ∈ s, fee ‖1-a i‖ ≤ -(H0/10)*n^8 := by
  let B := s.filter (fun i => ‖1-a i‖ ≤ R0)
  have hB : B ⊆ s := filter_subset _ _
  obtain ⟨_,hp,hk,hd⟩ := n_bounds hn
  have hr : 0 < R0 := by norm_num [R0]
  have he := packing (by positivity) (hspace.mono hB) 1
    (show 1 ≤ 2000*n^4*R0 by unfold R0;linarith) (fun i hi => (mem_filter.mp hi).2)
  have h₁ := reciprocal (by positivity) hspace 1 hmin
  have h₂ := reciprocal (by positivity) (hspace.mono hB) 1 (fun i hi => hmin i (hB hi))
  have h₃ : Real.sqrt s.card ≤ n^4 := Real.sqrt_le_iff.mpr
    ⟨by positivity,by rw [←pow_mul];exact hc⟩
  have h₄ : Real.sqrt B.card ≤ 20000*n^4*R0 := Real.sqrt_le_iff.mpr ⟨by positivity,he⟩
  have hu := h₁.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  have hv := h₂.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
  unfold fee
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,
    ←mul_sum,←mul_sum]
  change _ + _ + 3*H0*(∑ i ∈ B, ‖1-a i‖⁻¹) ≤ _
  unfold R0 at hv
  unfold H0 W0
  linarith

set_option maxHeartbeats 800000 in
lemma factor_value [DecidableEq ι] {R : ℂ[X]} (hp : factored s a R)
    {j : ι} (hj : j ∈ s) (hroot : a j = 1)
    (e : ι → ℝ) (he : ∀ i ∈ s.erase j,
      ‖ray H0 y 0-a i‖ ≤ ‖1-a i‖ * Real.exp (e i))
    (hy : |y| ≤ W0) :
    ‖R.eval (ray H0 y 0)‖ ≤ ‖R.derivative.eval 1‖ * Real.exp (∑ i ∈ s.erase j, e i) := by
  obtain ⟨c,hc⟩ := hp
  rw [←mul_prod_erase _ _ hj,hroot] at hc
  let z := ray H0 y 0
  have hv : R.derivative.eval 1 = c*∏ i ∈ s.erase j, (1-a i) := by
    rw [hc,derivative_C_mul,derivative_mul]
    simp [eval_prod]
  have hw : R.eval z = c*((z-1)*∏ i ∈ s.erase j, (z-a i)) := by
    rw [hc];simp [eval_prod]
  have hx : ‖z-1‖ ≤ 1 := (shift_size hy).trans (by norm_num [H0])
  have hmul := prod_le_prod (fun i _ => norm_nonneg (z-a i)) he
  rw [prod_mul_distrib,← Real.exp_sum] at hmul
  change ‖R.eval z‖ ≤ _
  rw [hw,hv,norm_mul,norm_mul,norm_prod,norm_mul,norm_prod,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_trans
    (mul_le_of_le_one_left (by positivity) hx) hmul) (norm_nonneg _)

set_option maxHeartbeats 800000 in
lemma exp_budget (hn : 10^180 ≤ n) :
    1000*n^5 + 240*n^5 + -(H0/10)*n^8 + 20*n ≤ 0 := by
  obtain ⟨ha,hp,_,_⟩ := n_bounds hn
  have h₃ := hn.trans (le_self_pow₀ ha (show 3 ≠ 0 by decide))
  have hm := le_self_pow₀ ha (show 5 ≠ 0 by decide)
  unfold H0
  linarith [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ n^5 by positivity)]

set_option maxHeartbeats 800000 in
lemma cost_prefactor (hn : 10^180 ≤ n) : 10^8*n^8 ≤ Real.exp (20*n) := by
  obtain ⟨ha,hp,h₄,_⟩ := n_bounds hn
  have hc : 1+n^20 ≤ Real.exp (20*n) := by simpa using power_cost ha 20 (by decide)
  have h₁₂ : 10^8 ≤ n^12 := (show (10:ℝ)^8 ≤ 10^180 by norm_num).trans
    (hn.trans (le_self_pow₀ ha (show 12 ≠ 0 by decide)))
  exact (mul_le_mul_of_nonneg_right h₁₂ (by positivity)).trans
    (by rw [←pow_add];norm_num;linarith)

set_option maxHeartbeats 800000 in
lemma startup [DecidableEq ι] {R : ℂ[X]} (hp : factored s a R)
    {j : ι} (hj : j ∈ s) (hroot : a j = 1)
    (hn : 10^180 ≤ n) (hd : ‖R.derivative.eval 1‖ ≤ Real.exp (1000*n^5))
    {g : Finset ι} (hg : g ⊆ s.erase j)
    (hc : (g.card:ℝ) ≤ n^8) (hl : n^8/2 ≤ g.card)
    (hspace : Spaced g a (n^4)) (hunit : ∀ i ∈ g, ‖a i‖ ≤ 1)
    (hmin : ∀ i ∈ g, 1 ≤ 2000*n^4*‖1-a i‖)
    (hb : ((s.erase j \ g).card:ℝ) ≤ 20*n^4)
    (ha : ∀ i ∈ s.erase j \ g, 1 ≤ n^12*‖1-a i‖)
    (hy : |y| ≤ W0) : ‖R.eval (ray H0 y 0)‖ * (10^8*n^8) ≤ 1 := by
  let e : ι → ℝ := fun i => if i ∈ g then fee ‖1-a i‖ else 12*n
  obtain ⟨h₀,hpos,_,_⟩ := n_bounds hn
  have he : ∀ i ∈ s.erase j, ‖ray H0 y 0-a i‖ ≤ ‖1-a i‖ * Real.exp (e i) := by
    intro i hi
    unfold e
    split_ifs with h
    · apply unit_start hy (hunit i h)
      by_contra! hn'
      have hu : ‖1-a i‖ = 0 := le_antisymm hn' (norm_nonneg _)
      have hv := hmin i h
      rw [hu,mul_zero] at hv
      norm_num at hv
    exact irregular_start hy h₀ (ha i (mem_sdiff.mpr ⟨hi,h⟩))
  have hg' := paid hn hspace hl hc hmin
  have esum : ∑ i ∈ s.erase j, e i ≤ 240*n^5 + -(H0/10)*n^8 := by
    rw [←sum_sdiff hg]
    apply add_le_add
    · rw [sum_congr (s₂:=s.erase j \ g) (g:=fun _ => 12*n) rfl
        (fun i hi => if_neg (mem_sdiff.mp hi).2),sum_const,nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_right hb hpos.le]
    rw [sum_congr (s₂:=g) (g:=fun i => fee ‖1-a i‖) rfl (fun i hi => if_pos hi)]
    exact hg'
  have hm := factor_value hp hj hroot e he hy
  apply le_trans (mul_le_mul hm (cost_prefactor hn) (by positivity) (by positivity))
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right hd (by positivity))
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_one_iff]
  linarith [exp_budget hn]

end

/-! ## The obstruction in normalized coordinates -/

noncomputable section

set_option maxHeartbeats 800000 in
lemma contradiction_from_data {ι : Type} [DecidableEq ι]
    {s g : Finset ι} {a : ι → ℂ} {n : ℝ} {R : ℂ[X]} {v : Finset ℂ}
    (hn : 10^180 ≤ n) (hp : factored s a R)
    (hdeg : 1 < R.natDegree)
    (hD : (s.card:ℝ) = n^8)
    (hg : g ⊆ s) (hb : ((s \ g).card:ℝ) ≤ 20*n^4)
    (hs : Spaced g a (n^4)) (hx : ∀ i ∈ g, ‖a i‖ ≤ 1)
    {j : ι} (hj : j ∈ g) (hr : a j = 1)
    (ha : ∀ i ∈ s \ g, 1 ≤ n^12*‖1-a i‖)
    (hd : ‖R.derivative.eval 1‖ ≤ Real.exp (1000*n^5))
    (hv : (v.card:ℝ) ≤ 20*n^4)
    (hcover : ∀ q, R.derivative.eval q = -1 → q + R.eval q ∈ v) : False := by
  obtain ⟨hy,hnp,hk,hd₀⟩ := n_bounds hn
  obtain ⟨y,hy',hreg,hirr,hval,hmid⟩ := pick_slope hn ⟨s.card,hD⟩ hs hb hv
  have hm : (s.erase j \ g.erase j) ⊆ (s \ g) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_of_mem_erase h₁,
      fun he => h₂ (mem_erase.mpr ⟨(mem_erase.mp h₁).1,he⟩)⟩
  have hu : ((g.erase j).card:ℝ) ≤ n^8 :=
    le_trans (by exact_mod_cast card_le_card ((erase_subset j g).trans hg)) hD.le
  have hl : n^8/2 ≤ ((g.erase j).card:ℝ) := by
    have he : ((s \ g).card:ℝ) + (g.erase j).card + 1 = s.card := by
      exact_mod_cast (by rw [add_assoc,card_erase_add_one hj,card_sdiff_add_card_eq_card hg])
    linarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ n^4 by positivity)]
  have hmin : ∀ i ∈ g.erase j, 1 ≤ 2000*n^4*‖1-a i‖ := by
    intro i hi
    have he := hs j hj i (mem_of_mem_erase hi) (mem_erase.mp hi).1.symm
    rw [hr] at he
    linarith
  have hi := startup hp (hg hj) hr hn hd (erase_subset_erase j hg) hu hl
    (hs.mono (erase_subset j g)) (fun i hi => hx i (mem_of_mem_erase hi)) hmin
    (le_trans (by exact_mod_cast card_le_card hm) hb) (fun i hi => ha i (hm hi)) hy'
  exact ray_conflict hp hdeg (by positivity : 0 < n^8) H0 y
    (fun t ht => all_bounds hn ht hD hg hb hs hx hy' hreg hirr hmid) hi
    (by
      intro t ht q hq
      have hy₀ := hy'.trans (show W0 ≤ 1 by norm_num [W0])
      obtain ⟨h₁,_,_,_,h₅,_⟩ := n_ineq hn
      obtain ⟨h₂,h₃⟩ := irregular_ray ht hy₀ h₅ (hval _ (hcover q hq))
      rw [influence_norm (by linarith), div_le_iff₀ (norm_pos_iff.mpr h₂)] at h₃
      rw [norm_sub_rev]
      have hh := mul_le_mul_of_nonneg_right h₁
        (norm_nonneg (ray H0 y t - (q + R.eval q)))
      linarith)

end

/-! ## Polynomial bounds by successive interpolation -/

noncomputable section

set_option maxHeartbeats 800000 in
lemma polynomial_bound {ι : Type} {a : ι → ℂ} {k : ℝ} (hk : 1 ≤ k)
    {d : ℕ} {P : ℂ[X]} {s : Finset ι} (hdeg : P.natDegree ≤ d)
    (hsize : d < s.card) (hs : Spaced s a k)
    (hx : ∀ i ∈ s, ‖a i‖ ≤ 1)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ i ∈ s, ‖P.eval (a i)‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖P.eval z‖ ≤ M*(10000*k)^d ∧ ‖P.derivative.eval z‖ ≤ M*(10000*k)^d := by
  classical
  induction d generalizing P M s with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp hsize
    have he := hb i hi
    have hc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    rw [hc,eval_C] at he
    rw [hc,eval_C,derivative_C,eval_zero,norm_zero,pow_zero,mul_one]
    exact ⟨he,hm⟩
  | succ d ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.lt_trans (Nat.zero_lt_succ _) hsize)
    obtain ⟨Q,hQ⟩ := X_sub_C_dvd_sub_C_eval (p:=P) (a:=a i)
    have hde : Q.natDegree ≤ d := by
      by_cases hn : Q = 0
      · simp [hn]
      have hl : (P - C (P.eval (a i))).natDegree ≤ d+1 := by rw [natDegree_sub_C];exact hdeg
      rw [hQ,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C] at hl
      omega
    have hE : ∀ w, P.eval w-P.eval (a i) = (w-a i)*Q.eval w := by
      intro w
      simpa using congrArg (eval w) hQ
    have hbe : ∀ j ∈ s.erase i, ‖Q.eval (a j)‖ ≤ (2000*k)*M := by
      intro j hj
      obtain ⟨hn,hj'⟩ := mem_erase.mp hj
      have hl := hs j hj' i hi hn
      have hu := norm_sub_le (P.eval (a j)) (P.eval (a i))
      rw [hE,norm_mul] at hu
      have he : ‖a j-a i‖*‖Q.eval (a j)‖ ≤ 2*M := by linarith [hb i hi,hb j hj']
      linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 1000*k by linarith),
        mul_le_mul_of_nonneg_right hl (norm_nonneg (Q.eval (a j)))]
    have hk' : 0 < k := by linarith
    have hse : d < (s.erase i).card := by
      have := card_erase_add_one hi
      omega
    obtain ⟨hu,hv⟩ := ih hde hse (hs.mono (erase_subset _ _))
      (fun j hj => hx j (mem_of_mem_erase hj)) (by positivity) hbe
    have he : ‖z-a i‖ ≤ 2 := by linarith [norm_sub_le z (a i),hx i hi]
    have hpow : 1 ≤ (10000*k)^d := one_le_pow₀ (by linarith)
    have hbound : M ≤ k*M*(10000*k)^d :=
      (show M ≤ k*M by nlinarith).trans (le_mul_of_one_le_right (by positivity) hpow)
    rw [pow_succ]
    constructor
    · have hw := norm_sub_norm_le (P.eval z) (P.eval (a i))
      rw [hE,norm_mul] at hw
      linarith [mul_le_mul he hu (norm_nonneg _) (by norm_num), hb i hi]
    have hw : P.derivative.eval z = Q.eval z + (z-a i)*Q.derivative.eval z := by
      have hu := congrArg derivative hQ
      rw [map_sub,derivative_C,sub_zero,derivative_mul,derivative_X_sub_C,one_mul] at hu
      rw [hu];simp
    rw [hw]
    apply le_trans (norm_add_le _ _)
    rw [norm_mul]
    linarith [mul_le_mul he hv (norm_nonneg _) (by norm_num)]

end

/-! ## Discarding exceptional points -/

noncomputable section

variable {ι : Type} [DecidableEq ι] {s : Finset ι} {a : ι → ℂ} {k : ℝ}

set_option maxHeartbeats 800000 in
lemma thin_representatives {T : Finset ℂ}
    (hT : ∀ x ∈ T, ∃ i ∈ s, a i = x)
    (hx : ∀ x ∈ T, ‖x‖ ≤ 1)
    (hspace : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 1 ≤ 1000*k*‖x-y‖) :
    ∃ G ⊆ s, G.card = T.card ∧ Spaced G a k ∧ ∀ i ∈ G, ‖a i‖ ≤ 1 := by
  classical
  choose f hf hf' using hT
  let b : ↥T → ι := fun i => f i.1 i.2
  have hb : ∀ i : ↥T, a (b i) = i.val := fun i => hf' _ _
  have hu : Function.Injective b := by
    intro i j he
    apply Subtype.ext
    rw [←hb i,he,hb j]
  refine ⟨T.attach.image b,?_,?_,?_,?_⟩
  · intro i hi; obtain ⟨x,_,rfl⟩ := mem_image.mp hi; exact hf _ _
  · rw [card_image_of_injective _ hu,card_attach]
  · intro i hi j hj ne
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    rw [hb,hb]
    exact hspace _ x.2 _ y.2 (fun he => ne (congrArg b (Subtype.ext he)))
  intro i hi; obtain ⟨x,_,rfl⟩ := mem_image.mp hi;rw [hb];exact hx _ x.2

set_option maxHeartbeats 800000 in
lemma drop_bound {G : Finset ι} (hg : G ⊆ s) (p : ι → Prop) [DecidablePred p]
    (hp : (G.filter (fun i => ¬ p i)).card ≤ (s \ G).card) :
    (s \ G.filter p).card ≤ 2*(s \ G).card := by
  have h₁ := card_sdiff_add_card_eq_card hg
  have h₂ := card_sdiff_add_card_eq_card ((filter_subset p G).trans hg)
  have h₃ := card_filter_add_card_filter_not (s:=G) p
  omega

set_option maxHeartbeats 800000 in
lemma trim_mates {G : Finset ι} {P : ℂ → ℂ}
    (hg : G ⊆ s) (hx : ∀ i ∈ G, ‖a i‖ ≤ 1) (hs : Spaced G a k)
    (hmap : ∀ i ∈ s, P (a i) ∈ s.image a)
    (hsq : ∀ i ∈ s, P (P (a i)) = a i) :
    ∃ B ⊆ G, (s \ B).card ≤ 2*(s \ G).card ∧ ∀ i ∈ B, ‖P (a i)‖ ≤ 1 := by
  classical
  refine ⟨G.filter (fun i => ‖P (a i)‖ ≤ 1),filter_subset _ _,
    drop_bound hg _ ?_,fun i hi => (mem_filter.mp hi).2⟩
  let C := G.filter (fun i => ¬ ‖P (a i)‖ ≤ 1)
  have hi : Set.InjOn (fun i => P (a i)) (C : Set ι) := by
    intro i hi j hj he
    have hi' : i ∈ G := (mem_filter.mp hi).1
    have hj' : j ∈ G := (mem_filter.mp hj).1
    have hu := congrArg P he
    dsimp at hu
    rw [hsq i (hg hi'),hsq j (hg hj')] at hu
    by_contra hn
    have hv := hs i hi' j hj' hn
    norm_num [hu] at hv
  have hh : C.image (fun i => P (a i)) ⊆ (s \ G).image a := by
    intro x hx'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨j,hj,hj'⟩ := mem_image.mp (hmap i (hg hi))
    exact mem_image.mpr ⟨j,mem_sdiff.mpr ⟨hj,fun hj₁ => he (hj' ▸ hx j hj₁)⟩,hj'⟩
  exact (card_image_iff.mpr hi).symm.le.trans ((card_le_card hh).trans card_image_le)

set_option maxHeartbeats 800000 in
lemma trim_near {G : Finset ι} (hk : 2000 ≤ k) (hg : G ⊆ s) (hs : Spaced G a k) :
    ∃ B ⊆ G, (s \ B).card ≤ 2*(s \ G).card ∧
      ∀ i ∈ B, ∀ j ∈ s, i ≠ j → 1 ≤ k^3*‖a i-a j‖ := by
  classical
  have hk' : 0 < k := by linarith
  have h₃ : 2000*k ≤ k^3 := by
    rw [show k^3 = k^2*k by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hk'.le
  let p := fun i => ∀ j ∈ s, i ≠ j → 1 ≤ k^3*‖a i-a j‖
  refine ⟨G.filter p,filter_subset _ _,drop_bound hg _ ?_,fun i hi => (mem_filter.mp hi).2⟩
  let T := G.filter (fun i => ¬ p i)
  have hw : ∀ i : ↥T, ∃ j ∈ s \ G, 2000*k*‖a j-a i‖ < 1 := by
    intro i
    obtain ⟨hi,hn⟩ := mem_filter.mp i.2
    unfold p at hn
    push Not at hn
    obtain ⟨j,hj,ne,hclose⟩ := hn
    have hu := (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)).trans_lt hclose
    have hnot : j ∉ G := by
      intro hj'
      linarith [hs _ hi j hj' ne]
    rw [norm_sub_rev] at hu
    exact ⟨j,mem_sdiff.mpr ⟨hj,hnot⟩,hu⟩
  choose f hf hf' using hw
  have hsurj : Function.Injective f := by
    intro i j he
    have hi := hf' i
    rw [he] at hi
    exact Subtype.ext (close_unique hk' hs _ (mem_filter.mp i.2).1 (mem_filter.mp j.2).1 hi (hf' j))
  have hu := card_le_card_of_injOn f (s:=T.attach) (t:=s \ G)
    (fun i _ => hf i) hsurj.injOn
  rwa [card_attach] at hu

end

/-! ## Polynomial displacement, normalization and critical values -/

noncomputable section

open OMA.S_mo_513379

def displacement (P : ℂ[X]) := P.comp P - X

set_option maxHeartbeats 800000 in
lemma comp_dvd (P Q : ℂ[X]) : P-X ∣ Q.comp P-Q := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp,add_sub_add_comm]
    exact dvd_add hp hq
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,←mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow P X n) _

set_option maxHeartbeats 800000 in
lemma displacement_degree {P : ℂ[X]} {k : ℕ} (hdeg : P.natDegree = k) (hk : 1 < k) :
    (displacement P).natDegree = k^2 := by
  unfold displacement
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_comp,hdeg,sq]
  rw [natDegree_X,natDegree_comp,hdeg]
  nlinarith

set_option maxHeartbeats 800000 in
lemma covered_roots {P : ℂ[X]} {k : ℕ} (hdeg : P.natDegree = k) (hk : 1 < k)
    {x : ℂ} (hx : x ∈ diskRoots P) : x ∈ (displacement P).roots := by
  have hp : P-X ≠ 0 := sub_ne_zero.mpr (by
    intro e;rw [e,natDegree_X] at hdeg;omega)
  have hdvd : P-X ∣ displacement P := by
    convert dvd_add (comp_dvd P P) (dvd_refl (P-X)) using 1
    unfold displacement;ring
  have hfactor : (P-X)*quotA P = displacement P := EuclideanDomain.mul_div_cancel' hp hdvd
  have hn : displacement P ≠ 0 := by
    intro e
    have hu := displacement_degree hdeg hk
    rw [e,natDegree_zero] at hu
    nlinarith
  have hv := (mem_roots'.mp (Multiset.mem_filter.mp hx).1).2
  rw [mem_roots hn,IsRoot.def,←hfactor,eval_mul,hv.eq_zero,mul_zero]

set_option maxHeartbeats 800000 in
lemma factor_list (Q : ℂ[X]) :
    ∃ (m : ℕ) (a : Fin m → ℂ), m = Q.natDegree ∧ factored univ a Q ∧
      ∀ z, z ∈ Q.roots ↔ ∃ i : Fin m, a i = z := by
  let L := Q.roots.toList
  refine ⟨L.length,L.get,?_,?_,?_⟩
  · simpa [L] using (IsAlgClosed.splits Q).natDegree_eq_card_roots.symm
  · refine ⟨Q.leadingCoeff,?_⟩
    have he : (∏ i : Fin L.length, (X-C (L.get i))) =
        (Q.roots.map (fun x => X-C x)).prod := by
      rw [← Fin.prod_ofFn]
      change (List.ofFn (fun i : Fin L.length => X-C L[i.val])).prod = _
      rw [List.ofFn_getElem_eq_map L (fun x => X-C x)]
      rw [←Multiset.prod_coe,←Multiset.map_coe]
      simp [L]
    rw [he]
    exact (IsAlgClosed.splits Q).eq_prod_roots
  intro z
  rw [←List.mem_iff_get]
  exact Multiset.mem_toList.symm

def rescale (Q : ℂ[X]) (u : ℂ) := C u⁻¹ * Q.comp (C u * X)

set_option maxHeartbeats 800000 in
lemma rescale_degree {Q : ℂ[X]} {u : ℂ} (hu : u ≠ 0) :
    (rescale Q u).natDegree = Q.natDegree := by
  unfold rescale
  rw [natDegree_C_mul (inv_ne_zero hu),natDegree_comp,natDegree_C_mul hu,natDegree_X,mul_one]

set_option maxHeartbeats 800000 in
lemma rescale_eval (Q : ℂ[X]) (u z : ℂ) :
    (rescale Q u).eval z = Q.eval (u*z) / u := by
  rw [rescale,eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,div_eq_mul_inv,mul_comm]

set_option maxHeartbeats 800000 in
lemma rescale_deriv (Q : ℂ[X]) {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    (rescale Q u).derivative.eval z = Q.derivative.eval (u*z) := by
  simp only [rescale,derivative_C_mul,derivative_comp,derivative_X,eval_mul,
    eval_C,eval_comp,eval_X,mul_one]
  exact inv_mul_cancel_left₀ hu _

set_option maxHeartbeats 800000 in
lemma rescale_factor {Q : ℂ[X]} {ι : Type} {s : Finset ι} {a : ι → ℂ} {u : ℂ}
    (hu : u ≠ 0) (hf : factored s a Q) :
    factored s (fun i => a i / u) (rescale Q u) := by
  obtain ⟨c,rfl⟩ := hf
  refine ⟨u⁻¹*c*u^s.card,?_⟩
  simp only [rescale,mul_comp,C_comp,Polynomial.prod_comp,sub_comp,X_comp]
  have he : ∀ i, C u * X - C (a i) = C u * (X-C (a i/u)) := by
    intro i
    rw [mul_sub,←map_mul,mul_div_cancel₀ _ hu]
  simp_rw [he]
  rw [prod_mul_distrib,prod_const,map_mul,map_mul,map_pow]
  ring

def criticalSet (P : ℂ[X]) (u : ℂ) : Finset ℂ :=
  (P.derivative.roots.toFinset.image fun c => P.eval c /u) ∪
  (P.derivative.roots.toFinset.image fun c => P.eval (P.eval c)/u)

set_option maxHeartbeats 800000 in
lemma critical_card (P : ℂ[X]) (u : ℂ) :
    (criticalSet P u).card ≤ 2*P.natDegree := by
  let T := P.derivative.roots.toFinset
  have ht : T.card ≤ P.natDegree := by
    apply le_trans (Multiset.toFinset_card_le _)
    apply le_trans (card_roots' _)
    rw [natDegree_derivative]
    omega
  unfold criticalSet
  apply le_trans (card_union_le _ _)
  rw [two_mul]
  exact add_le_add (card_image_le.trans ht) (card_image_le.trans ht)

set_option maxHeartbeats 800000 in
lemma hits_critical {P : ℂ[X]} (hP : 1 < P.natDegree) {u : ℂ}
    (hu : u ≠ 0) (q : ℂ)
    (hq : (rescale (displacement P) u).derivative.eval q = -1) :
    q+(rescale (displacement P) u).eval q ∈ criticalSet P u := by
  have hn : P.derivative ≠ 0 := by
    intro h
    have he := natDegree_derivative P
    rw [h,natDegree_zero] at he
    omega
  rw [rescale_deriv _ hu] at hq
  unfold displacement at hq
  rw [map_sub,derivative_comp,derivative_X,eval_sub,eval_mul,eval_comp,eval_one] at hq
  have hz : P.derivative.eval (u*q) * P.derivative.eval (P.eval (u*q)) = 0 := by
    linear_combination hq
  rw [rescale_eval,displacement,eval_sub,eval_comp,eval_X,
    show q+(P.eval (P.eval (u*q))-u*q)/u = P.eval (P.eval (u*q))/u by field_simp;ring]
  rcases mul_eq_zero.mp hz with h|h
  · exact mem_union_right _ (mem_image.mpr ⟨u*q,Multiset.mem_toFinset.mpr
      ((mem_roots hn).mpr h),rfl⟩)
  exact mem_union_left _ (mem_image.mpr ⟨P.eval (u*q),Multiset.mem_toFinset.mpr
    ((mem_roots hn).mpr h),rfl⟩)

end

/-! ## Passing to normalized coordinates -/

noncomputable section

variable {ι : Type} [DecidableEq ι] {s g : Finset ι} {a : ι → ℂ}
    {n : ℝ} {P : ℂ[X]}

set_option maxHeartbeats 800000 in
lemma derivative_on_disk (hn : 10^180 ≤ n) (hP : (P.natDegree:ℝ) = n^4)
    (hg : P.natDegree < g.card) (hs : Spaced g a (n^4))
    (hx : ∀ i ∈ g, ‖a i‖ ≤ 1) (hy : ∀ i ∈ g, ‖P.eval (a i)‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖P.derivative.eval z‖ ≤ Real.exp (5*n^5) := by
  obtain ⟨ha,hp,h₄,_⟩ := n_bounds hn
  have he := (polynomial_bound (by linarith : 1 ≤ n^4) le_rfl hg hs hx zero_le_one hy hz).2
  rw [one_mul] at he
  have hm : 10000*n^4 ≤ Real.exp (5*n) := by
    have hu : 1+n^5 ≤ Real.exp (5*n) := by simpa using power_cost ha 5 (by decide)
    linarith [mul_le_mul_of_nonneg_right (show (10000:ℝ) ≤ n by linarith) (show 0 ≤ n^4 by positivity)]
  have hc := pow_le_pow_left₀ (by positivity) hm P.natDegree
  rw [←Real.exp_nat_mul,hP,show n^4*(5*n) = 5*n^5 by ring] at hc
  exact he.trans hc

set_option maxHeartbeats 800000 in
lemma derivative_initial (hn : 10^180 ≤ n) (hP : (P.natDegree:ℝ) = n^4)
    (hg : P.natDegree < g.card) (hs : Spaced g a (n^4))
    (hx : ∀ i ∈ g, ‖a i‖ ≤ 1) (hy : ∀ i ∈ g, ‖P.eval (a i)‖ ≤ 1)
    {j : ι} (hj : j ∈ g) (hz : a j ≠ 0) :
    ‖(rescale (displacement P) (a j)).derivative.eval 1‖ ≤ Real.exp (1000*n^5) := by
  rw [rescale_deriv _ hz,mul_one,displacement,map_sub,derivative_comp,
    derivative_X,eval_sub,eval_mul,eval_comp,eval_one]
  apply le_trans (norm_sub_le _ _)
  rw [norm_mul,norm_one]
  have h₁ := derivative_on_disk hn hP hg hs hx hy (hx j hj)
  have h₂ := derivative_on_disk hn hP hg hs hx hy (hy j hj)
  have hh := mul_le_mul h₁ h₂ (norm_nonneg _) (Real.exp_pos _).le
  rw [←Real.exp_add,show 5*n^5+5*n^5 = 10*n^5 by ring] at hh
  have hn' := (n_bounds hn).1
  have hn₅ : 1 ≤ n^5 := one_le_pow₀ hn'
  have h₃ : 2 ≤ Real.exp (990*n^5) := by linarith [Real.add_one_le_exp (990*n^5)]
  have h₄ : 1 ≤ Real.exp (10*n^5) := by linarith [Real.add_one_le_exp (10*n^5)]
  rw [show 1000*n^5 = 10*n^5+990*n^5 by ring,Real.exp_add]
  nlinarith

set_option maxHeartbeats 800000 in
lemma normalize {u x : ℂ} (hu : u ≠ 0) (hv : ‖u‖ ≤ 1) :
    ‖u-x‖ ≤ ‖1-x/u‖ := by
  rw [show 1-x/u=(u-x)/u by field_simp, norm_div,le_div_iff₀ (norm_pos_iff.mpr hu)]
  exact mul_le_of_le_one_right (norm_nonneg _) hv

set_option maxHeartbeats 800000 in
lemma clean_impossible (hn : 10^180 ≤ n) (hP : (P.natDegree:ℝ) = n^4)
    (hdeg : (displacement P).natDegree = s.card)
    (hD : (s.card:ℝ) = n^8) (hf : factored s a (displacement P))
    (hg : g ⊆ s) (hb : ((s \ g).card:ℝ) ≤ 20*n^4)
    (hs : Spaced g a (n^4))
    (hx : ∀ i ∈ g, ‖a i‖ ≤ 1) (hy : ∀ i ∈ g, ‖P.eval (a i)‖ ≤ 1)
    (ha : ∀ i ∈ g, ∀ j ∈ s, i ≠ j → 1 ≤ (n^4)^3*‖a i-a j‖) : False := by
  obtain ⟨h₁,hp,h₄,h₈⟩ := n_bounds hn
  have hₚ : 1 < P.natDegree := by
    have h' : (1:ℝ) < P.natDegree := by linarith
    exact_mod_cast h'
  have hsize : P.natDegree < g.card := by
    have hcs : ((s \ g).card:ℝ) + g.card = s.card := by exact_mod_cast card_sdiff_add_card_eq_card hg
    have hu : (P.natDegree:ℝ) < g.card := by
      nlinarith [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ n^4 by positivity)]
    exact_mod_cast hu
  obtain ⟨j,hj,hmax⟩ := g.exists_max_image (fun i => ‖a i‖) (card_pos.mp (by omega))
  have hz : a j ≠ 0 := by
    intro he
    have hu : g.card ≤ 1 := card_le_one.mpr (by
      intro i hi k hk
      by_contra hne
      have h₁ := hmax i hi
      have h₂ := hmax k hk
      rw [he,norm_zero] at h₁ h₂
      have hh := hs i hi k hk hne
      norm_num [norm_le_zero_iff.mp h₁,norm_le_zero_iff.mp h₂] at hh)
    omega
  have hd : 1 < (rescale (displacement P) (a j)).natDegree := by
    rw [rescale_degree hz,hdeg]
    have ht := card_le_card hg
    omega
  have hcard : ((criticalSet P (a j)).card : ℝ) ≤ 20*n^4 := by
    have hu : ((criticalSet P (a j)).card:ℝ) ≤ 2*P.natDegree := by exact_mod_cast critical_card P (a j)
    linarith
  refine contradiction_from_data hn (rescale_factor hz hf) hd hD hg hb ?_ ?_ hj
    (div_self hz) ?_ (derivative_initial hn hP hsize hs hx hy hj hz) hcard (hits_critical hₚ hz)
  · intro i hi k hk hn
    rw [←sub_div,norm_div]
    apply le_trans (hs i hi k hk hn)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_div_iff₀ (norm_pos_iff.mpr hz)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hx j hj)
  · intro i hi
    rw [norm_div,div_le_one (norm_pos_iff.mpr hz)]
    exact hmax i hi
  intro i hi
  obtain ⟨hi,he⟩ := mem_sdiff.mp hi
  have hh := ha j hj i hi (by rintro rfl; exact he hj)
  rw [←pow_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (normalize hz (hx j hj)) (by positivity))

end

/-! ## Counting roots and refuting eventual existence -/

noncomputable section

open OMA.S_mo_513379

set_option maxHeartbeats 800000 in
lemma final_count {P : ℂ[X]} {k : ℕ} {n : ℝ}
    (hn : 10^180 ≤ n) (hk : (k:ℝ) = n^4) (hP : P.natDegree = k)
    (hc : n^8 - 2*n^4 ≤ ((diskRoots P).card:ℝ))
    (hd : (diskRoots P).Nodup)
    (hs : ∀ z ∈ diskRoots P, ∀ w ∈ diskRoots P, z ≠ w → 1/(1000*(k:ℝ)) ≤ ‖z-w‖) :
    False := by
  classical
  obtain ⟨h₁,hp,h₄,h₈⟩ := n_bounds hn
  have hk' : 1 < k := by
    have hk₁ : (1:ℝ) < k := by linarith
    exact_mod_cast hk₁
  obtain ⟨m,a,hm,hf,ha⟩ := factor_list (displacement P)
  let s : Finset (Fin m) := univ
  have hdeg : (displacement P).natDegree = s.card := by simp [s,hm]
  have hD : (s.card:ℝ) = n^8 := by
    rw [← hdeg,displacement_degree hP hk']
    push_cast
    rw [hk];ring
  let T := (diskRoots P).toFinset
  have ht : (T.card:ℝ) = (diskRoots P).card := by
    unfold T
    rw [Multiset.toFinset_card_of_nodup hd]
  have hT : ∀ x ∈ T, ∃ i ∈ s, a i = x := by
    intro x hx
    obtain ⟨i,hi⟩ := (ha _).mp (covered_roots hP hk' (Multiset.mem_toFinset.mp hx))
    exact ⟨i,mem_univ _,hi⟩
  have hX : ∀ x ∈ T, ‖x‖ ≤ 1 :=
    fun x hx => (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx)).2
  have hS : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 1 ≤ 1000*n^4*‖x-y‖ := by
    intro x hx y hy ne
    have hh := hs x (Multiset.mem_toFinset.mp hx) y (Multiset.mem_toFinset.mp hy) ne
    rw [hk,div_le_iff₀ (by positivity),mul_comm] at hh
    exact hh
  obtain ⟨G,hg,cg,sg,xg⟩ := thin_representatives hT hX hS
  have hd₀ : displacement P ≠ 0 := by
    intro he
    have hu := displacement_degree hP hk'
    rw [he,natDegree_zero] at hu
    nlinarith
  have hsq : ∀ i ∈ s, P.eval (P.eval (a i)) = a i := by
    intro i _
    have h := (mem_roots hd₀).mp ((ha (a i)).mpr ⟨i,rfl⟩)
    rw [IsRoot.def,displacement,eval_sub,eval_comp,eval_X] at h
    exact sub_eq_zero.mp h
  have hmap : ∀ i ∈ s, P.eval (a i) ∈ s.image a := by
    intro i hi
    have hh : P.eval (a i) ∈ (displacement P).roots := by
      rw [mem_roots hd₀,IsRoot.def,displacement,eval_sub,eval_comp,eval_X,hsq i hi,sub_self]
    obtain ⟨j,hj⟩ := (ha _).mp hh
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩
  obtain ⟨B,hB,cB,yB⟩ := trim_mates (P:=fun x => P.eval x) hg xg sg hmap hsq
  obtain ⟨g,hg',cg',ha'⟩ := trim_near (by linarith : 2000 ≤ n^4) (hB.trans hg) (sg.mono hB)
  have hb : ((s \ g).card:ℝ) ≤ 20*n^4 := by
    have count : ((s \ G).card:ℝ) + G.card = s.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hg
    rw [cg] at count
    have he : ((s \ g).card:ℝ) ≤ 2*((s \ B).card:ℝ) := by exact_mod_cast cg'
    have he' : ((s \ B).card:ℝ) ≤ 2*((s \ G).card:ℝ) := by exact_mod_cast cB
    linarith
  exact clean_impossible hn (by rw [hP,hk]) hdeg hD hf (hg'.trans (hB.trans hg))
    hb (sg.mono (hg'.trans hB)) (fun i hi => xg i (hB (hg' hi))) (fun i hi => yB i (hg' hi)) ha'

set_option maxHeartbeats 800000 in
/-- No polynomial of sufficiently large degree can have even k² - 2k roots
of the quotient in the disk with the proposed simplicity and separation. -/
lemma exclusion {P : ℂ[X]} {k : ℕ} (hk : 10^720 ≤ k)
    (hP : P.natDegree = k) (hd : (diskRoots P).Nodup)
    (hs : ∀ z ∈ diskRoots P, ∀ w ∈ diskRoots P, z ≠ w → 1/(1000*(k:ℝ)) ≤ ‖z-w‖) :
    ((diskRoots P).card:ℝ) < (k:ℝ)^2 - 2*k := by
  let n := Real.sqrt (Real.sqrt (k:ℝ))
  have h₄ : (k:ℝ) = n^4 := by
    unfold n
    rw [show (4:ℕ) = 2*2 by decide, pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
  have hn : 10^180 ≤ n := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by unfold n; positivity)
    rw [← h₄,← pow_mul]
    exact_mod_cast hk
  by_contra! hc
  rw [h₄,←pow_mul] at hc
  exact final_count hn h₄ hP hc hd hs

end
end PeriodTwo

open OMA.S_mo_513379

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513379.main) := by
  rintro ⟨g,hg,he⟩
  have hc := hg.def (show (0:ℝ) < 1 by norm_num)
  obtain ⟨k,hk,⟨P,hP,hc,hd,hs⟩,hu⟩ :=
    ((Filter.eventually_ge_atTop (10^720:ℕ)).and (he.and hc)).exists
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),one_mul] at hu
  linarith [le_abs_self (g k), PeriodTwo.exclusion hk hP hd hs]
