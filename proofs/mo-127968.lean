import OMAStatements.S_mo_127968
import Mathlib

namespace OMA.W3018
open Filter Topology MeasureTheory Set

lemma geom_sin {x θ : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun k : ℕ => x^(k+1) * Real.sin (((k:ℝ)+1) * θ))
      (x * Real.sin θ / (1 - 2 * x * Real.cos θ + x^2)) := by
  set w : ℂ := (x:ℂ) * Complex.exp (θ * Complex.I) with hwdef
  have hw : ‖w‖ < 1 := by
    rw [hwdef, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg h0,
      mul_one]
    exact h1
  have hg := hasSum_geometric_of_norm_lt_one hw
  have hg1 : HasSum (fun k : ℕ => w^(k+1)) (w * (1 - w)⁻¹) := by
    refine (hg.mul_left w).congr_fun (fun k => ?_)
    ring
  have him := Complex.hasSum_im hg1
  have hre_w : w.re = x * Real.cos θ := by
    rw [hwdef, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him_w : w.im = x * Real.sin θ := by
    rw [hwdef, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hterm : ∀ k : ℕ, (w^(k+1)).im = x^(k+1) * Real.sin (((k:ℝ)+1) * θ) := by
    intro k
    rw [hwdef, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow, Complex.im_ofReal_mul]
    congr 1
    have : ((↑(k+1:ℕ):ℂ) * (↑θ * Complex.I)) = ((((k:ℝ)+1) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_im]
  have hden : 0 < 1 - 2 * x * Real.cos θ + x^2 := by
    have hc := Real.cos_le_one θ
    nlinarith
  have hval : (w * (1 - w)⁻¹).im = x * Real.sin θ / (1 - 2 * x * Real.cos θ + x^2) := by
    have hns : Complex.normSq (1 - w) = 1 - 2 * x * Real.cos θ + x^2 := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        hre_w, him_w]
      have := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [Complex.mul_im, Complex.inv_re, Complex.inv_im, hns, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, hre_w, him_w]
    field_simp
    ring
  rw [← hval]
  refine him.congr_fun (fun k => ?_)
  rw [hterm]

lemma frac_bound {x c d : ℝ} (hx : 0 ≤ x) (hcd : c^2 + d^2 = 1) :
    |x * c / (1 - 2 * x * d + x^2)| ≤ (2 + 2/|c|) * Real.sqrt x := by
  have hsx := Real.sqrt_nonneg x
  rcases eq_or_ne c 0 with hc | hc
  · rw [hc]; simp
  have hcpos : 0 < |c| := abs_pos.2 hc
  have hden_eq : 1 - 2 * x * d + x^2 = (x - d)^2 + c^2 := by nlinarith
  have hc2 : c^2 = |c|^2 := (sq_abs c).symm
  have hden : 0 < 1 - 2 * x * d + x^2 := by rw [hden_eq]; positivity
  have hd1 : |d| ≤ 1 := by
    rw [← abs_one, ← sq_le_sq]; nlinarith [sq_nonneg c]
  rw [abs_div, abs_of_pos hden, abs_mul, abs_of_nonneg hx, div_le_iff₀ hden]
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
  rcases le_total x 2 with h2 | h2
  · -- x ≤ 2: den ≥ c², x ≤ 2 √x
    have hsx2 : Real.sqrt x ≤ 2 := by
      rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hx2 : x ≤ 2 * Real.sqrt x := by nlinarith
    have hdc : |c|^2 ≤ 1 - 2 * x * d + x^2 := by rw [hden_eq, ← hc2]; nlinarith [sq_nonneg (x - d)]
    have key : x * |c| ≤ (2/|c|) * Real.sqrt x * |c|^2 := by
      have : (2/|c|) * Real.sqrt x * |c|^2 = 2 * Real.sqrt x * |c| := by field_simp
      rw [this]
      have := mul_le_mul_of_nonneg_right hx2 hcpos.le
      linarith
    have h3 : (2/|c|) * Real.sqrt x * |c|^2 ≤ (2/|c|) * Real.sqrt x * (1 - 2 * x * d + x^2) :=
      mul_le_mul_of_nonneg_left hdc (by positivity)
    have h4 : (2/|c|) * Real.sqrt x * (1 - 2 * x * d + x^2) ≤
        (2 + 2/|c|) * Real.sqrt x * (1 - 2 * x * d + x^2) := by
      apply mul_le_mul_of_nonneg_right _ hden.le
      apply mul_le_mul_of_nonneg_right _ hsx
      linarith
    linarith
  · -- x ≥ 2: den ≥ x²/4
    have hd : x^2 / 4 ≤ 1 - 2 * x * d + x^2 := by
      rw [hden_eq]
      have : x - d ≥ x / 2 := by
        have := neg_abs_le d
        have := le_abs_self d
        linarith
      nlinarith [sq_nonneg c]
    have hs1 : 1 ≤ Real.sqrt x := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have hcle : |c| ≤ 1 := by
      rw [← abs_one, ← sq_le_sq]; nlinarith [sq_nonneg d]
    have : x * |c| ≤ x := by nlinarith
    have h5 : x ≤ 2 * Real.sqrt x * (x^2 / 4) := by nlinarith
    have h6 : 2 * Real.sqrt x * (x^2 / 4) ≤ (2 + 2/|c|) * Real.sqrt x * (1 - 2 * x * d + x^2) := by
      have h7 : 2 * Real.sqrt x ≤ (2 + 2/|c|) * Real.sqrt x := by
        apply mul_le_mul_of_nonneg_right _ hsx
        have : 0 ≤ 2/|c| := by positivity
        linarith
      exact mul_le_mul h7 hd (by positivity) (by positivity)
    linarith

end OMA.W3018

namespace OMA.W3018
open Filter Topology MeasureTheory Set OMA.S_mo_127968

lemma summable_shift1 {y : ℝ} (hy : 1 < y) :
    Summable (fun n : ℕ => ((n:ℝ) + 1)^(-y)) := by
  have h := (Real.summable_nat_rpow (p := -y)).2 (by linarith)
  have h2 := (summable_nat_add_iff (f := fun n : ℕ => ((n:ℝ))^(-y)) 1).2 h
  simpa [Nat.cast_add] using h2

noncomputable def Kc (m : ℝ) : ℝ := 2 + 2 / |Real.sin (Real.pi * (-m) / 2)|

lemma Kc_nonneg (m : ℝ) : 0 ≤ Kc m := by unfold Kc; positivity

lemma r_nonneg (m t : ℝ) (ht : 0 ≤ t) (n : ℕ) : 0 ≤ OMA.S_mo_127968.r m t n := by
  unfold OMA.S_mo_127968.r
  apply Real.rpow_nonneg
  have := Real.pi_pos
  positivity

lemma sqrt_r {m t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Real.sqrt (OMA.S_mo_127968.r m t n) =
      (t / (2 * Real.pi))^((-m)/2) * (((n:ℝ)+1)^((-m)/2))⁻¹ := by
  have hp := Real.pi_pos
  have h1 : 0 ≤ t / (2 * Real.pi) := by positivity
  have h2 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  unfold OMA.S_mo_127968.r
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  rw [show t / (2 * Real.pi * ((n:ℝ) + 1)) = (t / (2 * Real.pi)) / ((n:ℝ) + 1) by
    field_simp]
  rw [Real.div_rpow h1 h2.le, div_eq_mul_inv]
  congr 2 <;> ring_nf

lemma closed_bound {m t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    |closedTerm m t n| ≤ Kc m * (t / (2 * Real.pi))^((-m)/2) * ((n:ℝ)+1)^(-(1 + (-m)/2)) := by
  have h2 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hcd : Real.sin (Real.pi * (-m) / 2)^2 + Real.cos (Real.pi * (-m) / 2)^2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hb := frac_bound (r_nonneg m t ht n) hcd
  unfold closedTerm
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1))]
  have e : ((n:ℝ)+1)^(-(1 + (-m)/2)) = 1 / ((n:ℝ)+1) * (((n:ℝ)+1)^((-m)/2))⁻¹ := by
    rw [Real.rpow_neg h2.le, Real.rpow_add h2, Real.rpow_one]; field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 1 / ((n:ℝ)+1))
  rw [sqrt_r ht] at this
  calc _ ≤ _ := this
    _ = _ := by unfold Kc; ring

lemma closed_summable {m t : ℝ} (hm : m < 0) (ht : 0 ≤ t) : Summable (closedTerm m t) := by
  refine Summable.of_norm_bounded ((summable_shift1 (y := 1 + (-m)/2) (by linarith)).mul_left
    (Kc m * (t / (2 * Real.pi))^((-m)/2))) (fun n => ?_)
  rw [Real.norm_eq_abs]
  exact closed_bound ht n

noncomputable def Sm (m : ℝ) : ℝ := ∑' n : ℕ, ((n:ℝ) + 1)^(-(1 + (-m)/2))

lemma B_bound {m t : ℝ} (hm : m < 0) (ht : 0 < t) :
    |B m t| ≤ (-m) / Real.pi * Kc m * (2 * Real.pi)^(-((-m)/2)) * Sm m * t^((-m)/2 - 1) := by
  have hp := Real.pi_pos
  have hs : 0 < -m := by linarith
  have hq : (0:ℝ) < (-m) / (Real.pi * t) := div_pos hs (by positivity)
  unfold B
  have hsum := closed_summable hm ht.le
  have hb : |∑' n, closedTerm m t n| ≤ Kc m * (t / (2 * Real.pi))^((-m)/2) * Sm m := by
    rw [← Real.norm_eq_abs, Sm, ← tsum_mul_left]
    refine tsum_of_norm_bounded ((summable_shift1 (y := 1 + (-m)/2) (by linarith)).mul_left
      (Kc m * (t / (2 * Real.pi))^((-m)/2))).hasSum (fun n => ?_)
    rw [Real.norm_eq_abs]
    exact closed_bound ht.le n
  rw [abs_mul, abs_of_pos hq]
  have e : t^((-m)/2 - 1) = t^((-m)/2) / t := by rw [Real.rpow_sub_one ht.ne']
  have e2 : (t / (2 * Real.pi))^((-m)/2) = t^((-m)/2) * (2 * Real.pi)^(-((-m)/2)) := by
    rw [Real.div_rpow ht.le (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]
  rw [e2] at hb
  calc (-m) / (Real.pi * t) * |∑' n, closedTerm m t n|
      ≤ (-m) / (Real.pi * t) * (Kc m * (t^((-m)/2) * (2 * Real.pi)^(-((-m)/2))) * Sm m) :=
        mul_le_mul_of_nonneg_left hb hq.le
    _ = _ := by rw [e]; field_simp

end OMA.W3018

namespace OMA.W3018
open Filter Topology MeasureTheory Set OMA.S_mo_127968

noncomputable def Rc (m : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (z / (2 * (Real.pi:ℂ) * ((n:ℂ) + 1)))^(((-m : ℝ)) : ℂ)

noncomputable def denc (m : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  1 - 2 * Rc m n z * (Real.cos (Real.pi * (-m) / 2) : ℂ) + Rc m n z ^ 2

noncomputable def Tc (m : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  1 / ((n:ℂ) + 1) * (Rc m n z * (Real.sin (Real.pi * (-m) / 2) : ℂ) / denc m n z)

lemma Rc_real (m t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    Rc m n (t:ℂ) = ((OMA.S_mo_127968.r m t n : ℝ) : ℂ) := by
  have hp := Real.pi_pos
  unfold Rc OMA.S_mo_127968.r
  rw [Complex.ofReal_cpow (by positivity)]
  congr 1
  push_cast
  ring

lemma Tc_real (m t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    Tc m n (t:ℂ) = ((closedTerm m t n : ℝ) : ℂ) := by
  unfold Tc denc closedTerm
  rw [Rc_real m t ht n]
  push_cast
  ring

lemma norm_Rc (m : ℝ) (n : ℕ) (z : ℂ) :
    ‖Rc m n z‖ = (‖z‖ / (2 * Real.pi * ((n:ℝ) + 1)))^(-m) := by
  have hp := Real.pi_pos
  unfold Rc
  rw [Complex.norm_cpow_real, norm_div]
  congr 2
  have : (2 * (Real.pi:ℂ) * ((n:ℂ) + 1)) = (((2 * Real.pi * ((n:ℝ) + 1)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma Rc_diff (m : ℝ) (n : ℕ) {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (Rc m n) z := by
  have hp := Real.pi_pos
  unfold Rc
  apply DifferentiableAt.cpow_const (differentiableAt_id.div_const _)
  rw [Complex.mem_slitPlane_iff]
  left
  have : (2 * (Real.pi:ℂ) * ((n:ℂ) + 1)) = (((2 * Real.pi * ((n:ℝ) + 1)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [id, this, Complex.div_ofReal_re]
  positivity

lemma F_analytic {m : ℝ} (hm : m < 0) (hc : Real.sin (Real.pi * (-m) / 2) ≠ 0) {t0 : ℝ}
    (ht0 : 0 < t0) : AnalyticAt ℂ (fun z => ∑' n, Tc m n z) (t0:ℂ) := by
  have hp := Real.pi_pos
  set c := Real.sin (Real.pi * (-m) / 2) with hcdef
  set d := Real.cos (Real.pi * (-m) / 2) with hddef
  have hs : 0 < -m := by linarith
  have hcd : c^2 + d^2 = 1 := Real.sin_sq_add_cos_sq _
  have hd1 : |d| ≤ 1 := Real.abs_cos_le_one _
  have hc2 : 0 < c^2 := by positivity
  -- β n
  set q := (3 * t0 / (4 * Real.pi))^(-m) with hq
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hβ : Tendsto (fun n : ℕ => q * ((n:ℝ) + 1)^(-(-m))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have h2 := (tendsto_rpow_neg_atTop hs).comp h1
    have h3 := h2.const_mul q
    rw [mul_zero] at h3
    exact h3
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hβ.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1/4)))
  -- continuity of the denominators at t0
  have hden_real : ∀ n : ℕ, c^2 / 2 < ‖denc m n (t0:ℂ)‖ := by
    intro n
    have hr := r_nonneg m t0 ht0.le n
    have e : denc m n (t0:ℂ) = (((1 - 2 * OMA.S_mo_127968.r m t0 n * d + OMA.S_mo_127968.r m t0 n ^ 2) : ℝ) : ℂ) := by
      unfold denc; rw [Rc_real m t0 ht0.le n]
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_one, Complex.ofReal_ofNat, hddef]
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    have : c^2 ≤ 1 - 2 * OMA.S_mo_127968.r m t0 n * d + OMA.S_mo_127968.r m t0 n ^ 2 := by
      nlinarith [sq_nonneg (OMA.S_mo_127968.r m t0 n - d)]
    rw [abs_of_pos (by linarith)]
    linarith
  have hden_cont : ∀ n : ℕ, ContinuousAt (fun z => ‖denc m n z‖) (t0:ℂ) := by
    intro n
    apply ContinuousAt.norm
    have hR := (Rc_diff m n (z := (t0:ℂ)) (by simpa using ht0)).continuousAt
    unfold denc
    exact (continuousAt_const.sub ((continuousAt_const.mul hR).mul continuousAt_const)).add (hR.pow 2)
  have hfin : ∀ᶠ z in 𝓝 (t0:ℂ), ∀ n ∈ Finset.range N0, c^2 / 2 < ‖denc m n z‖ := by
    rw [Filter.eventually_all_finset]
    intro n _
    exact (hden_cont n).eventually (lt_mem_nhds (hden_real n))
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1 hfin
  set ρ := min ε (t0 / 2) with hρ
  have hρ0 : 0 < ρ := lt_min hε (by linarith)
  set U := Metric.ball (t0:ℂ) ρ with hU
  have hUre : ∀ z ∈ U, t0 / 2 < z.re ∧ ‖z‖ ≤ 3 * t0 / 2 := by
    intro z hz
    have hz' : ‖z - t0‖ < ρ := by rw [← dist_eq_norm]; exact hz
    have hρ2 : ρ ≤ t0 / 2 := min_le_right _ _
    constructor
    · have ha := Complex.abs_re_le_norm (z - t0)
      rw [Complex.sub_re, Complex.ofReal_re] at ha
      have hb := neg_abs_le (z.re - t0)
      linarith
    · have ha := norm_add_le (z - t0) (t0:ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg ht0.le] at ha
      linarith
  set δ0 := min (c^2 / 2) (7/16) with hδ0
  have hδ0pos : 0 < δ0 := lt_min (by positivity) (by norm_num)
  have hRbound : ∀ n : ℕ, ∀ z ∈ U, ‖Rc m n z‖ ≤ q * ((n:ℝ) + 1)^(-(-m)) := by
    intro n z hz
    rw [norm_Rc]
    have h1 : (‖z‖ / (2 * Real.pi * ((n:ℝ) + 1))) ≤ (3 * t0 / (4 * Real.pi)) / ((n:ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have e : 3 * t0 / (4 * Real.pi) * (2 * Real.pi * ((n:ℝ) + 1)) = 3 * t0 / 2 * ((n:ℝ)+1) := by
        field_simp; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (hUre z hz).2 (by positivity)
    calc (‖z‖ / (2 * Real.pi * ((n:ℝ) + 1)))^(-m) ≤ ((3 * t0 / (4 * Real.pi)) / ((n:ℝ) + 1))^(-m) :=
          Real.rpow_le_rpow (by positivity) h1 hs.le
      _ = q * ((n:ℝ) + 1)^(-(-m)) := by
          rw [Real.div_rpow (by positivity) (by positivity), hq,
            Real.rpow_neg (by positivity : (0:ℝ) ≤ (n:ℝ) + 1) (-m), div_eq_mul_inv]
  have hdenb : ∀ n : ℕ, ∀ z ∈ U, δ0 ≤ ‖denc m n z‖ := by
    intro n z hz
    rcases lt_or_ge n N0 with hn | hn
    · have hzε : z ∈ Metric.ball (t0:ℂ) ε := Metric.ball_subset_ball (min_le_left _ _) hz
      exact (min_le_left _ _).trans (hεb z hzε n (Finset.mem_range.2 hn)).le
    · have hR := (hRbound n z hz).trans (hN0 n hn)
      have hRn := norm_nonneg (Rc m n z)
      refine (min_le_right _ _).trans ?_
      unfold denc
      have h1 : ‖2 * Rc m n z * (d:ℂ)‖ ≤ 2 * ‖Rc m n z‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        simp only [Complex.norm_ofNat]
        nlinarith
      have h2 : ‖Rc m n z ^ 2‖ = ‖Rc m n z‖^2 := norm_pow _ _
      have h3 := norm_sub_norm_le (1 : ℂ) (2 * Rc m n z * (d:ℂ))
      have h4 := norm_sub_norm_le (1 - 2 * Rc m n z * (d:ℂ)) (-(Rc m n z ^ 2))
      rw [sub_neg_eq_add, norm_neg, h2] at h4
      rw [norm_one] at h3
      nlinarith
  have hTbound : ∀ n : ℕ, ∀ z ∈ U, ‖Tc m n z‖ ≤ (|c| / δ0 * q) * ((n:ℝ) + 1)^(-(1 + (-m))) := by
    intro n z hz
    have h2 : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have hn1 : ‖(1:ℂ) / ((n:ℂ) + 1)‖ = 1 / ((n:ℝ) + 1) := by
      rw [norm_div, norm_one]
      congr 1
      have : ((n:ℂ) + 1) = (((n:ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg h2.le]
    unfold Tc
    rw [norm_mul, hn1, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hD := hdenb n z hz
    have hR := hRbound n z hz
    have e : ((n:ℝ) + 1)^(-(1 + (-m))) = 1 / ((n:ℝ) + 1) * ((n:ℝ) + 1)^(-(-m)) := by
      rw [Real.rpow_neg h2.le, Real.rpow_add h2, Real.rpow_one, Real.rpow_neg h2.le]; field_simp
    rw [e]
    have k1 : ‖Rc m n z‖ * |c| / ‖denc m n z‖ ≤ ‖Rc m n z‖ * |c| / δ0 :=
      div_le_div_of_nonneg_left (by positivity) hδ0pos hD
    have k2 : ‖Rc m n z‖ * |c| / δ0 ≤ q * ((n:ℝ) + 1)^(-(-m)) * |c| / δ0 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR (abs_nonneg _)) hδ0pos.le
    calc 1 / ((n:ℝ) + 1) * (‖Rc m n z‖ * |c| / ‖denc m n z‖)
        ≤ 1 / ((n:ℝ) + 1) * (q * ((n:ℝ) + 1)^(-(-m)) * |c| / δ0) :=
          mul_le_mul_of_nonneg_left (k1.trans k2) (by positivity)
      _ = |c| / δ0 * q * (1 / ((n:ℝ) + 1) * ((n:ℝ) + 1)^(-(-m))) := by ring
  have hdiffU : DifferentiableOn ℂ (fun z => ∑' n, Tc m n z) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (F := fun n z => Tc m n z)
      ((summable_shift1 (y := 1 + (-m)) (by linarith)).mul_left (|c| / δ0 * q)) ?_ Metric.isOpen_ball
      (fun n z hz => hTbound n z hz)
    intro n z hz
    apply DifferentiableAt.differentiableWithinAt
    have hre := (hUre z hz).1
    have hR := Rc_diff m n (z := z) (by linarith)
    have hD : denc m n z ≠ 0 := by
      intro h0
      have := hdenb n z hz
      rw [h0, norm_zero] at this
      linarith
    have hDd : DifferentiableAt ℂ (denc m n) z := by
      unfold denc
      exact ((differentiableAt_const _).sub ((hR.const_mul _).mul (differentiableAt_const _))).add (hR.pow 2)
    unfold Tc
    exact (differentiableAt_const _).mul ((hR.mul (differentiableAt_const _)).div hDd hD)
  exact hdiffU.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ0))

lemma part4 {m : ℝ} (hm : m < 0) : AnalyticOnNhd ℝ (B m) (Ioi 0) := by
  intro t0 ht0
  have ht0' : 0 < t0 := ht0
  by_cases hc : Real.sin (Real.pi * (-m) / 2) = 0
  · have : B m = fun _ => 0 := by
      funext t; unfold B closedTerm; simp only [hc, mul_zero, zero_div, tsum_zero]
    rw [this]; exact analyticAt_const
  · have hF := F_analytic hm hc ht0'
    have h1 : AnalyticAt ℝ (fun t : ℝ => (∑' n, Tc m n (t:ℂ)).re) t0 := hF.re_ofReal
    have hne : Real.pi * t0 ≠ 0 := by have := Real.pi_pos; positivity
    have h2 : AnalyticAt ℝ (fun t : ℝ => (-m) / (Real.pi * t) * (∑' n, Tc m n (t:ℂ)).re) t0 :=
      (analyticAt_const.div (analyticAt_const.mul analyticAt_id) hne).mul h1
    refine h2.congr ?_
    filter_upwards [lt_mem_nhds ht0'] with t ht
    unfold B
    congr 1
    have : (∑' n, Tc m n (t:ℂ)) = ((∑' n, closedTerm m t n : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      congr 1; funext n; rw [Tc_real m t ht.le]
    rw [this, Complex.ofReal_re]

end OMA.W3018

namespace OMA.W3018
open Filter Topology MeasureTheory Set OMA.S_mo_127968

lemma part1 {m : ℝ} (hm : m < 0) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in Ioi (0:ℝ), Real.exp (-t) * (t ^ ((k : ℝ) * (-m) - 1) / Real.Gamma ((k : ℝ) * (-m))) = 1 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < (k:ℝ) * (-m) := mul_pos (by linarith) (by linarith)
  have hG := Real.Gamma_pos_of_pos ha
  simp_rw [← mul_div_assoc]
  rw [integral_div, ← Real.Gamma_eq_integral ha, div_self hG.ne']

lemma part5 {m : ℝ} (hm : m < 0) : IntegrableOn (fun t => Real.exp (-t) * B m t) (Ioi 0) := by
  have hs : 0 < (-m)/2 := by linarith
  set K := (-m) / Real.pi * Kc m * (2 * Real.pi)^(-((-m)/2)) * Sm m with hK
  have hg := (Real.GammaIntegral_convergent hs).const_mul K
  refine hg.mono' ?_ ?_
  · exact ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
      (part4 hm).continuousOn).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hb := B_bound hm ht'
    calc Real.exp (-t) * |B m t| ≤ Real.exp (-t) * (K * t^((-m)/2 - 1)) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = K * (Real.exp (-t) * t^((-m)/2 - 1)) := by ring

end OMA.W3018

namespace OMA.W3018
open Filter Topology MeasureTheory Set OMA.S_mo_127968

lemma zeta_real {x : ℝ} (hx : 1 < x) :
    riemannZeta (x:ℂ) = ((∑' n : ℕ, ((n:ℝ)+1)^(-x) : ℝ) : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hx), Complex.ofReal_tsum]
  congr 1; funext n
  have h2 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have : ((n:ℂ) + 1) = (((n:ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [this, ← Complex.ofReal_cpow h2.le, Real.rpow_neg h2.le, one_div, Complex.ofReal_inv]

lemma borel_eq {m t : ℝ} (hm : m < 0) (ht : 0 < t) (k : ℕ) :
    borelTerm m t (k + 1) =
      (((-m) / (Real.pi * t) * (t / (2 * Real.pi))^(((k:ℝ)+1) * (-m)) *
        Real.sin (((k:ℝ)+1) * (Real.pi * (-m) / 2)) *
        ∑' n : ℕ, ((n:ℝ)+1)^(-(1 + ((k:ℝ)+1) * (-m))) : ℝ) : ℂ) := by
  have hp := Real.pi_pos
  have hs : 0 < -m := by linarith
  set κ := ((k:ℝ)+1) * (-m) with hκ
  have hκ0 : 0 < κ := by positivity
  set Z := ∑' n : ℕ, ((n:ℝ)+1)^(-(1 + κ)) with hZ
  have hfe := riemannZeta_one_sub (s := ((1 + κ : ℝ) : ℂ))
    (by
      intro n h
      have := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n])
    (by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.one_re] at this
      linarith)
  have harg : ((↑(k+1:ℕ) : ℂ) * (m:ℂ)) = 1 - ((1 + κ : ℝ) : ℂ) := by
    rw [hκ]; push_cast; ring
  have hz1 : riemannZeta ((1 + κ : ℝ) : ℂ) = (Z : ℂ) := by
    rw [hZ]; exact zeta_real (by linarith)
  have h2pi : (2 * (Real.pi:ℂ)) ^ (-((1 + κ : ℝ) : ℂ)) = (((2 * Real.pi)^(-(1 + κ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]; push_cast; ring_nf
  have hG : Complex.Gamma ((1 + κ : ℝ) : ℂ) = ((κ * Real.Gamma κ : ℝ) : ℂ) := by
    rw [Complex.Gamma_ofReal, add_comm, Real.Gamma_add_one hκ0.ne']
  have hcos : Complex.cos ((Real.pi:ℂ) * ((1 + κ : ℝ) : ℂ) / 2) =
      ((-Real.sin (Real.pi * κ / 2) : ℝ) : ℂ) := by
    rw [← Real.cos_add_pi_div_two, Complex.ofReal_cos]
    congr 1; push_cast; ring
  unfold borelTerm OMA.S_mo_127968.a
  rw [harg, hfe, hz1, h2pi, hG, hcos]
  have hk1 : ((↑(k+1:ℕ) : ℂ)) = (((k:ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have hk2 : ((↑(k+1:ℕ) : ℝ)) * (-m) = κ := by rw [hκ]; push_cast; ring
  rw [hk1, hk2]
  simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_div]
  congr 1
  have hsin : Real.sin (Real.pi * κ / 2) = Real.sin (((k:ℝ)+1) * (Real.pi * (-m) / 2)) := by
    congr 1; rw [hκ]; ring
  rw [← hsin]
  have hGκ := Real.Gamma_pos_of_pos hκ0
  have e1 : (2 * Real.pi)^(-(1 + κ)) = 1 / ((2 * Real.pi) * (2 * Real.pi)^κ) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_add (by positivity), Real.rpow_one, one_div]
  have e2 : t^(κ - 1) = t^κ / t := Real.rpow_sub_one ht.ne' κ
  have e3 : (t / (2 * Real.pi))^κ = t^κ / (2 * Real.pi)^κ := Real.div_rpow ht.le (by positivity) κ
  rw [e1, e2, e3]
  have : 0 < (2 * Real.pi)^κ := by positivity
  have hk0 : (k:ℝ) + 1 ≠ 0 := by positivity
  have hmk : -m = κ / ((k:ℝ) + 1) := by rw [hκ]; field_simp
  rw [hmk]
  field_simp

end OMA.W3018

namespace OMA.W3018
open Filter Topology MeasureTheory Set OMA.S_mo_127968

noncomputable def Dk (m t : ℝ) (k n : ℕ) : ℝ :=
  (-m) / (Real.pi * t) * (t / (2 * Real.pi))^(((k:ℝ)+1) * (-m)) *
    Real.sin (((k:ℝ)+1) * (Real.pi * (-m) / 2)) * ((n:ℝ)+1)^(-(1 + ((k:ℝ)+1) * (-m)))

lemma Dk_alt {m t : ℝ} (ht : 0 < t) (k n : ℕ) :
    Dk m t k n = (-m) / (Real.pi * t) * (1 / ((n:ℝ)+1)) *
      ((OMA.S_mo_127968.r m t n)^(k+1) * Real.sin (((k:ℝ)+1) * (Real.pi * (-m) / 2))) := by
  have hp := Real.pi_pos
  have h2 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have h1 : 0 ≤ t / (2 * Real.pi) := by positivity
  unfold Dk OMA.S_mo_127968.r
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  rw [show t / (2 * Real.pi * ((n:ℝ) + 1)) = (t / (2 * Real.pi)) / ((n:ℝ) + 1) by field_simp]
  rw [Real.div_rpow h1 h2.le, Real.rpow_neg h2.le, Real.rpow_add h2, Real.rpow_one]
  push_cast
  rw [show (-m) * ((k:ℝ) + 1) = ((k:ℝ)+1) * (-m) by ring]
  have : 0 < ((n:ℝ)+1)^(((k:ℝ)+1) * (-m)) := by positivity
  field_simp

lemma Dk_bound {m t : ℝ} (hm : m < 0) (ht : 0 < t) (k n : ℕ) :
    |Dk m t k n| ≤ ((-m) / (Real.pi * t) * ((t / (2 * Real.pi))^(-m))^(k+1)) *
      ((n:ℝ)+1)^(-(1 + (-m))) := by
  have hp := Real.pi_pos
  have hs : 0 < -m := by linarith
  have h2 : (1:ℝ) ≤ (n:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : 0 ≤ t / (2 * Real.pi) := by positivity
  unfold Dk
  have e : (t / (2 * Real.pi))^(((k:ℝ)+1) * (-m)) = ((t / (2 * Real.pi))^(-m))^(k+1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1]; push_cast; ring_nf
  rw [e, abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos hs (by positivity)),
    abs_of_nonneg (by positivity), abs_of_pos (by positivity : (0:ℝ) < ((n:ℝ)+1)^(-(1 + ((k:ℝ)+1) * (-m))))]
  have hsin := Real.abs_sin_le_one (((k:ℝ)+1) * (Real.pi * (-m) / 2))
  have hpow : ((n:ℝ)+1)^(-(1 + ((k:ℝ)+1) * (-m))) ≤ ((n:ℝ)+1)^(-(1 + (-m))) := by
    apply Real.rpow_le_rpow_of_exponent_le h2
    have : (-m) ≤ ((k:ℝ)+1) * (-m) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith
  have hA : 0 ≤ (-m) / (Real.pi * t) * ((t / (2 * Real.pi))^(-m))^(k+1) := by
    apply mul_nonneg (div_pos hs (by positivity)).le; positivity
  calc (-m) / (Real.pi * t) * ((t / (2 * Real.pi))^(-m))^(k+1) *
        |Real.sin (((k:ℝ)+1) * (Real.pi * (-m) / 2))| * ((n:ℝ)+1)^(-(1 + ((k:ℝ)+1) * (-m)))
      ≤ (-m) / (Real.pi * t) * ((t / (2 * Real.pi))^(-m))^(k+1) * 1 *
          ((n:ℝ)+1)^(-(1 + (-m))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hsin hA) hpow (by positivity) (by positivity)
    _ = _ := by ring

lemma Dk_summable {m t : ℝ} (hm : m < 0) (ht : 0 < t) (ht2 : t < 2 * Real.pi) :
    Summable (fun p : ℕ × ℕ => Dk m t p.1 p.2) := by
  have hp := Real.pi_pos
  have hs : 0 < -m := by linarith
  have hρ : (t / (2 * Real.pi))^(-m) < 1 :=
    Real.rpow_lt_one (by positivity) (by rw [div_lt_one (by positivity)]; exact ht2) hs
  have hf : Summable (fun k : ℕ => (-m) / (Real.pi * t) * ((t / (2 * Real.pi))^(-m))^(k+1)) := by
    apply Summable.mul_left
    have := (summable_geometric_of_lt_one (by positivity) hρ).mul_left ((t / (2 * Real.pi))^(-m))
    refine this.congr (fun k => ?_)
    ring
  have hg : Summable (fun n : ℕ => ((n:ℝ)+1)^(-(1 + (-m)))) := summable_shift1 (by linarith)
  have hprod := hf.mul_of_nonneg hg
    (fun k => by apply mul_nonneg (div_pos hs (by positivity)).le; positivity)
    (fun n => by positivity)
  refine Summable.of_norm_bounded hprod (fun p => ?_)
  rw [Real.norm_eq_abs]
  exact Dk_bound hm ht p.1 p.2

lemma part2 {m : ℝ} (hm : m < 0) {t : ℝ} (ht : 0 < t) (ht2 : t < 2 * Real.pi) :
    HasSum (fun k : ℕ => borelTerm m t (k + 1)) (B m t : ℂ) := by
  have hp := Real.pi_pos
  have hs : 0 < -m := by linarith
  have hD := Dk_summable hm ht ht2
  set T := ∑' p : ℕ × ℕ, Dk m t p.1 p.2 with hT
  -- fibers over n
  have hfibn : ∀ n : ℕ, HasSum (fun k : ℕ => Dk m t k n) ((-m) / (Real.pi * t) * closedTerm m t n) := by
    intro n
    have hr0 := r_nonneg m t ht.le n
    have hr1 : OMA.S_mo_127968.r m t n < 1 := by
      unfold OMA.S_mo_127968.r
      apply Real.rpow_lt_one (by positivity) _ hs
      rw [div_lt_one (by positivity)]
      have : (1:ℝ) ≤ (n:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    have hg := (geom_sin (θ := Real.pi * (-m) / 2) hr0 hr1).mul_left
      ((-m) / (Real.pi * t) * (1 / ((n:ℝ)+1)))
    unfold closedTerm
    rw [show (-m) / (Real.pi * t) * (1 / ((n:ℝ) + 1) *
        (OMA.S_mo_127968.r m t n * Real.sin (Real.pi * (-m) / 2) /
          (1 - 2 * OMA.S_mo_127968.r m t n * Real.cos (Real.pi * (-m) / 2) +
            OMA.S_mo_127968.r m t n ^ 2))) =
      (-m) / (Real.pi * t) * (1 / ((n:ℝ)+1)) *
        (OMA.S_mo_127968.r m t n * Real.sin (Real.pi * (-m) / 2) /
          (1 - 2 * OMA.S_mo_127968.r m t n * Real.cos (Real.pi * (-m) / 2) +
            OMA.S_mo_127968.r m t n ^ 2)) by ring]
    refine hg.congr_fun (fun k => ?_)
    rw [Dk_alt ht]
  have hswap : HasSum (fun p : ℕ × ℕ => Dk m t p.2 p.1) T := by
    have := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hD.hasSum
    exact this
  have hTn := hswap.prod_fiberwise (fun n => hfibn n)
  have hTval : T = B m t := by
    have := hTn.tsum_eq
    rw [tsum_mul_left] at this
    unfold B
    exact this.symm
  -- fibers over k
  have hfibk : ∀ k : ℕ, HasSum (fun n : ℕ => Dk m t k n)
      ((-m) / (Real.pi * t) * (t / (2 * Real.pi))^(((k:ℝ)+1) * (-m)) *
        Real.sin (((k:ℝ)+1) * (Real.pi * (-m) / 2)) *
        ∑' n : ℕ, ((n:ℝ)+1)^(-(1 + ((k:ℝ)+1) * (-m)))) := by
    intro k
    have hk : 0 < ((k:ℝ)+1) * (-m) := by positivity
    exact (summable_shift1 (by linarith)).hasSum.mul_left _
  have hTk := hD.hasSum.prod_fiberwise (fun k => hfibk k)
  rw [← hT, hTval] at hTk
  rw [← Complex.hasSum_ofReal] at hTk
  refine hTk.congr_fun (fun k => ?_)
  -- the functional equation
  exact borel_eq hm ht k

end OMA.W3018

namespace OMA.W3018
open Filter Topology MeasureTheory Set OMA.S_mo_127968

lemma mem_intCompl {t : ℝ} (ht : 0 < t) :
    ((t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I ∈ Complex.integerComplement := by
  have hp := Real.pi_pos
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have := congrArg Complex.im hn
  rw [Complex.intCast_im, Complex.im_ofReal_mul, Complex.I_im, mul_one] at this
  have : 0 < t / (2 * Real.pi) := by positivity
  linarith

lemma coth_ident {t : ℝ} (ht : 0 < t) :
    Real.pi * Real.cosh (t/2) / Real.sinh (t/2) - 1 / (t / (2 * Real.pi)) =
      2 * Real.pi * t * ((1 / 2 - 1 / t - 1 / (1 - Real.exp t)) / t) := by
  have hp := Real.pi_pos
  rw [Real.cosh_eq, Real.sinh_eq]
  set E := Real.exp (t/2) with hE
  have hE1 : 1 < E := by rw [hE]; exact Real.one_lt_exp_iff.2 (by linarith)
  have hEt : Real.exp t = E^2 := by rw [hE, sq, ← Real.exp_add]; ring_nf
  have hEn : Real.exp (-(t/2)) = 1 / E := by rw [Real.exp_neg, hE, one_div]
  rw [hEt, hEn]
  have h1 : E^2 - 1 ≠ 0 := by nlinarith
  have h2 : 1 - E^2 ≠ 0 := by nlinarith
  have h3 : E ≠ 0 := by positivity
  have h4 : E - 1 / E ≠ 0 := by
    intro h; field_simp at h; nlinarith
  field_simp
  ring

lemma phi_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => 2 / (t^2 + 4 * Real.pi^2 * ((n:ℝ)+1)^2))
      ((1 / 2 - 1 / t - 1 / (1 - Real.exp t)) / t) := by
  have hp := Real.pi_pos
  set a : ℝ := t / (2 * Real.pi) with ha
  have ha0 : 0 < a := by positivity
  set x : ℂ := (a : ℂ) * Complex.I with hx
  have hxm := mem_intCompl ht
  have hs : HasSum (fun n : ℕ => cotTerm x n) ((Real.pi:ℂ) * Complex.cot ((Real.pi:ℂ) * x) - 1 / x) := by
    rw [cot_series_rep' hxm]; exact (summable_cotTerm hxm).hasSum
  set T := (1 / 2 - 1 / t - 1 / (1 - Real.exp t)) / t with hT
  have hterm : ∀ n : ℕ, cotTerm x n =
      ((2 / (t^2 + 4 * Real.pi^2 * ((n:ℝ)+1)^2) : ℝ) : ℂ) * (-(2 * Real.pi * t : ℝ) * Complex.I) := by
    intro n
    have hN : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have hne1 : x - ((n:ℂ) + 1) ≠ 0 := by
      intro h; have := congrArg Complex.im h
      rw [hx] at this; simp at this; linarith
    have hne2 : x + ((n:ℂ) + 1) ≠ 0 := by
      intro h; have := congrArg Complex.im h
      rw [hx] at this; simp at this; linarith
    have huv : (x - ((n:ℂ) + 1)) * (x + ((n:ℂ) + 1)) = -((a^2 + ((n:ℝ)+1)^2 : ℝ) : ℂ) := by
      rw [hx]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hD : (a^2 + ((n:ℝ)+1)^2 : ℝ) ≠ 0 := by positivity
    have hD' : ((a^2 + ((n:ℝ)+1)^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD
    unfold cotTerm
    rw [div_add_div _ _ hne1 hne2, huv, hx]
    have hD2 : (t^2 + 4 * Real.pi^2 * ((n:ℝ)+1)^2 : ℝ) ≠ 0 := by positivity
    have hD2' : ((t^2 + 4 * Real.pi^2 * ((n:ℝ)+1)^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD2
    rw [ha]
    push_cast at hD' hD2' ⊢
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
    ring
  have hval : (Real.pi:ℂ) * Complex.cot ((Real.pi:ℂ) * x) - 1 / x =
      (T : ℂ) * (-(2 * Real.pi * t : ℝ) * Complex.I) := by
    have hpx : (Real.pi:ℂ) * x = ((t/2 : ℝ) : ℂ) * Complex.I := by
      rw [hx, ha]; push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
    rw [hpx, Complex.cot_eq_cos_div_sin, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, hx]
    have e1 : ∀ z : ℂ, 1 / (z * Complex.I) = -(Complex.I / z) := by
      intro z; rw [one_div, mul_inv, Complex.inv_I]; ring
    have hS : Real.sinh (t/2) ≠ 0 := by
      have := Real.sinh_pos_iff.2 (by linarith : (0:ℝ) < t/2); exact this.ne'
    have hS' : ((Real.sinh (t/2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS
    rw [div_eq_mul_one_div ((Real.cosh (t/2) : ℝ) : ℂ), e1, e1]
    have key := coth_ident ht
    rw [← hT] at key
    have key' : ((Real.pi * Real.cosh (t/2) / Real.sinh (t/2) - 1 / a : ℝ) : ℂ) =
        ((2 * Real.pi * t * T : ℝ) : ℂ) := by rw [ha, key]
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_ofNat] at key' ⊢
    linear_combination (-Complex.I) * key'
  rw [hval] at hs
  have hne : (-(2 * Real.pi * t : ℝ) * Complex.I) ≠ 0 := by
    apply mul_ne_zero _ Complex.I_ne_zero
    have : (2 * Real.pi * t : ℝ) ≠ 0 := by positivity
    exact_mod_cast neg_ne_zero.2 this
  have h2 := hs.div_const (-(2 * Real.pi * t : ℝ) * Complex.I)
  rw [mul_div_assoc, div_self hne, mul_one] at h2
  rw [← Complex.hasSum_ofReal]
  refine h2.congr_fun (fun n => ?_)
  rw [hterm n, mul_div_assoc, div_self hne, mul_one]

lemma part6 {t : ℝ} (ht : 0 < t) : B (-1) t = (1 / 2 - 1 / t - 1 / (1 - Real.exp t)) / t := by
  have hp := Real.pi_pos
  rw [← (phi_hasSum ht).tsum_eq]
  unfold B
  rw [← tsum_mul_left]
  congr 1
  funext n
  unfold closedTerm OMA.S_mo_127968.r
  have hN : (0:ℝ) < (n:ℝ) + 1 := by positivity
  simp only [neg_neg, Real.rpow_one, mul_one]
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp only [mul_zero, sub_zero, mul_one]
  have hD : t^2 + 4 * Real.pi^2 * ((n:ℝ)+1)^2 ≠ 0 := by positivity
  have hr : 1 + (t / (2 * Real.pi * ((n:ℝ)+1)))^2 ≠ 0 := by positivity
  have ht0 : t ≠ 0 := ht.ne'
  have hp0 : Real.pi ≠ 0 := hp.ne'
  have hn0 : (n:ℝ) + 1 ≠ 0 := hN.ne'
  field_simp
  ring

end OMA.W3018

namespace OMA.W3018
open Filter Topology MeasureTheory Set OMA.S_mo_127968

noncomputable def phi (t : ℝ) : ℝ := (1 / 2 - 1 / t - 1 / (1 - Real.exp t)) / t

noncomputable def Cphi : ℝ := ∑' n : ℕ, 1 / ((n:ℝ)+1)^2

lemma summable_inv_sq : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^2) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  simpa [Nat.cast_add] using this

lemma phi_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ phi t := by
  unfold phi
  rw [← (phi_hasSum ht).tsum_eq]
  exact tsum_nonneg (fun n => by positivity)

lemma phi_le {t : ℝ} (ht : 0 < t) : phi t ≤ Cphi := by
  unfold phi Cphi
  rw [← (phi_hasSum ht).tsum_eq]
  apply Summable.tsum_le_tsum _ (phi_hasSum ht).summable summable_inv_sq
  intro n
  have hp := Real.pi_gt_three
  have hN : (0:ℝ) < (n:ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hq : 2 * ((n:ℝ)+1)^2 ≤ 4 * Real.pi^2 * ((n:ℝ)+1)^2 := by
    have : (2:ℝ) ≤ 4 * Real.pi^2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  nlinarith [sq_nonneg t]

lemma phi_cont : ContinuousOn phi (Ioi 0) := by
  intro t ht
  have ht' : t ≠ 0 := (ne_of_gt ht)
  have he : 1 - Real.exp t ≠ 0 := by
    have := Real.one_lt_exp_iff.2 (show (0:ℝ) < t from ht); linarith
  apply ContinuousAt.continuousWithinAt
  unfold phi
  exact ((continuousAt_const.sub (continuousAt_const.div continuousAt_id ht')).sub
    (continuousAt_const.div (continuousAt_const.sub Real.continuous_exp.continuousAt) he)).div
    continuousAt_id ht'

lemma int_exp_mul {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) {C : ℝ}
    (hC : ∀ t ∈ Ioi (0:ℝ), |g t| ≤ C) :
    IntegrableOn (fun t => Real.exp (-(a * t)) * g t) (Ioi 0) := by
  have hi : IntegrableOn (fun t => Real.exp ((-a) * t)) (Ioi 0) := integrableOn_exp_mul_Ioi (by linarith) 0
  refine (hi.const_mul C).mono' ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      hg).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul]
    have := hC t ht
    have := Real.exp_pos (-(a * t))
    nlinarith

noncomputable def Gf (t : ℝ) : ℝ := (1 - Real.exp (-t)) / t

lemma Gf_bounds {t : ℝ} (ht : 0 < t) : 1 / (1 + t) ≤ Gf t ∧ Gf t ≤ 1 := by
  unfold Gf
  have h1 : -t + 1 ≤ Real.exp (-t) := Real.add_one_le_exp (-t)
  have h2 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-t)
  constructor
  · rw [div_le_div_iff₀ (by linarith) ht]
    nlinarith
  · rw [div_le_one ht]; linarith

lemma Gf_cont : ContinuousOn Gf (Ioi 0) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  unfold Gf
  exact (continuousAt_const.sub (Real.continuous_exp.comp continuous_neg).continuousAt).div
    continuousAt_id (ne_of_gt ht)

lemma fr_integrable {N : ℝ} (hN : 0 < N) :
    IntegrableOn (fun x => x⁻¹ • (Real.exp (-(N * x)) - Real.exp (-((N+1) * x)))) (Ioi 0) := by
  have h := int_exp_mul hN Gf_cont (C := 1) (fun t ht => by
    have ht' : (0:ℝ) < t := ht
    obtain ⟨h1, h2⟩ := Gf_bounds ht'
    have : 0 ≤ Gf t := le_trans (by positivity) h1
    rw [abs_of_nonneg this]; exact h2)
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx' : x ≠ 0 := ne_of_gt hx
  unfold Gf
  rw [smul_eq_mul, show -((N+1) * x) = -(N * x) + -x by ring, Real.exp_add]
  field_simp

lemma fr_value {N : ℝ} (hN : 0 < N) :
    ∫ x in Ioi (0:ℝ), x⁻¹ • (Real.exp (-(N * x)) - Real.exp (-((N+1) * x))) =
      Real.log ((N+1) / N) := by
  have := Frullani.integral_Ioi_eq (f := fun x => Real.exp (-x)) (L := 1) (R := 0)
    ((Real.continuous_exp.comp continuous_neg).continuousOn.locallyIntegrableOn measurableSet_Ioi)
    hN (by linarith : 0 < N + 1)
    (by
      have h := ((Real.continuous_exp.comp continuous_neg).tendsto 0)
      simp only [Function.comp_def, neg_zero, Real.exp_zero] at h
      exact h.mono_left nhdsWithin_le_nhds)
    Real.tendsto_exp_neg_atTop_nhds_zero
    (fr_integrable hN)
  simpa using this

noncomputable def Fd (N x : ℝ) : ℝ :=
  Real.exp (-(N * x)) * (-N * Gf x + (Real.exp (-x) * x - (1 - Real.exp (-x))) / x^2)

noncomputable def Ff (N t : ℝ) : ℝ := if t = 0 then 1 else Real.exp (-(N * t)) * Gf t

lemma Ff_deriv (N : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (Ff N) (Fd N x) x := by
  have hx' : x ≠ 0 := ne_of_gt hx
  have hv : HasDerivAt (fun t => Real.exp (-(N * t))) (Real.exp (-(N * x)) * (-(N * 1))) x :=
    ((hasDerivAt_id x).const_mul N).neg.exp
  have hG : HasDerivAt Gf ((-(Real.exp (-x) * -1) * x - (1 - Real.exp (-x)) * 1) / x^2) x := by
    have h1 : HasDerivAt (fun t => 1 - Real.exp (-t)) (-(Real.exp (-x) * (-1))) x :=
      ((hasDerivAt_neg x).exp).const_sub 1
    have := h1.div (hasDerivAt_id' x) hx'
    unfold Gf
    exact this
  have hmul := hv.mul hG
  have heq : (fun t => Real.exp (-(N * t)) * Gf t) =ᶠ[𝓝 x] Ff N := by
    filter_upwards [eventually_ne_nhds hx'] with t ht
    unfold Ff; rw [if_neg ht]
  refine (hmul.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  unfold Fd
  ring

lemma Ff_cont0 (N : ℝ) : ContinuousWithinAt (Ff N) (Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  unfold ContinuousWithinAt
  have hF0 : Ff N 0 = 1 := by unfold Ff; simp
  rw [hF0]
  have hG : Tendsto Gf (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ => 1 / (1 + t)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
    have hlow := hc.tendsto
    rw [show (1:ℝ) / (1 + 0) = 1 by norm_num] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlow.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht using (Gf_bounds ht).1
    · filter_upwards [self_mem_nhdsWithin] with t ht using (Gf_bounds ht).2
  have hE : Tendsto (fun t : ℝ => Real.exp (-(N * t))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ => Real.exp (-(N * t))) := by fun_prop
    have h := hc.tendsto 0
    simp only [mul_zero, neg_zero, Real.exp_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hprod := hE.mul hG
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ne_of_gt ht
  unfold Ff; rw [if_neg ht']

lemma Ff_lim (N : ℝ) (hN : 0 ≤ N) : Tendsto (Ff N) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    unfold Ff; rw [if_neg (ne_of_gt ht)]
    have := (Gf_bounds ht).1
    have : 0 ≤ Gf t := le_trans (by positivity) this
    positivity
  · filter_upwards [eventually_gt_atTop 0] with t ht
    unfold Ff Gf; rw [if_neg (ne_of_gt ht)]
    have h1 : Real.exp (-(N * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 := Real.exp_pos (-t)
    have h3 := Real.exp_pos (-(N * t))
    rw [mul_div_assoc', div_le_iff₀ ht, inv_mul_cancel₀ (ne_of_gt ht)]
    nlinarith

lemma pointwise_id {N t : ℝ} (ht : 0 < t) :
    Real.exp (-(N * t)) * (1 - Real.exp (-t)) * phi t =
      Fd N t + (N + 1/2) * (t⁻¹ • (Real.exp (-(N * t)) - Real.exp (-((N+1) * t)))) := by
  have ht' : t ≠ 0 := ne_of_gt ht
  unfold Fd Gf phi
  rw [smul_eq_mul, show -((N+1) * t) = -(N * t) + -t by ring, Real.exp_add]
  have hu : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have he : 1 - Real.exp t ≠ 0 := by
    have := Real.one_lt_exp_iff.2 ht; linarith
  have hEt : Real.exp t = 1 / Real.exp (-t) := by
    rw [Real.exp_neg, one_div, inv_inv]
  rw [hEt] at he ⊢
  have hu0 : Real.exp (-t) ≠ 0 := (Real.exp_pos _).ne'
  have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hu1 : Real.exp (-t) - 1 ≠ 0 := by linarith
  have hu2 : 1 - Real.exp (-t) ≠ 0 := by linarith
  have hu3 : -1 + Real.exp (-t) ≠ 0 := by linarith
  field_simp
  ring

lemma cN_value {N : ℝ} (hN : 0 < N) :
    ∫ t in Ioi (0:ℝ), Real.exp (-(N * t)) * (1 - Real.exp (-t)) * phi t =
      (N + 1/2) * Real.log ((N+1) / N) - 1 := by
  have hh : IntegrableOn (fun t => Real.exp (-(N * t)) * ((1 - Real.exp (-t)) * phi t)) (Ioi 0) := by
    refine int_exp_mul hN (C := Cphi) ?_ ?_
    · exact ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn).mul phi_cont
    · intro t ht
      have h0 := phi_nonneg ht
      have h1 := phi_le ht
      have h2 := Real.exp_pos (-t)
      have h3 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by have : (0:ℝ) < t := ht; linarith)
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
  have hfr := fr_integrable hN
  have hFd : IntegrableOn (Fd N) (Ioi 0) := by
    refine (hh.sub (hfr.const_mul (N + 1/2))).congr_fun (fun t ht => ?_) measurableSet_Ioi
    have := pointwise_id (N := N) (show (0:ℝ) < t from ht)
    show Real.exp (-(N * t)) * ((1 - Real.exp (-t)) * phi t) -
      (N + 1/2) * (t⁻¹ • (Real.exp (-(N * t)) - Real.exp (-((N+1) * t)))) = Fd N t
    rw [← mul_assoc, this]
    ring
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto (Ff_cont0 N)
    (fun x hx => Ff_deriv N hx) hFd (Ff_lim N hN.le)
  have hF0 : Ff N 0 = 1 := by unfold Ff; simp
  rw [hF0] at hFTC
  have e : ∫ t in Ioi (0:ℝ), Real.exp (-(N * t)) * (1 - Real.exp (-t)) * phi t =
      ∫ t in Ioi (0:ℝ), (Fd N t + (N + 1/2) * (t⁻¹ • (Real.exp (-(N * t)) - Real.exp (-((N+1) * t))))) :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => pointwise_id ht)
  rw [e, integral_add hFd (hfr.const_mul _), integral_const_mul, hFTC, fr_value hN]
  ring

end OMA.W3018

namespace OMA.W3018
open Filter Topology MeasureTheory Set OMA.S_mo_127968

lemma h_int {N : ℝ} (hN : 0 < N) :
    IntegrableOn (fun t => Real.exp (-(N * t)) * (1 - Real.exp (-t)) * phi t) (Ioi 0) := by
  have hh : IntegrableOn (fun t => Real.exp (-(N * t)) * ((1 - Real.exp (-t)) * phi t)) (Ioi 0) := by
    refine int_exp_mul hN (C := Cphi) ?_ ?_
    · exact ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn).mul phi_cont
    · intro t ht
      have h0 := phi_nonneg ht
      have h1 := phi_le ht
      have h2 := Real.exp_pos (-t)
      have h3 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by have : (0:ℝ) < t := ht; linarith)
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
  refine hh.congr_fun (fun t _ => ?_) measurableSet_Ioi
  ring

lemma e_int {a : ℝ} (ha : 0 < a) : IntegrableOn (fun t => Real.exp (-(a * t)) * phi t) (Ioi 0) :=
  int_exp_mul ha phi_cont (C := Cphi) (fun t ht => by
    rw [abs_of_nonneg (phi_nonneg ht)]; exact phi_le ht)

lemma R_bounds {a : ℝ} (ha : 0 < a) :
    0 ≤ ∫ t in Ioi (0:ℝ), Real.exp (-(a * t)) * phi t ∧
      ∫ t in Ioi (0:ℝ), Real.exp (-(a * t)) * phi t ≤ Cphi / a := by
  constructor
  · apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (Real.exp_pos _).le (phi_nonneg ht)
  · have hE : ∫ t in Ioi (0:ℝ), Real.exp (-(a * t)) = a⁻¹ := by
      have := integral_comp_mul_left_Ioi (fun x => Real.exp (-x)) 0 ha
      simp only [mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one] at this
      exact this
    have hi : IntegrableOn (fun t => Cphi * Real.exp (-(a * t))) (Ioi 0) := by
      have := (integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0).const_mul Cphi
      refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
      simp only [neg_mul]
    calc ∫ t in Ioi (0:ℝ), Real.exp (-(a * t)) * phi t
        ≤ ∫ t in Ioi (0:ℝ), Cphi * Real.exp (-(a * t)) := by
          apply setIntegral_mono_on (e_int ha) hi measurableSet_Ioi
          intro t ht
          have := phi_le ht
          have := Real.exp_pos (-(a * t))
          nlinarith
      _ = Cphi / a := by rw [integral_const_mul, hE, div_eq_mul_inv]

lemma sum_h (J : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range J, Real.exp (-(((j:ℝ)+1) * t)) * (1 - Real.exp (-t)) * phi t =
      (Real.exp (-t) - Real.exp (-(((J:ℝ)+1) * t))) * phi t := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [show -(((J:ℝ)+1+1) * t) = -(((J:ℝ)+1) * t) + -t by ring, Real.exp_add]
    ring

lemma stir_diff (j : ℕ) :
    ((j:ℝ)+1 + 1/2) * Real.log (((j:ℝ)+1+1)/((j:ℝ)+1)) - 1 =
      Real.log (Stirling.stirlingSeq (j+1)) - Real.log (Stirling.stirlingSeq (j+1+1)) := by
  rw [Stirling.log_stirlingSeq_formula, Stirling.log_stirlingSeq_formula]
  have hn : (0:ℝ) < (j:ℝ) + 1 := by positivity
  have hA : Real.log ((j+1+1).factorial : ℝ) = Real.log ((j:ℝ)+1+1) + Real.log ((j+1).factorial : ℝ) := by
    rw [Nat.factorial_succ (j+1)]; push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [hA]
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_exp]
  ring

lemma part7 : L (-1) = 1 - Real.log (Real.sqrt (2 * Real.pi)) := by
  have hp := Real.pi_pos
  have hL : L (-1) = ∫ t in Ioi (0:ℝ), Real.exp (-(1 * t)) * phi t := by
    unfold L
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [part6 ht, one_mul]; rfl
  set R : ℕ → ℝ := fun J => ∫ t in Ioi (0:ℝ), Real.exp (-(((J:ℝ)+1) * t)) * phi t with hR
  have hkey : ∀ J : ℕ, L (-1) = Real.log (Stirling.stirlingSeq 1) -
      Real.log (Stirling.stirlingSeq (J+1)) + R J := by
    intro J
    have h1 : ∑ j ∈ Finset.range J,
        (∫ t in Ioi (0:ℝ), Real.exp (-(((j:ℝ)+1) * t)) * (1 - Real.exp (-t)) * phi t) =
        Real.log (Stirling.stirlingSeq 1) - Real.log (Stirling.stirlingSeq (J+1)) := by
      have : ∀ j ∈ Finset.range J,
          (∫ t in Ioi (0:ℝ), Real.exp (-(((j:ℝ)+1) * t)) * (1 - Real.exp (-t)) * phi t) =
          Real.log (Stirling.stirlingSeq (j+1)) - Real.log (Stirling.stirlingSeq (j+1+1)) := by
        intro j _
        rw [cN_value (by positivity), stir_diff]
      rw [Finset.sum_congr rfl this]
      exact Finset.sum_range_sub' (fun i => Real.log (Stirling.stirlingSeq (i+1))) J
    have h2 : ∑ j ∈ Finset.range J,
        (∫ t in Ioi (0:ℝ), Real.exp (-(((j:ℝ)+1) * t)) * (1 - Real.exp (-t)) * phi t) =
        ∫ t in Ioi (0:ℝ), (Real.exp (-(1 * t)) * phi t - Real.exp (-(((J:ℝ)+1) * t)) * phi t) := by
      rw [← integral_finsetSum _ (fun j _ => h_int (by positivity))]
      refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
      rw [sum_h, one_mul]; ring
    rw [integral_sub (e_int one_pos) (e_int (by positivity)), ← hL] at h2
    rw [hR]
    simp only
    linarith
  have hlim : Tendsto (fun J : ℕ => Real.log (Stirling.stirlingSeq 1) -
      Real.log (Stirling.stirlingSeq (J+1)) + R J) atTop
      (𝓝 (Real.log (Stirling.stirlingSeq 1) - Real.log (Real.sqrt Real.pi) + 0)) := by
    have hs : Tendsto (fun J : ℕ => Stirling.stirlingSeq (J+1)) atTop (𝓝 (Real.sqrt Real.pi)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
    have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    have hlog := ((Real.continuousAt_log hsq).tendsto).comp hs
    have hR0 : Tendsto R atTop (𝓝 0) := by
      have hc := (tendsto_const_div_atTop_nhds_zero_nat Cphi).comp (tendsto_add_atTop_nat 1)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun J => ?_) (fun J => ?_)
      · exact (R_bounds (a := (J:ℝ)+1) (by positivity)).1
      · have := (R_bounds (a := (J:ℝ)+1) (by positivity)).2
        simp only [Function.comp_apply]
        push_cast
        exact this
    exact (tendsto_const_nhds.sub hlog).add hR0
  have hconst : Tendsto (fun _ : ℕ => L (-1)) atTop (𝓝 (L (-1))) := tendsto_const_nhds
  have heq := tendsto_nhds_unique (hconst.congr (fun J => hkey J)) hlim
  rw [heq, add_zero, Stirling.stirlingSeq_one, Real.log_div (Real.exp_pos 1).ne'
    (Real.sqrt_pos.2 (by norm_num)).ne', Real.log_exp, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.log_mul (Real.sqrt_pos.2 (by norm_num)).ne' (Real.sqrt_pos.2 hp).ne']
  ring

end OMA.W3018


theorem OMA.solution : type_of% @OMA.S_mo_127968.main := by
  refine ⟨fun m hm k hk => OMA.W3018.part1 hm hk,
    fun m hm t ht ht2 => OMA.W3018.part2 hm ht ht2,
    fun m hm t ht => OMA.W3018.closed_summable hm ht.le,
    fun m hm => OMA.W3018.part4 hm,
    fun m hm => OMA.W3018.part5 hm,
    fun t ht => OMA.W3018.part6 ht,
    OMA.W3018.part7⟩
