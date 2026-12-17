import OMAStatements.S_mo_163709
import Mathlib

open Filter MeasureTheory
open scoped Topology Real

namespace OMA.Aux_mo163709

open OMA.S_mo_163709

lemma phi_nonneg (t : ℝ) : 0 ≤ Real.exp t - 1 - t := by
  have := Real.add_one_le_exp t; linarith

lemma phi_lower1 (t : ℝ) (ht : |t| ≤ 2) : t^2/4 ≤ Real.exp t - 1 - t := by
  rcases le_or_gt 0 t with h | h
  · have := Real.quadratic_le_exp_of_nonneg h
    nlinarith [sq_nonneg t]
  · have h2 : -2 ≤ t := by have := neg_abs_le t; linarith
    have h1 : 0 ≤ 1 + t/2 := by linarith
    have h3 : 1 + t/2 ≤ Real.exp (t/2) := by have := Real.add_one_le_exp (t/2); linarith
    have h4 : Real.exp t = Real.exp (t/2) * Real.exp (t/2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 : (1+t/2)*(1+t/2) ≤ Real.exp (t/2) * Real.exp (t/2) :=
      mul_le_mul h3 h3 h1 (le_trans h1 h3)
    nlinarith

lemma phi_lower2 (t : ℝ) (ht : 2 ≤ |t|) : |t|/2 ≤ Real.exp t - 1 - t := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h] at ht ⊢
    have := Real.quadratic_le_exp_of_nonneg h
    nlinarith
  · rw [abs_of_neg h] at ht ⊢
    have := Real.exp_pos t
    linarith

lemma phi_cubic (t : ℝ) (ht : |t| ≤ 1) :
    |Real.exp t - 1 - t - t^2/2| ≤ |t|^3 := by
  have h := Real.exp_bound ht (n := 3) (by norm_num)
  have e : ∑ m ∈ Finset.range 3, t^m / (m.factorial:ℝ) = 1 + t + t^2/2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [e] at h
  have hc : ((Nat.succ 3 : ℕ):ℝ) / ((Nat.factorial 3 : ℕ) * (3:ℕ)) ≤ 1 := by
    norm_num [Nat.factorial]
  have h0 : 0 ≤ |t|^3 := by positivity
  calc |Real.exp t - 1 - t - t^2/2| = |Real.exp t - (1 + t + t^2/2)| := by
        congr 1; ring
    _ ≤ |t|^3 * (((Nat.succ 3 : ℕ):ℝ) / ((Nat.factorial 3 : ℕ) * (3:ℕ))) := h
    _ ≤ |t|^3 := mul_le_of_le_one_right h0 hc

noncomputable def Bf (c y : ℝ) : ℝ := Real.exp y + Real.exp (-c*y)/c - 1 - 1/c

lemma Bf_eq {c : ℝ} (hc : 0 < c) (y : ℝ) :
    Bf c y = (Real.exp y - 1 - y) + (Real.exp (-c*y) - 1 - (-c*y))/c := by
  unfold Bf; field_simp; ring

lemma Bf_ge {c : ℝ} (hc : 0 < c) (y : ℝ) : Real.exp y - 1 - y ≤ Bf c y := by
  rw [Bf_eq hc]
  have := div_nonneg (phi_nonneg (-c*y)) hc.le
  linarith

lemma Bf_approx {c : ℝ} (hc : 0 < c) (y : ℝ) (hy : |y| ≤ 1) (hcy : |c*y| ≤ 1) :
    |Bf c y - (1+c)/2*y^2| ≤ (1+c^2)*|y|^3 := by
  have h1 := phi_cubic y hy
  have h2 := phi_cubic (-c*y) (by rw [neg_mul, abs_neg]; exact hcy)
  have key : Bf c y - (1+c)/2*y^2 = (Real.exp y - 1 - y - y^2/2)
      + (Real.exp (-c*y) - 1 - (-c*y) - (-c*y)^2/2)/c := by
    unfold Bf; field_simp; ring
  rw [key]
  have h3 : |(Real.exp (-c*y) - 1 - (-c*y) - (-c*y)^2/2)/c| ≤ c^2*|y|^3 := by
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    calc _ ≤ |-c*y|^3 := h2
      _ = c^2*|y|^3*c := by rw [abs_mul, abs_neg, abs_of_pos hc]; ring
  calc _ ≤ |Real.exp y - 1 - y - y^2/2| + |(Real.exp (-c*y) - 1 - (-c*y) - (-c*y)^2/2)/c| :=
        abs_add_le _ _
    _ ≤ |y|^3 + c^2*|y|^3 := add_le_add h1 h3
    _ = (1+c^2)*|y|^3 := by ring

lemma tendsto_NB {c : ℝ} (hc : 0 < c) (u : ℝ) :
    Tendsto (fun N : ℝ => N * Bf c (u/Real.sqrt N)) atTop (𝓝 ((1+c)/2*u^2)) := by
  have hlim : Tendsto (fun N : ℝ => (1+c^2)*|u|^3/Real.sqrt N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h0 : Tendsto (fun N : ℝ => N * Bf c (u/Real.sqrt N) - (1+c)/2*u^2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    have hev := (tendsto_atTop.1 Real.tendsto_sqrt_atTop (|u| *(1+c)+1)).and
      (eventually_ge_atTop (1:ℝ))
    filter_upwards [hev] with N ⟨hr, hN1⟩
    have hu0 : 0 ≤ |u| *(1+c) := by positivity
    have hr0 : 0 < Real.sqrt N := by linarith
    have hNr : N = (Real.sqrt N)^2 := (Real.sq_sqrt (by linarith)).symm
    generalize Real.sqrt N = r at hr hr0 hNr ⊢
    obtain ⟨y, hy⟩ : ∃ y, u/r = y := ⟨_, rfl⟩
    rw [hy]
    have hu : u = y*r := by rw [← hy]; field_simp
    have hyabs : |y| = |u|/r := by rw [← hy, abs_div, abs_of_pos hr0]
    have hyle : |y| *(1+c) ≤ 1 := by
      rw [hyabs, div_mul_eq_mul_div, div_le_one hr0]; linarith
    have hy0 := abs_nonneg y
    have hy1 : |y| ≤ 1 := by nlinarith
    have hcy1 : |c*y| ≤ 1 := by rw [abs_mul, abs_of_pos hc]; nlinarith
    have e : N*Bf c y - (1+c)/2*u^2 = r^2*(Bf c y - (1+c)/2*y^2) := by
      rw [hNr, hu]; ring
    rw [Real.norm_eq_abs, e, abs_mul, abs_of_nonneg (sq_nonneg r)]
    calc r^2*|Bf c y - (1+c)/2*y^2| ≤ r^2*((1+c^2)*|y|^3) :=
          mul_le_mul_of_nonneg_left (Bf_approx hc y hy1 hcy1) (sq_nonneg r)
      _ = (1+c^2)*|u|^3/r := by rw [hu, abs_mul, abs_of_pos hr0]; field_simp
  have := h0.add_const ((1+c)/2*u^2)
  simpa using this

lemma exp_neg_abs_le (u : ℝ) : Real.exp (-|u|) ≤ 2 * (1 + u^2)⁻¹ := by
  have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg u)
  have h2 : (1+u^2)/2 ≤ Real.exp |u| := by nlinarith [sq_abs u, abs_nonneg u]
  calc Real.exp (-|u|) = (Real.exp |u|)⁻¹ := Real.exp_neg _
    _ ≤ ((1+u^2)/2)⁻¹ := inv_anti₀ (by positivity) h2
    _ = 2 * (1+u^2)⁻¹ := by rw [inv_div, div_eq_mul_inv]

lemma dom {A c : ℝ} (hA : 0 < A) (hc : 0 < c) (d r u : ℝ) (hr1 : 1 ≤ r)
    (hr2 : 2*(1+|d|)/A ≤ r) :
    Real.exp (d*(u/r) - A*(r^2*Bf c (u/r))) ≤
      Real.exp (2*|d|) * Real.exp (-(A/4)*u^2) + 2*(1+u^2)⁻¹ := by
  have hr0 : 0 < r := by linarith
  obtain ⟨y, hy⟩ : ∃ y, u/r = y := ⟨_, rfl⟩
  rw [hy]
  have hu : u = y*r := by rw [← hy]; field_simp
  have hdy : d*y ≤ |d| *|y| := (le_abs_self _).trans (abs_mul d y).le
  have hAr : 1+|d| ≤ A*r/2 := by
    have := (div_le_iff₀ hA).1 hr2; linarith
  have hB := Bf_ge hc y
  have hpos : 0 < 2*(1+u^2)⁻¹ := by positivity
  rcases le_or_gt |y| 2 with h | h
  · have h1 := phi_lower1 y h
    have hB2 : y^2/4 ≤ Bf c y := h1.trans hB
    have e1 : r^2*(y^2/4) = u^2/4 := by rw [hu]; ring
    have h3 : u^2/4 ≤ r^2*Bf c y := by
      rw [← e1]; exact mul_le_mul_of_nonneg_left hB2 (sq_nonneg r)
    have h4 : d*y ≤ 2*|d| := by nlinarith [abs_nonneg d, abs_nonneg y]
    have h5 := mul_le_mul_of_nonneg_left h3 hA.le
    calc Real.exp (d*y - A*(r^2*Bf c y)) ≤ Real.exp (2*|d| + -(A/4)*u^2) := by
          apply Real.exp_le_exp.2; nlinarith
      _ = Real.exp (2*|d|) * Real.exp (-(A/4)*u^2) := Real.exp_add _ _
      _ ≤ _ := by linarith
  · have h1 := phi_lower2 y h.le
    have hB2 : |y|/2 ≤ Bf c y := h1.trans hB
    have h3 : r^2*(|y|/2) ≤ r^2*Bf c y := mul_le_mul_of_nonneg_left hB2 (sq_nonneg r)
    have h5 := mul_le_mul_of_nonneg_left h3 hA.le
    have h6 : |d| + r ≤ A*r^2/2 := by
      nlinarith [mul_le_mul_of_nonneg_left hAr hr0.le, abs_nonneg d,
        mul_nonneg (sub_nonneg.2 hr1) (abs_nonneg d)]
    have h7 : |y| *(|d| + r) ≤ |y| *(A*r^2/2) := mul_le_mul_of_nonneg_left h6 (abs_nonneg y)
    have hua : |u| = |y| *r := by rw [hu, abs_mul, abs_of_pos hr0]
    have hex : d*y - A*(r^2*Bf c y) ≤ -|u| := by
      rw [hua]; nlinarith
    calc Real.exp (d*y - A*(r^2*Bf c y)) ≤ Real.exp (-|u|) := Real.exp_le_exp.2 hex
      _ ≤ 2*(1+u^2)⁻¹ := exp_neg_abs_le u
      _ ≤ _ := by have := Real.exp_pos (2*|d|); have := Real.exp_pos (-(A/4)*u^2); nlinarith [mul_pos ‹0 < Real.exp (2*|d|)› ‹0 < Real.exp (-(A/4)*u^2)›]

lemma tendsto_int {A c : ℝ} (hA : 0 < A) (hc : 0 < c) (d : ℝ) :
    Tendsto (fun N : ℝ => ∫ u : ℝ, Real.exp (d*(u/Real.sqrt N) - A*(N*Bf c (u/Real.sqrt N))))
      atTop (𝓝 (∫ u : ℝ, Real.exp (-(A*(1+c)/2)*u^2))) := by
  have hGint : Integrable (fun u : ℝ => Real.exp (2*|d|) * Real.exp (-(A/4)*u^2)
      + 2*(1+u^2)⁻¹) := by
    refine Integrable.add ?_ ?_
    · exact (integrable_exp_neg_mul_sq (by positivity : 0 < A/4)).const_mul _
    · exact integrable_inv_one_add_sq.const_mul 2
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hGint ?_
  · refine Eventually.of_forall (fun N => ?_)
    refine Continuous.aestronglyMeasurable ?_
    unfold Bf; fun_prop
  · have hR : 0 < max 1 (2*(1+|d|)/A) := lt_of_lt_of_le one_pos (le_max_left _ _)
    filter_upwards [eventually_ge_atTop ((max 1 (2*(1+|d|)/A))^2)] with N hN
    refine ae_of_all _ (fun u => ?_)
    have hN0 : 0 ≤ N := le_trans (by positivity) hN
    have hr : max 1 (2*(1+|d|)/A) ≤ Real.sqrt N := (Real.le_sqrt' hR).2 hN
    have := dom hA hc d (Real.sqrt N) u (le_trans (le_max_left _ _) hr)
      (le_trans (le_max_right _ _) hr)
    rw [Real.sq_sqrt hN0] at this
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact this
  · refine ae_of_all _ (fun u => ?_)
    have h1 : Tendsto (fun N : ℝ => u/Real.sqrt N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have h2 := (h1.const_mul d).sub ((tendsto_NB hc u).const_mul A)
    have h3 := (Real.continuous_exp.tendsto _).comp h2
    have e : Real.exp (-(A*(1+c)/2)*u^2) = Real.exp (d*0 - A*((1+c)/2*u^2)) := by
      congr 1; ring
    rw [e]; exact h3


lemma quad_lb {A c t : ℝ} (hA : 0 < A) (hc : 0 < c) (ht : 1 ≤ t) (x : ℝ) :
    A * min 1 c * x^2 / 2 ≤ A*(t*Real.exp x + Real.exp (-c*x)/c) := by
  have hm1 : min 1 c ≤ 1 := min_le_left _ _
  have hm2 : min 1 c ≤ c := min_le_right _ _
  have hm0 : 0 < min 1 c := lt_min one_pos hc
  have e1 := Real.exp_pos x
  have e2 : 0 < Real.exp (-c*x) / c := by positivity
  rcases le_or_gt 0 x with h | h
  · have q := Real.quadratic_le_exp_of_nonneg h
    have h3 : min 1 c * x^2/2 ≤ t*Real.exp x := by
      have : Real.exp x ≤ t * Real.exp x := by nlinarith
      nlinarith [sq_nonneg x]
    have := mul_le_mul_of_nonneg_left h3 hA.le
    nlinarith
  · have q := Real.quadratic_le_exp_of_nonneg (by nlinarith : 0 ≤ -c*x)
    have h1 : c*x^2/2 ≤ Real.exp (-c*x)/c := by
      rw [le_div_iff₀ hc]; nlinarith [sq_nonneg x]
    have h2 : min 1 c * x^2/2 ≤ Real.exp (-c*x)/c := by
      nlinarith [sq_nonneg x]
    have h4 := mul_le_mul_of_nonneg_left h2 hA.le
    have h5 : 0 < A * (t*Real.exp x) := by positivity
    nlinarith

lemma integrable_moment {A c d t : ℝ} (hA : 0 < A) (hc : 0 < c) (ht : 1 ≤ t) :
    Integrable (momentFn A c d t) := by
  obtain ⟨b, hb⟩ : ∃ b, b = A * min 1 c / 2 := ⟨_, rfl⟩
  have hm0 : 0 < min 1 c := lt_min one_pos hc
  have hb0 : 0 < b := by rw [hb]; positivity
  have hint : Integrable (fun x : ℝ => Real.exp (d^2/(2*b)) * Real.exp (-(b/2)*x^2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  refine hint.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun x => ?_)
  · unfold momentFn; fun_prop
  · unfold momentFn
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h := quad_lb hA hc ht x
    have hbx : A * min 1 c * x^2 / 2 = b * x^2 := by rw [hb]; ring
    have h2 : d*x ≤ b*x^2/2 + d^2/(2*b) := by
      rw [← sub_nonneg]
      have : b*x^2/2 + d^2/(2*b) - d*x = (b*x-d)^2/(2*b) := by field_simp; ring
      rw [this]; positivity
    linarith

lemma moment_mono {A c d : ℝ} (hA : 0 < A) {t : ℝ} (ht : 1 ≤ t) (x : ℝ) :
    momentFn A c d t x ≤ momentFn A c d 1 x := by
  unfold momentFn; apply Real.exp_le_exp.2
  have h := mul_nonneg hA.le (mul_nonneg (sub_nonneg.2 ht) (Real.exp_pos x).le)
  nlinarith

lemma moment_succ (A c d : ℝ) (m : ℕ) (x : ℝ) :
    momentFn A c d ((m+1:ℕ):ℝ) x = momentFn A c d 1 x * (kernel A x)^m := by
  unfold momentFn kernel
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; push_cast; ring

lemma hasSum_gen {μ A c d : ℝ} (hA : 0 < A) (hc : 0 < c) (z : ℝ) (hz : |μ*z| < 1) :
    HasSum (fun n : ℕ => coeff μ A c d n * z^n) (generating μ A c d z) := by
  obtain ⟨r, hr⟩ : ∃ r, r = μ*z := ⟨_, rfl⟩
  rw [← hr] at hz
  let F : ℕ → ℝ → ℝ := fun n x => if n = 0 then 0 else r^n * momentFn A c d n x
  have hn1 : ∀ n : ℕ, n ≠ 0 → (1:ℝ) ≤ (n:ℝ) := fun n hn => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hint : ∀ n, Integrable (F n) := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · simp only [F, if_neg hn]
      exact (integrable_moment hA hc (hn1 n hn)).const_mul _
  have hM := integrable_moment (d := d) hA hc (le_refl (1:ℝ))
  have hbound : ∀ n : ℕ, ∫ x, ‖F n x‖ ≤ |r|^n * ∫ x, momentFn A c d 1 x := by
    intro n
    by_cases hn : n = 0
    · simp only [F, if_pos hn, norm_zero, integral_zero]
      refine mul_nonneg (by positivity) (integral_nonneg ?_)
      intro x
      show (0:ℝ) ≤ momentFn A c d 1 x
      exact (Real.exp_pos _).le
    · rw [← integral_const_mul]
      refine integral_mono (hint n).norm (hM.const_mul _) (fun x => ?_)
      simp only [F, if_neg hn]
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (show 0 < momentFn A c d n x from Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (moment_mono hA (hn1 n hn) x) (by positivity)
  have hsum : Summable fun n => ∫ x, ‖F n x‖ :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) hbound
      ((summable_geometric_of_lt_one (abs_nonneg r) hz).mul_right _)
  have H := hasSum_integral_of_summable_integral_norm hint hsum
  have hfun : (fun n : ℕ => ∫ a, F n a) = fun n => coeff μ A c d n * z^n := by
    funext n
    by_cases hn : n = 0
    · simp [F, hn, coeff]
    · simp only [F, if_neg hn]
      rw [integral_const_mul]
      simp only [coeff, moment, if_neg hn, hr, mul_pow]
      ring
  have hgen : ∫ a, ∑' i, F i a = generating μ A c d z := by
    unfold generating
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    have hk0 : 0 < kernel A x := Real.exp_pos _
    have hk1 : kernel A x ≤ 1 := by
      unfold kernel
      rw [Real.exp_le_one_iff]
      have := Real.exp_pos x
      nlinarith
    have hrk : |r * kernel A x| < 1 := by
      rw [abs_mul, abs_of_pos hk0]
      calc |r| * kernel A x ≤ |r| * 1 := mul_le_mul_of_nonneg_left hk1 (abs_nonneg r)
        _ < 1 := by linarith
    have hg := (hasSum_geometric_of_abs_lt_one hrk).mul_left (momentFn A c d 1 x * r)
    have hg' : HasSum (fun m : ℕ => F (m+1) x) (momentFn A c d 1 x * r * (1 - r * kernel A x)⁻¹) := by
      have hfm : (fun m : ℕ => F (m+1) x) =
          fun m : ℕ => momentFn A c d 1 x * r * (r * kernel A x)^m := by
        funext m
        simp only [F, Nat.succ_ne_zero, if_false]
        have := moment_succ A c d m x
        rw [this, mul_pow, pow_succ]
        ring
      rw [hfm]; exact hg
    have h0 : F 0 x = 0 := by simp [F]
    have := (hasSum_nat_add_iff (f := fun n => F n x) 1).1 hg'
    simp only [Finset.sum_range_one, h0, add_zero] at this
    rw [this.tsum_eq, hr, div_eq_mul_inv]
  rw [hfun, hgen] at H
  exact H

lemma coeff_pos {μ A c d : ℝ} (hA : 0 < A) (hc : 0 < c) (hμ : 0 < μ) (n : ℕ) (hn : 0 < n) :
    0 < coeff μ A c d n := by
  unfold coeff
  rw [if_neg hn.ne']
  refine mul_pos (pow_pos hμ n) ?_
  unfold moment
  have hi := integrable_moment (A := A) (c := c) (d := d) hA hc
    (by exact_mod_cast hn : (1:ℝ) ≤ (n:ℝ))
  rw [integral_pos_iff_support_of_nonneg (f := momentFn A c d n)
    (fun x => (Real.exp_pos _).le) hi]
  have : Function.support (momentFn A c d n) = Set.univ := by
    ext x; simp [Function.mem_support, momentFn, (Real.exp_pos _).ne']
  simp [this]

lemma moment_eq {A c : ℝ} (hc : 0 < c) (d n N x0 : ℝ) (hN : 0 < N)
    (h1 : n * Real.exp x0 = N) (h2 : Real.exp (-c*x0) = N) :
    ∫ x, momentFn A c d n x = Real.exp (d*x0) * Real.exp (-A*N*(1+1/c)) *
      ((Real.sqrt N)⁻¹ * ∫ u : ℝ, Real.exp (d*(u/Real.sqrt N) - A*(N*Bf c (u/Real.sqrt N)))) := by
  have hpt : ∀ y, momentFn A c d n (x0+y) = Real.exp (d*x0) * Real.exp (-A*N*(1+1/c)) *
      Real.exp (d*y - A*(N*Bf c y)) := by
    intro y
    unfold momentFn Bf
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have e1 : Real.exp (x0+y) = Real.exp x0 * Real.exp y := Real.exp_add _ _
    have e2 : Real.exp (-c*(x0+y)) = Real.exp (-c*x0) * Real.exp (-c*y) := by
      rw [mul_add, Real.exp_add]
    rw [e1, e2, h2]
    linear_combination (-A*Real.exp y)*h1
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  calc ∫ x, momentFn A c d n x = ∫ y, momentFn A c d n (x0+y) :=
        (integral_add_left_eq_self (momentFn A c d n) x0).symm
    _ = ∫ y, Real.exp (d*x0) * Real.exp (-A*N*(1+1/c)) *
          Real.exp (d*y - A*(N*Bf c y)) := by
        congr 1; funext y; exact hpt y
    _ = Real.exp (d*x0) * Real.exp (-A*N*(1+1/c)) *
          ∫ y, Real.exp (d*y - A*(N*Bf c y)) := integral_const_mul _ _
    _ = _ := by
        congr 1
        have := Measure.integral_comp_div (fun y => Real.exp (d*y - A*(N*Bf c y))) (Real.sqrt N)
        simp only [abs_of_pos hs, smul_eq_mul] at this
        rw [this]; field_simp

lemma ratio {μ ρ σ g A c d : ℝ} (hμ : 0 < μ) (hρ0 : 0 < ρ) (hc : 0 < c)
    (hcσ : c*(1-σ) = σ) (hAc : A*(1+1/c) = -Real.log ρ) (hd : d = -(c+1)*(g+σ/2))
    (n : ℕ) (hn : 1 ≤ n) :
    coeff μ A c d n / (μ^n*((n:ℝ)^g*ρ^((n:ℝ)^σ))) =
      ∫ u : ℝ, Real.exp (d*(u/Real.sqrt ((n:ℝ)^σ)) -
        A*(((n:ℝ)^σ)*Bf c (u/Real.sqrt ((n:ℝ)^σ)))) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨N, hNdef⟩ : ∃ N, N = (n:ℝ)^σ := ⟨_, rfl⟩
  rw [← hNdef]
  have hNpos : 0 < N := by rw [hNdef]; exact Real.rpow_pos_of_pos hn0 σ
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = -(1-σ)*Real.log n := ⟨_, rfl⟩
  have hN_exp : N = Real.exp (σ*Real.log n) := by
    rw [hNdef, Real.rpow_def_of_pos hn0]; congr 1; ring
  have h1 : (n:ℝ)*Real.exp x0 = N := by
    have : Real.exp x0 = (n:ℝ)^(-(1-σ)) := by
      rw [Real.rpow_def_of_pos hn0, hx0]; congr 1; ring
    rw [this, hNdef]
    calc (n:ℝ) * (n:ℝ)^(-(1-σ)) = (n:ℝ)^((1:ℝ) + -(1-σ)) := by
          rw [Real.rpow_add hn0, Real.rpow_one]
      _ = _ := by congr 1; ring
  have h2 : Real.exp (-c*x0) = N := by
    rw [hN_exp]; congr 1; rw [hx0]; linear_combination (Real.log n)*hcσ
  have hmom := moment_eq hc d (n:ℝ) N x0 hNpos h1 h2 (A := A)
  have hsq : Real.sqrt N = Real.exp (σ/2*Real.log n) := by
    have : N = (Real.exp (σ/2*Real.log n))^2 := by
      rw [hN_exp, sq, ← Real.exp_add]; congr 1; ring
    rw [this, Real.sqrt_sq (Real.exp_pos _).le]
  have hdx : Real.exp (d*x0) = (n:ℝ)^g * Real.sqrt N := by
    rw [hsq, Real.rpow_def_of_pos hn0, ← Real.exp_add]; congr 1
    rw [hd, hx0]
    linear_combination ((g+σ/2)*Real.log n) * hcσ
  have hρ : Real.exp (-A*N*(1+1/c)) = ρ^N := by
    rw [Real.rpow_def_of_pos hρ0]; congr 1
    linear_combination (-N)*hAc
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hg : 0 < (n:ℝ)^g := Real.rpow_pos_of_pos hn0 g
  have hρN : 0 < ρ^N := Real.rpow_pos_of_pos hρ0 N
  unfold coeff
  rw [if_neg (by omega)]
  unfold moment
  rw [hmom, hdx, hρ]
  have hμn : 0 < μ^n := pow_pos hμ n
  field_simp

lemma asymp {μ ρ σ g A c d : ℝ} (hμ : 0 < μ) (hρ0 : 0 < ρ) (hσ0 : 0 < σ)
    (hA : 0 < A) (hc : 0 < c)
    (hcσ : c*(1-σ) = σ) (hAc : A*(1+1/c) = -Real.log ρ) (hd : d = -(c+1)*(g+σ/2)) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun n : ℕ => coeff μ A c d n /
      (μ^n * ((n : ℝ)^g * ρ^((n : ℝ)^σ)))) atTop (𝓝 C) := by
  refine ⟨∫ u : ℝ, Real.exp (-(A*(1+c)/2)*u^2), ?_, ?_⟩
  · rw [integral_gaussian]
    exact Real.sqrt_pos.2 (by positivity)
  · have hNt : Tendsto (fun n : ℕ => (n:ℝ)^σ) atTop atTop :=
      (tendsto_rpow_atTop hσ0).comp tendsto_natCast_atTop_atTop
    have hT := (tendsto_int hA hc d).comp hNt
    refine hT.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (ratio hμ hρ0 hc hcσ hAc hd n hn).symm

end OMA.Aux_mo163709

open OMA.S_mo_163709 OMA.Aux_mo163709 in
theorem OMA.solution : type_of% @OMA.S_mo_163709.main := by
  intro μ ρ σ hμ hρ0 hρ1 hσ0 hσ1 g
  intro c A d
  have hc : 0 < c := div_pos hσ0 (by linarith)
  have hlog : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hA : 0 < A := mul_pos (neg_pos.2 hlog) hσ0
  have hcσ : c*(1-σ) = σ := by
    have : (1-σ) ≠ 0 := by linarith
    show σ/(1-σ)*(1-σ) = σ
    field_simp
  have hAc : A*(1+1/c) = -Real.log ρ := by
    have : (1-σ) ≠ 0 := by linarith
    show (-Real.log ρ)*σ*(1+1/(σ/(1-σ))) = -Real.log ρ
    field_simp
    ring
  refine ⟨fun z hz => hasSum_gen hA hc z hz, fun n hn => coeff_pos hA hc hμ n hn, ?_⟩
  exact asymp hμ hρ0 hσ0 hA hc hcσ hAc rfl
