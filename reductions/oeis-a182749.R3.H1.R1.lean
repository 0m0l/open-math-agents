import OMAReductions.R_oeis_a182749_R3

-- Credit: @qtyan0721
-- First Riesz mean of the von Mangoldt function. Unlike a pointwise PNT,
-- this smoothing has Mellin kernel 1 / (s (s+1)). The second difference
-- cancels affine terms, and higher prime powers are removed using R3.
-- The parameter d gives a prime window of width 2*d*x/log x.
-- The endpoint d=1 is this step; d=5/2 also works with a larger error.

namespace OMA.R_oeis_a182749_R3_H1_R1

open MeasureTheory

/-- Finite majorant version of the integrated explicit formula.
The factor 1 / |rho (rho+1)| is bounded by 1 / |Im rho|^2.
The finite set may depend on t, with both signs counted and multiplicity. -/
def H1 : Prop := ∀ t : ℝ, (2:ℝ)^626 ≤ t →
  ∃ S : Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ 2 ≤ |z.im|) ∧
    |(∫ u in (0:ℝ)..t, Chebyshev.psi u) - t^2/2| ≤
      4*t + t^2 * ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) *
        Real.exp (-(1-z.re)*Real.log t - 2*Real.log |z.im|)

/-- A classical zero-free region; e.g. Mossinghoff, Trudgian and Yang,
Explicit zero-free regions for the Riemann zeta-function (2024) give
the stronger constant 5.558691 in place of 5.6. -/
def H2 : Prop := ∀ z : ℂ, riemannZeta z = 0 → 2 ≤ |z.im| →
  1 ≤ (28/5) * (1-z.re) * Real.log |z.im|

/-- A single absolute moment of zero ordinates, stated via finite subsums. -/
def H3 : Prop := ∀ S : Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ 2 ≤ |z.im|) →
  (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) *
    Real.exp (-(5/4)*Real.log |z.im|)) ≤ 5

/-- A second difference of a primitive bounds the rise of a monotone function. -/
theorem secant_rise (f : ℝ → ℝ) (hf : Monotone f) (x h : ℝ) (hh : 0 ≤ h) :
    (∫ u in (0:ℝ)..(x+2*h), f u) + (∫ u in (0:ℝ)..x, f u) -
      2 * (∫ u in (0:ℝ)..(x+h), f u) ≤ h * (f (x+2*h) - f x) := by
  have left := intervalIntegral.integral_mono_on
    (μ := volume) (f := fun _ => f x) (g := f)
    (show x ≤ x+h by linarith) intervalIntegrable_const hf.intervalIntegrable
    (fun _ ht => hf ht.1)
  have right := intervalIntegral.integral_mono_on
    (μ := volume) (f := f) (g := fun _ => f (x+2*h))
    (show x+h ≤ x+2*h by linarith) hf.intervalIntegrable intervalIntegrable_const
    (fun _ ht => hf ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at left right
  have split (a b : ℝ) : (∫ u in (0:ℝ)..a, f u) + (∫ u in a..b, f u) =
      (∫ u in (0:ℝ)..b, f u) :=
    intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable
  linarith only [left, right, split x (x+h), split (x+h) (x+2*h)]

theorem start_log {x : ℝ} (hx : (2:ℝ)^626 ≤ x) : 400 ≤ Real.log x := by
  have he := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at he
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he, Real.log_two_gt_d9]

/-- Explicit slack for removing prime powers. -/
theorem sqrt_budget {x : ℝ} (hx : 0 < x) (hl : 400 ≤ Real.log x) :
    800 * (Real.log x)^2 < Real.sqrt x := by
  have ht := Real.pow_div_factorial_le_exp (Real.log x / 2) (by linarith) 5
  rw [Real.exp_half, Real.exp_log hx] at ht
  norm_num [Nat.factorial] at ht
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 400) hl 3
  have hpos : (0:ℝ) < (Real.log x)^2 := pow_pos (by linarith) _
  have hh := mul_le_mul_of_nonneg_right h3 hpos.le
  linarith only [ht, hh, hpos]

theorem power_cost {x h : ℝ} (hx : 1 ≤ x) (hl : 400 ≤ Real.log x)
    (hw : x / Real.log x ≤ h) (hy : x + 2*h ≤ 81/80 * x) :
    2 * Real.sqrt (x+2*h) * Real.log (x+2*h) < h / 100 := by
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hw
  have hs := sqrt_budget hx0 hl
  have h1 : Real.sqrt (x+2*h) ≤ 2 * Real.sqrt x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hx0.le]
    linarith
  have h2 : Real.log (x+2*h) ≤ 2 * Real.log x := by
    have ha := Real.log_le_log (by positivity : 0 < x+2*h) hy
    rw [Real.log_mul (by norm_num) hx0.ne'] at ha
    linarith only [ha, hl, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 81/80)]
  have h3 := mul_lt_mul_of_pos_left hs (Real.sqrt_pos.mpr hx0)
  rw [← sq, Real.sq_sqrt hx0.le] at h3
  calc
    _ ≤ 2 * (2 * Real.sqrt x) * (2 * Real.log x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        (Real.log_nonneg (by linarith)) (by positivity)
    _ < (x / Real.log x) / 100 := by
      rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ hl0]
      linarith only [h3]
    _ ≤ _ := by linarith only [hw]

theorem error_budget {x t d : ℝ} (hx : 0 < x) (hl : 400 ≤ Real.log x)
    (ht : x ≤ t) (htu : t ≤ 81/80*x) :
    (6/25) * (d * (t / Real.log t))^2 ≤ (247/1000) * (d * (x / Real.log x))^2 := by
  have hl0 : 0 < Real.log x := by linarith
  have ht0 := hx.trans_le ht
  have hlt := Real.log_le_log hx ht
  have hb : t / Real.log t ≤ 81/80 * (x / Real.log x) := calc
    _ ≤ t / Real.log x := div_le_div_of_nonneg_left ht0.le hl0 hlt
    _ ≤ _ := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right htu hl0.le
  have hl1 := hl0.trans_le hlt
  rw [mul_pow d, mul_pow d, mul_left_comm (6/25 : ℝ), mul_left_comm (247/1000 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg d)
  have hs := pow_le_pow_left₀ (by positivity) hb 2
  linarith only [hs, sq_nonneg (x / Real.log x)]

/-- Only the lower bound at the ends and the upper bound at the midpoint
are needed. The assumptions may start at x itself. -/
theorem prime_of_mean {x d : ℝ} (hx : 1 ≤ x) (hl : 400 ≤ Real.log x)
    (hd : 1 ≤ d) (hdu : d ≤ 5/2)
    (lo : ∀ t : ℝ, x ≤ t →
      t^2/2 - (6/25)*(d*(t/Real.log t))^2 ≤ ∫ u in (0:ℝ)..t, Chebyshev.psi u)
    (hi : ∀ t : ℝ, x ≤ t →
      (∫ u in (0:ℝ)..t, Chebyshev.psi u) ≤ t^2/2 + (6/25)*(d*(t/Real.log t))^2) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ) ≤ x * (1 + (2*d) / Real.log x) := by
  let h := d * (x / Real.log x)
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have hd0 : 0 < d := by linarith
  have hh : 0 < h := by unfold h; positivity
  have hw : x / Real.log x ≤ h := le_mul_of_one_le_left (by positivity) hd
  have hy : x + 2*h ≤ 81/80 * x := by
    have hh' : h ≤ x / 160 := by
      unfold h
      rw [← mul_div_assoc, div_le_div_iff₀ hl0 (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_right hdu hx0.le,
        mul_le_mul_of_nonneg_left hl hx0.le]
    linarith
  have ha : x ≤ x+h := by linarith
  have hb : x ≤ x+2*h := by linarith
  have er (t : ℝ) (ht : x ≤ t) (htu : t ≤ x+2*h) :
      (6/25)*(d*(t/Real.log t))^2 ≤ (247/1000)*h^2 :=
    error_budget hx0 hl ht (htu.trans hy)
  have rise : h / 100 < Chebyshev.psi (x+2*h) - Chebyshev.psi x := by
    apply (mul_lt_mul_iff_right₀ hh).mp
    have sec := secant_rise Chebyshev.psi Chebyshev.psi_mono x h hh.le
    linarith only [sec, lo x le_rfl, lo (x+2*h) hb, hi (x+h) ha,
      er x le_rfl hb, er (x+2*h) hb le_rfl, er (x+h) ha (by linarith), sq_pos_of_pos hh]
  rw [show x * (1 + 2*d / Real.log x) = x + 2*h by unfold h; ring]
  exact A182749.prime_in_interval_of_psi_increase hx hb ((power_cost hx hl hw hy).trans rise)

theorem exp_budget {L B a z M c : ℝ} (hB : 0 < B) (hL : B ≤ L) (ha : 4 ≤ a)
    (hz : 0 ≤ z) (hscale : a^2*L ≤ B*z^2)
    (hm : 0 ≤ M) (hc : M * B^2 ≤ c * Real.exp a) :
    M * L^2 * Real.exp (-z) ≤ c := by
  have ha0 : 0 < a := by linarith
  have haz : a ≤ z := by
    apply (pow_le_pow_iff_left₀ ha0.le hz (by decide : (2:ℕ) ≠ 0)).mp
    apply (mul_le_mul_iff_right₀ hB).mp
    linarith only [hscale, mul_le_mul_of_nonneg_left hL (sq_nonneg a)]
  have hrat : z/a ≤ Real.exp ((z-a)/4) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [div_le_iff₀ ha0]
    nlinarith only [mul_nonneg (sub_nonneg.mpr haz) (sub_nonneg.mpr ha)]
  have hsq : L ≤ B * (z/a)^2 := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [hscale]
  have he : (z/a)^4 ≤ Real.exp (z-a) := calc
    _ ≤ (Real.exp ((z-a)/4))^4 := pow_le_pow_left₀ (by positivity) hrat _
    _ = Real.exp ((4:ℕ) * ((z-a)/4)) := (Real.exp_nat_mul _ _).symm
    _ = _ := by norm_num; ring_nf
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_left
    ((show 0 ≤ M*B^2 by positivity).trans hc) (Real.exp_pos a)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos z)]
  calc
    _ ≤ M * (B * (z/a)^2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hB.le.trans hL) hsq _) hm
    _ = (M * B^2) * (z/a)^4 := by ring
    _ ≤ (c * Real.exp a) * Real.exp (z-a) :=
      mul_le_mul hc he (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add, add_sub_cancel]

theorem damping {L B a R u v M c : ℝ}
    (hB : 0 < B) (hL : B ≤ L) (ha : 4 ≤ a)
    (hr : 0 < R) (hRa : R*a^2 ≤ 3*B) (hu : 0 < u) (hv : 1 ≤ R*v*u)
    (hm : 0 ≤ M) (hc : M*B^2 ≤ c * Real.exp a) :
    M * L^2 * Real.exp (-v*L-2*u) ≤ c * Real.exp (-(5/4)*u) := by
  have hL0 := hB.trans_le hL
  have hv0 : 0 < v := by
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.le h) hu.le
    linarith only [hn, hv]
  let z := v*L + 3*u/4
  have hz : 0 ≤ z := by unfold z; positivity
  have hscale : a^2*L ≤ B*z^2 := by
    have h1 : 3 * L ≤ R*z^2 := by
      unfold z
      linarith only [mul_le_mul_of_nonneg_right hv hL0.le,
        mul_nonneg hr.le (sq_nonneg (v*L - 3*u/4))]
    apply (mul_le_mul_iff_right₀ hr).mp
    linarith only [mul_le_mul_of_nonneg_right hRa hL0.le, mul_le_mul_of_nonneg_left h1 hB.le]
  rw [show -v*L-2*u = -z + -(5/4)*u by unfold z; ring, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (exp_budget hB hL ha hz hscale hm hc) (Real.exp_pos _).le

theorem exp15 : (2.718:ℝ)^15 ≤ Real.exp 15 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (show (2.718:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 15
  rw [← Real.exp_nat_mul] at h
  simpa only [Nat.cast_ofNat, mul_one] using h

theorem num_core : (5:ℝ)*432^2 ≤ (239/1000) * Real.exp (76/5) := by
  have he : (6/5:ℝ) ≤ Real.exp (1/5) := by linarith [Real.add_one_le_exp (1/5)]
  rw [show (76/5:ℝ) = 15 + 1/5 by norm_num, Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul exp15 he (by norm_num) (by positivity))
    (by norm_num))
  norm_num

/-- The inequality is uniform over finite cutoffs. Splitting off 5/4 powers
leaves the exponent v*L + 3*u/4, whose square is at least 3*L/R. -/
theorem moment_transfer {S : Finset ℂ} {L B a R M c : ℝ}
    (hB : 0 < B) (hL : B ≤ L) (ha : 4 ≤ a)
    (hr : 0 < R) (hRa : R*a^2 ≤ 3*B)
    (hm : 0 < M) (hc : M*B^2 ≤ c * Real.exp a)
    (ht : ∀ z ∈ S, 2 ≤ |z.im|)
    (hf : ∀ z ∈ S, 1 ≤ R * (1-z.re) * Real.log |z.im|)
    (hs : (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) *
        Real.exp (-(5/4)*Real.log |z.im|)) ≤ M) :
    L^2 * (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) *
        Real.exp (-(1-z.re)*L - 2*Real.log |z.im|)) ≤ c := by
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_left
    ((show 0 ≤ M*B^2 by positivity).trans hc) (Real.exp_pos a)
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    _ ≤ c * ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) *
        Real.exp (-(5/4)*Real.log |z.im|) := by
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z hz
      have hu : 0 < Real.log |z.im| := Real.log_pos (by linarith only [ht z hz])
      have hh := damping hB hL ha hr hRa hu (hf z hz) hm.le hc
      rw [mul_left_comm (M*L^2), mul_left_comm c]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ c*M := mul_le_mul_of_nonneg_left hs hc0
    _ = _ := mul_comm _ _

theorem absorb_linear {x I Z c : ℝ} (hx : 0 < x) (hl : 400 ≤ Real.log x)
    (he : |I - x^2/2| ≤ 4*x + x^2*Z) (hz : (Real.log x)^2 * Z ≤ c) :
    |I - x^2/2| ≤ (c+1/1000)*(x/Real.log x)^2 := by
  have hl0 : 0 < Real.log x := by linarith
  have hs := sqrt_budget hx hl
  have hk : 4000 * (Real.log x)^2 ≤ x := by
    have hb : 5 ≤ Real.sqrt x := by nlinarith only [hs, hl]
    have ha := mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg x)
    rw [← sq, Real.sq_sqrt hx.le] at ha
    linarith only [hs, ha]
  apply he.trans
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hk hx.le,
    mul_le_mul_of_nonneg_left hz (sq_nonneg x)]

theorem mean_bound (h1 : H1) (h2 : H2) (h3 : H3) (x : ℝ) (hx : (2:ℝ)^626 ≤ x) :
    |(∫ u in (0:ℝ)..x, Chebyshev.psi u) - x^2/2| ≤
      (6/25)*(x/Real.log x)^2 := by
  obtain ⟨S,hS,he⟩ := h1 x hx
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hl : 432 ≤ Real.log x := by
    have ht := Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at ht
    norm_num only [Nat.cast_ofNat] at ht
    linarith only [ht, Real.log_two_gt_d9]
  have hz := moment_transfer (S := S) (R := 28/5) (by norm_num : (0:ℝ)<432) hl
    (by norm_num : (4:ℝ) ≤ 76/5) (by norm_num) (by norm_num) (by norm_num) num_core
    (fun z hz => (hS z hz).2) (fun z hz => h2 z (hS z hz).1 (hS z hz).2) (h3 S hS)
  have hh := absorb_linear hx0 (by linarith only [hl]) he hz
  rwa [show (239/1000:ℝ)+1/1000 = 6/25 by norm_num] at hh

theorem main : H1 → H2 → H3 → OMA.R_oeis_a182749_R3.H1 := by
  intro h1 h2 h3 x hx hlog
  have hx1 : 1 ≤ x := le_trans (one_le_pow₀ (by norm_num)) hx
  have h := prime_of_mean (d := 1) hx1 (start_log hx) le_rfl (by norm_num)
    (fun t ht => by
      rw [one_mul]
      linarith only [(abs_le.mp (mean_bound h1 h2 h3 t (hx.trans ht))).1])
    (fun t ht => by
      rw [one_mul]
      linarith only [(abs_le.mp (mean_bound h1 h2 h3 t (hx.trans ht))).2])
  simpa only [mul_one] using h

end OMA.R_oeis_a182749_R3_H1_R1
