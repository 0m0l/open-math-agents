import OMAStatements.S_oeis_a276517

/-!
# A276517. Nonvanishing after degree 7169.

The analytic part uses Poisson summation and the 84 major arcs. The finite
part uses nine blocks, logarithmic derivatives and an exact two-adic check.
The values generated with Mathlib eval% are untrusted candidates. Each needed
property is established separately by the kernel.
-/
noncomputable section

/-! Formal coefficient and modular-computation bridges for A276517.
The imported statement is used only for its definition of c. -/

namespace A276517

open PowerSeries
open OMA.S_oeis_a276517

/-- Partial square product from r=1 through m. -/
def partialSeries (m : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.Icc 1 m, (1 - X ^ (k ^ 2) : PowerSeries ℤ)

@[simp] lemma partialSeries_zero : partialSeries 0 = 1 := by
  simp [partialSeries]

lemma partialSeries_succ (m : ℕ) :
    partialSeries (m+1) = partialSeries m * (1 - X ^ ((m+1)^2)) :=
  Finset.prod_Icc_succ_top (by omega : 1 ≤ m+1) _

lemma coeff_succ (m j : ℕ) :
    coeff j (partialSeries (m+1)) =
      coeff j (partialSeries m) -
      if (m+1)^2 ≤ j then coeff (j-(m+1)^2) (partialSeries m) else 0 := by
  rw [partialSeries_succ, mul_sub, mul_one, map_sub, coeff_mul_X_pow']

lemma stable {n m r : ℕ} (hm : n < (m+1)^2) (hr : m ≤ r) :
    coeff n (partialSeries r) = coeff n (partialSeries m) := by
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    have h : n < (r+1)^2 := hm.trans_le (Nat.pow_le_pow_left (Nat.succ_le_succ hr) 2)
    rw [coeff_succ, if_neg (not_le.mpr h), sub_zero, ih]

theorem coefficient_stable {n m : ℕ} (hm : n < (m+1)^2) :
    coeff n (partialSeries m) = c n := by
  have hn : n < (n+1)^2 := by nlinarith
  exact (stable hm (le_max_left m n)).symm.trans (stable hn (le_max_right m n))

/-- Array after m square factors, computed in the same residue ring as Finite.cpp.
The guarded subtraction is essential when j is smaller than the new square. -/
def dp : ℕ → ℕ → ZMod (2^32)
  | 0, j => if j = 0 then 1 else 0
  | m+1, j =>
      dp m j - if (m+1)^2 ≤ j then dp m (j-(m+1)^2) else 0

theorem dp_eq (m j : ℕ) :
    dp m j = ((coeff j (partialSeries m) : ℤ) : ZMod (2^32)) := by
  induction m generalizing j with
  | zero => simp [dp, coeff_one]
  | succ m ih =>
    rw [dp, coeff_succ, ih, Int.cast_sub]
    split <;> simp [ih]

theorem finite_array_correct {n : ℕ} (h : n ≤ 36000000) :
    dp 6000 n = (c n : ZMod (2^32)) := by
  rw [dp_eq, coefficient_stable (by omega : n < (6000+1)^2)]

theorem finite_nonzero {n : ℕ} (h : n ≤ 36000000) (hd : dp 6000 n ≠ 0) :
    c n ≠ 0 := by
  intro hz
  exact hd (by rw [finite_array_correct h, hz, Int.cast_zero])

end A276517

/-! The eight dominant phases cannot cancel for any coefficient index. -/

namespace A276517

/-- The nonzero nonsquares modulo 17. -/
def ns : Finset ℕ := {3, 5, 6, 7, 10, 11, 12, 14}

theorem ns_exact : ∀ a : Fin 17, a.val ∈ ns ↔
    ¬ ∃ b : Fin 17, b.val ^ 2 % 17 = a.val := by
  unfold ns
  decide

def period (z : ℂ) := ∑ a ∈ ns, z ^ a

lemma period_eq (z : ℂ) :
    period z = z^3 + z^5 + z^6 + z^7 + z^10 + z^11 + z^12 + z^14 := by
  norm_num [period, ns, Finset.sum_insert]
  ring

theorem period_quadratic {z : ℂ} (hz : z^17 = 1) (hne : z ≠ 1) :
    period z ^ 2 + period z = 4 := by
  have h : (z-1)*(period z^2+period z-4) =
      (z^17-1) * ((z-1) * (8 + 4*z + 4*z^2 + 3*z^3 + 4*z^4 + 3*z^5 +
          2*z^6 + 3*z^7 + 2*z^8 + 2*z^9 + z^11) + 4) := by
    rw [period_eq]
    ring
  rw [hz, sub_self, zero_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))

theorem period_lower {z : ℂ} (hz : z^17 = 1) :
    3/2 < ‖period z‖ := by
  by_cases h : z = 1
  · rw [h, period_eq]
    norm_num
  have hb := norm_add_le (period z ^ 2) (period z)
  rw [period_quadratic hz h, norm_pow] at hb
  norm_num at hb
  by_contra! hn
  nlinarith [norm_nonneg (period z)]

open Complex

/-- A single step of the root of unity at index n. -/
def root (n : ℕ) : ℂ := exp (-((n : ℂ) * (2 * Real.pi * I))/17)

theorem root_pow (n : ℕ) : root n ^ 17 = 1 := by
  unfold root
  rw [← exp_nat_mul]
  norm_num
  rw [show (17 : ℂ) * (-((n : ℂ) * (2 * Real.pi * I))/17) =
        -((n : ℂ) * (2 * Real.pi * I)) by ring, exp_neg, exp_nat_mul_two_pi_mul_I, inv_one]

theorem phases_lower (n : ℕ) :
    3/2 < ‖∑ h ∈ ns, exp (-((n : ℂ) * (2 * Real.pi * I)) * h / 17)‖ := by
  have h := period_lower (root_pow n)
  unfold period root at h
  convert h using 2
  apply Finset.sum_congr rfl
  intro k _
  rw [← exp_nat_mul]
  congr 1
  ring

end A276517

/-! Fourier coefficient extraction for the actual infinite product in the unit disk. -/

namespace A276517
open Complex PowerSeries OMA.S_oeis_a276517 Filter Topology MeasureTheory

def point (r a : ℝ) : ℂ := r * exp (2 * Real.pi * I * a)
def character (n : ℕ) (a : ℝ) : ℂ := exp (-((n : ℂ)*(2 * Real.pi * I)) * a)
def factor (r a : ℝ) (i : ℕ) : ℂ := 1 - point r a ^ ((i+1)^2)
def finite (r a : ℝ) (m : ℕ) : ℂ := ∏ i ∈ Finset.range m, factor r a i
def product (r a : ℝ) : ℂ := ∏' i : ℕ, factor r a i

lemma cont_finite (r : ℝ) (m : ℕ) : Continuous (fun a => finite r a m) := by
  unfold finite factor point
  fun_prop

lemma cont_character (n : ℕ) : Continuous (character n) := by
  unfold character
  fun_prop

lemma norm_character (n : ℕ) (a : ℝ) : ‖character n a‖ = 1 := by
  simp [character, norm_exp]

lemma norm_point {r : ℝ} (hr : 0 ≤ r) (a : ℝ) : ‖point r a‖ = r := by
  simp [point, norm_exp, abs_of_nonneg hr]

lemma mono_integral (r : ℝ) (b n : ℕ) :
    (∫ a : ℝ in 0..1, point r a ^ b * character n a) =
      (r : ℂ)^n * (if b = n then 1 else 0) := by
  have h (a : ℝ) : point r a ^ b * character n a =
      (r : ℂ)^b * exp (((b : ℂ)-n)*(2*Real.pi*I) * a) := by
    unfold point character
    rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]
  by_cases he : b=n
  · subst b
    simp
  · have hbn : (b : ℂ) ≠ n := by exact_mod_cast he
    have hr0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have h0 : ((b : ℂ)-n)*(2*Real.pi*I) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hbn) (mul_ne_zero (mul_ne_zero (by norm_num) hr0) I_ne_zero)
    rw [integral_exp_mul_complex h0]
    simp [he, sub_mul, exp_sub, exp_nat_mul_two_pi_mul_I]

lemma finite_integral (r : ℝ) (m b n : ℕ) :
    (∫ a : ℝ in 0..1, finite r a m * point r a ^ b * character n a)
      = (r : ℂ)^n * ((coeff n (partialSeries m * X^b) : ℤ) : ℂ) := by
  induction m generalizing b with
  | zero =>
    simp only [finite, Finset.range_zero, Finset.prod_empty, one_mul, partialSeries_zero,
      mono_integral, coeff_X_pow]
    split <;> simp_all [eq_comm]
  | succ m ih =>
    let u : ℕ → ℝ → ℂ := fun j a => finite r a m * point r a ^ j * character n a
    have hu (j : ℕ) : IntervalIntegrable (u j) volume 0 1 := by
      apply Continuous.intervalIntegrable
      exact ((cont_finite r m).mul ((show Continuous (point r) by unfold point; fun_prop).pow j)).mul
        (cont_character n)
    have h (a : ℝ) : finite r a (m+1) * point r a ^ b * character n a =
        u b a - u ((m+1)^2+b) a := by
      simp only [u, finite, Finset.prod_range_succ, factor, pow_add]
      ring
    simp_rw [h]
    rw [intervalIntegral.integral_sub (hu b) (hu _)]
    unfold u
    rw [ih, ih, partialSeries_succ]
    rw [show partialSeries m * (1 - X ^ ((m+1)^2)) * X ^ b =
            partialSeries m * X ^ b - partialSeries m * X ^ ((m+1)^2+b) by
          rw [pow_add]; ring, map_sub, Int.cast_sub, mul_sub]

lemma point_majorant {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (a : ℝ) (i : ℕ) :
    ‖point r a ^ ((i+1)^2)‖ ≤ r ^ i := by
  rw [norm_pow, norm_point h0]
  exact pow_le_pow_of_le_one h0 h1.le (by nlinarith)

lemma product_limit {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (a : ℝ) :
    Tendsto (finite r a) atTop (𝓝 (product r a)) := by
  have h : Multipliable (factor r a) := by
    unfold factor
    simp only [sub_eq_add_neg]
    apply multipliable_one_add_of_summable (f := fun i : ℕ => -point r a ^ ((i+1)^2))
    simp only [norm_neg]
    exact (summable_geometric_of_lt_one h0 h1).of_nonneg_of_le
      (fun _ => norm_nonneg _) (point_majorant h0 h1 a)
  exact h.hasProd.tendsto_prod_nat

lemma norm_finite {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (m : ℕ) (a : ℝ) :
    ‖finite r a m‖ ≤ Real.exp (∑' i : ℕ, r ^ i) := by
  calc
    ‖finite r a m‖ ≤ ∏ i ∈ Finset.range m, ‖factor r a i‖ := Finset.norm_prod_le ..
    _ ≤ ∏ i ∈ Finset.range m, Real.exp (r ^ i) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro i _
      calc
        _ ≤ ‖(1:ℂ)‖ + ‖point r a ^ ((i+1)^2)‖ := norm_sub_le _ _
        _ ≤ 1 + r ^ i := by rw [norm_one]; exact add_le_add le_rfl (point_majorant h0 h1 a i)
        _ ≤ _ := by rw [add_comm]; exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_sum, Real.exp_le_exp]
      exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ (fun _ _ => by positivity)

theorem circle_identity {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    (∫ a : ℝ in 0..1, product r a * character n a) = (r : ℂ)^n * (c n : ℂ) := by
  let v : ℕ → ℝ → ℂ := fun m a => finite r a m * character n a
  have hl : Tendsto (fun m => ∫ a : ℝ in 0..1, v m a) atTop
      (𝓝 (∫ a : ℝ in 0..1, product r a * character n a)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.exp (∑' i : ℕ, r ^ i))
    · exact Eventually.of_forall (fun m =>
        ((cont_finite r m).mul (cont_character n)).aestronglyMeasurable)
    · apply Eventually.of_forall
      intro m
      exact ae_of_all _ (fun a _ => by
        simp only [v, norm_mul, norm_character, mul_one]
        exact norm_finite h0 h1 m a)
    · exact intervalIntegrable_const
    · exact ae_of_all _ (fun a _ => (product_limit h0 h1 a).mul_const (character n a))
  apply tendsto_nhds_unique hl
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  have hx : n < (m+1)^2 := by nlinarith
  simpa only [v, pow_zero, mul_one, coefficient_stable hx] using (finite_integral r m 0 n).symm

theorem circle_nonzero {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ)
    (hn : (∫ a : ℝ in 0..1, product r a * character n a) ≠ 0) : c n ≠ 0 := by
  intro h
  apply hn
  rw [circle_identity h0 h1 n, h, Int.cast_zero, mul_zero]

end A276517

/-! Real algebra for the right inverse square root of 1 + i y. -/

namespace A276517

def rad (y : ℝ) : ℝ := Real.sqrt (1+y^2)
def ar (y : ℝ) : ℝ := Real.sqrt ((rad y + 1) / (2 * rad y ^ 2))
def br (y : ℝ) : ℝ := y * ar y / (rad y + 1)
def rightInvSqrt (y : ℝ) : ℂ := (ar y : ℂ) - (br y : ℂ) * Complex.I

lemma rad_sq (y : ℝ) : rad y ^ 2 = 1+y^2 := Real.sq_sqrt (by positivity)
lemma one_le_rad (y : ℝ) : 1 ≤ rad y := by
  have h : 0 ≤ rad y := Real.sqrt_nonneg _
  nlinarith [rad_sq y, sq_nonneg y]

lemma rad_pos (y : ℝ) : 0 < rad y := zero_lt_one.trans_le (one_le_rad _)

lemma ar_pos (y : ℝ) : 0 < ar y := by
  have := rad_pos y
  unfold ar
  positivity

lemma ar_sq (y : ℝ) : ar y ^ 2 = (rad y + 1) / (2 * rad y ^ 2) := by
  have := rad_pos y
  exact Real.sq_sqrt (by positivity)

lemma ar_identity (y : ℝ) : 2 * rad y ^ 2 * ar y ^ 2 = rad y + 1 := by
  have := rad_pos y
  rw [ar_sq]
  field_simp

lemma ar_le_one (y : ℝ) : ar y ≤ 1 := by
  have h := one_le_rad y
  have hh : ar y ^ 2 ≤ 1 := by
    rw [ar_sq, div_le_iff₀ (by positivity : 0 < 2 * rad y ^ 2)]
    nlinarith
  nlinarith

lemma ar_mul_rad (y : ℝ) : 1 ≤ ar y * rad y := by
  have h := one_le_rad y
  have ha := ar_pos y
  nlinarith [ar_identity y, mul_pos ha (rad_pos y)]

lemma ar_loss_identity (y : ℝ) :
    2 * rad y ^ 2 * (1 - ar y ^ 2) = (2 * rad y + 1) * (rad y - 1) := by
  nlinarith [ar_identity y]

lemma ar_loss_lower (y : ℝ) :
    3 * y^2 ≤ 8 * rad y ^ 2 * (1 - ar y) := by
  have h := one_le_rad y
  have hh : 3 * y^2 ≤ 4 * rad y ^ 2 * (1 - ar y ^ 2) := by
    nlinarith [rad_sq y, ar_loss_identity y, sq_nonneg (rad y - 1)]
  nlinarith [mul_nonneg (sq_nonneg (rad y)) (sq_nonneg (1 - ar y))]

lemma ar_loss_upper (y : ℝ) : 8 * (1 - ar y) ≤ 3 * y^2 := by
  have h := one_le_rad y
  have hx := ar_mul_rad y
  have ha := ar_le_one y
  have h1 : 4 * rad y * (1 - ar y ^ 2) ≤ 3 * y^2 := by
    apply le_of_mul_le_mul_left _ (rad_pos y)
    have ht : 2 * (2*rad y+1) ≤ 3 * rad y * (rad y + 1) := by nlinarith
    have hp := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h)
    nlinarith [ar_loss_identity y, congrArg (fun t => rad y * t) (rad_sq y)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha)
    (show 0 ≤ rad y + ar y * rad y - 2 by linarith)]

lemma br_bounds {y : ℝ} (hy : 0 ≤ y) : 0 ≤ br y ∧ br y ≤ y/2 := by
  have h := one_le_rad y
  have ha := ar_pos y
  unfold br
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [ar_le_one y]

lemma br_loss {y : ℝ} (hy : 0 ≤ y) :
    16 * (y/2 - br y) ≤ 5 * y ^ 3 := by
  have h := one_le_rad y
  have h1 : 2 * (rad y - 1) ≤ y^2 := by nlinarith [rad_sq y, sq_nonneg (rad y - 1)]
  have h2 := ar_loss_upper y
  have h3 := (br_bounds hy).2
  have he : (y/2 - br y) * (rad y + 1) =
      y * ((rad y - 1)/2 + (1 - ar y)) := by
    unfold br
    field_simp
    ring
  have h4 := mul_le_mul_of_nonneg_left (show
    8 * ((rad y - 1)/2 + (1 - ar y)) ≤ 5*y^2 by linarith) hy
  nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h)]

lemma br_sq (y : ℝ) :
    br y ^ 2 = (rad y - 1) / (2 * rad y ^ 2) := by
  have h := rad_pos y
  unfold br
  rw [div_pow, mul_pow, ar_sq]
  field_simp
  nlinarith [rad_sq y]

lemma br_cross (y : ℝ) :
    2 * ar y * br y = y / rad y ^ 2 := by
  have h := rad_pos y
  unfold br
  rw [show 2 * ar y * (y * ar y / (rad y + 1)) =
      2 * y * ar y ^ 2 / (rad y + 1) by ring, ar_sq]
  field_simp

theorem rightInvSqrt_spec (y : ℝ) :
    0 < (rightInvSqrt y).re ∧ rightInvSqrt y ^ 2 * (1 + (y:ℂ) * Complex.I) = 1 := by
  refine ⟨by simpa [rightInvSqrt] using ar_pos y, ?_⟩
  have h := rad_pos y
  have hs := rad_sq y
  have hm : ar y ^ 2 - br y ^ 2 = 1 / rad y ^ 2 := by
    rw [ar_sq, br_sq]
    field_simp
    ring
  have hr : ar y ^ 2 - br y ^ 2 + (2 * ar y * br y) * y = 1 := by
    rw [hm, br_cross]
    field_simp
    nlinarith
  have hi : (ar y ^ 2 - br y ^ 2) * y - 2 * ar y * br y = 0 := by
    rw [hm, br_cross]
    ring
  apply Complex.ext <;> simp [rightInvSqrt, pow_two] <;> linarith

theorem norm_rightInvSqrt_le (y : ℝ) : ‖rightInvSqrt y‖ ≤ 1 := by
  have h := one_le_rad y
  have he : ar y ^ 2 + br y ^ 2 = 1 / rad y := by
    rw [ar_sq, br_sq]
    field_simp
    ring
  have hs : ‖rightInvSqrt y‖ ^ 2 = ar y ^ 2 + br y ^ 2 := by
    rw [Complex.sq_norm]
    simp [rightInvSqrt, Complex.normSq_apply, pow_two]
  have hu : 1 / rad y ≤ 1 := (div_le_iff₀ (rad_pos _)).mpr (by simpa)
  nlinarith

end A276517

/-! Direct effective saddle estimate for every real s = sqrt(x) ≥ 12. -/

namespace A276517
open Complex MeasureTheory

def angleS (s y : ℝ) := s^2 * (y/2 - br y)
def argS (s y : ℝ) : ℂ :=
    (s : ℂ)^2 * (rightInvSqrt y - 1 + (y:ℂ) * I / 2)
def wave (s y : ℝ) : ℂ := rightInvSqrt y * exp (argS s y)
def saddle (s : ℝ) := ∫ y : ℝ in (-2)..2, wave s y

lemma argS_re (s y : ℝ) : (argS s y).re = s^2 * (ar y - 1) := by
  simp [argS, rightInvSqrt, pow_two]

lemma argS_im (s y : ℝ) : (argS s y).im = angleS s y := by
  simp [argS, rightInvSqrt, pow_two, angleS]
  left
  ring

lemma wave_re (s y : ℝ) :
    (wave s y).re = Real.exp (s^2 * (ar y - 1)) *
      (ar y * Real.cos (angleS s y) + br y * Real.sin (angleS s y)) := by
  rw [wave, mul_re, exp_re, exp_im, argS_re, argS_im]
  simp [rightInvSqrt]
  ring

lemma wave_re_even (s y : ℝ) : (wave s (-y)).re = (wave s y).re := by
  have ha : ar (-y) = ar y := by simp [ar, rad]
  have hb : br (-y) = -br y := by simp [br, ha, rad, neg_div]
  have ht : angleS s (-y) = - angleS s y := by unfold angleS; rw [hb]; ring
  rw [wave_re, wave_re, ha, hb, ht, Real.sin_neg, Real.cos_neg]
  ring

lemma angleS_nonneg {s y : ℝ} (hy : 0 ≤ y) : 0 ≤ angleS s y :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (br_bounds hy).2)

lemma angleS_bound {s y : ℝ} (hs : 12 ≤ s) (hy : 0 ≤ y) :
    192 * angleS s y ≤ 5 * (s*y)^3 := by
  have ht : 16 * s * angleS s y ≤ 5 * (s*y)^3 := by
    unfold angleS
    nlinarith only [mul_le_mul_of_nonneg_left (br_loss hy) (show 0 ≤ s ^ 3 by positivity)]
  nlinarith [angleS_nonneg (s:=s) hy]

lemma core_est {s y : ℝ} (hs : 12 ≤ s) (hy : 0 ≤ y) (hu : s*y ≤ 1) :
    62/100 ≤ (wave s y).re := by
  have h0 : 0 ≤ s*y := by positivity
  have hy1 : y ≤ 1/12 := by nlinarith
  have ha : 997/1000 ≤ ar y := by nlinarith [ar_loss_upper y]
  have ht : 0 ≤ angleS s y := angleS_nonneg hy
  have ht1 : angleS s y ≤ 3/100 := by
    have h3 := pow_le_pow_left₀ h0 hu 3
    linarith [angleS_bound hs hy]
  have hc : 999/1000 ≤ Real.cos (angleS s y) := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=angleS s y)]
  have hsin : 0 ≤ Real.sin (angleS s y) :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_gt_three])
  have he : 5/8 ≤ Real.exp (s^2 * (ar y - 1)) := by
    have h2 := mul_le_mul_of_nonneg_left (ar_loss_upper y) (sq_nonneg s)
    nlinarith [Real.add_one_le_exp (s^2 * (ar y - 1)), pow_le_pow_left₀ h0 hu 2]
  rw [wave_re]
  have hp := mul_le_mul ha hc (by norm_num) (ar_pos _).le
  have hh := le_add_of_nonneg_right (a:=ar y * Real.cos (angleS s y))
    (mul_nonneg (br_bounds hy).1 hsin)
  exact le_trans (by norm_num : (62:ℝ)/100 ≤ 5/8 * (997/1000 * (999/1000)))
    (mul_le_mul he (hp.trans hh) (by norm_num) (Real.exp_pos _).le)

lemma middle_est {s y : ℝ} (hs : 12 ≤ s) (hy : 0 ≤ y) (hu : s*y ≤ 7/2) :
    0 ≤ (wave s y).re := by
  have h0 : 0 ≤ s*y := by positivity
  have ht : 0 ≤ angleS s y := angleS_nonneg hy
  have ht1 : angleS s y ≤ 6/5 := by
    have h3 := pow_le_pow_left₀ h0 hu 3
    linarith [angleS_bound hs hy]
  have hc : 0 ≤ Real.cos (angleS s y) := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=angleS s y)]
  have hsin : 0 ≤ Real.sin (angleS s y) :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_gt_three])
  rw [wave_re]
  exact mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg (ar_pos _).le hc)
    (mul_nonneg (br_bounds hy).1 hsin))

lemma tail_exponent {s y : ℝ} (hs : 12 ≤ s) (hy : 0 ≤ y) (hy2 : y ≤ 2)
    (hu : 7/2 ≤ s*y) : s^2 * (ar y - 1) ≤ 5/4 - s*y := by
  have h := ar_loss_lower y
  rw [rad_sq] at h
  by_cases hsmall : y ≤ 1
  · have hl : 3*y^2 ≤ 16*(1 - ar y) := by
      have h1 : 1+y^2 ≤ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (ar_le_one y))]
    have h2 := mul_le_mul_of_nonneg_left hl (sq_nonneg s)
    nlinarith [sq_nonneg (s*y-7/2)]
  · have hh : 3/16 ≤ 1-ar y := by
      by_contra! hh
      have hi := mul_lt_mul_of_pos_left hh (show 0 < 1 + y^2 by positivity)
      nlinarith
    have hh2 := mul_le_mul_of_nonneg_left hh (sq_nonneg s)
    nlinarith

lemma tail_est {s y : ℝ} (hs : 12 ≤ s) (hy : 0 ≤ y) (hy2 : y ≤ 2)
    (hu : 7/2 ≤ s*y) :
    -Real.exp (5/4 - s*y) ≤ (wave s y).re := by
  have h : ‖wave s y‖ ≤ Real.exp (5/4 - s*y) := by
    rw [wave, norm_mul, norm_exp, argS_re]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (norm_rightInvSqrt_le y)).trans
      (Real.exp_le_exp.mpr (tail_exponent hs hy hy2 hu))
  exact (abs_le.mp ((abs_re_le_norm _).trans h)).1

lemma cont_wave (s : ℝ) : Continuous (wave s) := by
  have hp (y : ℝ) : 2 * rad y ^2 ≠ 0 := by have := rad_pos y; positivity
  have hq (y : ℝ) : rad y + 1 ≠ 0 := by have := rad_pos y; positivity
  have hr : Continuous rad := by unfold rad; fun_prop
  have ha : Continuous ar := by
    unfold ar
    exact Real.continuous_sqrt.comp ((hr.add continuous_const).div
      (continuous_const.mul (hr.pow 2)) hp)
  have hb : Continuous br := (continuous_id.mul ha).div (hr.add continuous_const) hq
  unfold wave argS rightInvSqrt
  fun_prop

lemma exp_tail : Real.exp (-(9/4)) < 11/100 := by
  have h : 100/11 < Real.exp (9/4) := by
    rw [show (9:ℝ)/4 = 1+1+1/4 by norm_num, Real.exp_add, Real.exp_add]
    have h1 : (271:ℝ)/100 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (5:ℝ)/4 ≤ Real.exp (1/4) := by linarith [Real.add_one_le_exp (1/4)]
    have h3 := mul_le_mul (pow_le_pow_left₀ (by norm_num) h1.le 2) h2
      (by norm_num) (sq_nonneg _)
    nlinarith
  rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
  linarith

lemma exp_integral {s : ℝ} (hs : 12 ≤ s) :
    (∫ y : ℝ in ((7/2)/s)..2, Real.exp (5/4 - s*y)) ≤ (11/100)/s := by
  have hp : 0 < s := by linarith
  have he (y : ℝ) : Real.exp (5/4 - s*y) = Real.exp (5/4) * Real.exp ((-s)*y) := by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hp.ne'),
    integral_exp, smul_eq_mul]
  have hh : (-s) * (7/2/s) = -(7/2) := by field_simp
  rw [hh]
  calc
    _ = (Real.exp (-(9/4)) - Real.exp (5/4 + -s*2)) / s := by
      rw [show -(9/4:ℝ) = 5/4 + -(7/2) by ring, Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      ((sub_le_self _ (Real.exp_pos _).le).trans exp_tail.le) hp.le

lemma half_integral {s : ℝ} (hs : 12 ≤ s) :
    (51/100)/s ≤ ∫ y : ℝ in 0..2, (wave s y).re := by
  let f : ℝ → ℝ := fun y => (wave s y).re
  have cf : Continuous f := Complex.continuous_re.comp (cont_wave s)
  have cs (a b : ℝ) : IntervalIntegrable f volume a b := cf.intervalIntegrable a b
  have hp : 0 < s := by linarith
  have hb : 0 ≤ 1/s := by positivity
  have hc : 1/s ≤ (7/2)/s := div_le_div_of_nonneg_right (by norm_num) hp.le
  have hd : (7/2)/s ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  have ha : (62/100)/s ≤ ∫ y in 0..(1/s), f y := by
    have h := intervalIntegral.integral_mono_on hb
      (intervalIntegrable_const (c := (62:ℝ)/100)) (cs 0 (1/s))
      (fun y hy => core_est hs hy.1 (by rw [mul_comm]; exact (le_div_iff₀ hp).mp hy.2))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    convert h using 1
    ring
  have hm : 0 ≤ ∫ y in (1/s)..((7/2)/s), f y := by
    have h := intervalIntegral.integral_mono_on hc
      (intervalIntegrable_const (c := (0:ℝ))) (cs _ _)
      (fun y hy => middle_est hs (hb.trans hy.1)
        (by rw [mul_comm]; exact (le_div_iff₀ hp).mp hy.2))
    simpa only [intervalIntegral.integral_const, smul_zero] using h
  have ht : -((11/100)/s) ≤ ∫ y in ((7/2)/s)..2, f y := by
    have h := intervalIntegral.integral_mono_on hd
      ((show Continuous (fun y : ℝ => -Real.exp (5/4 - s*y)) by fun_prop).intervalIntegrable _ _)
      (cs _ _) (fun y hy => tail_est hs ((hb.trans hc).trans hy.1) hy.2
        (by rw [mul_comm]; exact (div_le_iff₀ hp).mp hy.1))
    rw [intervalIntegral.integral_neg] at h
    exact (neg_le_neg (exp_integral hs)).trans h
  change _ ≤ ∫ y : ℝ in 0..2, f y
  rw [← intervalIntegral.integral_add_adjacent_intervals (cs 0 (1/s)) (cs _ 2),
    ← intervalIntegral.integral_add_adjacent_intervals (cs (1/s) ((7/2)/s)) (cs _ 2)]
  linear_combination ha + hm + ht

theorem saddle_lower {s : ℝ} (hs : 12 ≤ s) : 1/s < ‖saddle s‖ := by
  let f : ℝ → ℝ := fun y => (wave s y).re
  have cf : Continuous f := Complex.continuous_re.comp (cont_wave s)
  have he : (saddle s).re = ∫ y : ℝ in (-2)..2, f y := by
    unfold saddle
    rw [intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2),
        intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2)]
    exact (integral_re ((cont_wave s).intervalIntegrable (-2) 2).1).symm
  have hr : (∫ y : ℝ in (-2)..0, f y) = ∫ y : ℝ in 0..2, f y := by
    have h := intervalIntegral.integral_comp_neg (a:=0) (b:=2) f
    have h1 (y : ℝ) : f (-y) = f y := wave_re_even s y
    simp_rw [h1, neg_zero] at h
    exact h.symm
  apply lt_of_lt_of_le _ (re_le_norm _)
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals
    (cf.intervalIntegrable (-2) 0) (cf.intervalIntegrable 0 2), hr]
  have hh : (51/100)/s ≤ ∫ y : ℝ in 0..2, f y := half_integral hs
  have hi : 0 < 1/s := by positivity
  linear_combination 2 * hh + (1/50) * hi

end A276517

/-! The 84 major arcs and their weighted pointwise error budget. -/
namespace A276517
open MeasureTheory Filter Topology

def unitInterval : Set ℝ := Set.Icc 0 1

/-- Coordinates are (denominator, numerator). -/
def charts : Finset (ℕ × ℕ) :=
  (({17,24,33,40,56} : Finset ℕ) ×ˢ (Finset.range 56)).filter
    (fun p => 0 < p.2 ∧ p.2 < p.1 ∧ p.1.Coprime p.2)

def weight (p : ℕ × ℕ) : ℕ := if p.1 = 40 then 6 else 1

set_option maxHeartbeats 1000000 in
theorem charts_count : charts.card = 84 ∧ ∑ p ∈ charts, weight p = 164 := by
  unfold charts weight
  decide

lemma main_chart {h : ℕ} (hh : h ∈ ns) : (17,h) ∈ charts := by
  have u : ∀ h ∈ ns, (17,h) ∈ charts := by
    unfold ns charts
    decide
  exact u h hh

lemma chart_bounds {p : ℕ × ℕ} (hp : p ∈ charts) :
    1 ≤ p.2 ∧ p.2 + 1 ≤ p.1 ∧ p.1 ≤ 56 := by
  simp only [charts, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton] at hp
  omega

def center (p : ℕ × ℕ) : ℝ := p.2 / (p.1:ℝ)
def window (D u : ℝ) := Set.Icc (u-2/D) (u+2/D)

lemma window_sub {D : ℝ} (hd : 1000 ≤ D) {p : ℕ × ℕ} (hp : p ∈ charts) :
    window D (center p) ⊆ unitInterval := by
  obtain ⟨hu,hv,hw⟩ := chart_bounds hp
  have hu' : (1:ℝ) ≤ p.2 := by exact_mod_cast hu
  have hv' : (p.2:ℝ)+1 ≤ p.1 := by exact_mod_cast hv
  have hw' : (p.1:ℝ) ≤ 56 := by exact_mod_cast hw
  have hk : 0 < (p.1:ℝ) := by linarith
  have hq : 2 / D ≤ (1:ℝ)/56 := (div_le_iff₀ (by linarith : 0 < D)).mpr (by linarith)
  have h0 : 1 / (56:ℝ) ≤ center p := (le_div_iff₀ hk).mpr (by linarith)
  have h1 : center p ≤ 55 / (56:ℝ) := (div_le_iff₀ hk).mpr (by linarith)
  intro a ha
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

lemma peak_unique {D a : ℝ} (hd : 1000 ≤ D) {h j : ℕ}
    (hh : a ∈ window D (center (17,h))) (hj : a ∈ window D (center (17,j))) :
    j = h := by
  have hq : 2 / D ≤ (1:ℝ)/500 := (div_le_iff₀ (by linarith : 0 < D)).mpr (by linarith)
  simp [window, center] at hh hj
  rcases lt_trichotomy j h with hlt | heq | hgt
  · have hjh : (j:ℝ)+1 ≤ h := by exact_mod_cast hlt
    linarith
  · exact heq
  · have hhj : (h:ℝ)+1 ≤ j := by exact_mod_cast hgt
    linarith

def localBudget (D K : ℝ) (p : ℕ × ℕ) : ℝ → ℝ :=
  (window D (center p)).indicator (fun _ => weight p * K / 1000)

def envelope (D K a : ℝ) : ℝ := K/(100*D) + ∑ p ∈ charts, localBudget D K p a

lemma local_nonneg {D K a : ℝ} (hk : 0 < K) (p : ℕ × ℕ) :
    0 ≤ localBudget D K p a := by
  by_cases h : a ∈ window D (center p)
  · simp only [localBudget, Set.indicator_of_mem h]
    positivity
  · simp [localBudget, Set.indicator_of_notMem h]

lemma minor_budget {D K a : ℝ} (hk : 0 < K) :
    K/(100*D) ≤ envelope D K a :=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun p _ => local_nonneg hk p))

lemma chart_budget {D K a : ℝ} (hd : 1000 ≤ D) (hk : 0 < K) {p : ℕ × ℕ}
    (hp : p ∈ charts) (ha : a ∈ window D (center p)) :
    weight p * K / 1000 ≤ envelope D K a := by
  have h := Finset.single_le_sum (f:=fun j => localBudget D K j a)
    (fun j _ => local_nonneg hk j) hp
  have he : localBudget D K p a = weight p * K / 1000 :=
    Set.indicator_of_mem ha _
  rw [he] at h
  exact h.trans (le_add_of_nonneg_left (by positivity))

lemma int_local (D K : ℝ) (p : ℕ × ℕ) :
    IntegrableOn (localBudget D K p) unitInterval := by
  exact (continuous_const.integrableOn_Icc).indicator measurableSet_Icc

lemma int_budget (D K : ℝ) : IntegrableOn (envelope D K) unitInterval := by
  exact (continuous_const.integrableOn_Icc).add
    (integrable_finsetSum charts (fun p _ => int_local D K p))

lemma local_integral {D : ℝ} (hd : 1000 ≤ D) (K : ℝ) {p : ℕ × ℕ}
    (hp : p ∈ charts) :
    (∫ a in unitInterval, localBudget D K p a) = (weight p : ℝ) * (4*K/(1000*D)) := by
  unfold localBudget
  rw [setIntegral_indicator (show MeasurableSet (window D (center p)) from measurableSet_Icc),
    Set.inter_eq_self_of_subset_right (window_sub hd hp), setIntegral_const]
  unfold window
  rw [Real.volume_real_Icc, max_eq_left (by linarith [show 0 < 2/D by positivity]), smul_eq_mul]
  ring

lemma integral_budget {D : ℝ} (hd : 1000 ≤ D) (K : ℝ) :
    (∫ a in unitInterval, envelope D K a) = (666/1000)*(K/D) := by
  have h0 : IntegrableOn (fun _ => K/(100*D)) unitInterval volume :=
    continuous_const.integrableOn_Icc
  have h1 (p : ℕ × ℕ) (_ : p ∈ charts) :
      Integrable (localBudget D K p) (volume.restrict unitInterval) := int_local D K p
  unfold envelope
  rw [integral_add h0 (integrable_finsetSum charts h1), setIntegral_const,
    integral_finsetSum charts h1]
  rw [Finset.sum_congr rfl (fun p hp => local_integral hd K hp), ← Finset.sum_mul,
    ← Nat.cast_sum, charts_count.2]
  unfold unitInterval
  rw [Real.volume_real_Icc, max_eq_left (by norm_num), smul_eq_mul]
  push_cast
  ring

def circleFn (r : ℝ) (n : ℕ) (a : ℝ) := product r a * character n a

lemma int_circle {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    IntegrableOn (circleFn r n) unitInterval := by
  let f : ℕ → ℝ → ℂ := fun m a => finite r a m * character n a
  have ht (a : ℝ) : Tendsto (fun m => f m a) atTop (𝓝 (circleFn r n a)) :=
    (product_limit h0 h1 a).mul_const (character n a)
  have hc (m : ℕ) : Continuous (f m) := (cont_finite r m).mul (cont_character n)
  unfold IntegrableOn
  apply Integrable.mono' (f:=circleFn r n) (show IntegrableOn (fun _ => Real.exp (∑' i : ℕ, r ^ i))
    unitInterval volume from continuous_const.integrableOn_Icc)
  · exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun m => (hc m).aestronglyMeasurable) (ae_of_all _ ht)
  · apply ae_of_all
    intro a
    apply le_of_tendsto (ht a).norm
    exact Eventually.of_forall (fun m => by
      simp only [f, norm_mul, norm_character, mul_one]
      exact norm_finite h0 h1 m a)

end A276517

/-! Conditional reduction of the original A276517 target to the finite scan
and explicit pointwise major/minor-arc inequalities. No such inequalities
are assumed as axioms or used outside theorems taking explicit hypotheses. -/
namespace A276517
open Complex MeasureTheory OMA.S_oeis_a276517

/-- The coefficient of the translated model wave on one of the eight main arcs. -/
def amplitude (s K : ℝ) (n h : ℕ) : ℂ := (s:ℂ) * K * root n ^ h

def localModel (D s K : ℝ) (n h : ℕ) (a : ℝ) : ℂ :=
  amplitude s K n h * wave s (-D*(a-center (17,h)))

def pulse (D s K : ℝ) (n h : ℕ) : ℝ → ℂ :=
    (window D (center (17,h))).indicator (localModel D s K n h)

def model (D s K : ℝ) (n : ℕ) (a : ℝ) := ∑ h ∈ ns, pulse D s K n h a

/-- The three analytic estimates, in the units D=2*pi*T^2, s=sqrt(A*T),
K=2*pi*T*exp(A*T)/(17*s), r=exp(-1/T^2). The constants here have slack. -/
structure ArcEstimates (n : ℕ) (r D s K : ℝ) : Prop where
  peak : ∀ h ∈ ns, ∀ a ∈ window D (center (17,h)),
    ‖circleFn r n a - localModel D s K n h a‖ ≤ K/1000
  secondary : ∀ p ∈ charts, (p.1 ≠ 17 ∨ p.2 ∉ ns) → ∀ a ∈ window D (center p),
    ‖circleFn r n a‖ ≤ weight p * K/1000
  minor : ∀ a ∈ unitInterval, (∀ p ∈ charts, a ∉ window D (center p)) →
    ‖circleFn r n a‖ ≤ K/(100*D)

lemma model_at {D a : ℝ} (hd : 1000 ≤ D) {h : ℕ} (hh : h ∈ ns)
    (ha : a ∈ window D (center (17,h))) (s K : ℝ) (n : ℕ) :
    model D s K n a = localModel D s K n h a := by
  unfold model
  rw [Finset.sum_eq_single_of_mem h hh]
  · exact Set.indicator_of_mem ha _
  · intro j _ hj
    exact Set.indicator_of_notMem (fun hu => hj (peak_unique hd ha hu)) _

lemma model_away {D a : ℝ} (ha : ∀ h ∈ ns, a ∉ window D (center (17,h)))
    (s K : ℝ) (n : ℕ) : model D s K n a = 0 := by
  exact Finset.sum_eq_zero (fun h hh => Set.indicator_of_notMem (ha h hh) _)

lemma residual_bound {D s K r a : ℝ} {n : ℕ} (hd : 1000 ≤ D) (hk : 0 < K)
    (he : ArcEstimates n r D s K) (ha : a ∈ unitInterval) :
    ‖circleFn r n a - model D s K n a‖ ≤ envelope D K a := by
  by_cases main : ∃ h ∈ ns, a ∈ window D (center (17,h))
  · obtain ⟨h,hh,hw⟩ := main
    rw [model_at hd hh hw]
    apply (he.peak h hh a hw).trans
    simpa [weight] using (chart_budget hd hk (main_chart hh) hw)
  push Not at main
  rw [model_away main, sub_zero]
  by_cases sec : ∃ p ∈ charts, a ∈ window D (center p)
  · obtain ⟨⟨k,h⟩,hp,hw⟩ := sec
    have hh : k ≠ 17 ∨ h ∉ ns := by
      by_cases h1 : k = 17
      · subst k; exact Or.inr (fun h2 => main h h2 hw)
      · exact Or.inl h1
    exact (he.secondary (k,h) hp hh a hw).trans (chart_budget hd hk hp hw)
  push Not at sec
  exact (he.minor a ha sec).trans (minor_budget hk)

lemma int_pulse (D s K : ℝ) (n h : ℕ) :
    IntegrableOn (pulse D s K n h) unitInterval := by
  have hc : Continuous (localModel D s K n h) := by
    have := cont_wave s
    unfold localModel
    fun_prop
  exact hc.integrableOn_Icc.indicator measurableSet_Icc

lemma int_model (D s K : ℝ) (n : ℕ) : IntegrableOn (model D s K n) unitInterval :=
  integrable_finsetSum ns (fun h _ => int_pulse D s K n h)

lemma translate_wave {D : ℝ} (hd : 1000 ≤ D) (s u : ℝ) :
    (∫ a in window D u, wave s (-D*(a-u))) = (D:ℂ)⁻¹ * saddle s := by
  have hp : 0 < D := by linarith
  have hh : u-2/D ≤ u+2/D := by linarith [show 0 < 2/D by positivity]
  unfold window
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_comp_sub_right (fun a => wave s (-D*a)) u,
    intervalIntegral.integral_comp_mul_left (wave s) (neg_ne_zero.mpr hp.ne')]
  rw [show -D * (u-2/D-u) = 2 by field_simp; ring,
      show -D * (u+2/D-u) = -2 by field_simp; ring,
      intervalIntegral.integral_symm]
  rw [Complex.real_smul, ofReal_inv, ofReal_neg, inv_neg, neg_mul_neg]
  rfl

lemma integral_pulse {D : ℝ} (hd : 1000 ≤ D) (s K : ℝ) (n : ℕ) {h : ℕ} (hh : h ∈ ns) :
    (∫ a in unitInterval, pulse D s K n h a) =
      root n ^ h * ((s:ℂ) * K * (D:ℂ)⁻¹ * saddle s) := by
  unfold pulse localModel amplitude
  rw [setIntegral_indicator (show MeasurableSet (window D (center (17,h))) from measurableSet_Icc),
    Set.inter_eq_self_of_subset_right (window_sub hd (main_chart hh)),
    integral_const_mul, translate_wave hd]
  ring

theorem integral_model {D : ℝ} (hd : 1000 ≤ D) (s K : ℝ) (n : ℕ) :
    (∫ a in unitInterval, model D s K n a) =
      period (root n) * ((s:ℂ) * K * (D:ℂ)⁻¹ * saddle s) := by
  have hi (h : ℕ) (_ : h ∈ ns) :
      Integrable (pulse D s K n h) (volume.restrict unitInterval) := int_pulse D s K n h
  unfold model period
  rw [integral_finsetSum ns hi, Finset.sum_congr rfl (fun _ hh => integral_pulse hd s K n hh),
    Finset.sum_mul]

lemma integral_model_lower {D s K : ℝ} (hd : 1000 ≤ D) (hs : 12 ≤ s) (hk : 0 < K) (n : ℕ) :
    (3/2)*(K/D) < ‖∫ a in unitInterval, model D s K n a‖ := by
  have hp : 0 < D := by linarith
  have hsp : 0 < s := by linarith
  rw [integral_model hd]
  simp only [norm_mul, norm_inv, norm_real, Real.norm_eq_abs,
    abs_of_pos hp, abs_of_pos hsp, abs_of_pos hk]
  have h1 := period_lower (root_pow n)
  have h2 := saddle_lower hs
  have h3 : 1 < s*‖saddle s‖ := by rw [mul_comm]; exact (div_lt_iff₀ hsp).mp h2
  calc
    _ < ‖period (root n)‖ * (K/D) := mul_lt_mul_of_pos_right h1 (by positivity)
    _ < ‖period (root n)‖ * (K/D) * (s*‖saddle s‖) := by
      apply lt_mul_of_one_lt_right _ h3
      positivity
    _ = _ := by ring

theorem nonzero_of_arc_estimates {n : ℕ} {r D s K : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hd : 1000 ≤ D) (hs : 12 ≤ s) (hk : 0 < K)
    (he : ArcEstimates n r D s K) : c n ≠ 0 := by
  have hbound : ∀ᵐ a ∂volume.restrict unitInterval,
      ‖circleFn r n a - model D s K n a‖ ≤ envelope D K a :=
    (ae_restrict_mem (show MeasurableSet unitInterval from measurableSet_Icc)).mono
      (fun _ ha => residual_bound hd hk he ha)
  have h := norm_integral_le_of_norm_le (int_budget D K) hbound
  rw [integral_sub (int_circle hr hr1 n) (int_model D s K n), integral_budget hd] at h
  apply circle_nonzero hr hr1 n
  intro hz
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hz
  change (∫ a in unitInterval, circleFn r n a) = 0 at hz
  rw [hz, zero_sub, norm_neg] at h
  have hpos : 0 < K/D := by positivity
  linarith [integral_model_lower hd hs hk n]

end A276517

/-! Uniform scalar estimates from T=700 onwards. -/
namespace A276517

def rhoT (T : ℝ) := Real.exp (-(1/T^2))
def scaleD (T : ℝ) := 2*Real.pi*T^2
def scaleK (T s : ℝ) := (2*Real.pi*T) * Real.exp (s^2) / (17*s)

def den (k : ℕ) : ℝ :=
  if k = 17 then 17 else if k = 24 then 12 else if k = 33 then 33 else
    if k = 40 then 20 else 28

def upperA (k : ℕ) : ℝ :=
  if k = 17 then 0 else if k = 24 then 183/1000 else if k = 33 then 193/1000 else
    if k = 40 then 1951/10000 else 175/1000

def upperB (k : ℕ) : ℝ :=
  if k = 17 then 1/1000 else if k = 24 then 1/1000 else if k = 33 then 12/1000 else
    if k = 40 then 14/100 else 34/10

lemma den_pos (k : ℕ) : 0 < den k := by
  unfold den
  split_ifs <;> norm_num

lemma upperA_le (k : ℕ) : upperA k ≤ 1951/10000 := by
  unfold upperA
  split_ifs <;> norm_num

lemma exp_nat_bound (n : ℕ) : (2718 / 1000 : ℝ) ^ n ≤ Real.exp n := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
    (show (2718:ℝ)/1000 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) n
  rwa [← Real.exp_nat_mul, mul_one] at h

lemma exp_at_749 : 1775 ≤ Real.exp (749/100) := by
  have hl : (1625:ℝ)/1000 ≤ Real.exp (49/100) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 49/100) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [show (749:ℝ)/100 = ((7:ℕ):ℝ) + 49/100 by norm_num, Real.exp_add]
  refine le_trans ?_ (mul_le_mul (exp_nat_bound 7) hl (by norm_num) (Real.exp_pos _).le)
  norm_num

lemma exp_at_9 : 8000 ≤ Real.exp 9 := by
  have h := exp_nat_bound 9
  norm_num at h
  exact le_trans (by norm_num) h

lemma exp_at_10 : 20000 ≤ Real.exp 10 := by
  have h := exp_nat_bound 10
  norm_num at h
  exact le_trans (by norm_num) h

lemma exp_at_18 : 64000000 ≤ Real.exp 18 := by
  rw [show (18:ℝ) = 9 + 9 by norm_num, Real.exp_add]
  nlinarith [exp_at_9]

lemma linear_scale {T a b c E : ℝ} (ht : 700 ≤ T)
    (hb : 0 ≤ b) (hc : 1/700 ≤ c) (he : 700*a ≤ b*Real.exp (700*c-E)) :
    T*a ≤ b*Real.exp (c*T-E) := by
  have h1 : T/700 ≤ Real.exp (c*(T-700)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith
  calc
    T*a = T/700 * (700*a) := by ring
    _ ≤ T/700 * (b*Real.exp (700*c-E)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ Real.exp (c*(T-700)) * (b*Real.exp (700*c-E)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = b * Real.exp (c*T-E) := by
      rw [mul_left_comm, ← Real.exp_add]
      ring_nf

lemma scalar_initial (p : ℕ × ℕ) :
    700*(17/(56*den p.1)) ≤
      (weight p : ℝ)/1000 * Real.exp (700*(206/1000-upperA p.1)-upperB p.1) := by
  by_cases h1 : p.1 = 40
  · norm_num [weight, den, upperA, upperB, h1]
    linarith [exp_at_749]
  by_cases h2 : p.1 = 33
  · have h := exp_at_9.trans (Real.exp_le_exp.mpr
      (by norm_num : (9:ℝ) ≤ 700*(206/1000-193/1000)-12/1000))
    simp only [weight, den, upperA, upperB, h2]
    norm_num
    linarith
  have h : 10 ≤ 700*(206/1000-upperA p.1)-upperB p.1 := by
    unfold upperA upperB
    split_ifs <;> norm_num
  have hi := exp_at_10.trans (Real.exp_le_exp.mpr h)
  have hw : weight p = 1 := if_neg h1
  rw [hw, Nat.cast_one]
  have hd : 12 ≤ den p.1 := by unfold den; split_ifs <;> norm_num
  have hl : 17/(56*den p.1) ≤ (17:ℝ)/(56*12) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith

lemma scale_bounds {T s : ℝ} (ht : 700 ≤ T) (hs : 0 ≤ s)
    (hlo : 206/1000*T ≤ s^2) (hhi : s^2 ≤ 207/1000*T) :
    12 ≤ s ∧ s ≤ T/56 ∧ 1000 ≤ scaleD T ∧ 0 < scaleK T s := by
  have h12 : 12 ≤ s := by nlinarith
  refine ⟨h12, ?_, ?_, ?_⟩
  · nlinarith
  · unfold scaleD
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg T)]
  · have hp : 0 < s := by linarith
    unfold scaleK
    positivity

lemma secondary_scalars {T s : ℝ} (ht : 700 ≤ T) (hs : 12 ≤ s)
    (hu : s ≤ T/56) (hlo : 206/1000*T ≤ s^2) (p : ℕ × ℕ) :
    2*Real.pi*T / den p.1 * Real.exp (upperA p.1*T + upperB p.1) ≤
      (weight p : ℝ) * scaleK T s / 1000 := by
  have h := linear_scale ht (by positivity : 0 ≤ (weight p : ℝ)/1000)
    (show 1/700 ≤ 206/1000-upperA p.1 by linarith [upperA_le p.1])
    (scalar_initial p)
  have hd := den_pos p.1
  have hp : 0 < s := by linarith
  have h1 : s*17 / den p.1 ≤ (weight p : ℝ)/1000 *
      Real.exp (s^2-(upperA p.1*T+upperB p.1)) := by
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (by positivity)))
    field_simp
    linarith
  rw [Real.exp_sub] at h1
  unfold scaleK
  field_simp at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.pi * T by positivity)]

lemma minor_scalars {T s : ℝ} (ht : 700 ≤ T) (hs : 12 ≤ s)
    (hu : s ≤ T/56) (hlo : 206/1000*T ≤ s^2) :
    Real.exp (18/100*T) ≤ scaleK T s / (100 * scaleD T) := by
  have hp : 0 < s := by linarith
  have h1 : T/700 ≤ Real.exp (13/1000*(T-700)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith
  have h2 := mul_le_mul exp_at_18 (pow_le_pow_left₀ (by positivity) h1 2)
    (sq_nonneg _) (Real.exp_pos _).le
  rw [sq, sq, ← Real.exp_add, ← Real.exp_add] at h2
  have h3 : 1700*s*T ≤ Real.exp (s^2-18/100*T) := by
    refine le_trans ?_ (h2.trans (Real.exp_le_exp.mpr (by linarith)))
    nlinarith
  rw [Real.exp_sub] at h3
  unfold scaleD scaleK
  field_simp at h3 ⊢
  nlinarith

lemma peak_scalars {T s : ℝ} (ht : 700 ≤ T) (hu : s ≤ T/56) :
    40 * Real.exp (-(34/1000*T)) ≤ 1 ∧
    s*80*Real.exp (-(34/1000*T)) ≤ 1/1000 := by
  have h0 := exp_at_18.trans (Real.exp_le_exp.mpr (by norm_num : (18:ℝ) ≤ 700*(34/1000)-0))
  have h := linear_scale ht (by norm_num : (0:ℝ) ≤ 1/1000)
    (by norm_num : (1:ℝ)/700 ≤ 34/1000)
    (show (700:ℝ)*(80/56) ≤ 1/1000*Real.exp (700*(34/1000)-0) by linarith)
  rw [sub_zero] at h
  rw [Real.exp_neg]
  constructor <;> rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] <;> linarith

end A276517

namespace A276517
open Complex

/-- The normalized Gauss average G_k(jh,0). -/
def gauss (p : ℕ × ℕ) (j : ℕ) : ℂ :=
  (p.1 : ℂ)⁻¹ * ∑ a ∈ Finset.range p.1,
    exp (2 * Real.pi * I * ((j:ℂ)*p.2*a^2/p.1))

/-- The constant A_{h,k} at p=(k,h). -/
def leading (p : ℕ × ℕ) : ℂ :=
  -(Real.sqrt Real.pi : ℂ) / 2 *
    ∑' i : ℕ, gauss p (i+1) / (((i:ℂ)+1) * (Real.sqrt ((i:ℝ)+1) : ℂ))

def dominant : ℝ := (leading (17,3)).re

def term17 (j : ℕ) (h : ℤ) (a : ℕ) :=
  exp (2 * Real.pi * I * ((j:ℂ) * h * (a:ℂ)^2/17))

lemma term_congr {j a b : ℕ} {h k : ℤ}
    (hu : (h*(a:ℤ)^2)%17 = (k*(b:ℤ)^2)%17) :
    term17 j h a = term17 j k b := by
  have hd : 17 ∣ h*(a:ℤ)^2 - k*(b:ℤ)^2 := by omega
  obtain ⟨m,hm⟩ := hd
  have hm' : (h:ℂ)*(a:ℂ)^2 - (k:ℂ)*(b:ℂ)^2 = 17*(m:ℂ) := by exact_mod_cast hm
  refine exp_eq_exp_iff_exists_int.mpr ⟨(j:ℤ)*m, ?_⟩
  push_cast
  linear_combination (2 * (Real.pi:ℂ) * I * j / 17) * hm'

/-- This relation exhibits two mutually inverse permutations of the 17 entries. -/
def PermWitness (h : ℤ) (u v : ℕ) : Prop :=
  ∀ a ∈ Finset.range 17, v*(u*a%17)%17 = a ∧ u*(v*a%17)%17 = a ∧
    (h*(a:ℤ)^2)%17 = (3*((u*a%17:ℕ):ℤ)^2)%17

instance (h : ℤ) (u v : ℕ) : Decidable (PermWitness h u v) := by
  unfold PermWitness
  infer_instance

lemma reindex17 {j : ℕ} {h : ℤ} {u v : ℕ} (hw : PermWitness h u v) :
    (∑ a ∈ Finset.range 17, term17 j h a) = ∑ a ∈ Finset.range 17, term17 j 3 a := by
  exact Finset.sum_bij' (fun a _ => u*a%17) (fun a _ => v*a%17)
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
    (fun a ha => (hw a ha).1) (fun a ha => (hw a ha).2.1)
    (fun a ha => term_congr (hw a ha).2.2)

lemma gauss17 (j h : ℕ) :
    gauss (17,h) j = (17:ℂ)⁻¹ * ∑ a ∈ Finset.range 17, term17 j h a := by
  simp [gauss,term17]

set_option maxHeartbeats 3000000 in
lemma gauss_same {h : ℕ} (hh : h ∈ ns) (j : ℕ) :
    gauss (17,h) j = gauss (17,3) j := by
  have hall : ∀ h ∈ ns, ∃ u ∈ Finset.range 17, ∃ v ∈ Finset.range 17, PermWitness h u v := by
    unfold ns
    decide
  obtain ⟨u,_,v,_,hu⟩ := hall h hh
  rw [gauss17, gauss17, reindex17 hu]
  norm_num

lemma conj_two : (starRingEnd ℂ) 2 = 2 := by simpa only [Nat.cast_ofNat] using map_natCast (starRingEnd ℂ) 2
lemma conj_three : (starRingEnd ℂ) 3 = 3 := by simpa only [Nat.cast_ofNat] using map_natCast (starRingEnd ℂ) 3
lemma conj_17 : (starRingEnd ℂ) 17 = 17 := by simpa only [Nat.cast_ofNat] using map_natCast (starRingEnd ℂ) 17

lemma gauss_real (j : ℕ) : (starRingEnd ℂ) (gauss (17,3) j) = gauss (17,3) j := by
  have h0 : PermWitness (-3) 4 13 := by decide
  have he (a : ℕ) : (starRingEnd ℂ) (term17 j 3 a) = term17 j (-3) a := by
    unfold term17
    rw [← exp_conj]
    congr 1
    simp [conj_two, conj_three, conj_17]
    ring
  rw [gauss17, map_mul, map_sum]
  push_cast
  simp_rw [he]
  rw [reindex17 h0]
  simp [conj_17]

lemma leading_real : leading (17,3) = (dominant:ℂ) := by
  have hstar (f : ℕ → ℂ) :
      (starRingEnd ℂ) (∑' i, f i) = ∑' i, (starRingEnd ℂ) (f i) := conjCLE.map_tsum
  have h : (starRingEnd ℂ) (leading (17,3)) = leading (17,3) := by
    unfold leading
    rw [map_mul, hstar]
    simp [gauss_real, conj_two]
  apply Complex.ext
  · simp [dominant]
  · simpa using conj_eq_iff_im.mp h

theorem equal_peaks {h : ℕ} (hh : h ∈ ns) : leading (17,h) = (dominant:ℂ) := by
  rw [← leading_real]
  unfold leading
  simp_rw [gauss_same hh]

end A276517

/-! Explicit remaining analytic inputs. The Fourier coefficient, phase
noncancellation, saddle integral, and arc geometry are already proved. -/

namespace A276517
open Complex OMA.S_oeis_a276517

def offset (T : ℝ) (p : ℕ × ℕ) (a : ℝ) := -scaleD T * (a - center p)

def kernel (T : ℝ) (p : ℕ × ℕ) (a : ℝ) (B : ℂ) : ℂ :=
  ((2*Real.pi*T/den p.1 : ℝ) : ℂ) * rightInvSqrt (offset T p a) *
    exp ((T:ℂ) * leading p * rightInvSqrt (offset T p a) + B)

/-- The remaining analytic work is split into four distinct propositions.
No field here contains the original coefficient or its nonvanishing. -/
structure AnalyticInputs : Prop where
  range : 206/1000 ≤ dominant ∧ dominant ≤ 207/1000
  second : ∀ p ∈ charts, (p.1 ≠ 17 ∨ p.2 ∉ ns) → ∀ y : ℝ, |y| ≤ 2 →
    (leading p * rightInvSqrt y).re ≤ upperA p.1
  transform : ∀ T : ℝ, 700 ≤ T → ∀ p ∈ charts, ∀ a ∈ window (scaleD T) (center p),
    ∃ B : ℂ, product (rhoT T) a = kernel T p a B ∧
      ‖B‖ ≤ upperB p.1 ∧ (p.1 = 17 → ‖B‖ ≤ 40 * Real.exp (-(34/1000*T)))
  minor : ∀ T : ℝ, 700 ≤ T → ∀ a ∈ unitInterval,
    (∀ p ∈ charts, a ∉ window (scaleD T) (center p)) →
    ‖product (rhoT T) a‖ ≤ Real.exp (18/100*T)

lemma offset_bound {T a : ℝ} {p : ℕ × ℕ} (hd : 1000 ≤ scaleD T)
    (ha : a ∈ window (scaleD T) (center p)) : |offset T p a| ≤ 2 := by
  have hp : 0 < scaleD T := by linarith
  have hm : scaleD T * (2/scaleD T) = 2 := by field_simp
  unfold offset
  rw [abs_le]
  constructor <;> nlinarith [ha.1, ha.2]

lemma norm_kernel {T a : ℝ} {p : ℕ × ℕ} {B : ℂ} (ht : 700 ≤ T)
    (hb : ‖B‖ ≤ upperB p.1)
    (ha : (leading p * rightInvSqrt (offset T p a)).re ≤ upperA p.1) :
    ‖kernel T p a B‖ ≤ 2*Real.pi*T / den p.1 * Real.exp (upperA p.1*T + upperB p.1) := by
  have hd := den_pos p.1
  have hp : 0 ≤ 2*Real.pi*T/den p.1 := by positivity
  unfold kernel
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hp, norm_exp, add_re,
      mul_assoc (T:ℂ), mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  apply mul_le_mul (mul_le_of_le_one_right hp (norm_rightInvSqrt_le _)) _ (Real.exp_pos _).le hp
  apply Real.exp_le_exp.mpr
  exact add_le_add (by rw [mul_comm (upperA p.1)]; exact mul_le_mul_of_nonneg_left ha (by positivity))
    ((re_le_norm B).trans hb)

lemma peak_identity {s T : ℝ} {n h : ℕ} (a : ℝ) (B : ℂ)
    (hs : 12 ≤ s) (hsq : s^2 = dominant*T) (hn : s^2*T^2 = 2*(n:ℝ))
    (hl : leading (17,h) = (dominant:ℂ)) :
    kernel T (17,h) a B * character n a =
      localModel (scaleD T) s (scaleK T s) n h a * exp B := by
  let y := offset T (17,h) a
  have hs0 : (s:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hn' : (s:ℂ)^2*(T:ℂ)^2 = 2*(n:ℂ) := by exact_mod_cast hn
  have hsq' : (s:ℂ)^2 = dominant*(T:ℂ) := by exact_mod_cast hsq
  have hy : (y:ℂ) = -(2*(Real.pi:ℂ)*(T:ℂ)^2)*((a:ℂ) - (h:ℂ)/17) := by
    simp [y, offset, scaleD, center]
  have hp : (T:ℂ)*leading (17,h)*rightInvSqrt y + B +
        -((n:ℂ)*(2*Real.pi*I))*a =
      (s:ℂ)^2 + (h:ℂ)*(-((n:ℂ)*(2*Real.pi*I))/17) + argS s y + B := by
    unfold argS
    rw [hl, hy]
    linear_combination -rightInvSqrt y * hsq' +
      ((Real.pi:ℂ)*I*((a:ℂ)-(h:ℂ)/17)) * hn'
  have ha : (s:ℂ) * scaleK T s =
      ((2*Real.pi*T/den 17 : ℝ) : ℂ) * exp ((s:ℂ)^2) := by
    unfold scaleK
    rw [ofReal_div, ofReal_mul, ofReal_exp, ofReal_pow]
    norm_num [den]
    field_simp
  change ((2*Real.pi*T/den 17 : ℝ) : ℂ) * rightInvSqrt y *
      exp ((T:ℂ)*leading (17,h)*rightInvSqrt y+B) * exp (-((n:ℂ)*(2*Real.pi*I))*a) =
      ((s:ℂ)*scaleK T s * root n ^ h) * (rightInvSqrt y * exp (argS s y)) * exp B
  rw [mul_assoc, ← exp_add, hp, ha, root, ← exp_nat_mul, exp_add, exp_add, exp_add]
  ring

lemma norm_model_value {s T : ℝ} {n h : ℕ} (hs : 12 ≤ s) (hk : 0 < scaleK T s)
    (a : ℝ) : ‖localModel (scaleD T) s (scaleK T s) n h a‖ ≤ s * scaleK T s := by
  have hp : 0 < s := by linarith
  have hn : ‖root n‖ = 1 := by simp [root, norm_exp]
  have hw (y : ℝ) : ‖wave s y‖ ≤ 1 := by
    rw [wave, norm_mul, norm_exp, argS_re]
    exact mul_le_one₀ (norm_rightInvSqrt_le _) (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (sub_nonpos.mpr (ar_le_one _))))
  unfold localModel amplitude
  simp only [norm_mul, norm_pow, hn, one_pow, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hk,
    abs_of_pos hp]
  exact mul_le_of_le_one_right (by positivity) (hw _)

lemma derive_estimates (hi : AnalyticInputs) {n : ℕ} {s T : ℝ}
    (ht : 700 ≤ T) (hs : 12 ≤ s) (hu : s ≤ T/56) (hd : 1000 ≤ scaleD T)
    (hk : 0 < scaleK T s) (hsq : s^2 = dominant*T) (hn : s^2*T^2 = 2*(n:ℝ)) :
    ArcEstimates n (rhoT T) (scaleD T) s (scaleK T s) := by
  have hlo : 206/1000*T ≤ s^2 := by
    rw [hsq]
    exact mul_le_mul_of_nonneg_right hi.range.1 (by positivity)
  constructor
  · intro h hh a ha
    obtain ⟨B,hB,_,hE⟩ := hi.transform T ht (17,h) (main_chart hh) a ha
    have h1 := hE rfl
    have h2 := peak_scalars ht hu
    rw [circleFn, hB, peak_identity a B hs hsq hn (equal_peaks hh),
      ← mul_sub_one, norm_mul]
    refine le_trans (mul_le_mul (norm_model_value hs hk a)
      (norm_exp_sub_one_le (h1.trans h2.1)) (norm_nonneg _) (by positivity)) ?_
    have h3 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ 2*s*scaleK T s by positivity)
    have h4 := mul_le_mul_of_nonneg_right h2.2 hk.le
    nlinarith
  · intro p hp hsec a ha
    obtain ⟨B,hB,hE,_⟩ := hi.transform T ht p hp a ha
    rw [circleFn, hB, norm_mul, norm_character, mul_one]
    exact (norm_kernel ht hE (hi.second p hp hsec _ (offset_bound hd ha))).trans
      (secondary_scalars ht hs hu hlo p)
  · intro a ha hminor
    rw [circleFn, norm_mul, norm_character, mul_one]
    exact (hi.minor T ht a ha hminor).trans (minor_scalars ht hs hu hlo)

theorem tail_nonzero (hi : AnalyticInputs) {n : ℕ} (hn : 36000000 < n) : c n ≠ 0 := by
  have hn' : (36000000:ℝ) < n := by exact_mod_cast hn
  have ha : 0 < dominant := by linarith [hi.range.1]
  let T : ℝ := (2*(n:ℝ)/dominant) ^ (((3:ℕ):ℝ)⁻¹)
  have hT : T^3 = 2*(n:ℝ)/dominant :=
    Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have ht : 700 ≤ T := by
    by_contra! h
    have hp : 0 ≤ T := Real.rpow_nonneg (by positivity) _
    have h1 := pow_le_pow_left₀ hp h.le 3
    rw [hT, div_le_iff₀ ha] at h1
    linarith [hi.range.2]
  let s := Real.sqrt (dominant * T)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s^2 = dominant * T := Real.sq_sqrt (by positivity)
  have hlo : 206/1000*T ≤ s^2 := hsq.symm ▸ mul_le_mul_of_nonneg_right hi.range.1 (by positivity)
  have hhi : s^2 ≤ 207/1000*T := hsq.symm ▸ mul_le_mul_of_nonneg_right hi.range.2 (by positivity)
  obtain ⟨hs,hu,hd,hk⟩ := scale_bounds ht hs0 hlo hhi
  have heq : s^2*T^2 = 2*(n:ℝ) := by
    rw [hsq, mul_assoc, ← pow_succ', hT]
    field_simp
  have hr : rhoT T < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  exact nonzero_of_arc_estimates (Real.exp_pos _).le hr hd hs hk
    (derive_estimates hi ht hs hu hd hk hsq heq)

/-- The finite computation left to certify in the Lean kernel. -/
def FiniteScan : Prop :=
  ∀ n : ℕ, 7169 < n → n ≤ 36000000 → dp 6000 n ≠ 0

/-- Conditional implication with precisely the imported target as conclusion.
The imported placeholder proof does not occur in its dependencies. -/
theorem reduction (hf : FiniteScan) (hi : AnalyticInputs) :
    type_of% @OMA.S_oeis_a276517.main := by
  intro n hn
  by_cases h : n ≤ 36000000
  · exact finite_nonzero h (hf n hn h)
  · exact tail_nonzero hi (not_le.mp h)

end A276517

/-! Rigorous enclosures for the residue-class weights of all major arcs. -/
namespace A276517
namespace Wt

open Filter Topology Real

def f (x : ℝ) : ℝ := 1 / (√x)^3
def lo (k x : ℝ) : ℝ := 2 / (k*√x) + f x / 2
def hi (k x : ℝ) : ℝ := 2 / (k*√(x-k/2))

lemma lo_step {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    lo k x - lo k (x+k) ≤ f x := by
  let a := √x
  let b := √(x+k)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hd : b^2 - a^2 = k := by
    unfold a b
    rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
    ring
  have he : 2 / (k*a) - 2 / (k*b) = 2 / (a*b*(a+b)) := by
    field_simp
    linarith
  have hh : 2 / (a*b*(a+b)) ≤ (1/a^3+1/b^3)/2 := by
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg (a-b))
      (show 0 ≤ a^2+3*a*b+b^2 by positivity)]
  change 2/(k*a) + 1/a^3/2 - (2/(k*b) + 1/b^3/2) ≤ 1/a^3
  linarith

lemma hi_step {k x : ℝ} (hk : 0 < k) (hx : k/2 < x) :
    f x ≤ hi k x - hi k (x+k) := by
  have hx0 : 0 < x := by linarith
  let a := √(x-k/2)
  let b := √(x+k-k/2)
  let c := √x
  have ha : 0 < a := sqrt_pos.mpr (by linarith)
  have hb : 0 < b := sqrt_pos.mpr (by linarith)
  have hc : 0 < c := sqrt_pos.mpr hx0
  have ha2 : a^2 = x-k/2 := sq_sqrt (by linarith)
  have hb2 : b^2 = x+k-k/2 := sq_sqrt (by linarith)
  have hc2 : c^2 = x := sq_sqrt hx0.le
  have he : 2 / (k*a) - 2 / (k*b) = 2 / (a*b*(a+b)) := by
    field_simp
    linarith
  have h1 : a*b ≤ c^2 := by nlinarith [sq_nonneg (a-b)]
  have h2 : a+b ≤ 2*c := by nlinarith
  change 1/c^3 ≤ 2/(k*a) - 2/(k*b)
  rw [he]
  field_simp
  nlinarith only [mul_le_mul h1 h2 (by positivity : 0 ≤ a+b) (sq_nonneg c)]

def w (k a : ℕ) : ℝ := ∑' i : ℕ, f (a+(k:ℝ)*i)

lemma positive (x : ℝ) : 0 ≤ f x := by unfold f; positivity

lemma lower_sum {k a : ℕ} (hk : 0 < k) (ha : 0 < a) (N : ℕ) :
    lo k a - lo k (a+(k:ℝ)*N) ≤ ∑ i ∈ Finset.range N, f (a+(k:ℝ)*i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    linarith [lo_step (show (0:ℝ) < k by positivity)
      (show (0:ℝ) < a+(k:ℝ)*N by positivity)]

lemma upper_sum {k a : ℕ} (hk : 0 < k) (ha : k < 2*a) (N : ℕ) :
    ∑ i ∈ Finset.range N, f (a+(k:ℝ)*i) ≤ hi k a - hi k (a+(k:ℝ)*N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    have hap : (k:ℝ) < 2*a := by exact_mod_cast ha
    linarith [hi_step (show (0:ℝ) < k by positivity)
      (show (k:ℝ)/2 < a+(k:ℝ)*N by linarith [show (0:ℝ) ≤ k*(N:ℝ) by positivity])]

lemma tail_bound {k a : ℕ} (hk : 0 < k) (ha : k < 2*a) :
    lo k a ≤ w k a ∧ w k a ≤ hi k a := by
  have ha' : 0 < a := by omega
  have hs : ∀ N : ℕ, ∑ i ∈ Finset.range N, f (a+(k:ℝ)*i) ≤ hi k a :=
    fun n ↦ (upper_sum hk ha n).trans (sub_le_self _ (by unfold hi; positivity))
  refine ⟨?_, Real.tsum_le_of_sum_range_le (fun _ ↦ positive _) hs⟩
  have ht : Tendsto (fun n : ℕ ↦ √(a+(k:ℝ)*n)) atTop atTop := by
    apply Real.tendsto_sqrt_atTop.comp
    exact tendsto_atTop_mono (fun i ↦ show (i:ℝ) ≤ a+(k:ℝ)*i by
      have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [Nat.cast_nonneg (α := ℝ) i]) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ lo k (a+(k:ℝ)*n)) atTop (𝓝 0) := by
    have hi := tendsto_inv_atTop_zero.comp ht
    have he (x : ℝ) : lo k x = (2/(k:ℝ))*(√x)⁻¹ + ((√x)⁻¹)^3/2 := by
      simp [lo, f, div_eq_mul_inv, mul_assoc, inv_pow, mul_comm, mul_left_comm]
    simp_rw [he]
    simpa only [Function.comp_def, mul_zero, zero_pow, zero_div, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true] using
      (hi.const_mul (2/(k:ℝ))).add ((hi.pow 3).div_const 2)
  have ht1 := (summable_of_sum_range_le (fun _ ↦ positive _) hs).hasSum.tendsto_sum_nat
  have ht2 := tendsto_const_nhds (x := lo k a) |>.sub hlim
  rw [sub_zero] at ht2
  exact le_of_tendsto_of_tendsto' ht2 ht1 (lower_sum hk ha')

lemma summable_step {k a : ℕ} (hk : 0 < k) (ha : 0 < a) :
    Summable (fun i : ℕ ↦ f (a+(k:ℝ)*i)) := by
  apply summable_of_sum_range_le (fun _ ↦ positive _) (c := hi (↑(1:ℕ)) (↑(1:ℕ)))
  intro n
  refine le_trans (Finset.sum_le_sum (g := fun i : ℕ ↦ f ((1:ℕ)+(↑(1:ℕ):ℝ)*i)) ?_)
    ((upper_sum (by decide : 0 < 1) (by decide : 1 < 2*1) n).trans
      (sub_le_self _ (by unfold hi; positivity)))
  intro i _
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1:ℝ) ≤ a := by exact_mod_cast ha
  unfold f
  push_cast
  gcongr

end Wt
end A276517

namespace A276517.Wt

def D : ℕ := 10^12
theorem D_pos : 0 < D := by decide
theorem D_real : 0 < (D:ℝ) := by exact_mod_cast D_pos

def isqrt (u v : ℕ) : ℕ := Nat.sqrt (D^2*u/v)

def total (k a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total k a n + isqrt 1 ((a+k*n)^3)

def loInt (k m : ℕ) := isqrt ((4*m+k)^2) (4*k^2*m^3)
def hiInt (k m : ℕ) := isqrt 8 (k^2*(2*m-k))
def W (k a : ℕ) := total k a 64 + loInt k (a+k*64)

def WTest (k a : ℕ) : Prop :=
  hiInt k (a+k*64) + 65 ≤ loInt k (a+k*64) + 100000 ∧ W k a ≤ 3*D

instance (k a : ℕ) : Decidable (WTest k a) := by unfold WTest; infer_instance

lemma isqrt_bound (u v : ℕ) (hv : 0 < v) {x : ℝ} (hx : 0 ≤ x)
    (he : x^2 = (u:ℝ) / v) :
    isqrt u v ≤ (D:ℝ)*x ∧ (D:ℝ)*x ≤ (isqrt u v : ℝ)+1 := by
  let t := isqrt u v
  have hl : t^2 * v ≤ D^2*u := (Nat.le_div_iff_mul_le hv).mp (by
    rw [sq]; exact Nat.sqrt_le _)
  have hu : D^2*u < (t+1)^2*v := (Nat.div_lt_iff_lt_mul hv).mp (by
    rw [sq (t+1)]; exact Nat.lt_succ_sqrt _)
  have hl' : (t:ℝ)^2*v ≤ (D:ℝ)^2*u := by exact_mod_cast hl
  have hu' : (D:ℝ)^2*u < ((t:ℝ)+1)^2*v := by exact_mod_cast hu
  have hv' : (0:ℝ) < v := by positivity
  have hh : ((D:ℝ)*x)^2*v = (D:ℝ)^2*u := by rw [mul_pow, he]; field_simp
  have h1 : (t:ℝ)^2 ≤ ((D:ℝ)*x)^2 := le_of_mul_le_mul_right (hl'.trans_eq hh.symm) hv'
  have h2 : ((D:ℝ)*x)^2 ≤ ((t:ℝ)+1)^2 :=
    le_of_mul_le_mul_right (hh.trans_le hu'.le) hv'
  change (t:ℝ) ≤ _ ∧ _ ≤ (t:ℝ)+1
  constructor <;> nlinarith [show 0 ≤ (D:ℝ)*x by positivity, Nat.cast_nonneg (α := ℝ) t]

lemma f_bound (a : ℕ) (ha : 0 < a) :
    isqrt 1 (a^3) ≤ (D:ℝ)*f a ∧ (D:ℝ)*f a ≤ (isqrt 1 (a^3) : ℝ)+1 := by
  refine isqrt_bound 1 (a^3) (by positivity) (positive _) ?_
  unfold f
  rw [div_pow, ← pow_mul, mul_comm (3:ℕ), pow_mul, Real.sq_sqrt (by positivity)]
  norm_num

lemma lo_bound (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    loInt k m ≤ (D:ℝ)*lo k m := by
  refine (isqrt_bound ((4*m+k)^2) (4*k^2*m^3) (by positivity)
    (x := lo k m) (by unfold lo f; positivity) ?_).1
  have hs : Real.sqrt m ^ 2 = (m:ℝ) := Real.sq_sqrt (by positivity)
  unfold lo f
  push_cast
  field_simp
  ring_nf
  simp [show Real.sqrt m ^ 6 = (m:ℝ)^3 by rw [show 6 = 2*3 from rfl, pow_mul, hs],
    show Real.sqrt m ^ 4 = (m:ℝ)^2 by rw [show 4 = 2*2 from rfl, pow_mul, hs], hs]
  ring

lemma hi_bound (k m : ℕ) (hk : 0 < k) (hm : k < 2*m) :
    (D:ℝ)*hi k m ≤ (hiInt k m:ℝ)+1 := by
  refine (isqrt_bound 8 (k^2*(2*m-k)) (by have := Nat.sub_pos_of_lt hm; positivity)
    (x := hi k m) (by unfold hi; positivity) ?_).2
  have hh : (k:ℝ) < 2*m := by exact_mod_cast hm
  unfold hi
  rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), Nat.cast_mul, Nat.cast_sub hm.le]
  push_cast
  have hp : 0 < 2*(m:ℝ)-(k:ℝ) := by linarith
  have hq : 0 < (m:ℝ)-(k:ℝ)/2 := by linarith
  field_simp
  ring

end A276517.Wt

namespace A276517.Wt

lemma prefix_bound {k a : ℕ} (ha : 0 < a) (n : ℕ) :
    total k a n ≤ (D:ℝ)*(∑ i ∈ Finset.range n, f (a+(k:ℝ)*i)) ∧
    (D:ℝ)*(∑ i ∈ Finset.range n, f (a+(k:ℝ)*i)) ≤ (total k a n:ℝ) + n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hv := f_bound (a+k*n) (by omega)
    rw [total, Finset.sum_range_succ, Nat.cast_add, Nat.cast_succ, mul_add]
    have he : (↑(a+k*n):ℝ) = a+(k:ℝ)*n := by push_cast; rfl
    rw [he] at hv
    constructor <;> linarith

lemma w_split {k a : ℕ} (hk : 0 < k) (ha : 0 < a) (n : ℕ) :
    w k a = (∑ i ∈ Finset.range n, f (a+(k:ℝ)*i)) + w k (a+k*n) := by
  unfold w
  rw [← (summable_step hk ha).sum_add_tsum_nat_add n]
  congr 1
  apply tsum_congr
  intro i
  congr 1
  push_cast
  ring

theorem valid {k a : ℕ} (hk : 0 < k) (ha : 0 < a) (ht : WTest k a) :
    W k a ≤ (D:ℝ)*w k a ∧ (D:ℝ)*w k a ≤ (W k a : ℝ)+100000 := by
  let m := a+k*64
  have hm : k < 2*m := by unfold m; omega
  have hl := lo_bound k m hk (by omega)
  have hu := hi_bound k m hk hm
  have hw := tail_bound hk hm
  have hl' := hl.trans (mul_le_mul_of_nonneg_left hw.1 D_real.le)
  have hu' := (mul_le_mul_of_nonneg_left hw.2 D_real.le).trans hu
  have hp := prefix_bound (k := k) ha 64
  have hi : (hiInt k m:ℝ) + 65 ≤ (loInt k m:ℝ) + 100000 := by exact_mod_cast ht.1
  rw [w_split hk ha 64, mul_add, W, Nat.cast_add]
  norm_num only [Nat.cast_ofNat] at hp
  change (total k a 64:ℝ) + loInt k m ≤ _ ∧ _ ≤ (total k a 64:ℝ) + loInt k m + 100000
  constructor <;> linarith

end A276517.Wt

/-! A verified enclosure for a real and imaginary fixed-point table of roots of unity. -/
namespace A276517.Wt
open Complex

def point (p : ℤ × ℤ) : ℂ := ((p.1:ℂ)+(p.2:ℂ)*I)/D
def x0 (k : ℕ) : ℝ := 2*(3141592653589793/10^15)/(k:ℝ)
def oneRoot (k : ℕ) := exp ((2*Real.pi/(k:ℝ) : ℝ)*I)

lemma point_re (p : ℤ × ℤ) : (point p).re = (p.1:ℝ)/D := by norm_num [point, div_eq_mul_inv, D]
lemma point_im (p : ℤ × ℤ) : (point p).im = (p.2:ℝ)/D := by norm_num [point, div_eq_mul_inv, D]

lemma norm_oneRoot (k : ℕ) : ‖oneRoot k‖ = 1 := by simp [oneRoot, norm_exp]

lemma x0_range {k : ℕ} (hk : 17 ≤ k) : 0 ≤ x0 k ∧ x0 k ≤ 2/5 ∧
    |2*Real.pi/(k:ℝ)-x0 k| ≤ 1/10^15 := by
  have hk' : (17:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  unfold x0
  refine ⟨by positivity, (div_le_iff₀ hk0).mpr (by linarith), ?_⟩
  rw [← sub_div, abs_div, abs_of_pos hk0, div_le_iff₀ hk0, abs_le]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

def poly (t : ℝ) : ℂ := ∑ m ∈ Finset.range 12, ((t:ℂ)*I)^m / m.factorial

lemma poly_error {k : ℕ} (hk : 17 ≤ k) : ‖oneRoot k - poly (x0 k)‖ ≤ 1/(D:ℝ) := by
  obtain ⟨hp,hq,hr⟩ := x0_range hk
  let a : ℂ := (2*Real.pi/(k:ℝ) : ℝ)*I
  let b : ℂ := (x0 k : ℂ)*I
  have hb : ‖b‖ ≤ 2/5 := by simpa [b, norm_mul, abs_of_nonneg hp] using hq
  have hd : ‖a-b‖ ≤ 1/10^15 := by
    unfold a b
    rw [← sub_mul, norm_mul, norm_I, mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact hr
  have hs : ‖oneRoot k - exp b‖ ≤ 2*(1/10^15) := by
    have he : oneRoot k - exp b = (exp (a-b)-1)*exp b := by
      rw [sub_mul, ← exp_add, sub_add_cancel, one_mul]
      rfl
    rw [he, norm_mul, show ‖exp b‖ = 1 by simp [b, norm_exp], mul_one]
    exact (norm_exp_sub_one_le (by linarith : ‖a-b‖ ≤ 1)).trans (by linarith)
  have h1 := exp_bound (show ‖b‖ ≤ 1 by linarith) (by decide : 0 < 12)
  have h2 := pow_le_pow_left₀ (norm_nonneg b) hb 12
  change ‖exp b - poly (x0 k)‖ ≤ _ at h1
  norm_num [Nat.factorial] at h1
  refine (norm_sub_le_norm_sub_add_norm_sub (oneRoot k) (exp b) (poly (x0 k))).trans ?_
  unfold D
  push_cast
  linarith

lemma poly_real (t : ℝ) : (poly t).re =
    1-t^2/2+t^4/24-t^6/720+t^8/40320-t^10/3628800 := by
  norm_num [poly, Finset.sum_range_succ, Nat.factorial, pow_succ,
    div_eq_mul_inv, mul_re, mul_im]
  ring

lemma poly_imag (t : ℝ) : (poly t).im =
    t-t^3/6+t^5/120-t^7/5040+t^9/362880-t^11/39916800 := by
  norm_num [poly, Finset.sum_range_succ, Nat.factorial, pow_succ,
    div_eq_mul_inv, mul_re, mul_im]
  ring

end A276517.Wt

namespace A276517.Wt
open Complex

abbrev Pt := ℤ × ℤ

def Good (p : Pt) : Prop := |p.1| ≤ (D:ℤ) ∧ |p.2| ≤ (D:ℤ)

def Step (a b c : Pt) : Prop := Good b ∧
  |a.1*b.1 - a.2*b.2 - D * c.1| ≤ 4*(D:ℤ) ∧
  |a.1*b.2 + a.2*b.1 - D * c.2| ≤ 4*(D:ℤ)

instance (a b c : Pt) : Decidable (Step a b c) := by unfold Step Good; infer_instance

def RootStart (k : ℕ) (a : Pt) : Prop :=
  |(poly (x0 k)).re-(a.1:ℝ)/D| ≤ 1/(D:ℝ) ∧
  |(poly (x0 k)).im-(a.2:ℝ)/D| ≤ 1/(D:ℝ)

lemma start_error {k : ℕ} (hk : 17 ≤ k) {a : Pt} (h : RootStart k a) :
    ‖oneRoot k - point a‖ ≤ 3/(D:ℝ) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (poly (x0 k)) _).trans ?_
  refine (add_le_add (poly_error hk) (norm_le_abs_re_add_abs_im _)).trans ?_
  rw [sub_re, sub_im, point_re, point_im]
  refine (add_le_add le_rfl (add_le_add h.1 h.2)).trans ?_
  exact le_of_eq (by ring)

lemma good_bound {p : Pt} (h : Good p) : ‖point p‖ ≤ 2 := by
  have hx : |(p.1:ℝ)| ≤ (D:ℝ) := by exact_mod_cast h.1
  have hy : |(p.2:ℝ)| ≤ (D:ℝ) := by exact_mod_cast h.2
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [point_re, point_im, abs_div, abs_div, abs_of_pos D_real, ← add_div, div_le_iff₀ D_real]
  linarith

lemma step_error {a b c : Pt} (h : Step a b c) :
    ‖point a * point b - point c‖ ≤ 8/(D:ℝ) := by
  have hx : |(a.1:ℝ)*b.1-a.2*(b.2:ℝ)-D*(c.1:ℝ)| ≤ 4*(D:ℝ) := by exact_mod_cast h.2.1
  have hy : |(a.1:ℝ)*b.2+a.2*(b.1:ℝ)-D*(c.2:ℝ)| ≤ 4*(D:ℝ) := by exact_mod_cast h.2.2
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simp only [sub_re, sub_im, mul_re, mul_im, point_re, point_im]
  have hd := D_real
  rw [show (a.1:ℝ)/D * (b.1/D) - a.2/(D:ℝ) * (b.2/D) - c.1/(D:ℝ) =
      ((a.1:ℝ)*b.1-a.2*(b.2:ℝ)-D*(c.1:ℝ))/(D:ℝ)^2 by field_simp,
    show (a.1:ℝ)/D * (b.2/D) + a.2/(D:ℝ) * (b.1/D) - c.2/(D:ℝ) =
      ((a.1:ℝ)*b.2+a.2*(b.1:ℝ)-D*(c.2:ℝ))/(D:ℝ)^2 by field_simp,
    abs_div, abs_div, abs_of_pos (sq_pos_of_pos hd), ← add_div]
  refine (div_le_div_of_nonneg_right (add_le_add hx hy) (by positivity)).trans ?_
  field_simp
  linarith

structure RootCheck (k : ℕ) (u : ℕ → Pt) : Prop where
  lower : 17 ≤ k
  upper : k ≤ 56
  zero : u 0 = ((D:ℤ),0)
  start : RootStart k (u 1)
  steps : ∀ i ∈ Finset.range k, Step (u 1) (u i) (u (i+1))

theorem root_close {k : ℕ} {u : ℕ → Pt} (h : RootCheck k u) (j : ℕ) (hj : j ≤ k) :
    ‖oneRoot k ^ j - point (u j)‖ ≤ 14*j/(D:ℝ) := by
  induction j with
  | zero =>
    rw [h.zero]
    norm_num [point, D]
  | succ j ih =>
    have hs := h.steps j (Finset.mem_range.mpr hj)
    have hp := good_bound hs.1
    have ha := start_error h.lower h.start
    have hb := step_error hs
    have he : oneRoot k ^ (j+1) - point (u (j+1)) =
        oneRoot k * (oneRoot k ^ j - point (u j)) +
        (oneRoot k - point (u 1)) * point (u j) +
        (point (u 1)*point (u j)-point (u (j+1))) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hb).trans ?_)
    rw [norm_mul, norm_oneRoot, one_mul, norm_mul]
    have hd := mul_le_mul ha hp (norm_nonneg _) (by positivity)
    push_cast
    refine (add_le_add (add_le_add (ih (by omega)) hd) le_rfl).trans ?_
    exact le_of_eq (by ring)

end A276517.Wt

namespace A276517.Wt
open Complex

lemma root_power {k : ℕ} (hk : 0 < k) : oneRoot k ^ k = 1 := by
  rw [oneRoot, ← exp_nat_mul]
  convert exp_two_pi_mul_I using 2
  push_cast
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

lemma root_period {k : ℕ} (hk : 0 < k) (j : ℕ) :
    oneRoot k ^ j = oneRoot k ^ (j%k) := by
  conv_lhs => rw [← Nat.mod_add_div j k, pow_add, pow_mul, root_power hk, one_pow, mul_one]

lemma oneRoot_eval {k : ℕ} (hk : 0 < k) (j h a : ℕ) :
    exp (2*Real.pi*I*((j:ℂ)*h*a^2/k)) =
      oneRoot k ^ ((j*h%k)*a^2%k) := by
  rw [show j*h%k*a^2%k = (j*h*a^2)%k by simp [Nat.mod_mul_mod],
    ← root_period hk, oneRoot, ← exp_nat_mul]
  congr 1
  push_cast
  ring

def z (k r : ℕ) := ∑ a ∈ Finset.range k, oneRoot k ^ (r*a^2%k)

lemma gauss_eval {k : ℕ} (hk : 0 < k) (h j : ℕ) :
    gauss (k,h) j = (k:ℂ)⁻¹*z k (j*h%k) := by
  simp [gauss,z,oneRoot_eval hk]

lemma z_bound (k r : ℕ) : ‖z k r‖ ≤ (k:ℝ) := by
  unfold z
  refine (norm_sum_le _ _).trans ?_
  simp [norm_oneRoot]

lemma gauss_bound {k : ℕ} (hk : 0 < k) (h j : ℕ) : ‖gauss (k,h) j‖ ≤ 1 := by
  rw [gauss_eval hk, norm_mul, norm_inv, norm_natCast]
  exact (mul_le_mul_of_nonneg_left (z_bound _ _) (by positivity : 0 ≤ (k:ℝ)⁻¹)).trans
    (inv_mul_cancel₀ (by positivity : (k:ℝ) ≠ 0)).le

lemma residue_leading {k : ℕ} (hk : 0 < k) (h : ℕ) :
    leading (k,h) = -(Real.sqrt Real.pi:ℂ)/2 *
      ((k:ℂ)⁻¹*∑ i ∈ Finset.range k, (w k (i+1):ℂ) * z k ((i+1)*h%k)) := by
  let : NeZero k := ⟨hk.ne'⟩
  let g (i : ℕ) : ℂ := (f ((i:ℝ)+1) : ℂ) * gauss (k,h) (i+1)
  have hs : Summable g := by
    have h1 : Summable (fun i : ℕ ↦ f ((i:ℝ)+1)) := by
      simpa [add_comm] using summable_step (by decide : 0 < 1) (by decide : 0 < 1)
    refine h1.of_norm_bounded (fun i ↦ ?_)
    rw [show g i = _ from rfl, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (positive _)]
    exact mul_le_of_le_one_right (positive _) (gauss_bound hk _ _)
  have he (i : ℕ) : gauss (k,h) (i+1) / (((i:ℂ)+1)*(Real.sqrt ((i:ℝ)+1):ℂ)) = g i := by
    have hv : (Real.sqrt ((i:ℝ)+1):ℂ)^2 = (i:ℂ)+1 := by
      exact_mod_cast Real.sq_sqrt (by positivity : (0:ℝ) ≤ (i:ℝ)+1)
    unfold g f
    push_cast
    rw [pow_succ _ 2, hv]
    ring
  unfold leading
  simp_rw [he]
  let e := (Equiv.prodComm (Fin k) ℕ).trans (Nat.divModEquiv k).symm
  have hx : Summable (fun c ↦ g (e c)) := hs.comp_injective e.injective
  rw [← e.tsum_eq g, hx.tsum_prod, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hh (m : ℕ) : g (i.val+k*m) =
      (k:ℂ)⁻¹ * ((f ((i.val+1:ℕ)+(k:ℝ)*m):ℂ) * z k ((i.val+1)*h%k)) := by
    have hv : (i.val+k*m+1)*h%k = (i.val+1)*h%k := by
      rw [show (i.val+k*m+1)*h = (i.val+1)*h+k*(m*h) by ring]
      simp
    unfold g
    rw [gauss_eval hk, hv]
    push_cast
    rw [show (i.val:ℝ)+k*(m:ℝ)+1 = i.val+1+k*(m:ℝ) by ring]
    ring
  change (∑' m : ℕ, g (m*k+i.val)) = _
  simp_rw [Nat.mul_comm _ k, Nat.add_comm _ i.val, hh]
  rw [tsum_mul_left, tsum_mul_right, w, ofReal_tsum]

end A276517.Wt

namespace A276517.Wt
open Complex

def acc (F : ℕ → Pt) : ℕ → Pt
  | 0 => (0,0)
  | n+1 =>
      let s := acc F n
      let t := F n
      (s.1 + t.1, s.2 + t.2)

def mult (j : ℕ) (a : Pt) : Pt := ((j:ℤ)*a.1, (j:ℤ)*a.2)

def samples (k : ℕ) (u : ℕ → Pt) (r : ℕ) := acc (fun a ↦ u (r*a^2%k)) k

def moment (k : ℕ) (g : ℕ → Pt) (v : ℕ → ℕ) (h : ℕ) : Pt :=
  acc (fun i ↦ mult (v i) (g ((i+1)*h%k))) k

lemma point_acc (F : ℕ → Pt) (n : ℕ) :
    point (acc F n) = ∑ i ∈ Finset.range n, point (F i) := by
  induction n with
  | zero => simp [point, acc]
  | succ n ih =>
    rw [acc, Finset.sum_range_succ, ← ih]
    simp only [point, Int.cast_add]
    ring

lemma point_mult (j : ℕ) (a : Pt) : point (mult j a) = (j:ℂ)*point a := by
  simp [point,mult]
  ring

structure Witness (k : ℕ) (g : ℕ → Pt) (v : ℕ → ℕ) : Prop where
  phases : ∃ u, RootCheck k u ∧ ∀ r ∈ Finset.range k, g r = samples k u r
  weights : ∀ i ∈ Finset.range k, WTest k (i+1) ∧ v i = W k (i+1)

variable {k : ℕ} {g : ℕ → Pt} {v : ℕ → ℕ}

lemma Witness.kpos (hw : Witness k g v) : 0 < k := by
  obtain ⟨_,hx,_⟩ := hw.phases
  exact lt_of_lt_of_le (by decide) hx.lower

lemma Witness.kle (hw : Witness k g v) : k ≤ 56 := by
  obtain ⟨_,hx,_⟩ := hw.phases
  exact hx.upper

lemma phase_error (hw : Witness k g v) {r : ℕ} (hr : r < k) :
    ‖z k r - point (g r)‖ ≤ k * (1000/(D:ℝ)) := by
  obtain ⟨u,h0,h1⟩ := hw.phases
  rw [h1 r (Finset.mem_range.mpr hr), samples, point_acc,z,← Finset.sum_sub_distrib]
  have h (a : ℕ) : ‖oneRoot k ^ (r*a^2%k) - point (u (r*a^2%k))‖ ≤ 1000/(D:ℝ) := by
    have ha := (Nat.mod_lt (r*a^2) hw.kpos).le
    refine (root_close h0 _ ha).trans (div_le_div_of_nonneg_right ?_ D_real.le)
    have hv : (↑(r*a^2%k):ℝ) ≤ 56 := by exact_mod_cast ha.trans hw.kle
    linarith
  simpa using norm_sum_le_of_le (Finset.range k) (fun a _ ↦ h a)

def realC := Real.sqrt Real.pi / 2
def intC : ℕ := 886226925453
def approxC := (intC:ℝ)/D

lemma pi_interval :
    0 ≤ realC ∧ realC ≤ 1 ∧ 0 ≤ approxC ∧ approxC ≤ 1 ∧ |realC-approxC| ≤ 1/(D:ℝ) := by
  have hq := Real.sq_sqrt Real.pi_pos.le
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  have hl : 886226925452/10^12 ≤ Real.sqrt Real.pi / 2 := by
    nlinarith [Real.pi_gt_d20]
  have hu : Real.sqrt Real.pi / 2 ≤ 886226925454/10^12 := by
    nlinarith [Real.pi_lt_d20]
  unfold realC approxC intC D
  rw [abs_le]
  push_cast
  constructor
  · positivity
  constructor
  · linarith
  norm_num
  constructor <;> linarith

lemma factor_error (hw : Witness k g v) (i : ℕ) (hi : i < k) :
    |realC * w k (i+1) - approxC * ((v i:ℝ)/D)| ≤ 100003/(D:ℝ) ∧
    |approxC * ((v i:ℝ)/D)| ≤ 3 := by
  obtain ⟨ht,hv⟩ := hw.weights i (Finset.mem_range.mpr hi)
  obtain ⟨hlo,hup⟩ := valid hw.kpos (by omega) ht
  have hd := D_real
  have hw0 : (v i : ℝ)/D ≤ 3 := by
    rw [hv,div_le_iff₀ hd]
    exact_mod_cast ht.2
  rw [← hv] at hlo hup
  have he : |w k (i+1) - (v i:ℝ)/D| ≤ 100000/(D:ℝ) := by
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  obtain ⟨hc,hC,ha,hA,he'⟩ := pi_interval
  have hv0 : 0 ≤ (v i:ℝ)/D := by positivity
  refine ⟨?_, by rw [abs_of_nonneg (by positivity)]; nlinarith⟩
  rw [show realC * w k (i+1) - approxC * ((v i:ℝ)/D) =
    realC * (w k (i+1)-(v i:ℝ)/D) + (realC-approxC)*((v i:ℝ)/D) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul, abs_of_nonneg hc, abs_of_nonneg hv0]
  refine (add_le_add (mul_le_mul hC he (abs_nonneg _) zero_le_one)
    (mul_le_mul he' hw0 hv0 (by positivity))).trans ?_
  exact le_of_eq (by ring)

end A276517.Wt

namespace A276517.Wt
open Complex

variable {k : ℕ} {g : ℕ → Pt} {v : ℕ → ℕ}

lemma residue_error (hw : Witness k g v) (i : ℕ) (hi : i < k) (r : ℕ) (hr : r < k) :
    ‖(realC:ℂ) * ((w k (i+1):ℂ)*z k r) -
        (approxC:ℂ)/D * point (mult (v i) (g r))‖ ≤ 104000 * k / (D:ℝ) := by
  let A := realC * w k (i+1)
  let B := approxC * ((v i:ℝ)/D)
  have he : (realC:ℂ) * ((w k (i+1):ℂ)*z k r) -
      (approxC:ℂ)/D * point (mult (v i) (g r)) =
      ((A-B:ℝ):ℂ)*z k r + (B:ℂ)*(z k r-point (g r)) := by
    unfold A B
    rw [point_mult]
    push_cast
    ring
  rw [he]
  obtain ⟨ha,hb⟩ := factor_error hw i hi
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul ha (z_bound k r) (norm_nonneg _) (by positivity))
    (mul_le_mul hb (phase_error hw hr) (norm_nonneg _) (by norm_num))).trans ?_
  have hd := D_real
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) k]

def estimate (k : ℕ) (s : Pt) : ℂ := -((k:ℂ)⁻¹ * ((approxC:ℂ)/D * point s))

theorem close (hw : Witness k g v) (h : ℕ) :
    ‖leading (k,h) - estimate k (moment k g v h)‖ ≤ 1/100000 := by
  let F (i : ℕ) := (realC:ℂ) * ((w k (i+1):ℂ)*z k ((i+1)*h%k))
  let G (i : ℕ) := (approxC:ℂ)/D * point (mult (v i) (g ((i+1)*h%k)))
  have he : leading (k,h) - estimate k (moment k g v h) =
      -((k:ℂ)⁻¹ * ∑ i ∈ Finset.range k, (F i - G i)) := by
    rw [residue_leading hw.kpos, estimate, moment, point_acc, Finset.sum_sub_distrib]
    unfold F G realC
    rw [← Finset.mul_sum, ← Finset.mul_sum, ofReal_div]
    norm_num
    ring
  rw [he, norm_neg, norm_mul, norm_inv, norm_natCast]
  have ht (i : ℕ) (hi : i ∈ Finset.range k) : ‖F i - G i‖ ≤ 104000*k/(D:ℝ) :=
    residue_error hw i (Finset.mem_range.mp hi) _ (Nat.mod_lt _ hw.kpos)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ ht) (by positivity : 0 ≤ (k:ℝ)⁻¹)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀
    (show (k:ℝ) ≠ 0 from by exact_mod_cast hw.kpos.ne')]
  have hk : (k:ℝ) ≤ 56 := by exact_mod_cast hw.kle
  unfold D
  push_cast
  linarith

def Q (k : ℕ) (s : ℤ) : ℝ := -((intC:ℝ)*s)/(D^3*(k:ℝ))
lemma estimate_re (hk : 0 < k) (s : Pt) : (estimate k s).re = Q k s.1 := by
  unfold estimate Q
  simp [mul_re, mul_im, point_re, point_im, approxC, div_eq_mul_inv, D]
  field_simp

lemma estimate_im (hk : 0 < k) (s : Pt) : (estimate k s).im = Q k s.2 := by
  unfold estimate Q
  simp [mul_re, mul_im, point_re, point_im, approxC, div_eq_mul_inv, D]
  field_simp

end A276517.Wt

namespace A276517.Wt
def u17 (n : ℕ) : Pt :=
  ([(1000000000000, 0),(932472229404, 361241666187),(739008917221, 673695643647),(445738355777, 895163291355),(92268359463, 995734176295),(-273662990072, 961825643173),(-602634636379, 798017227280),(-850217135730, 526432162877),(-982973099684, 183749517817),(-982973099684, -183749517817),(-850217135730, -526432162877),(-602634636379, -798017227280),(-273662990072, -961825643173),(92268359463, -995734176295),(445738355777, -895163291355),(739008917221, -673695643647),(932472229404, -361241666187),(1000000000000, 0)] : List Pt).getD n (0,0)

def g17 (n : ℕ) : Pt :=
  ([(17000000000000, 0),(4123105625616, 0),(4123105625616, 0),(-4123105625616, 0),(4123105625616, 0),(-4123105625616, 0),(-4123105625616, 0),(-4123105625616, 0),(4123105625616, 0),(4123105625616, 0),(-4123105625616, 0),(-4123105625616, 0),(-4123105625616, 0),(4123105625616, 0),(-4123105625616, 0),(4123105625616, 0),(4123105625616, 0)] : List Pt).getD n (0,0)

def v17 (n : ℕ) : ℕ :=
  ([1035679471866,387815837404,225441164443,156843072573,120243230007,97890183665,82970881089,72366203408,64465740060,58361741010,53506982509,49553563924,46270539800,43499008362,41126281670,39070351865,37270188085] : List ℕ).getD n 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem root17 : RootCheck 17 u17 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_, by decide +kernel⟩
  change RootStart 17 (932472229404,361241666187)
  norm_num [RootStart,poly_real,poly_imag,x0,D,abs_le]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem vcert17 : ∀ i ∈ Finset.range 17, WTest 17 (i+1) ∧ v17 i = W 17 (i+1) := by
  decide +kernel

def u24 (n : ℕ) : Pt :=
  ([(1000000000000, 0),(965925826289, 258819045103),(866025403784, 500000000000),(707106781187, 707106781187),(500000000000, 866025403784),(258819045103, 965925826289),(0, 1000000000000),(-258819045103, 965925826289),(-500000000000, 866025403784),(-707106781187, 707106781187),(-866025403784, 500000000000),(-965925826289, 258819045103),(-1000000000000, 0),(-965925826289, -258819045103),(-866025403784, -500000000000),(-707106781187, -707106781187),(-500000000000, -866025403784),(-258819045103, -965925826289),(0, -1000000000000),(258819045103, -965925826289),(500000000000, -866025403784),(707106781187, -707106781187),(866025403784, -500000000000),(965925826289, -258819045103),(1000000000000, 0)] : List Pt).getD n (0,0)

def g24 (n : ℕ) : Pt :=
  ([(24000000000000, 0),(4898979485564, 4898979485572),(6928203230272, 6928203230272),(8485281374244, 8485281374244),(0, 0),(4898979485572, 4898979485564),(12000000000000, 12000000000000),(-4898979485572, 4898979485564),(0, 13856406460544),(-8485281374244, 8485281374244),(-6928203230272, -6928203230272),(-4898979485564, 4898979485572),(0, 0),(-4898979485564, -4898979485572),(-6928203230272, 6928203230272),(-8485281374244, -8485281374244),(0, -13856406460544),(-4898979485572, -4898979485564),(12000000000000, -12000000000000),(4898979485572, -4898979485564),(0, 0),(8485281374244, -8485281374244),(6928203230272, -6928203230272),(4898979485564, -4898979485572)] : List Pt).getD n (0,0)

def v24 (n : ℕ) : ℕ :=
  ([1021535409593,374460236733,212776504646,144788564574,108731289389,86863767655,72381451337,62172148783,54631142182,48855398060,44301630220,40625248388,37598108455,35063693810,32911358905,31060854222,29452670250,28041813210,26793677523,25681239809,24683108757,23782142850,22964453158,22218672296] : List ℕ).getD n 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem root24 : RootCheck 24 u24 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_, by decide +kernel⟩
  change RootStart 24 (965925826289,258819045103)
  norm_num [RootStart,poly_real,poly_imag,x0,D,abs_le]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem vcert24 : ∀ i ∈ Finset.range 24, WTest 24 (i+1) ∧ v24 i = W 24 (i+1) := by
  decide +kernel

def u33 (n : ℕ) : Pt :=
  ([(1000000000000, 0),(981928697263, 189251244360),(928367933016, 371662455660),(841253532831, 540640817456),(723734038105, 690079011482),(580056909571, 814575952050),(415415013002, 909631995355),(235758935509, 971811568324),(47581915824, 998867339183),(-142314838273, 989821441881),(-327067963317, 945000818715),(-500000000000, 866025403784),(-654860733945, 755749574354),(-786053094743, 618158986221),(-888835448655, 458226521727),(-959492973614, 281732556841),(-995471922573, 95056043304),(-995471922573, -95056043304),(-959492973614, -281732556841),(-888835448655, -458226521727),(-786053094743, -618158986221),(-654860733945, -755749574354),(-500000000000, -866025403784),(-327067963317, -945000818715),(-142314838273, -989821441881),(47581915824, -998867339183),(235758935509, -971811568324),(415415013002, -909631995355),(580056909571, -814575952050),(723734038105, -690079011482),(841253532831, -540640817456),(928367933016, -371662455660),(981928697263, -189251244360),(1000000000000, 0)] : List Pt).getD n (0,0)

def g33 (n : ℕ) : Pt :=
  ([(33000000000000, 0),(5744562646542, -2),(5744562646542, 2),(6, 9949874371062),(5744562646542, -2),(-5744562646538, -10),(6, -9949874371062),(-5744562646538, 10),(5744562646542, 2),(6, 9949874371062),(-5744562646538, 10),(0, 19052558883248),(6, 9949874371062),(-5744562646538, 10),(-5744562646538, -10),(6, 9949874371062),(5744562646542, -2),(5744562646542, 2),(6, -9949874371062),(-5744562646538, 10),(-5744562646538, -10),(6, -9949874371062),(0, -19052558883248),(-5744562646538, -10),(6, -9949874371062),(5744562646542, -2),(-5744562646538, -10),(6, 9949874371062),(-5744562646538, 10),(5744562646542, 2),(6, -9949874371062),(5744562646542, -2),(5744562646542, 2)] : List Pt).getD n (0,0)

def v33 (n : ℕ) : ℕ :=
  ([1013468718814,366728939906,205349373782,137638442234,101834430938,80199308114,65930969984,55919311244,48561404207,42955759012,38560426630,35031980251,32143292284,29738737724,27708455993,25972891108,24473148350,23164780697,22013670295,20993230094,20082460216,19264571244,18525991753,17855641396,17244390768,16684654674,16170082256,15695318147,15255816611,14847695442,14467620182,14112711528,13780470829] : List ℕ).getD n 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem root33 : RootCheck 33 u33 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_, by decide +kernel⟩
  change RootStart 33 (981928697263,189251244360)
  norm_num [RootStart,poly_real,poly_imag,x0,D,abs_le]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem vcert33 : ∀ i ∈ Finset.range 33, WTest 33 (i+1) ∧ v33 i = W 33 (i+1) := by
  decide +kernel

def u40 (n : ℕ) : Pt :=
  ([(1000000000000, 0),(987688340595, 156434465040),(951056516295, 309016994375),(891006524188, 453990499740),(809016994375, 587785252292),(707106781187, 707106781187),(587785252292, 809016994375),(453990499740, 891006524188),(309016994375, 951056516295),(156434465040, 987688340595),(0, 1000000000000),(-156434465040, 987688340595),(-309016994375, 951056516295),(-453990499740, 891006524188),(-587785252292, 809016994375),(-707106781187, 707106781187),(-809016994375, 587785252292),(-891006524188, 453990499740),(-951056516295, 309016994375),(-987688340595, 156434465040),(-1000000000000, 0),(-987688340595, -156434465040),(-951056516295, -309016994375),(-891006524188, -453990499740),(-809016994375, -587785252292),(-707106781187, -707106781187),(-587785252292, -809016994375),(-453990499740, -891006524188),(-309016994375, -951056516295),(-156434465040, -987688340595),(0, -1000000000000),(156434465040, -987688340595),(309016994375, -951056516295),(453990499740, -891006524188),(587785252292, -809016994375),(707106781187, -707106781187),(809016994375, -587785252292),(891006524188, -453990499740),(951056516295, -309016994375),(987688340595, -156434465040),(1000000000000, 0)] : List Pt).getD n (0,0)

def g40 (n : ℕ) : Pt :=
  ([(40000000000000, 0),(6324555320332, 6324555320332),(8944271910000, 8944271910000),(6324555320332, -6324555320332),(0, 0),(14142135623740, 14142135623740),(-8944271910000, 8944271910000),(-6324555320332, 6324555320332),(17888543820000, 0),(6324555320332, 6324555320332),(20000000000000, 20000000000000),(-6324555320332, 6324555320332),(0, 0),(6324555320332, 6324555320332),(-8944271910000, 8944271910000),(-14142135623740, 14142135623740),(-17888543820000, 0),(-6324555320332, -6324555320332),(8944271910000, 8944271910000),(-6324555320332, 6324555320332),(0, 0),(-6324555320332, -6324555320332),(8944271910000, -8944271910000),(-6324555320332, 6324555320332),(-17888543820000, 0),(-14142135623740, -14142135623740),(-8944271910000, -8944271910000),(6324555320332, -6324555320332),(0, 0),(-6324555320332, -6324555320332),(20000000000000, -20000000000000),(6324555320332, -6324555320332),(17888543820000, 0),(-6324555320332, -6324555320332),(-8944271910000, -8944271910000),(14142135623740, -14142135623740),(0, 0),(6324555320332, 6324555320332),(8944271910000, -8944271910000),(6324555320332, -6324555320332)] : List Pt).getD n (0,0)

def v40 (n : ℕ) : ℕ :=
  ([1010132534736,363501790069,202223259904,134606189616,98889583058,77336037043,63143999981,53203853275,45913099649,40370631044,36034838137,32562597195,29727051796,27372820163,25390260446,23700013804,22243363666,20976024279,19864024128,18880909237,18005800949,17222020495,16516097639,15877044713,15295817375,14764908603,14278039484,13829921016,13416068716,13032657048,12676404003,12344478916,12034428296,11744115629,11471672278,11215457167,10974023452,10746090854,10530522538,10326305717] : List ℕ).getD n 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem root40 : RootCheck 40 u40 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_, by decide +kernel⟩
  change RootStart 40 (987688340595,156434465040)
  norm_num [RootStart,poly_real,poly_imag,x0,D,abs_le]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem vcert40 : ∀ i ∈ Finset.range 40, WTest 40 (i+1) ∧ v40 i = W 40 (i+1) := by
  decide +kernel

def u56 (n : ℕ) : Pt :=
  ([(1000000000000, 0),(993712209893, 111964476103),(974927912182, 222520933956),(943883330308, 330279061955),(900968867902, 433883739118),(846724199228, 532032076515),(781831482468, 623489801859),(707106781187, 707106781187),(623489801859, 781831482468),(532032076515, 846724199228),(433883739118, 900968867902),(330279061955, 943883330308),(222520933956, 974927912182),(111964476103, 993712209893),(0, 1000000000000),(-111964476103, 993712209893),(-222520933956, 974927912182),(-330279061955, 943883330308),(-433883739118, 900968867902),(-532032076515, 846724199228),(-623489801859, 781831482468),(-707106781187, 707106781187),(-781831482468, 623489801859),(-846724199228, 532032076515),(-900968867902, 433883739118),(-943883330308, 330279061955),(-974927912182, 222520933956),(-993712209893, 111964476103),(-1000000000000, 0),(-993712209893, -111964476103),(-974927912182, -222520933956),(-943883330308, -330279061955),(-900968867902, -433883739118),(-846724199228, -532032076515),(-781831482468, -623489801859),(-707106781187, -707106781187),(-623489801859, -781831482468),(-532032076515, -846724199228),(-433883739118, -900968867902),(-330279061955, -943883330308),(-222520933956, -974927912182),(-111964476103, -993712209893),(0, -1000000000000),(111964476103, -993712209893),(222520933956, -974927912182),(330279061955, -943883330308),(433883739118, -900968867902),(532032076515, -846724199228),(623489801859, -781831482468),(707106781187, -707106781187),(781831482468, -623489801859),(846724199228, -532032076515),(900968867902, -433883739118),(943883330308, -330279061955),(974927912182, -222520933956),(993712209893, -111964476103),(1000000000000, 0)] : List Pt).getD n (0,0)

def g56 (n : ℕ) : Pt :=
  ([(56000000000000, 0),(7483314773548, 7483314773540),(10583005244264, 10583005244248),(-7483314773548, 7483314773540),(0, 0),(7483314773540, 7483314773548),(10583005244264, -10583005244248),(19798989873236, 19798989873236),(16, 21166010488512),(7483314773548, 7483314773540),(-10583005244248, -10583005244264),(7483314773540, -7483314773548),(0, 0),(7483314773540, 7483314773548),(28000000000000, 28000000000000),(-7483314773540, 7483314773548),(16, 21166010488512),(-7483314773540, -7483314773548),(10583005244264, 10583005244248),(-7483314773548, 7483314773540),(0, 0),(-19798989873236, 19798989873236),(-10583005244248, 10583005244264),(-7483314773540, 7483314773548),(16, -21166010488512),(7483314773548, 7483314773540),(-10583005244248, -10583005244264),(-7483314773548, 7483314773540),(0, 0),(-7483314773548, -7483314773540),(-10583005244248, 10583005244264),(7483314773548, -7483314773540),(16, 21166010488512),(-7483314773540, -7483314773548),(-10583005244248, -10583005244264),(-19798989873236, -19798989873236),(0, 0),(-7483314773548, -7483314773540),(10583005244264, -10583005244248),(-7483314773540, 7483314773548),(16, -21166010488512),(-7483314773540, -7483314773548),(28000000000000, -28000000000000),(7483314773540, -7483314773548),(0, 0),(7483314773540, 7483314773548),(-10583005244248, 10583005244264),(7483314773548, -7483314773540),(16, -21166010488512),(19798989873236, -19798989873236),(10583005244264, 10583005244248),(7483314773540, -7483314773548),(0, 0),(-7483314773548, -7483314773540),(10583005244264, -10583005244248),(7483314773548, -7483314773540)] : List Pt).getD n (0,0)

def v56 (n : ℕ) : ℕ :=
  ([1006149632526,359621890363,198440324253,130914681225,95284414493,73812524441,59697822754,49831018616,42609911164,37133660932,32860902492,29448734029,26670501397,24371007556,22440779639,20800613671,19391935216,18170589197,17102724432,16161997863,15327633299,14583046707,13914855547,13312153500,12765971696,12268873295,11814644678,11398057683,11014684555,10660752725,10333029697,10028731141,9745446945,9481081277,9233803656,9002008858,8784283744,8579379735,8386189865,8203729487,8031120058,7867575387,7712389936,7564928897,7424619585,7290944155,7163433244,7041660427,6925237583,6813810619,6707055899,6604677060,6506402253,6411981616,6321185164,6233800858] : List ℕ).getD n 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem root56 : RootCheck 56 u56 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_, by decide +kernel⟩
  change RootStart 56 (993712209893,111964476103)
  norm_num [RootStart,poly_real,poly_imag,x0,D,abs_le]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem vcert56 : ∀ i ∈ Finset.range 56, WTest 56 (i+1) ∧ v56 i = W 56 (i+1) := by
  decide +kernel

end A276517.Wt

namespace A276517.Wt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem inputs17 : Witness 17 g17 v17 := by
  refine ⟨⟨u17, root17, ?_⟩, vcert17⟩
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem inputs24 : Witness 24 g24 v24 := by
  refine ⟨⟨u24, root24, ?_⟩, vcert24⟩
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem inputs33 : Witness 33 g33 v33 := by
  refine ⟨⟨u33, root33, ?_⟩, vcert33⟩
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem inputs40 : Witness 40 g40 v40 := by
  refine ⟨⟨u40, root40, ?_⟩, vcert40⟩
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem inputs56 : Witness 56 g56 v56 := by
  refine ⟨⟨u56, root56, ?_⟩, vcert56⟩
  decide +kernel

end A276517.Wt

namespace A276517.Wt
open Complex

def upperRe (k : ℕ) : ℕ :=
  if k = 24 then 14310 else if k = 33 then 19130 else if k = 40 then 17050 else 14080

def upperIm (k : ℕ) : ℕ :=
  if k = 24 then 21480 else if k = 33 then 3740 else if k = 40 then 17340 else 19420

def ci (k : ℕ) : ℤ := (D:ℤ)^3*k
def ai (s : ℤ) : ℤ := -((intC:ℤ)*s)*100000

def inner (k : ℕ) (t : Pt) (a b : ℤ) : Prop :=
  ai t.1 ≤ (a-1)*ci k ∧ |ai t.2| ≤ (b-1)*ci k

def peakCert (t : Pt) : Prop := 20601*ci 17 ≤ ai t.1 ∧ ai t.1 ≤ 20699*ci 17

def altCert (k : ℕ) (t : Pt) : Prop :=
  if k = 17 then inner k t (-20000) 10000
  else inner k t 0 40000 ∨ inner k t (upperRe k) (upperIm k)

instance (k : ℕ) (t : Pt) (a b : ℤ) : Decidable (inner k t a b) := by
  unfold inner; infer_instance
instance (t : Pt) : Decidable (peakCert t) := by unfold peakCert; infer_instance
instance (k : ℕ) (t : Pt) : Decidable (altCert k t) := by unfold altCert; infer_instance

lemma scale_expr (k : ℕ) (s : ℤ) : Q k s = (ai s:ℝ)/(ci k:ℝ)/100000 := by
  unfold Q ai ci
  push_cast
  ring

lemma box_re {k : ℕ} {d : ℤ} (hk : 0 < k) {s : ℤ} (h : ai s ≤ (d-1)*ci k) :
    Q k s + 1/100000 ≤ (d:ℝ)/100000 := by
  have hp : 0 < (ci k:ℝ) := by unfold ci; push_cast; have := D_real; positivity
  have he : (ai s:ℝ) ≤ (d-1:ℝ)*(ci k:ℝ) := by exact_mod_cast h
  rw [scale_expr]
  linarith [(div_le_iff₀ hp).mpr he]

lemma box_im {k : ℕ} {d : ℤ} (hk : 0 < k) {s : ℤ} (h : |ai s| ≤ (d-1)*ci k) :
    |Q k s| + 1/100000 ≤ (d:ℝ)/100000 := by
  have hp : 0 < (ci k:ℝ) := by unfold ci; push_cast; have := D_real; positivity
  have he : |(ai s:ℝ)| ≤ (d-1:ℝ)*(ci k:ℝ) := by exact_mod_cast h
  rw [scale_expr, abs_div, abs_div, abs_of_pos hp, abs_of_pos (by norm_num : (0:ℝ)<100000)]
  linarith [(div_le_iff₀ hp).mpr he]

variable {k : ℕ} {g : ℕ → Pt} {v : ℕ → ℕ}

theorem peak_from_cert (hw : Witness 17 g v) (hc : peakCert (moment 17 g v 3)) :
    206/1000 ≤ dominant ∧ dominant ≤ 207/1000 := by
  let t := moment 17 g v 3
  have hh := (abs_re_le_norm _).trans (close hw 3)
  rw [sub_re,estimate_re hw.kpos,abs_le] at hh
  have hu := box_re (d := 20700) hw.kpos hc.2
  have hp : 0 < (ci 17:ℝ) := by unfold ci; push_cast; have := D_real; positivity
  have hl : 20601*(ci 17:ℝ) ≤ (ai t.1:ℝ) := by exact_mod_cast hc.1
  have he : 20601/100000 ≤ Q 17 t.1 := by
    rw [scale_expr]
    linarith [(le_div_iff₀ hp).mpr hl]
  unfold dominant t at *
  push_cast at hu
  constructor <;> linarith

theorem box_from_cert {a b : ℤ} (hw : Witness k g v) (h : ℕ)
    (hc : inner k (moment k g v h) a b) :
    (leading (k,h)).re ≤ (a:ℝ)/100000 ∧ |(leading (k,h)).im| ≤ (b:ℝ)/100000 := by
  have hh := (abs_re_le_norm _).trans (close hw h)
  have hi := (abs_im_le_norm _).trans (close hw h)
  rw [sub_re, estimate_re hw.kpos, abs_le] at hh
  rw [sub_im, estimate_im hw.kpos, abs_le] at hi
  have hb := box_im hw.kpos hc.2
  rw [show ∀ t r s : ℝ, |t|+r ≤ s ↔ |t| ≤ s-r from
    fun _ _ _ ↦ le_sub_iff_add_le.symm, abs_le] at hb
  rw [abs_le]
  constructor
  · linarith [box_re hw.kpos hc.1]
  · constructor <;> linarith

end A276517.Wt

namespace A276517.Wt

theorem dominant_range : 206/1000 ≤ dominant ∧ dominant ≤ 207/1000 := by
  apply peak_from_cert inputs17
  decide +kernel

def knowG (k : ℕ) :=
  if k = 17 then g17 else if k = 24 then g24 else if k = 33 then g33
  else if k = 40 then g40 else g56

def knowV (k : ℕ) :=
  if k = 17 then v17 else if k = 24 then v24 else if k = 33 then v33
  else if k = 40 then v40 else v56

lemma chart_proof {p : ℕ × ℕ} (hp : p ∈ charts) : Witness p.1 (knowG p.1) (knowV p.1) := by
  have hd := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with h | h | h | h | h
  · rw [h]; exact inputs17
  · rw [h]; exact inputs24
  · rw [h]; exact inputs33
  · rw [h]; exact inputs40
  · rw [h]; exact inputs56

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem all_boxes :
    ∀ p ∈ charts, (p.1 ≠ 17 ∨ p.2 ∉ ns) →
    altCert p.1 (moment p.1 (knowG p.1) (knowV p.1) p.2) := by
  unfold charts ns
  decide +kernel

end A276517.Wt

namespace A276517.Wt
open Complex

lemma linear_cap {z : ℂ} {a b : ℝ} (ha : z.re ≤ a) (hb : |z.im| ≤ b) (y : ℝ) :
    (z * rightInvSqrt y).re ≤ a*ar y + b*|br y| := by
  have he : (z * rightInvSqrt y).re = z.re*ar y + z.im*br y := by
    simp [rightInvSqrt]
  rw [he]
  refine add_le_add (mul_le_mul_of_nonneg_right ha (ar_pos y).le) ?_
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)

lemma abs_br (y : ℝ) : |br y| ≤ ar y ∧ |br y| ≤ 36/100 := by
  have hr := rad_pos y
  have h1 : br y ^ 2 ≤ ar y ^ 2 := by
    rw [br_sq, ar_sq]
    gcongr
    linarith
  have h2 : br y ^ 2 ≤ 1/8 := by
    rw [br_sq,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (rad y - 2)]
  constructor <;> nlinarith [sq_abs (br y), ar_pos y]

lemma quad_envelope (x a L : ℝ) (hl : 0 < L) :
    a*x ≤ L*x^2+a^2/(4*L) := by
  field_simp
  nlinarith [sq_nonneg (2*L*x-a)]

lemma quadratic_cap (a b L M y : ℝ) (hl : 0 < L) (hm : L < M) :
    a*ar y + b*|br y| ≤ a^2/(4*L)+b^2/(4*M)+(L+M)^2/(8*(M-L)) := by
  have h1 := quad_envelope (ar y) a L hl
  have h2 := quad_envelope |br y| b M (hl.trans hm)
  rw [sq_abs] at h2
  have h3 : L*ar y^2 + M*br y^2 ≤ (L+M)^2/(8*(M-L)) := by
    have hr := rad_pos y
    have hd := sub_pos.mpr hm
    rw [ar_sq, br_sq]
    field_simp
    nlinarith only [sq_nonneg ((L+M)*rad y-2*(M-L))]
  linarith

lemma cap_table {k : ℕ} (hk : k = 24 ∨ k = 33 ∨ k = 40 ∨ k = 56) (y : ℝ) :
    (upperRe k:ℝ)/100000*ar y + (upperIm k:ℝ)/100000*|br y| ≤ upperA k := by
  rcases hk with rfl | rfl | rfl | rfl
  · exact (quadratic_cap _ _ (85/1000) (375/1000) _ (by norm_num) (by norm_num)).trans
      (by norm_num [upperA,upperRe,upperIm])
  · exact (quadratic_cap _ _ (96/1000) (292/1000) _ (by norm_num) (by norm_num)).trans
      (by norm_num [upperA,upperRe,upperIm])
  · exact (quadratic_cap _ _ (95/1000) (357/1000) _ (by norm_num) (by norm_num)).trans
      (by norm_num [upperA,upperRe,upperIm])
  · exact (quadratic_cap _ _ (82/1000) (349/1000) _ (by norm_num) (by norm_num)).trans
      (by norm_num [upperA,upperRe,upperIm])

theorem projections (p : ℕ × ℕ) (hp : p ∈ charts) (hs : p.1 ≠ 17 ∨ p.2 ∉ ns)
    (y : ℝ) : (leading p * rightInvSqrt y).re ≤ upperA p.1 := by
  have hw := chart_proof hp
  have hx := all_boxes p hp hs
  have hd := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  unfold altCert at hx
  split at hx
  · next he =>
    have hb := box_from_cert hw p.2 hx
    refine (linear_cap hb.1 hb.2 y).trans ?_
    norm_num [upperA,he]
    linarith [(abs_br y).1,ar_pos y]
  · next he =>
    have hd' := hd.resolve_left he
    rcases hx with hx | hx
    · have hb := box_from_cert hw p.2 hx
      refine (linear_cap hb.1 hb.2 y).trans ?_
      have h0 : 175/1000 ≤ upperA p.1 := by
        rcases hd' with hh | hh | hh | hh <;> norm_num [upperA,hh]
      push_cast
      linarith [(abs_br y).2]
    · have hb := box_from_cert hw p.2 hx
      refine (linear_cap hb.1 hb.2 y).trans ?_
      push_cast
      exact cap_table hd' y

end A276517.Wt

namespace A276517
open Complex

/-- The only two analytic hypotheses remaining after certifying the 84 complex constants. -/
structure RemainingArcs : Prop where
  transform : ∀ T : ℝ, 700 ≤ T → ∀ p ∈ charts, ∀ a ∈ window (scaleD T) (center p),
    ∃ B : ℂ, product (rhoT T) a = kernel T p a B ∧
      ‖B‖ ≤ upperB p.1 ∧ (p.1 = 17 → ‖B‖ ≤ 40 * Real.exp (-(34/1000*T)))
  minor : ∀ T : ℝ, 700 ≤ T → ∀ a ∈ unitInterval,
    (∀ p ∈ charts, a ∉ window (scaleD T) (center p)) →
    ‖product (rhoT T) a‖ ≤ Real.exp (18/100*T)

theorem from_remaining (h : RemainingArcs) : AnalyticInputs where
  range := Wt.dominant_range
  second := fun p hp hs y _ ↦ Wt.projections p hp hs y
  transform := h.transform
  minor := h.minor

theorem reduce_three (hf : FiniteScan) (h : RemainingArcs) :
    type_of% @OMA.S_oeis_a276517.main := reduction hf (from_remaining h)

end A276517

/-! Exact guard-bit packing for modular coefficients.
Each 33-bit field stores a 32-bit residue, followed by a carry/borrow guard. -/
namespace A276517.Lanes

def B : ℕ := 2^33
def P : ℕ := 2^32
def lane (n : ℕ) := ((1 <<< (33*n)) - 1 : ℕ) / (B-1)
def mask (n : ℕ) := (P-1) * lane n
def off (n : ℕ) := P * lane n
def digit (x j : ℕ) := x / B^j % B

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + B * pack n (fun i ↦ f (i+1))

theorem b0 : 0 < B := by decide
theorem p0 : 0 < P := by decide
theorem pb : P < B := by decide
theorem bp : B = 2*P := by decide

lemma bin (n : ℕ) : (1 <<< (33*n) : ℕ) = B^n := by
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]; rfl

theorem lane_mul (n : ℕ) : (B-1)*lane n + 1 = B^n := by
  have h : 1 < B := by decide
  have hd : B-1 ∣ B^n-1 := Nat.sub_dvd_pow_sub_pow B 1 n |>.trans (by simp)
  rw [lane, bin, Nat.mul_div_cancel' hd, Nat.sub_add_cancel (Nat.one_le_of_lt (pow_pos b0 n))]

lemma lane_succ (n : ℕ) : lane (n+1) = 1 + B*lane n := by
  have hh := lane_mul (n+1)
  rw [pow_succ', ← lane_mul n] at hh
  have h0 : 0 < B-1 := by decide
  apply Nat.eq_of_mul_eq_mul_left h0
  rw [mul_add, mul_one, mul_left_comm (B-1) B]
  rw [mul_add, mul_one] at hh
  omega

lemma pack_const (n a : ℕ) : pack n (fun _ ↦ a) = a * lane n := by
  induction n with
  | zero => simp [lane,pack]
  | succ n ih => rw [pack,ih,lane_succ]; ring

lemma pack_add (n : ℕ) (f g : ℕ → ℕ) :
    pack n (fun i ↦ f i + g i) = pack n f + pack n g := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i ↦ f (i+1)) (fun i ↦ g (i+1))]
    ring

lemma pack_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    pack n f = pack n g := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, h 0 (by omega)]
    congr 2
    exact ih (fun i hi ↦ h _ (by omega))

lemma pack_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < B) :
    pack n f < B^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have hh := ih (f := fun i ↦ f (i+1)) (fun i hi ↦ h _ (by omega))
    have hm := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hh)
    rw [Nat.mul_succ] at hm
    rw [pack,pow_succ']
    have h0 := h 0 (by omega)
    omega

lemma digit_zero (x : ℕ) : digit x 0 = x % B := by simp [digit]

lemma digit_succ (x j : ℕ) : digit x (j+1) = digit (x/B) j := by
  rw [digit,digit,Nat.div_div_eq_div_mul,pow_succ']

theorem digit_pack {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < B) (j : ℕ) (hj : j < n) :
    digit (pack n f) j = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    rw [pack]
    cases j with
    | zero => rw [digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
    | succ j =>
      rw [digit_succ,Nat.add_mul_div_left _ _ b0,Nat.div_eq_of_lt h0, zero_add]
      exact ih (f := fun i ↦ f (i+1)) (fun i hi ↦ h _ (by omega)) _ (by omega)

theorem pack_digit (n x : ℕ) : pack n (digit x) = x % B^n := by
  induction n generalizing x with
  | zero => simp [pack,Nat.mod_one]
  | succ n ih =>
    rw [pack,pow_succ',Nat.mod_mul,digit_zero]
    simp_rw [digit_succ]
    rw [ih]

lemma digit_mask {n j : ℕ} (hj : j < n) : digit (mask n) j = P-1 := by
  rw [mask,← pack_const]
  exact digit_pack (fun _ _ ↦ by have := pb; omega) j hj

lemma digit_off {n j : ℕ} (hj : j < n) : digit (off n) j = P := by
  rw [off,← pack_const]
  exact digit_pack (fun _ _ ↦ pb) j hj

lemma digit_and (x y j : ℕ) : digit (x &&& y) j = digit x j &&& digit y j := by
  simp only [digit,B,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

lemma digit_shift (x s j : ℕ) : digit (x <<< (33*s)) j =
    if s ≤ j then digit x (j-s) else 0 := by
  rw [Nat.shiftLeft_eq, pow_mul, show (2:ℕ)^33 = B from rfl]
  unfold digit
  split
  · next hs =>
    rw [show B^j = B^(j-s)*B^s by rw [← pow_add,Nat.sub_add_cancel hs],
      Nat.mul_div_mul_right _ _ (pow_pos b0 s)]
  · next hs =>
    have he : B^s = B^(s-j-1)*B*B^j := by rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [he, ← mul_assoc, Nat.mul_div_cancel _ (pow_pos b0 _), ← mul_assoc, Nat.mul_mod_left]

end A276517.Lanes

namespace A276517.Lanes

def step (n x s : ℕ) :=
  ((x + off n) - ((x <<< (33*s)) % (1 <<< (33*n)))) &&& mask n

def runPacked (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => step n (runPacked n j) ((j+1)^2)

def Fits (n x : ℕ) : Prop := x < B^n ∧ ∀ i < n, digit x i < P

lemma digit_step {n x : ℕ} (hx : Fits n x) (s i : ℕ) (hi : i < n) :
    digit (step n x s) i =
      (digit x i + P - (if s ≤ i then digit x (i-s) else 0)) % P := by
  let y := digit (x <<< (33*s))
  let f (i : ℕ) := digit x i + P - y i
  have hy (j : ℕ) (hj : j < n) : y j < P := by
    unfold y
    rw [digit_shift]
    split
    · exact hx.2 _ (by omega)
    · exact p0
  have hf (j : ℕ) (hj : j < n) : f j < B := by
    have := hx.2 j hj
    unfold f
    rw [bp]
    omega
  have he : pack n f + pack n y = x + off n := by
    rw [← pack_add, off, ← pack_const]
    conv_rhs => lhs; rw [← Nat.mod_eq_of_lt hx.1, ← pack_digit]
    rw [← pack_add]
    apply pack_congr
    intro j hj
    exact Nat.sub_add_cancel (by have := hy j hj; omega)
  rw [step, bin, ← pack_digit, ← he, Nat.add_sub_cancel, digit_and, digit_mask hi,
    digit_pack hf _ hi]
  change f i &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  unfold f y P
  rw [digit_shift]

lemma fits_step (n x s : ℕ) : Fits n (step n x s) := by
  constructor
  · unfold step
    refine lt_of_le_of_lt Nat.and_le_right ?_
    rw [mask, ← pack_const]
    exact pack_lt (fun _ _ ↦ by have := pb; omega)
  · intro i hi
    unfold step
    rw [digit_and,digit_mask hi,P,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ p0

lemma digit_one (i : ℕ) : digit 1 i = if i = 0 then 1 else 0 := by
  by_cases h : i = 0
  · rw [h]; decide
  · have hb : 1 < B^i := one_lt_pow₀ (by decide : 1 < B) h
    rw [digit,Nat.div_eq_of_lt hb,Nat.zero_mod,if_neg h]

lemma fits_run {n : ℕ} (hn : 0 < n) (j : ℕ) : Fits n (runPacked n j) := by
  cases j with
  | zero =>
    rw [runPacked]
    refine ⟨one_lt_pow₀ (by decide : 1 < B) hn.ne',fun i _ ↦ ?_⟩
    rw [digit_one]
    split <;> decide
  | succ j => exact fits_step _ _ _

theorem run_correct {n : ℕ} (j i : ℕ) (hi : i < n) :
    (digit (runPacked n j) i : ZMod (2^32)) = dp j i := by
  have hn : 0 < n := by omega
  induction j generalizing i with
  | zero => rw [runPacked,digit_one,dp]; split <;> simp
  | succ j ih =>
    have hsub : (if (j+1)^2 ≤ i then digit (runPacked n j) (i-(j+1)^2) else 0) ≤
        digit (runPacked n j) i + P := by
      split
      · have h := (fits_run hn j).2 (i-(j+1)^2) (by omega)
        omega
      · omega
    rw [runPacked,digit_step (fits_run hn j) _ _ hi,dp]
    unfold P at hsub ⊢
    rw [ZMod.natCast_mod,Nat.cast_sub hsub,Nat.cast_add,ZMod.natCast_self,add_zero,ih i hi]
    split
    · rw [ih _ (by omega)]
    · simp

end A276517.Lanes

namespace A276517.Lanes
open OMA.S_oeis_a276517

def high (x m : ℕ) : ℕ := x >>> (33*m)

def certificate (m n j : ℕ) : Prop :=
  high ((runPacked n j + mask n) &&& off n) m = high (off n) m

instance (m n j : ℕ) : Decidable (certificate m n j) := by unfold certificate; infer_instance

lemma high_digit (x m j : ℕ) : digit (high x m) j = digit x (m+j) := by
  rw [high, Nat.shiftRight_eq_div_pow,pow_mul]
  change digit (x / B^m) j = _
  rw [digit,digit,Nat.div_div_eq_div_mul,pow_add]

lemma digit_mark {x n i : ℕ} (hx : Fits n x) (hi : i < n) :
    digit (x + mask n) i = digit x i + (P-1) := by
  rw [mask,← pack_const]
  conv_lhs => arg 1; lhs; rw [← Nat.mod_eq_of_lt hx.1, ← pack_digit]
  rw [← pack_add]
  exact digit_pack (f := fun j ↦ digit x j+(P-1))
    (fun j hj ↦ by have := hx.2 j hj; rw [bp]; omega) _ hi

theorem checked {m n j : ℕ} (h : certificate m n j) {i : ℕ} (hm : m ≤ i) (hn : i < n) :
    dp j i ≠ 0 := by
  let x := runPacked n j
  have hx : Fits n x := fits_run (by omega) j
  have ht := congrArg (fun z ↦ digit z (i-m)) h
  change digit (high ((x + mask n) &&& off n) m) (i-m) = digit (high (off n) m) (i-m) at ht
  rw [high_digit, high_digit, Nat.add_sub_of_le hm, digit_and, digit_off hn,
    digit_mark hx hn] at ht
  rw [← run_correct j i hn]
  intro hz
  have he : digit x i = 0 := by
    change (digit x i : ZMod P) = 0 at hz
    have hq := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (hx.2 i hn), ZMod.val_zero] at hq
    exact hq
  rw [he, zero_add] at ht
  exact (by decide : (P-1) &&& P ≠ P) ht

theorem verified {m n j : ℕ} (h : certificate m n j) (hj : n ≤ (j+1)^2)
    {i : ℕ} (hm : m ≤ i) (hn : i < n) : c i ≠ 0 := by
  have h0 := checked h hm hn
  rw [dp_eq, coefficient_stable (hn.trans_le hj)] at h0
  intro hz
  exact h0 (by rw [hz, Int.cast_zero])

end A276517.Lanes

namespace A276517.Lanes
open OMA.S_oeis_a276517

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem cert_100k : certificate 7170 100001 316 := by decide +kernel

theorem first_100k {i : ℕ} (h : 7169 < i) (hu : i ≤ 100000) : c i ≠ 0 :=
  verified cert_100k (by decide) (by omega) (by omega)

end A276517.Lanes

namespace A276517
open OMA.S_oeis_a276517

/-- The remaining *bounded* computation starts strictly past the verified prefix. -/
def LaterScan : Prop :=
  ∀ i : ℕ, 100000 < i → i ≤ 36000000 → dp 6000 i ≠ 0

theorem reduce_more (hf : LaterScan) (h : RemainingArcs) :
    type_of% @OMA.S_oeis_a276517.main := by
  intro i hi
  by_cases hu : i ≤ 100000
  · exact Lanes.first_100k hi hu
  by_cases hv : i ≤ 36000000
  · exact finite_nonzero hv (hf i (by omega) hv)
  · exact tail_nonzero (from_remaining h) (by omega)

end A276517

/-! A common Gaussian Poisson step for the major and minor arcs. -/
namespace A276517.Arc
open Complex

def phi (k : ℕ) (x : ℤ) : ℂ := exp (2*Real.pi*I*x/k)

def G (k h : ℕ) (l : ℤ) : ℂ := (k:ℂ)⁻¹ *
  ∑ a ∈ Finset.range k, phi k (h*(a:ℤ)^2-l*a)

def lattice (z : ℂ) (n : ℤ) : ℂ := exp (-z*(n:ℂ)^2)
def twist (k h : ℕ) (z : ℂ) (n : ℤ) : ℂ := phi k (h*n^2) * lattice z n
def dual (k : ℕ) (z : ℂ) := (Real.pi:ℂ)/((k:ℂ)^2*z)
def rate (k : ℕ) (z : ℂ) := (Real.pi:ℂ)*dual k z

lemma phi_norm (k : ℕ) (x : ℤ) : ‖phi k x‖ = 1 := by
  unfold phi
  rw [norm_exp]
  simp [div_re]

lemma phi_add (k : ℕ) (x y : ℤ) : phi k (x+y) = phi k x * phi k y := by
  unfold phi
  rw [← exp_add]
  congr 1
  push_cast
  ring

lemma phi_period {k : ℕ} (hk : 0 < k) (x t : ℤ) :
    phi k (x+t*k) = phi k x := by
  rw [phi_add]
  unfold phi
  push_cast
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [show 2*Real.pi*I*((t:ℂ)*k)/k = (t:ℂ)*(2*Real.pi*I) by field_simp,
    exp_int_mul_two_pi_mul_I,mul_one]

lemma G_zero (k h j : ℕ) : G k (j*h) 0 = gauss (k,h) j := by
  unfold G gauss
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  unfold phi
  congr 1
  push_cast
  ring

lemma lattice_sum {z : ℂ} (hz : 0 < z.re) : Summable (lattice z) := by
  have h := (isLittleO_exp_neg_mul_sq_cocompact hz (-2)).isBigO.comp_tendsto
    Int.tendsto_coe_cofinite
  unfold lattice
  simpa [Function.comp_def] using
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) h

lemma twist_sum (k h : ℕ) {z : ℂ} (hz : 0 < z.re) : Summable (twist k h z) := by
  refine (lattice_sum hz).norm.of_norm_bounded (fun i ↦ ?_)
  simp [twist, phi_norm]

lemma dual_pos {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : 0 < z.re) :
    0 < (dual k z).re := by
  have hh : 0 < ((k:ℂ)^2*z).re := by
    rw [← ofReal_natCast,← ofReal_pow, re_ofReal_mul]
    positivity
  have hx : ((k:ℂ)^2*z) ≠ 0 := fun h ↦ (by simp [h] at hh)
  rw [dual, div_eq_mul_inv,re_ofReal_mul,inv_re]
  exact mul_pos Real.pi_pos (div_pos hh (normSq_pos.mpr hx))

lemma rate_pos {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : 0 < z.re) :
    0 < (rate k z).re := by
  rw [rate,re_ofReal_mul]
  exact mul_pos Real.pi_pos (dual_pos hk hz)

lemma row_formula {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : 0 < z.re) (a : ℕ) :
    (∑' n : ℤ, lattice z (n*k+a)) =
    (dual k z) ^ (1/2:ℂ) *
      ∑' l : ℤ, phi k (-l*a) * lattice (rate k z) l := by
  have hp := dual_pos hk hz
  have hD : dual k z ≠ 0 := fun h ↦ (by simp [h] at hp)
  have hn : dual k z ^ (1/2:ℂ) ≠ 0 := by simp [cpow_eq_zero_iff,hD]
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hz' : z ≠ 0 := fun h ↦ (by simp [h] at hz)
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let b : ℂ := -I*a/k
  have he (l : ℤ) : phi k (-l*a) * lattice (rate k z) l =
      exp (-Real.pi * dual k z * (l:ℂ)^2 + 2 * Real.pi * b * l) := by
    unfold phi lattice rate b
    rw [← exp_add]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [tsum_exp_neg_quadratic hp, ← mul_assoc, mul_one_div, div_self hn, one_mul]
  apply tsum_congr
  intro n
  unfold lattice dual b
  congr 1
  rw [show I*(-I*(a:ℂ)/k) = (a:ℂ)/k by rw [← mul_div_assoc, ← mul_assoc]; simp]
  push_cast
  field_simp

end A276517.Arc

namespace A276517.Arc
open Complex

lemma int_rows {F : ℤ → ℂ} (hf : Summable F) {k : ℕ} (hk : 0 < k) :
    (∑' i : ℤ, F i) = ∑ a ∈ Finset.range k, ∑' n : ℤ, F (n*k+a) := by
  let : NeZero k := ⟨hk.ne'⟩
  let e := (Equiv.prodComm (Fin k) ℤ).trans (Int.divModEquiv k).symm
  have hx : Summable (fun c ↦ F (e c)) := hf.comp_injective e.injective
  rw [← e.tsum_eq F, hx.tsum_prod, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  rfl

lemma row_twist {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : 0 < z.re) (h a : ℕ) :
    (∑' n : ℤ, twist k h z (n*k+a)) =
      dual k z ^ (1/2:ℂ) *
      ∑' l : ℤ, phi k (h*(a:ℤ)^2-l*a) * lattice (rate k z) l := by
  have ht (n : ℤ) : phi k (h*(n*(k:ℤ)+a)^2) = phi k (h*(a:ℤ)^2) := by
    rw [show (h:ℤ)*(n*k+a)^2 = h*(a:ℤ)^2+(h*n*(n*k+2*a))*k by ring]
    exact phi_period hk _ _
  unfold twist
  simp_rw [ht]
  rw [tsum_mul_left, row_formula hk hz, mul_left_comm, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro l
  rw [← mul_assoc, ← phi_add, sub_eq_add_neg, neg_mul]

lemma summable_row {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : 0 < z.re) (h a : ℕ) :
    Summable (fun l : ℤ ↦ phi k (h*(a:ℤ)^2-l*a) * lattice (rate k z) l) := by
  refine (lattice_sum (rate_pos hk hz)).norm.of_norm_bounded (fun i ↦ ?_)
  simp [phi_norm]

lemma twist_even (k h : ℕ) (z : ℂ) (n : ℤ) : twist k h z (-n) = twist k h z n := by
  simp [twist,lattice]

def S (k h : ℕ) (z : ℂ) : ℂ := ∑' i : ℕ, twist k h z ((i:ℤ)+1)

lemma twist_pair (k h : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ∑' n : ℤ, twist k h z n = 1 + 2*S k h z := by
  have he := (twist_sum k h hz).comp_injective Int.ofNat_injective
  have he' : Summable (fun n : ℕ ↦ twist k h z (n:ℤ)) := he
  have hu := (summable_nat_add_iff 1).mpr he'
  have hd : Summable (fun n : ℕ ↦ twist k h z (-(n+1:ℤ))) := by
    simp_rw [twist_even]
    simpa using hu
  rw [tsum_of_nat_of_neg_add_one he' hd, he'.tsum_eq_zero_add]
  simp only [twist_even, Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  rw [show twist k h z 0 = 1 by simp [twist,phi,lattice]]
  unfold S
  ring

/-- The twisted theta transformation, for any numerator and positive denominator. -/
theorem gaussian_poisson {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : 0 < z.re) (h : ℕ) :
    1 + 2*S k h z = (k:ℂ)*dual k z ^ (1/2:ℂ) *
      ∑' l : ℤ, G k h l * lattice (rate k z) l := by
  rw [← twist_pair k h hz, int_rows (twist_sum k h hz) hk]
  simp_rw [row_twist hk hz]
  let F (a : ℕ) (l : ℤ) := phi k (h*(a:ℤ)^2-l*a) * lattice (rate k z) l
  have he : ∀ a ∈ Finset.range k, Summable (F a) := fun a _ ↦ summable_row hk hz h a
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum he, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro l
  unfold G F
  rw [← Finset.sum_mul]
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

end A276517.Arc

namespace A276517.Arc

open Complex

def reg (q u : ℂ) (i : ℕ) := u*q^((i+1)^2)
def regularized (q u : ℂ) := ∏' i : ℕ, (1-reg q u i)
def logWord (q u : ℂ) (i j : ℕ) := reg q u i ^ (j+1)/((j:ℂ)+1)
def logSum (q u : ℂ) := - ∑' j : ℕ, ∑' i : ℕ, logWord q u i j

lemma reg_small {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1) (i : ℕ) :
    ‖reg q u i‖ < 1 := by
  rw [reg,norm_mul,norm_pow]
  refine (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) hu).trans_lt ?_
  exact pow_lt_one₀ (norm_nonneg _) hq (pow_ne_zero 2 (Nat.succ_ne_zero _))

lemma logWord_bound {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1) (i j : ℕ) :
    ‖logWord q u i j‖ ≤ ‖q‖^i * ‖q‖^j := by
  have he : ‖(j:ℂ)+1‖ = (j:ℝ)+1 := by
    rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  rw [logWord, norm_div, he, norm_pow,reg,norm_mul,norm_pow,mul_pow,← pow_mul,← pow_add]
  refine (div_le_self (by positivity) (by have := Nat.cast_nonneg (α := ℝ) j; linarith)).trans ?_
  refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hu)).trans ?_
  apply pow_le_pow_of_le_one (norm_nonneg _) hq.le
  nlinarith only [Nat.zero_le (i^2*j),Nat.zero_le (i*j),Nat.zero_le (i^2),Nat.zero_le i]

lemma logs_summable {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1) :
    Summable (Function.uncurry (logWord q u)) := by
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hn : 0 ≤ (fun i : ℕ ↦ ‖q‖^i) := fun _ ↦ pow_nonneg (norm_nonneg _) _
  exact (hg.mul_of_nonneg hg hn hn).of_norm_bounded (fun x ↦ logWord_bound hq hu _ _)

theorem exact_log {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1) :
    regularized q u = exp (logSum q u) := by
  have hs := logs_summable hq hu
  have he (i : ℕ) : (∑' j : ℕ, logWord q u i j) = -log (1-reg q u i) :=
    (hasSum_taylorSeries_neg_log' (reg_small hq hu i)).tsum_eq
  have hp : Summable (fun i : ℕ ↦ ∑' j : ℕ, logWord q u i j) := hs.prod
  have hlog : Summable (fun i : ℕ ↦ log (1-reg q u i)) := by
    simp_rw [he] at hp
    simpa using hp.neg
  have hn (i : ℕ) : 1-reg q u i ≠ 0 := by
    have hv := reg_small hq hu i
    intro hc
    rw [← sub_eq_zero.mp hc, norm_one] at hv
    exact (lt_irrefl _ hv)
  rw [regularized, ← cexp_tsum_eq_tprod hn hlog, logSum, hs.tsum_comm]
  simp_rw [he]
  rw [tsum_neg,neg_neg]

theorem regroup {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1) :
    regularized q u =
      exp (-(∑' j : ℕ, u^(j+1)/((j:ℂ)+1) * ∑' i : ℕ, (q^((i+1)^2))^(j+1))) := by
  rw [exact_log hq hu, logSum]
  congr 2
  apply tsum_congr
  intro j
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [logWord,reg,mul_pow]
  ring

end A276517.Arc

namespace A276517.Arc
open Complex

def arg (T y : ℝ) : ℂ := (1+y*I)/(T:ℂ)^2
def mode (T y : ℝ) (j : ℕ) := ((j:ℂ)+1) * arg T y
def pref (T y : ℝ) (j : ℕ) :=
  ((Real.sqrt Real.pi*T/Real.sqrt ((j:ℝ)+1):ℝ):ℂ)*rightInvSqrt y

lemma arg_re (T y : ℝ) : (arg T y).re = 1/T^2 := by
  rw [arg, ← ofReal_pow, div_ofReal_re]
  simp

lemma mode_pos {T : ℝ} (ht : 0 < T) (y : ℝ) (j : ℕ) : 0 < (mode T y j).re := by
  rw [mode,← ofReal_natCast,← ofReal_one,← ofReal_add,re_ofReal_mul,arg_re]
  positivity

lemma mode_ne {T : ℝ} (ht : 0 < T) (y : ℝ) (j : ℕ) : mode T y j ≠ 0 := by
  have hx := mode_pos ht y j
  exact fun h ↦ (by simp [h] at hx)

lemma pref_pos {T : ℝ} (ht : 0 < T) (y : ℝ) (j : ℕ) : 0 < (pref T y j).re := by
  rw [pref,re_ofReal_mul]
  exact mul_pos (by positivity) (rightInvSqrt_spec y).1

lemma pref_squared {T : ℝ} (ht : 0 < T) (y : ℝ) (j : ℕ) :
    pref T y j ^ 2 * mode T y j = Real.pi := by
  have hT : (T:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hJ : (j:ℂ)+1 ≠ 0 := by
    rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add]
    exact ofReal_ne_zero.mpr (by positivity)
  have hj : (Real.sqrt ((j:ℝ)+1):ℂ)^2 = (j:ℂ)+1 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (j:ℝ)+1)
  have hp : (Real.sqrt Real.pi:ℂ)^2 = Real.pi := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  rw [pref,mode,arg,ofReal_div,ofReal_mul,mul_pow,div_pow,mul_pow,hj,hp]
  have hh := (rightInvSqrt_spec y).2
  field_simp
  linear_combination hh

lemma pref_normalized {k : ℕ} (hk : 0 < k) {T : ℝ} (ht : 0 < T) (y : ℝ) (j : ℕ) :
    (k:ℂ)*dual k (mode T y j) ^ (1/2:ℂ) = pref T y j := by
  let d := dual k (mode T y j)
  have hd : 0 < d.re := dual_pos hk (mode_pos ht _ _)
  have hp : 0 < (d ^ (1/2:ℂ)).re := by
    rw [one_div,cpow_inv_two_re]
    positivity
  have hs : (d ^ (1/2:ℂ))^2 = d := by
    simp
  have hm := mode_ne ht y j
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have he : ((k:ℂ)*d ^ (1/2:ℂ))^2 = pref T y j ^ 2 := by
    apply mul_right_cancel₀ hm
    rw [mul_pow,hs,pref_squared ht]
    unfold d dual
    field_simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact h
  · have h1 : 0 < ((k:ℂ)*d ^ (1/2:ℂ)).re := by
      rw [← ofReal_natCast,re_ofReal_mul]
      exact mul_pos (by positivity) hp
    rw [h,neg_re] at h1
    linarith [pref_pos ht y j]

lemma q_local {T : ℝ} (ht : 0 < T) {k : ℕ} (hk : 0 < k) (h : ℕ) (a : ℝ) :
    point (rhoT T) a = exp (2*Real.pi*I*h/k-arg T (offset T (k,h) a)) := by
  have hT : (T:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hK : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [point,rhoT,ofReal_exp,← exp_add]
  congr 1
  unfold arg offset scaleD center
  push_cast
  field_simp
  ring

lemma q_mode {T : ℝ} (ht : 0 < T) {k : ℕ} (hk : 0 < k) (h i j : ℕ) (a : ℝ) :
    (point (rhoT T) a ^ ((i+1)^2))^(j+1) =
      twist k ((j+1)*h) (mode T (offset T (k,h) a) j) ((i:ℤ)+1) := by
  rw [q_local ht hk h a,← exp_nat_mul, ← exp_nat_mul,twist,phi,lattice,← exp_add]
  congr 1
  unfold mode
  push_cast
  ring

end A276517.Arc

namespace A276517.Arc
open Complex Filter Topology

def theta (k h : ℕ) (T y : ℝ) (j : ℕ) : ℂ :=
  ∑' l : ℤ, G k ((j+1)*h) l * lattice (rate k (mode T y j)) l

def exponent (k h : ℕ) (T y : ℝ) (u : ℂ) : ℂ :=
  -(∑' j : ℕ, u^(j+1)/((j:ℂ)+1) * ((pref T y j * theta k h T y j - 1)/2))

lemma theta_local {T : ℝ} (ht : 0 < T) {k : ℕ} (hk : 0 < k) (h j : ℕ) (a : ℝ) :
    (∑' i : ℕ, (point (rhoT T) a ^ ((i+1)^2))^(j+1)) =
    (pref T (offset T (k,h) a) j * theta k h T (offset T (k,h) a) j - 1)/2 := by
  simp_rw [q_mode ht hk h _ j a]
  have hh := gaussian_poisson hk (mode_pos ht (offset T (k,h) a) j) ((j+1)*h)
  rw [pref_normalized hk ht] at hh
  unfold S at hh
  unfold theta
  linear_combination hh/2

lemma rho_lt {T : ℝ} (ht : 0 < T) : rhoT T < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))

theorem exact_expansion {T : ℝ} (ht : 0 < T) {k : ℕ} (hk : 0 < k)
    (h : ℕ) (a : ℝ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    regularized (point (rhoT T) a) u =
      exp (exponent k h T (offset T (k,h) a) u) := by
  have hp : ‖point (rhoT T) a‖ < 1 := by rw [norm_point (show 0 ≤ rhoT T from (Real.exp_pos _).le)]; exact rho_lt ht
  rw [regroup hp hu,exponent]
  simp_rw [theta_local ht hk h _ a]

theorem unsmoothed {T : ℝ} (ht : 0 < T) {k : ℕ} (hk : 0 < k) (h : ℕ) (a : ℝ) :
    product (rhoT T) a = exp (exponent k h T (offset T (k,h) a) 1) := by
  simpa [regularized, reg, product, factor] using
    exact_expansion ht hk h a (norm_one (α := ℂ)).le

lemma tendsto_regularized {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (a : ℝ) :
    Tendsto (fun t : ℝ ↦ regularized (point r a) (Real.exp (-t))) (𝓝[>] 0)
      (𝓝 (product r a)) := by
  unfold regularized product factor reg
  simp only [sub_eq_add_neg]
  refine tendsto_tprod_one_add_of_dominated_convergence
    (summable_geometric_of_lt_one hr hr') ?_ ?_
  · intro i
    have h0 := (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto (fun t : ℝ ↦ -(↑(Real.exp (-t)):ℂ) * point r a ^ ((i+1)^2))
          (𝓝 0) (𝓝 (-(↑(Real.exp (-0)):ℂ)*point r a ^ ((i+1)^2))) from
        (by fun_prop : Continuous (fun t : ℝ ↦ -(↑(Real.exp (-t)):ℂ) *
          point r a ^ ((i+1)^2))).continuousAt) (s := Set.Ioi 0))
    simpa using h0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    intro i
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt ht))
    rw [norm_neg,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (point_majorant hr hr' a i)

theorem remove_smoothing {T : ℝ} (ht : 0 < T) {k : ℕ} (hk : 0 < k) (h : ℕ) (a : ℝ) :
    Tendsto (fun t : ℝ ↦ exp (exponent k h T (offset T (k,h) a) (Real.exp (-t))))
      (𝓝[>] 0) (𝓝 (product (rhoT T) a)) := by
  refine (tendsto_regularized (Real.exp_pos _).le (rho_lt ht) a).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  refine exact_expansion ht hk h a ?_
  rw [norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt ht'))

end A276517.Arc

/-! Uniform smoothing for all parameters 0.93 ≤ u ≤ 1.
The majorant b - 12 b²/25 is independent of u. -/
namespace A276517.Arc
open Complex

def env (b : ℝ) := b - 12/25*b^2

lemma env_pos {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) : 0 ≤ env b := by
  unfold env
  nlinarith

lemma env_mono {b c : ℝ} (_hb : 0 ≤ b) (hbc : b ≤ c) (hu : c ≤ 1) :
    env b ≤ env c := by
  unfold env
  nlinarith [mul_nonneg (sub_nonneg.mpr hbc) (show 0 ≤ 2-(b+c) by linarith)]

lemma env_ratio {b u : ℝ} (hb : 0 ≤ b) (h1 : b ≤ 1) (hu : 93/100 ≤ u) :
    b/(1+u*b) ≤ env b := by
  have h0 : 0 < u := by linarith
  have h2 : 0 ≤ u-12/25-(12/25)*u*b := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  unfold env
  nlinarith [mul_nonneg (sq_nonneg b) h2]

lemma norm_one_sub_r (z : ℂ) (r : ℝ) :
    ‖1-(r:ℂ)*z‖^2 = 1-2*r*z.re+r^2*‖z‖^2 := by
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp [mul_re,mul_im]
  ring

lemma ratio_factor (z : ℂ) {u : ℝ} (h1 : ‖z‖ ≤ 1) (hu : 93/100 ≤ u) (hu' : u ≤ 1) :
    ‖1-z‖ ≤ ‖1-(u:ℂ)*z‖ * ((1+‖z‖)/(1+u*‖z‖)) := by
  have hp : 0 < u := by linarith
  have hq : 0 ≤ 1+u*‖z‖ := by positivity
  have h2 : 0 ≤ 1-u*‖z‖^2 := by
    exact sub_nonneg.mpr (mul_le_one₀ hu' (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) h1))
  have h3 : 0 ≤ ‖z‖+z.re := by linarith [(abs_le.mp (abs_re_le_norm z)).1]
  have hd := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu') h2) h3
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  have he : ‖1-z‖^2 = 1-2*z.re+‖z‖^2 := by simpa using norm_one_sub_r z 1
  rw [mul_pow,mul_pow,he,norm_one_sub_r]
  nlinarith only [hd]

theorem smooth_factor (z : ℂ) {u : ℝ} (h1 : ‖z‖ ≤ 1) (hu : 93/100 ≤ u) (hu' : u ≤ 1) :
    ‖1-z‖ ≤ ‖1-(u:ℂ)*z‖ * Real.exp ((1-u)*env ‖z‖) := by
  have hp : 0 < u := by linarith
  have he : (1+‖z‖)/(1+u*‖z‖) = (1-u)*(‖z‖/(1+u*‖z‖))+1 := by
    field_simp
    ring
  refine (ratio_factor z h1 hu hu').trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [he]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (env_ratio (norm_nonneg z) h1 hu) (sub_nonneg.mpr hu'))
    le_rfl).trans (Real.add_one_le_exp _)

end A276517.Arc

namespace A276517.Arc
open MeasureTheory Set

def W (T x : ℝ) := Real.exp (-(1/T^2)*x^2)
def H (T x : ℝ) := env (W T x)

lemma W_bounds (T x : ℝ) : 0 ≤ W T x ∧ W T x ≤ 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

lemma H_nonneg (T x : ℝ) : 0 ≤ H T x := env_pos (W_bounds T x).1 (W_bounds T x).2

lemma H_anti (T : ℝ) : AntitoneOn (H T) (Ici 0) := by
  intro x hx y _ hxy
  have hx' : 0 ≤ x := hx
  apply env_mono (W_bounds T y).1 _ (W_bounds T x).2
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ hx' hxy 2) (neg_nonpos.mpr (by positivity)))

lemma H_exp (T : ℝ) :
    H T = fun x : ℝ ↦
      Real.exp (-(1/T^2)*x^2) - 12/25 * Real.exp (-(2/T^2)*x^2) := by
  funext x
  unfold H env W
  rw [← Real.exp_nat_mul]
  push_cast
  ring_nf

lemma H_int {T : ℝ} (ht : 0 < T) : IntegrableOn (H T) (Ioi 0) := by
  rw [H_exp]
  exact ((integrable_exp_neg_mul_sq (show 0 < 1/T^2 by positivity)).sub
    ((integrable_exp_neg_mul_sq (show 0 < 2/T^2 by positivity)).const_mul _)).integrableOn

lemma H_integral {T : ℝ} (ht : 0 < T) :
    (∫ x in Ioi 0, H T x) ≤ 59/100 * T := by
  have h1 := (integrable_exp_neg_mul_sq (show 0 < 1/T^2 by positivity)).integrableOn
      (s := Ioi (0:ℝ))
  have h2 := (integrable_exp_neg_mul_sq (show 0 < 2/T^2 by positivity)).integrableOn
      (s := Ioi (0:ℝ))
  rw [H_exp,integral_sub h1 (h2.const_mul (12/25)),integral_const_mul, integral_gaussian_Ioi,
    integral_gaussian_Ioi]
  have hu : Real.sqrt (Real.pi / (1/T^2)) ≤ 1774/1000 * T := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [one_div,div_inv_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show Real.pi ≤ (1774/1000:ℝ)^2 by linarith [Real.pi_lt_d4]) (sq_nonneg T)]
  have hl : 125/100*T ≤ Real.sqrt (Real.pi / (2/T^2)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    rw [div_div_eq_mul_div]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 2*(125/100:ℝ)^2 ≤ Real.pi by linarith [Real.pi_gt_d2]) (sq_nonneg T)]
  linarith

lemma H_prefix {T : ℝ} (ht : 0 < T) (n : ℕ) :
    ∑ i ∈ Finset.range n, H T (↑(i+1:ℕ)) ≤ 59/100*T := by
  have hn (x : ℝ) (_ : x ∈ Ioi 0) := H_nonneg T x
  have hs := (H_anti T).summable_of_integrableOn_Ioi_zero (H_int ht) hn
  have hs' := (summable_nat_add_iff 1).mpr hs
  exact (hs'.sum_le_tsum (Finset.range n) (fun i _ ↦ H_nonneg T _)).trans
    (((H_anti T).tsum_add_one_le_integral (H_int ht) hn).trans (H_integral ht))

end A276517.Arc

namespace A276517.Arc
open Complex Filter Topology

lemma reg_mult {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1) :
    Multipliable (fun i ↦ 1-reg q u i) := by
  simp_rw [sub_eq_add_neg]
  apply multipliable_one_add_of_summable
  apply (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded
  intro i
  rw [norm_neg,reg,norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (by positivity) hu).trans
    (pow_le_pow_of_le_one (norm_nonneg _) hq.le (show i ≤ (i+1)^2 by nlinarith))

lemma exact_radius (T a : ℝ) (i : ℕ) :
    ‖point (rhoT T) a ^ ((i+1)^2)‖ = W T (↑(i+1:ℕ)) := by
  rw [norm_pow,norm_point (show 0 ≤ rhoT T from (Real.exp_pos _).le), rhoT,
    ← Real.exp_nat_mul,W,Nat.cast_pow,mul_comm]

lemma prefix_smooth {u T : ℝ} (ht : 0 < T) (hu : 93/100 ≤ u) (hu' : u ≤ 1)
    (a : ℝ) (n : ℕ) :
    ‖finite (rhoT T) a n‖ ≤
      ‖∏ i ∈ Finset.range n, (1-reg (point (rhoT T) a) u i)‖ *
      Real.exp (59/100*(1-u)*T) := by
  let q := point (rhoT T) a
  have h (i : ℕ) : ‖factor (rhoT T) a i‖ ≤
      ‖1-reg q u i‖ * Real.exp ((1-u)*H T (↑(i+1:ℕ))) := by
    have he := (exact_radius T a i).trans_le (W_bounds _ _).2
    have hv := smooth_factor _ he hu hu'
    rw [exact_radius] at hv
    exact hv
  unfold finite
  rw [norm_prod,norm_prod]
  refine (Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ h i)).trans ?_
  rw [Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hs := mul_le_mul_of_nonneg_left (H_prefix ht n) (sub_nonneg.mpr hu')
  exact hs.trans_eq (by ring)

theorem smooth_product {T : ℝ} (ht : 0 < T) {k : ℕ} (hk : 0 < k) (h : ℕ)
    (a : ℝ) {u : ℝ} (hu : 93/100 ≤ u) (hu' : u ≤ 1) :
    ‖product (rhoT T) a‖ ≤
      Real.exp ((exponent k h T (offset T (k,h) a) u).re + 59/100*(1-u)*T) := by
  have hp : 0 ≤ rhoT T := (Real.exp_pos _).le
  have hq : ‖point (rhoT T) a‖ < 1 := by rw [norm_point hp]; exact rho_lt ht
  have hU : ‖(u:ℂ)‖ ≤ 1 := by
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    exact hu'
  have hf := (reg_mult hq hU).hasProd.tendsto_prod_nat
  rw [Real.exp_add, ← norm_exp,← exact_expansion ht hk h a hU]
  exact le_of_tendsto_of_tendsto' ((product_limit hp (rho_lt ht) a).norm)
    (hf.norm.mul_const _) (prefix_smooth ht hu hu' a)

end A276517.Arc

namespace A276517.Arc
open Complex Filter Topology

/-- Only sums of theta series occur on the remaining analytic side. -/
structure GaussianInputs : Prop where
  major : ∀ T : ℝ, 700 ≤ T → ∀ p ∈ charts, ∀ a ∈ window (scaleD T) (center p),
    ∃ B : ℂ, Tendsto (fun t : ℝ ↦
      exp (exponent p.1 p.2 T (offset T p a) (Real.exp (-t)))) (𝓝[>] 0)
      (𝓝 (kernel T p a B)) ∧ ‖B‖ ≤ upperB p.1 ∧
      (p.1 = 17 → ‖B‖ ≤ 40 * Real.exp (-(34/1000*T)))
  minor : ∀ T : ℝ, 700 ≤ T → ∀ a ∈ unitInterval,
    (∀ p ∈ charts, a ∉ window (scaleD T) (center p)) →
    ∃ k h : ℕ, 0 < k ∧ ∃ u : ℝ, 93/100 ≤ u ∧ u ≤ 1 ∧
      (exponent k h T (offset T (k,h) a) u).re + 59/100*(1-u)*T ≤ 18/100*T

theorem arcs_of_gaussian (h : GaussianInputs) : RemainingArcs := by
  constructor
  · intro T ht p hp a ha
    obtain ⟨B,hb,h1,h2⟩ := h.major T ht p hp a ha
    have hk : 0 < p.1 := by have := chart_bounds hp; omega
    have h0 := remove_smoothing (show 0 < T by linarith) hk p.2 a
    exact ⟨B, tendsto_nhds_unique h0 hb, h1,h2⟩
  · intro T ht a ha hm
    obtain ⟨k,j,hk,u,h1,h2,h3⟩ := h.minor T ht a ha hm
    exact (smooth_product (by linarith : 0 < T) hk j a h1 h2).trans (Real.exp_le_exp.mpr h3)

theorem reduce_gaussian (hf : LaterScan) (h : GaussianInputs) :
    type_of% @OMA.S_oeis_a276517.main :=
  reduce_more hf (arcs_of_gaussian h)

end A276517.Arc

/-! Autocorrelation of a general quadratic exponential sum. No primitivity is assumed. -/
namespace A276517.Arc
open Complex

lemma phi_mul_nat (k : ℕ) (x : ℤ) (n : ℕ) : phi k (x*n) = phi k x ^ n := by
  rw [phi,phi,← exp_nat_mul]
  congr 1
  push_cast
  ring

lemma phi_eq_one {k : ℕ} (hk : 0 < k) (x : ℤ) :
    phi k x = 1 ↔ (k:ℤ) ∣ x := by
  constructor
  · intro he
    obtain ⟨t,ht⟩ := exp_eq_one_iff.mp he
    have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [div_eq_iff hk'] at ht
    have ha : (2*Real.pi*I:ℂ) ≠ 0 := mul_ne_zero
      (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hx : (x:ℂ) = k*(t:ℂ) := by
      apply mul_left_cancel₀ ha
      rw [ht]
      ring
    exact ⟨t,by exact_mod_cast hx⟩
  · rintro ⟨t,rfl⟩
    simpa [phi,mul_comm] using phi_period hk 0 t

lemma character_orthogonal {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ∑ n ∈ Finset.range k, phi k (m*(n:ℤ)) =
      if k ∣ m then (k:ℂ) else 0 := by
  simp_rw [phi_mul_nat]
  have hu : phi k m = 1 ↔ k ∣ m := (phi_eq_one hk _).trans Int.natCast_dvd_natCast
  split
  · next h => simp [hu.mpr h]
  · next h =>
    have hh : phi k m ^ k = 1 := by
      rw [← phi_mul_nat,phi_eq_one hk]
      exact dvd_mul_left _ _
    rw [geom_sum_eq (mt hu.mp h),hh,sub_self,zero_div]

def chirp (k h : ℕ) (l : ℤ) (a : ℕ) : ℂ := phi k (h*(a:ℤ)^2-l*a)

lemma chirp_shift (k h : ℕ) (l : ℤ) (a b : ℕ) :
    chirp k h l (a+b) = chirp k h l a * chirp k h l b *
      phi k (↑(2*h*b:ℕ)*(a:ℤ)) := by
  unfold chirp
  rw [← phi_add, ← phi_add]
  congr 1
  push_cast
  ring

lemma chirp_period {k : ℕ} (hk : 0 < k) (h : ℕ) (l : ℤ) (a : ℕ) :
    chirp k h l (k+a) = chirp k h l a := by
  unfold chirp
  push_cast
  rw [show (h:ℤ)*(k+a)^2-l*(k+a) =
    h*(a:ℤ)^2-l*a+(h*(k+2*a)-l)*k by ring]
  exact phi_period hk _ _

lemma chirp_shift_sum {k : ℕ} (hk : 0 < k) (h : ℕ) (l : ℤ) (b : ℕ) :
    ∑ a ∈ Finset.range k, chirp k h l (b+a) =
      ∑ a ∈ Finset.range k, chirp k h l a := by
  have h1 := Finset.sum_range_add (chirp k h l) b k
  rw [Nat.add_comm b k, Finset.sum_range_add] at h1
  simp_rw [chirp_period hk h l] at h1
  exact add_left_cancel ((h1.symm).trans (add_comm _ _))

lemma combined_chirp {k : ℕ} (hk : 0 < k) (h : ℕ) (l : ℤ) (b : ℕ) :
    (∑ a ∈ Finset.range k, chirp k h l a) * (starRingEnd ℂ) (chirp k h l b) =
      ∑ a ∈ Finset.range k, chirp k h l a * phi k (↑(2*h*a:ℕ)*(b:ℤ)) := by
  rw [← chirp_shift_sum hk h l b,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [chirp_shift, show chirp k h l b * chirp k h l a * _ *
      (starRingEnd ℂ) (chirp k h l b) = chirp k h l b * (starRingEnd ℂ) (chirp k h l b) *
      (chirp k h l a * phi k (↑(2*h*a:ℕ)*(b:ℤ))) by ring]
  rw [Complex.mul_conj, normSq_eq_norm_sq, chirp,phi_norm]
  simp [chirp]

lemma chirp_correlation {k : ℕ} (hk : 0 < k) (h : ℕ) (l : ℤ) :
    (‖∑ a ∈ Finset.range k, chirp k h l a‖:ℂ)^2 =
      (k:ℂ) * ∑ a ∈ Finset.range k, if k ∣ 2*h*a then chirp k h l a else 0 := by
  rw [← ofReal_pow,← normSq_eq_norm_sq,← Complex.mul_conj,map_sum,Finset.mul_sum]
  simp_rw [combined_chirp hk h l]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum, character_orthogonal hk]
  split <;> ring

end A276517.Arc

namespace A276517.Arc
open Complex

lemma split_step {k m : ℕ} (hk : 0 < k) (a : ℕ) :
    k ∣ m*a ↔ k/k.gcd m ∣ a := by
  let g := k.gcd m
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m hk
  have hd : g*(k/g) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hm : g*(m/g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hc : (k/g).Coprime (m/g) := Nat.coprime_div_gcd_div_gcd hg
  change k ∣ m*a ↔ k/g ∣ a
  rw [← hc.dvd_mul_left]
  conv_rhs => rw [← mul_dvd_mul_iff_left hg.ne', hd, ← mul_assoc, hm]

lemma sum_over_multiples {g d : ℕ} (hd : 0 < d) (F : ℕ → ℂ) :
    ∑ i ∈ Finset.range (g*d), (if d ∣ i then F i else 0) =
    ∑ j ∈ Finset.range g, F (j*d) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun a _ ↦ a*d) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp ha) hd), dvd_mul_left _ _⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_right hd he
  · intro a ha
    obtain ⟨h0,h1⟩ := Finset.mem_filter.mp ha
    refine ⟨a/d, Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr
      (Finset.mem_range.mp h0)),Nat.div_mul_cancel h1⟩

lemma chirp_on_kernel {k h d : ℕ} (hk : 0 < k) (hd : k ∣ 2*h*d) (l : ℤ) (n : ℕ) :
    chirp k h l (n*d) = chirp k h l d ^ n := by
  induction n with
  | zero => simp [chirp,phi]
  | succ n ih =>
    rw [Nat.succ_mul, chirp_shift, ih, pow_succ]
    have he : phi k (↑(2*h*d:ℕ) * (↑(n*d):ℤ)) = 1 := by
      rw [phi_eq_one hk]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _
    rw [he, mul_one]

lemma correlation_value {k : ℕ} (hk : 0 < k) (h : ℕ) (l : ℤ) :
    (∑ a ∈ Finset.range k, if k ∣ 2*h*a then chirp k h l a else 0) =
      if (k.gcd (2*h):ℤ) ∣ (h:ℤ)*(k/k.gcd (2*h):ℕ)-l then (k.gcd (2*h):ℂ) else 0 := by
  let g := k.gcd (2*h)
  let d := k/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hk
  have hd : g*d = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hdp : 0 < d := Nat.pos_of_ne_zero (fun he ↦ by simp [he] at hd; omega)
  have hm : k ∣ 2*h*d := (split_step hk _).mpr dvd_rfl
  have ht : chirp k h l d ^ g = 1 := by
    rw [← chirp_on_kernel hk hm,hd]
    simpa [chirp,phi] using chirp_period hk h l 0
  have hv : chirp k h l d = 1 ↔ (g:ℤ) ∣ (h:ℤ)*d-l := by
    rw [chirp,phi_eq_one hk]
    rw [show (k:ℤ) = (g:ℤ)*d by exact_mod_cast hd.symm,
      show (h:ℤ)*d^2-l*d = (h*d-l)*d by ring]
    exact mul_dvd_mul_iff_right (by positivity : (d:ℤ) ≠ 0)
  simp_rw [split_step hk]
  change (∑ a ∈ Finset.range k, if d ∣ a then chirp k h l a else 0) =
    (if (g:ℤ) ∣ (h:ℤ)*d-l then (g:ℂ) else 0)
  conv_lhs => arg 1; rw [← hd]
  rw [sum_over_multiples hdp]
  simp_rw [chirp_on_kernel hk hm]
  split
  · next hh => simp [hv.mpr hh]
  · next hh => rw [geom_sum_eq (mt hv.mp hh),ht,sub_self,zero_div]

/-- Exact magnitude, including all nonprimitive Gauss sums. -/
theorem G_norm_sq {k : ℕ} (hk : 0 < k) (h : ℕ) (l : ℤ) :
    ‖G k h l‖^2 =
      if (k.gcd (2*h):ℤ) ∣ (h:ℤ)*(k/k.gcd (2*h):ℕ)-l
      then (k.gcd (2*h):ℝ)/(k:ℝ) else 0 := by
  have hc := chirp_correlation hk h l
  rw [correlation_value hk h l] at hc
  change ‖(k:ℂ)⁻¹ * ∑ a ∈ Finset.range k, chirp k h l a‖^2 = _
  rw [norm_mul,norm_inv,norm_natCast,mul_pow]
  apply ofReal_injective
  rw [ofReal_mul,ofReal_pow,ofReal_inv,ofReal_natCast,ofReal_pow,hc]
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  split <;> push_cast <;> field_simp
  rw [mul_zero]

end A276517.Arc

namespace A276517.Arc

def V (k : ℕ) (y : ℝ) : ℝ := k * rad y

structure Approx (T a : ℝ) (k h : ℕ) : Prop where
  pos : 0 < k
  less : h ≤ k
  prim : k.Coprime h
  sq : V k (offset T (k,h) a)^2 ≤ (k:ℝ)^2 + 2*Real.pi*T^2
  bound : V k (offset T (k,h) a) ≤ 355/100*T

lemma dirichlet {T a : ℝ} (ht : 700 ≤ T) (ha : a ∈ unitInterval) :
    ∃ k h : ℕ, Approx T a k h := by
  let L := Real.sqrt (2*Real.pi)*T
  have ht0 : 0 < T := by linarith
  have hl : 1 ≤ L := by
    have h1 : 1 ≤ Real.sqrt (2*Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.pi_gt_d2]
    exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
  have hl0 : 0 < L := by linarith
  have hs : L^2 = 2*Real.pi*T^2 := by unfold L; rw [mul_pow,Real.sq_sqrt (by positivity)]
  obtain ⟨q,hq,hk⟩ := Real.exists_rat_abs_sub_le_and_den_le a (Nat.floor_pos.mpr hl)
  have hk' : (0:ℝ) < q.den := by exact_mod_cast q.pos
  have hu := (show (q.den:ℝ) ≤ ⌊L⌋₊ by exact_mod_cast hk).trans (Nat.floor_le hl0.le)
  have hp : |(q.den:ℝ)*a-q.num| ≤ 1/((⌊L⌋₊:ℝ)+1) := by
    rw [Rat.cast_def, ← div_div,le_div_iff₀ hk'] at hq
    conv_lhs at hq => rhs; rw [← abs_of_pos hk']
    rw [← abs_mul,sub_mul, div_mul_cancel₀ _ hk'.ne',mul_comm a] at hq
    exact hq
  have hh : |(q.den:ℝ)*a-q.num| < 1 := hp.trans_lt
    (one_div_lt_one_div_of_lt zero_lt_one (by linarith [Nat.lt_floor_add_one L]) |>.trans_eq
      (one_div_one : (1:ℝ)/1 = 1))
  have hlo : 0 ≤ q.num := by
    have hm : -(1:ℝ) < q.num :=
      by linarith [(abs_lt.mp hh).2,mul_nonneg hk'.le ha.1]
    have hm' : -1 < q.num := by exact_mod_cast hm
    omega
  have hhi : q.num.natAbs ≤ q.den := by
    have hm : (q.num:ℝ) < q.den + 1 :=
      by linarith [(abs_lt.mp hh).1,mul_le_mul_of_nonneg_left ha.2 hk'.le]
    have hm' : q.num < (q.den:ℤ) + 1 := by exact_mod_cast hm
    omega
  let h := q.num.natAbs
  have hcast : (h:ℝ) = q.num := by
    unfold h
    rw [← Int.cast_natCast,Int.ofNat_natAbs_of_nonneg hlo]
  have hy : |(q.den:ℝ)*offset T (q.den,h) a| ≤ L := by
    have he : (q.den:ℝ)*offset T (q.den,h) a = -(L^2)*((q.den:ℝ)*a-q.num) := by
      unfold offset scaleD center
      rw [hcast,hs]
      field_simp
    rw [he,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left (Nat.lt_floor_add_one L) hl0]
  have hsq : V q.den (offset T (q.den,h) a)^2 ≤ (q.den:ℝ)^2 + 2*Real.pi*T^2 := by
    rw [V,mul_pow,rad_sq,← hs]
    have hv := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs,mul_pow] at hv
    linarith
  refine ⟨q.den,h,q.pos,hhi,q.reduced.symm,hsq,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  have hv := pow_le_pow_left₀ hk'.le hu 2
  rw [hs] at hv
  nlinarith only [hv,hsq,mul_le_mul_of_nonneg_right
    (show 4*Real.pi ≤ (355/100:ℝ)^2 by linarith [Real.pi_lt_d4]) (sq_nonneg T)]

end A276517.Arc

namespace A276517.Arc
open Complex Set

lemma norm_lattice (z : ℂ) (n : ℤ) :
    ‖lattice z n‖ = Real.exp (-z.re * (n:ℝ)^2) := by
  rw [lattice,norm_exp,← ofReal_intCast,← ofReal_pow, mul_comm, re_ofReal_mul,neg_re,mul_comm]

lemma gaussian_bound {b : ℝ} (hb : 0 < b) :
    (∑' l : ℤ, Real.exp (-b*(l:ℝ)^2)) ≤ 1 + Real.sqrt (Real.pi/b) := by
  let F (x : ℝ) := Real.exp (-b*x^2)
  have h1 : AntitoneOn F (Ici 0) := by
    intro x hx y hy hxy
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ hx hxy 2) (neg_nonpos.mpr hb.le))
  have h2 := (integrable_exp_neg_mul_sq hb).integrableOn (s := Ioi (0:ℝ))
  have h3 (x : ℝ) (_ : x ∈ Ioi 0) : 0 ≤ F x := (Real.exp_pos _).le
  have h4 := h1.tsum_add_one_le_integral h2 h3
  have hs := (h1.summable_of_integrableOn_Ioi_zero h2 h3)
  let f (n : ℤ) := F n
  have h5 : Summable (fun n : ℕ ↦ f (↑n)) := by simpa [f] using hs
  have he (n : ℕ) : f (-(↑n+1)) = F (↑(n+1:ℕ)) := by simp [f,F]; left; ring
  have h6 : Summable (fun n : ℕ ↦ f (-(↑n+1))) := by
    simp_rw [he]
    exact (summable_nat_add_iff 1).mpr hs
  change (∑' l : ℤ, f l) ≤ _
  rw [tsum_of_nat_of_neg_add_one h5 h6,h5.tsum_eq_zero_add]
  simp_rw [he]
  unfold F at h4
  rw [integral_gaussian_Ioi] at h4
  simp only [f,F,Int.cast_natCast,Nat.cast_zero,Int.cast_zero]
  rw [show Real.exp (-b*0^2) = 1 by norm_num]
  linarith

lemma norm_tsum_major {α : Type} {f : α → ℂ} {g : α → ℝ}
    (hg : Summable g) (h : ∀ i, ‖f i‖ ≤ g i) : ‖∑' i, f i‖ ≤ ∑' i, g i := by
  have hs := hg.of_nonneg_of_le (fun i ↦ norm_nonneg (f i)) h
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h hg)

lemma G_support {k : ℕ} (hk : 0 < k) {m : ℕ} {l : ℤ} (h : G k m l ≠ 0) :
    ((k.gcd m : ℕ):ℤ) ∣ l := by
  have he := G_norm_sq hk m l
  split at he
  · next hv =>
    have h1 : ((k.gcd m : ℕ):ℤ) ∣ (m:ℤ)*(k/k.gcd (2*m):ℕ) :=
      dvd_mul_of_dvd_left (by exact_mod_cast Nat.gcd_dvd_right k m) _
    have h2 : ((k.gcd m : ℕ):ℤ) ∣ (m:ℤ)*(k/k.gcd (2*m):ℕ)-l :=
      dvd_trans (by exact_mod_cast Nat.gcd_dvd_gcd_of_dvd_right k (dvd_mul_left m 2)) hv
    exact (dvd_sub_right h1).mp h2
  · exact False.elim ((pow_ne_zero 2 (norm_ne_zero_iff.mpr h)) he)

lemma G_bound {k : ℕ} (hk : 0 < k) (m : ℕ) (l : ℤ) :
    ‖G k m l‖ ≤ Real.sqrt (2*(k.gcd m:ℝ)/k) := by
  have h1 := Nat.gcd_mul_right_dvd_mul_gcd k 2 m
  have h2 : k.gcd (2*m) ∣ 2*k.gcd m :=
    dvd_trans h1 (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right k 2) _)
  have h3 := Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.gcd_pos_of_pos_left m hk)) h2
  rw [Real.le_sqrt (norm_nonneg _) (by positivity),G_norm_sq hk]
  split
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h3) (by positivity)
  · positivity

theorem weighted_gaussian {k : ℕ} (hk : 0 < k) (m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ‖∑' l : ℤ, G k m l * lattice z l‖ ≤
    Real.sqrt (2*(k.gcd m:ℝ)/k) *
      (1+Real.sqrt (Real.pi/(z.re*(k.gcd m:ℝ)^2))) := by
  let d := k.gcd m
  let A := Real.sqrt (2*(d:ℝ)/k)
  let b := z.re*(d:ℝ)^2
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hk
  have hb : 0 < b := by unfold b; positivity
  have hi : Function.Injective (fun j : ℤ ↦ (d:ℤ)*j) :=
    mul_right_injective₀ (by positivity : (d:ℤ) ≠ 0)
  have hs : Function.support (fun l : ℤ ↦ G k m l * lattice z l) ⊆
      Set.range (fun j : ℤ ↦ (d:ℤ)*j) := by
    intro l hl
    have hg : G k m l ≠ 0 := left_ne_zero_of_mul hl
    obtain ⟨j,hj⟩ := G_support hk hg
    exact ⟨j,hj.symm⟩
  have hf : Summable (fun l : ℤ ↦ Real.exp (-b*(l:ℝ)^2)) := by
    simpa [norm_lattice] using (lattice_sum (show 0 < (b:ℂ).re by simpa using hb)).norm
  rw [← hi.tsum_eq hs]
  refine (norm_tsum_major (hf.mul_left A) (fun l ↦ ?_)).trans ?_
  · rw [norm_mul,norm_lattice]
    have he : -z.re * ((↑((d:ℤ)*l)):ℝ)^2 = -b*(l:ℝ)^2 := by
      unfold b; push_cast; ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (G_bound hk m _) (Real.exp_pos _).le
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (gaussian_bound hb) (Real.sqrt_nonneg _)

end A276517.Arc

namespace A276517.Arc
open Complex

lemma V_pos {k : ℕ} (hk : 0 < k) (y : ℝ) : 0 < V k y := by
  unfold V
  have := rad_pos y
  positivity

lemma pref_size (T y : ℝ) (j : ℕ) :
    ‖pref T y j‖^2 = Real.pi*T^2 / (((j:ℝ)+1)*rad y) := by
  have hv : ‖rightInvSqrt y‖^2 = 1/rad y := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    have hy : (rightInvSqrt y).re = ar y := by simp [rightInvSqrt]
    have hj : (rightInvSqrt y).im = -br y := by simp [rightInvSqrt]
    rw [hy,hj,neg_mul_neg,← sq,← sq,ar_sq,br_sq]
    have := rad_pos y
    field_simp
    ring
  rw [pref,norm_mul,norm_real,Real.norm_eq_abs,mul_pow,sq_abs,hv,div_pow,mul_pow,
    Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt (by positivity)]
  have := rad_pos y
  field_simp

lemma rate_real {k : ℕ} (hk : 0 < k) {T : ℝ} (ht : 0 < T) (y : ℝ) (j : ℕ) :
    (rate k (mode T y j)).re =
      Real.pi^2*T^2 / (((j:ℝ)+1)*V k y^2) := by
  have hp := V_pos hk y
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have ht' : (T:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hj : (j:ℂ)+1 ≠ 0 := by
    rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add]
    exact ofReal_ne_zero.mpr (by positivity)
  have hs : (rad y:ℂ)^2 = 1+(y:ℂ)^2 := by exact_mod_cast rad_sq y
  have hr : (rad y:ℂ) ≠ 0 := ofReal_ne_zero.mpr (rad_pos y).ne'
  have hq : 1 + (y:ℂ)*I ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    simp at h1
  have he : rate k (mode T y j) =
      ((Real.pi^2*T^2 / (((j:ℝ)+1)*V k y^2):ℝ):ℂ) * (1-y*I) := by
    unfold rate dual mode arg V
    push_cast
    field_simp
    rw [hs]
    ring_nf
    rw [I_sq]
    ring
  rw [he,re_ofReal_mul]
  simp

lemma size_main {T y : ℝ} {k j d : ℕ} (ht : 0 < T) (hk : 0 < k) (hd : d ≤ j+1)
    (hv : 6000 ≤ V k y) :
    ‖pref T y j‖ * Real.sqrt (2*(d:ℝ)/k) ≤ 33/1000*T := by
  have hd' : (d:ℝ) ≤ j+1 := by exact_mod_cast hd
  have hX := rad_pos y
  have hV := V_pos hk y
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,pref_size,Real.sq_sqrt (by positivity)]
  calc
    _ = 2*Real.pi*T^2/V k y * ((d:ℝ)/(j+1)) := by unfold V; field_simp
    _ ≤ 2*Real.pi*T^2/V k y := mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity : (0:ℝ)<j+1)).mpr hd')
    _ ≤ (33/1000*T)^2 := by
      rw [div_le_iff₀ hV,mul_pow]
      have hs : 2*Real.pi ≤ (33/1000:ℝ)^2*V k y := by linarith [Real.pi_lt_d2]
      nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg T)]

lemma size_dual {T y : ℝ} {k j d : ℕ} (ht : 0 < T) (hk : 0 < k) (hd : 0 < d)
    (hv : 6000 ≤ V k y) (hu : V k y ≤ 355/100*T) :
    ‖pref T y j‖ * Real.sqrt (2*(d:ℝ)/k) *
      Real.sqrt (Real.pi/((rate k (mode T y j)).re*(d:ℝ)^2)) ≤ 65/1000*T := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hX := rad_pos y
  have hV := V_pos hk y
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,pref_size,rate_real hk ht,
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  calc
    _ = 2*V k y/d := by unfold V; field_simp
    _ ≤ 2*V k y := div_le_self (by positivity) hd'
    _ ≤ (65/1000*T)^2 := by
      have hq := pow_le_pow_left₀ hV.le hu 2
      nlinarith [mul_le_mul_of_nonneg_left hv hV.le]

end A276517.Arc

namespace A276517.Arc
open Complex

theorem uniform_mode {k h : ℕ} {T y : ℝ} (ht : 700 ≤ T) (hk : 0 < k)
    (hc : k.Coprime h) (hv : 6000 ≤ V k y) (hu : V k y ≤ 355/100*T) (j : ℕ) :
    ‖(pref T y j * theta k h T y j - 1)/2‖ ≤ T/20 := by
  have ht0 : 0 < T := lt_of_lt_of_le (by norm_num : (0:ℝ) < 700) ht
  let d := k.gcd ((j+1)*h)
  have hp : 0 < d := Nat.gcd_pos_of_pos_left _ hk
  have hd : d ≤ j+1 := by
    unfold d
    rw [Nat.Coprime.gcd_mul_right_cancel_right _ hc.symm]
    exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  have hg := weighted_gaussian hk ((j+1)*h) (rate_pos hk (mode_pos ht0 y j))
  have hh := mul_le_mul_of_nonneg_left hg (norm_nonneg (pref T y j))
  rw [← mul_assoc,mul_add,mul_one] at hh
  rw [Complex.norm_div,Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [norm_mul,norm_one]
  unfold theta
  unfold d at hp hd
  linarith [size_main ht0 hk hd hv, size_dual (j := j) ht0 hk hp hv hu]

lemma log_control : -Real.log (1-93/100) ≤ 27/10 := by
  have hexp : (100:ℝ)/7 ≤ Real.exp (27/10) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 27/10) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [← Real.log_inv, Real.log_le_iff_le_exp (by norm_num)]
  exact le_trans (by norm_num) hexp

theorem far_sum {k h : ℕ} {T y : ℝ} (ht : 700 ≤ T) (hk : 0 < k)
    (hc : k.Coprime h) (hv : 6000 ≤ V k y) (hu : V k y ≤ 355/100*T) :
    (exponent k h T y (↑(93/100:ℝ))).re + 59/100*(1-93/100)*T ≤ 18/100*T := by
  let u : ℝ := 93/100
  have hp : 0 ≤ u := by unfold u; norm_num
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (by unfold u; norm_num : |u|<1)
  have hg := (hs.mul_right (T/20)).summable
  have he (j : ℕ) :
      ‖(u:ℂ)^(j+1)/((j:ℂ)+1) * ((pref T y j * theta k h T y j-1)/2)‖ ≤
      u^(j+1)/((j:ℝ)+1)*(T/20) := by
    have h1 : ‖(j:ℂ)+1‖ = (j:ℝ)+1 := by
      rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add,norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    rw [norm_mul,Complex.norm_div,norm_pow,norm_real,Real.norm_eq_abs,
      abs_of_nonneg hp,h1]
    exact mul_le_mul_of_nonneg_left (uniform_mode ht hk hc hv hu j) (by positivity)
  have hb := norm_tsum_major hg he
  rw [(hs.mul_right (T/20)).tsum_eq] at hb
  have hn : ‖exponent k h T y u‖ ≤ -(Real.log (1-u))*(T/20) := by
    rw [exponent,norm_neg]
    exact hb
  have hr := (re_le_norm _).trans hn
  unfold u at hr
  linarith [mul_le_mul_of_nonneg_right log_control (show 0 ≤ T/20 by linarith)]

theorem far_product {T a : ℝ} {k h : ℕ} (ht : 700 ≤ T) (ha : Approx T a k h)
    (hv : 6000 ≤ V k (offset T (k,h) a)) :
    ‖product (rhoT T) a‖ ≤ Real.exp (18/100*T) :=
  (smooth_product (by linarith : 0 < T) ha.pos h a le_rfl (by norm_num)).trans
    (Real.exp_le_exp.mpr (far_sum ht ha.pos ha.prim hv ha.bound))

end A276517.Arc

namespace A276517.Arc

/-- The residual small-denominator estimate involves only k<6000, 0≤h≤k, V<6000. -/
def NearBound : Prop :=
  ∀ T : ℝ, 700 ≤ T → ∀ a ∈ unitInterval,
    (∀ p ∈ charts, a ∉ window (scaleD T) (center p)) →
    ∀ k h : ℕ, Approx T a k h → k < 6000 → V k (offset T (k,h) a) < 6000 →
    ∃ u : ℝ, 93/100 ≤ u ∧ u ≤ 1 ∧
      (exponent k h T (offset T (k,h) a) u).re + 59/100*(1-u)*T ≤ 18/100*T

theorem small_arcs (hn : NearBound) (T : ℝ) (ht : 700 ≤ T) (a : ℝ) (ha : a ∈ unitInterval)
    (hm : ∀ p ∈ charts, a ∉ window (scaleD T) (center p)) :
    ∃ k h : ℕ, 0 < k ∧ ∃ u : ℝ, 93/100 ≤ u ∧ u ≤ 1 ∧
      (exponent k h T (offset T (k,h) a) u).re + 59/100*(1-u)*T ≤ 18/100*T := by
  obtain ⟨k,h,hp⟩ := dirichlet ht ha
  refine ⟨k,h,hp.pos,?_⟩
  rcases lt_or_ge (V k (offset T (k,h) a)) 6000 with hv | hv
  · have hk : (k:ℝ) < 6000 :=
      lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg k) (one_le_rad _)) hv
    exact hn T ht a ha hm k h hp (by exact_mod_cast hk) hv
  · exact ⟨93/100,le_rfl,by norm_num,far_sum ht hp.pos hp.prim hv hp.bound⟩

end A276517.Arc

/-! Quantitative damping of every nonzero frequency of the second transform. -/
namespace A276517.Arc
open Complex

def cut (k : ℕ) : ℝ := if k = 17 then 24 else if k = 24 then 14 else if k = 33 then 89/10
  else if k = 40 then 669/100 else 404/100

def power (k : ℕ) : ℕ := if k = 56 then 2 else if k = 40 then 3 else 4
def C (k : ℕ) (T : ℝ) := cut k*T/700
def amp (k : ℕ) (T : ℝ) (m : ℕ) := (2*Real.pi)^3*T^2*((m:ℝ)+1)/(k:ℝ)^3
def axis (y s : ℝ) := (s:ℂ)*I / (1+(y:ℂ)*I)
def dualRoot (k : ℕ) (T y s : ℝ) (m : ℕ) :=
  ((amp k T m:ℂ)*axis y s)^(2⁻¹:ℂ)

lemma chart_den {k h : ℕ} (hp : (k,h) ∈ charts) :
    k = 17 ∨ k = 24 ∨ k = 33 ∨ k = 40 ∨ k = 56 := by
  simpa using (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1

lemma axis_lower {y s : ℝ} (hy : |y| ≤ 2) (hs : |s| = 1) :
    236/10000 ≤ (‖axis y s‖ + (axis y s).re)/2 := by
  have hx := rad_pos y
  have hs1 := sq_abs s
  have hu : rad y ^ 2 ≤ 5 := by
    rw [rad_sq]
    nlinarith [sq_abs y,abs_nonneg y]
  have hx' : rad y ≤ 2237/1000 := by nlinarith
  have hv : ‖1+(y:ℂ)*I‖ = rad y := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [rad]
  have hn : ‖axis y s‖ = 1/rad y := by
    rw [axis,Complex.norm_div,norm_mul,hv,norm_real,Real.norm_eq_abs,hs,norm_I,mul_one]
  have hr : (axis y s).re = s*y/rad y ^ 2 := by
    rw [axis,div_re,normSq_eq_norm_sq,hv]
    simp
  have hw : rad y + s*y ≥ 236/1000 := by
    have hh : s*y ≤ 2 ∧ -2 ≤ s*y := by
      have hv' : |s*y| ≤ 2 := by rw [abs_mul,hs,one_mul]; exact hy
      exact (abs_le.mp hv').symm
    have hs2 : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
    have he : (rad y + s*y)*(rad y - s*y) = 1 := by
      rw [← sq_sub_sq,rad_sq,mul_pow,hs2]
      ring
    have hp : 0 ≤ rad y - s*y := by nlinarith [rad_sq y,mul_pow s y 2]
    nlinarith [mul_le_mul_of_nonneg_right
      (show rad y - s*y ≤ 4237/1000 by linarith) (show 0 ≤ rad y+s*y by
        nlinarith [rad_sq y,mul_pow s y 2])]
  rw [hn,hr]
  field_simp
  linarith

lemma cut_pos (k : ℕ) : 0 < cut k := by unfold cut; split_ifs <;> norm_num

lemma cut_rate {k h : ℕ} (hp : (k,h) ∈ charts) :
    (k:ℝ)^3*cut k^2 ≤ (2*Real.pi)^3*700^2*(236/10000) := by
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2*(31415/10000))
    (show 2*(31415/10000:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_d4]) 3
  rcases chart_den hp with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [cut] <;> linarith

lemma cut_power {k h : ℕ} (hp : (k,h) ∈ charts) (T : ℝ) (ht : 700 ≤ T) :
    2*(power k:ℝ) ≤ C k T := by
  have hx : 2*(power k:ℝ) ≤ cut k := by
    rcases chart_den hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [cut,power]
  unfold C
  nlinarith [cut_pos k]

lemma dualRoot_lower {k h : ℕ} (hp : (k,h) ∈ charts) {T y s : ℝ} (ht : 700 ≤ T)
    (hy : |y| ≤ 2) (hs : |s| = 1) (m : ℕ) :
    C k T * Real.sqrt ((m:ℝ)+1) ≤ (dualRoot k T y s m).re := by
  have hk : 0 < k := by have hb := chart_bounds hp; simp at hb; omega
  have ht0 : 0 < T := by linarith
  have ha : 0 < amp k T m := by unfold amp; positivity
  rw [dualRoot,cpow_inv_two_re,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos ha,re_ofReal_mul]
  rw [show (amp k T m * ‖axis y s‖ + amp k T m * (axis y s).re)/2 =
    amp k T m * ((‖axis y s‖ + (axis y s).re)/2) by ring]
  have hh := mul_le_mul_of_nonneg_left (axis_lower hy hs) ha.le
  refine le_trans ?_ (Real.sqrt_le_sqrt hh)
  have hc := cut_pos k
  rw [Real.le_sqrt (by unfold C; positivity) (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  unfold C amp
  field_simp
  nlinarith only [cut_rate hp]

end A276517.Arc

namespace A276517.Arc

def zetaCap (p : ℕ) : ℝ := if p = 2 then 165/100 else if p = 3 then 1375/1000 else 11/10

lemma zeta2shift : HasSum (fun i : ℕ ↦ 1/((i:ℝ)+1)^2) (Real.pi^2/6) := by
  simpa only [Nat.cast_add,Nat.cast_one] using (hasSum_nat_add_iff
    (f := fun i : ℕ ↦ (1:ℝ)/(i:ℝ)^2) (g := Real.pi^2/6) 1).mpr (by simpa using hasSum_zeta_two)

lemma zeta4shift : HasSum (fun i : ℕ ↦ 1/((i:ℝ)+1)^4) (Real.pi^4/90) := by
  simpa only [Nat.cast_add,Nat.cast_one] using (hasSum_nat_add_iff
    (f := fun i : ℕ ↦ (1:ℝ)/(i:ℝ)^4) (g := Real.pi^4/90) 1).mpr (by simpa using hasSum_zeta_four)

lemma zeta_cap {k h : ℕ} (_hp : (k,h) ∈ charts) :
    Summable (fun m : ℕ ↦ 1/((m:ℝ)+1)^power k) ∧
    (∑' m : ℕ, 1/((m:ℝ)+1)^power k) ≤ zetaCap (power k) := by
  have h2 : Real.pi^2/6 ≤ 165/100 := by
    nlinarith [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2]
  have h4 : Real.pi^4/90 ≤ 11/10 := by
    nlinarith [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 4]
  have hd : power k = 2 ∨ power k = 3 ∨ power k = 4 := by
    unfold power; split_ifs <;> simp
  rcases hd with hd | hd | hd
  · rw [hd]
    exact ⟨zeta2shift.summable,zeta2shift.tsum_eq.trans_le h2⟩
  · rw [hd]
    have hs := (zeta2shift.add zeta4shift).div_const 2
    have ht (m : ℕ) : 1/((m:ℝ)+1)^3 ≤ (1/((m:ℝ)+1)^2+1/((m:ℝ)+1)^4)/2 := by
      field_simp
      nlinarith
    have hg := hs.summable.of_nonneg_of_le (by intro i; positivity) ht
    refine ⟨hg,(hg.tsum_le_tsum ht hs.summable).trans (hs.tsum_eq.trans_le ?_)⟩
    norm_num [zetaCap]
    linarith
  · rw [hd]
    exact ⟨zeta4shift.summable,zeta4shift.tsum_eq.trans_le h4⟩

lemma power_vs_exp (p m : ℕ) :
    ((m:ℝ)+1)^p ≤ Real.exp (2*p*(Real.sqrt ((m:ℝ)+1)-1)) := by
  have hq := Real.add_one_le_exp (Real.sqrt ((m:ℝ)+1)-1)
  rw [sub_add_cancel] at hq
  have hu := pow_le_pow_left₀ (Real.sqrt_nonneg _) hq (2*p)
  rw [pow_mul,Real.sq_sqrt (by positivity),← Real.exp_nat_mul] at hu
  push_cast at hu
  exact hu

lemma exp_decay {p : ℕ} {c x : ℝ} (hp : 2*(p:ℝ) ≤ c) (m l : ℕ)
    (hx : c * Real.sqrt ((m:ℝ)+1) ≤ x) :
    Real.exp (-((l:ℝ)+1)*x) ≤
    Real.exp (-c)^(l+1)*(1/((m:ℝ)+1)^p) := by
  have hc : 0 ≤ c := le_trans (by positivity) hp
  have h1 : 1 ≤ Real.sqrt ((m:ℝ)+1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  have h2 : 2*(p:ℝ) ≤ ((l:ℝ)+1)*c := by
    exact hp.trans (le_mul_of_one_le_left hc (by simp))
  have hf : -((l:ℝ)+1)*x + 2*p*(Real.sqrt ((m:ℝ)+1)-1) ≤ ((l:ℝ)+1)*(-c) := by
    nlinarith only [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ l+1)]
  rw [← Real.exp_nat_mul,mul_one_div,le_div_iff₀ (by positivity)]
  push_cast
  exact (mul_le_mul_of_nonneg_left (power_vs_exp p m) (Real.exp_pos _).le).trans
    (by rw [← Real.exp_add];exact Real.exp_le_exp.mpr hf)

end A276517.Arc

namespace A276517.Arc
open Complex

def dualCoef (k h m l : ℕ) (s : ℤ) : ℂ :=
  ∑ a ∈ Finset.range k,
    if (k:ℤ) ∣ h*(a:ℤ)^2+s*(m+1:ℤ) then phi k (-(l+1:ℤ)*a) else 0

def dualTerm (k h : ℕ) (T y : ℝ) (m l : ℕ) (s : ℤ) : ℂ :=
  dualCoef k h m l s * exp (-((l:ℂ)+1)*dualRoot k T y s m)

def pairTerm (k h : ℕ) (T y : ℝ) (m l : ℕ) : ℂ :=
  (dualTerm k h T y m l 1 + dualTerm k h T y m l (-1))/((l:ℂ)+1)

/-- Group by m+1 = |k b - h a²| and l+1 the positive dual frequency. -/
def Bsum (k h : ℕ) (T y : ℝ) := -(∑' m : ℕ, ∑' l : ℕ, pairTerm k h T y m l)

lemma dualCoef_bound (k h m l : ℕ) (s : ℤ) : ‖dualCoef k h m l s‖ ≤ (k:ℝ) := by
  let f (a : ℕ) : ℂ :=
    if (k:ℤ) ∣ h*(a:ℤ)^2+s*(m+1:ℤ) then phi k (-(l+1:ℤ)*a) else 0
  have ht (a : ℕ) : ‖f a‖ ≤ 1 := by unfold f; split <;> simp [phi_norm]
  simpa [dualCoef,f] using norm_sum_le_of_le (Finset.range k) (fun a _ ↦ ht a)

variable {k h : ℕ} {T y : ℝ}

lemma term_bound (hp : (k,h) ∈ charts) (ht : 700 ≤ T) (hy : |y| ≤ 2)
    (m l : ℕ) (s : ℤ) (hs : |(s:ℝ)| = 1) :
    ‖dualTerm k h T y m l s‖ ≤
      k * (Real.exp (-C k T)^(l+1)*(1/((m:ℝ)+1)^power k)) := by
  rw [dualTerm,norm_mul,norm_exp,neg_mul,neg_re,← ofReal_natCast,
    ← ofReal_one,← ofReal_add,re_ofReal_mul,← neg_mul]
  exact mul_le_mul (dualCoef_bound _ _ _ _ _) (exp_decay (cut_power hp T ht) m l
    (dualRoot_lower hp ht hy hs m)) (Real.exp_pos _).le (by positivity)

lemma pair_bound (hp : (k,h) ∈ charts) (ht : 700 ≤ T) (hy : |y| ≤ 2)
    (m l : ℕ) :
    ‖pairTerm k h T y m l‖ ≤
      2*k*(1/((m:ℝ)+1)^power k)*Real.exp (-C k T)^(l+1) := by
  have he : ‖(l:ℂ)+1‖ = (l:ℝ)+1 := by
    rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  rw [pairTerm, Complex.norm_div,he]
  refine (div_le_self (norm_nonneg _) (by simp)).trans ((norm_add_le _ _).trans ?_)
  refine (add_le_add (term_bound hp ht hy m l 1 (by norm_num))
    (term_bound hp ht hy m l (-1) (by norm_num))).trans ?_
  exact le_of_eq (by ring)

lemma C_pos (k : ℕ) (ht : 700 ≤ T) : 0 < C k T := by
  have := cut_pos k
  have : 0 < T := by linarith
  unfold C
  positivity

lemma decay_sum {c : ℝ} (hc : 0 < c) :
    HasSum (fun l : ℕ ↦ Real.exp (-c)^(l+1)) (1/(Real.exp c-1)) := by
  have he := hasSum_geometric_of_lt_one (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hx : (1-Real.exp (-c))⁻¹ * Real.exp (-c) = 1/(Real.exp c-1) := by
    rw [Real.exp_neg]
    have hh := Real.exp_pos c
    have hh' := Real.one_lt_exp_iff.mpr hc
    field_simp
  simp_rw [pow_succ]
  rw [← hx]
  exact he.mul_right _

lemma dual_row_bound (hp : (k,h) ∈ charts) (ht : 700 ≤ T) (hy : |y| ≤ 2) (m : ℕ) :
    ‖∑' l : ℕ, pairTerm k h T y m l‖ ≤
      (2*k/(Real.exp (C k T)-1))*(1/((m:ℝ)+1)^power k) := by
  have hs := (decay_sum (C_pos k ht)).mul_left (2*k*(1/((m:ℝ)+1)^power k))
  refine (norm_tsum_major hs.summable (pair_bound hp ht hy m)).trans ?_
  rw [hs.tsum_eq]
  exact le_of_eq (by ring)

theorem B_master (hp : (k,h) ∈ charts) (ht : 700 ≤ T) (hy : |y| ≤ 2) :
    ‖Bsum k h T y‖ ≤ 2*k*zetaCap (power k)/(Real.exp (C k T)-1) := by
  rw [Bsum,norm_neg]
  obtain ⟨hs,hc⟩ := zeta_cap hp
  have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr (C_pos k ht))
  refine (norm_tsum_major (hs.mul_left _) (dual_row_bound hp ht hy)).trans ?_
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
  exact le_of_eq (by ring)

end A276517.Arc

namespace A276517.Arc
open Complex

lemma cut_le_C (k : ℕ) {T : ℝ} (ht : 700 ≤ T) : cut k ≤ C k T := by
  unfold C
  nlinarith [cut_pos k]

def expLower (n : ℕ) (x : ℝ) :=
  (2718/1000 : ℝ)^n * ∑ i ∈ Finset.range 5, x^i/i.factorial

lemma expLower_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    expLower n x ≤ Real.exp (n+x) := by
  rw [Real.exp_add]
  unfold expLower
  exact mul_le_mul (exp_nat_bound n) (Real.sum_le_exp_of_nonneg hx 5)
    (by positivity) (Real.exp_pos _).le

lemma cut_margin {k h : ℕ} (hp : (k,h) ∈ charts) :
    2*k*zetaCap (power k) ≤ upperB k * (Real.exp (cut k)-1) := by
  rcases chart_den hp with rfl | rfl | rfl | rfl | rfl
  · have he := exp_nat_bound 24
    norm_num [cut,power,zetaCap,upperB] at *
    linarith
  · have he := exp_nat_bound 14
    norm_num [cut,power,zetaCap,upperB] at *
    linarith
  · have he := expLower_le 8 (by norm_num : (0:ℝ) ≤ 9/10)
    rw [show (↑(8:ℕ):ℝ)+9/10 = 89/10 by norm_num] at he
    norm_num [cut,power,zetaCap,upperB,expLower,Finset.sum_range_succ,Nat.factorial] at he ⊢
    linarith
  · have he := expLower_le 6 (by norm_num : (0:ℝ) ≤ 69/100)
    rw [show (↑(6:ℕ):ℝ)+69/100 = 669/100 by norm_num] at he
    norm_num [cut,power,zetaCap,upperB,expLower,Finset.sum_range_succ,Nat.factorial] at he ⊢
    linarith
  · have he := expLower_le 4 (by norm_num : (0:ℝ) ≤ 4/100)
    rw [show (↑(4:ℕ):ℝ)+4/100 = 404/100 by norm_num] at he
    norm_num [cut,power,zetaCap,upperB,expLower,Finset.sum_range_succ,Nat.factorial] at he ⊢
    linarith

lemma B_decay17 {h : ℕ} (hp : (17,h) ∈ charts) {T y : ℝ} (ht : 700 ≤ T) (hy : |y| ≤ 2) :
    ‖Bsum 17 h T y‖ ≤ 40 * Real.exp (-(34/1000*T)) := by
  refine (B_master hp ht hy).trans ?_
  have h1 : Real.exp (34/1000*T) ≤ Real.exp (C 17 T) := by
    rw [Real.exp_le_exp,C]
    norm_num [cut]
    linarith
  have h2 : 40 ≤ Real.exp (C 17 T) :=
    (show (40:ℝ) ≤ 8000 by norm_num).trans (exp_at_9.trans
      (Real.exp_le_exp.mpr (le_trans (by norm_num [cut] : (9:ℝ) ≤ cut 17) (cut_le_C 17 ht))))
  have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr (C_pos 17 ht))
  rw [Real.exp_neg, ← div_eq_mul_inv,div_le_div_iff₀ hd (Real.exp_pos _)]
  norm_num [power,zetaCap]
  linarith

theorem B_caps {k h : ℕ} (hp : (k,h) ∈ charts) {T y : ℝ} (ht : 700 ≤ T) (hy : |y| ≤ 2) :
    ‖Bsum k h T y‖ ≤ upperB k ∧
      (k = 17 → ‖Bsum k h T y‖ ≤ 40 * Real.exp (-(34/1000*T))) := by
  constructor
  · refine (B_master hp ht hy).trans ?_
    rw [div_le_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (C_pos k ht)))]
    refine (cut_margin hp).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · exact sub_le_sub (Real.exp_le_exp.mpr (cut_le_C k ht)) le_rfl
    · unfold upperB
      split_ifs <;> norm_num
  · rintro rfl
    exact B_decay17 hp ht hy

end A276517.Arc

namespace A276517.Arc
open Complex Filter Topology

/-- The *identity* still needed from the second Poisson transform.
The damping estimate on its fully specified double series is proved separately. -/
def SecondIdentity : Prop :=
  ∀ T : ℝ, 700 ≤ T → ∀ p ∈ charts, ∀ a ∈ window (scaleD T) (center p),
    Tendsto (fun t : ℝ ↦ exp (exponent p.1 p.2 T (offset T p a) (Real.exp (-t))))
      (𝓝[>] 0) (𝓝 (kernel T p a (Bsum p.1 p.2 T (offset T p a))))

theorem remaining_gaussian (hM : SecondIdentity) (hn : NearBound) : GaussianInputs := by
  refine ⟨?_,small_arcs hn⟩
  intro T ht p hp a ha
  have hd : 1000 ≤ scaleD T := by
    unfold scaleD
    have h1 : 700^2 ≤ T^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (sq_nonneg T)]
  exact ⟨Bsum p.1 p.2 T (offset T p a),hM T ht p hp a ha,
    B_caps hp ht (offset_bound hd ha)⟩

theorem remaining (hf : LaterScan) (hM : SecondIdentity) (hn : NearBound) :
    type_of% @OMA.S_oeis_a276517.main :=
  reduce_gaussian hf (remaining_gaussian hM hn)

end A276517.Arc

/-! A real inverse-Gaussian integral from two changes of variables. -/
namespace A276517.Heat
open MeasureTheory Real Set

def shift (a b x : ℝ) := a*x-b/x
def density (a b x : ℝ) := exp (-(shift a b x)^2)
def ker (s p x : ℝ) := exp (-s*x^2-p*(x^2)⁻¹)

lemma ker_int {s p : ℝ} (hs : 0 < s) (hp : 0 < p) : Integrable (ker s p) := by
  apply (integrable_exp_neg_mul_sq hs).mono'
  · unfold ker; fun_prop
  · filter_upwards with x
    rw [ker, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (sub_le_self _ (by positivity))

lemma shift_surjective {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    shift a b '' Ioi 0 = univ := by
  apply eq_univ_of_forall
  intro t
  let d := √(t^2+4*a*b)
  have hd : d^2 = t^2+4*a*b := sq_sqrt (by positivity)
  have h0 : 0 ≤ d := sqrt_nonneg _
  have hl : 0 < t+d := by nlinarith [mul_pos ha hb]
  refine ⟨(t+d)/(2*a),div_pos hl (by positivity),?_⟩
  unfold shift
  field_simp
  nlinarith

lemma deriv_div {x : ℝ} (hx : 0 < x) (a : ℝ) :
    HasDerivAt (fun y ↦ a/y) (-a/x^2) x := by
  have h := (hasDerivAt_const x a).div (hasDerivAt_id' x) hx.ne'
  rw [zero_mul, mul_one,zero_sub] at h
  exact h

lemma shift_deriv (a b x : ℝ) (hx : x ∈ Ioi 0) :
    HasDerivWithinAt (shift a b) (a+b/x^2) (Ioi 0) x := by
  have hh := ((hasDerivAt_id' x).const_mul a).sub (deriv_div hx b)
  rw [mul_one,neg_div,sub_neg_eq_add] at hh
  exact hh.hasDerivWithinAt

lemma shift_mono {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MonotoneOn (shift a b) (Ioi 0) := by
  intro x hx y hy hxy
  exact sub_le_sub (mul_le_mul_of_nonneg_left hxy ha.le)
    (div_le_div_of_nonneg_left hb.le hx hxy)

lemma reciprocal_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in Ioi (0:ℝ), b/x^2 * density a b x) =
      ∫ x in Ioi (0:ℝ), a * density a b x := by
  let f (x : ℝ) := (b/a)/x
  have hs : f '' Ioi 0 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact div_pos (by positivity : 0 < b / a) hx
    · intro hy
      have h0 : 0 < y := hy
      exact ⟨f y,div_pos (by positivity) h0,by unfold f; field_simp⟩
  have hm : AntitoneOn f (Ioi 0) :=
    fun x hx y _ hxy ↦ div_le_div_of_nonneg_left (by positivity : 0 ≤ b/a) hx hxy
  have hd (x : ℝ) (hx : x ∈ Ioi 0) :
      HasDerivWithinAt f (-(b/a)/x^2) (Ioi 0) x :=
    (deriv_div hx _).hasDerivWithinAt
  have h := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi hd hm
    (fun x ↦ a*density a b x)
  rw [hs] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx0 : 0 < x := hx
  have he : density a b (f x) = density a b x := by
    unfold density
    rw [show shift a b (f x) = -shift a b x by unfold shift f; field_simp; ring,neg_sq]
  simp only [smul_eq_mul,he]
  field_simp

lemma density_formula {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) {x : ℝ} (hx : 0 < x) :
    density a b x = exp (2*a*b)*ker (a^2) (b^2) x := by
  rw [density,shift,ker,← exp_add]
  congr 1
  field_simp
  ring

lemma density_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (density a b) (Ioi 0) := by
  refine ((ker_int (sq_pos_of_pos ha) (sq_pos_of_pos hb)).const_mul
    (exp (2*a*b))).integrableOn.congr_fun ?_ measurableSet_Ioi
  exact fun x hx ↦ (density_formula ha hb hx).symm

lemma inverse_gaussian {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in Ioi (0:ℝ), ker (a^2) (b^2) x) = √π/(2*a)*exp (-2*a*b) := by
  have hm := shift_mono ha hb
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    (shift_deriv a b) hm (fun x ↦ exp (-1*x^2))
  rw [shift_surjective ha hb,setIntegral_univ,integral_gaussian,div_one] at h
  have hd := density_int ha hb
  have hg : IntegrableOn (fun x ↦ b/x^2*density a b x) (Ioi (0:ℝ)) := by
    apply Integrable.of_integral_ne_zero
    rw [reciprocal_eq ha hb]
    apply ne_of_gt
    rw [integral_const_mul]
    apply mul_pos ha
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · simp [Function.support,density,exp_ne_zero]
    · filter_upwards with x using (exp_pos _).le
    · exact hd
  have he : √π = (∫ x in Ioi (0:ℝ), a*density a b x + b/x^2*density a b x) := by
    rw [h]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp [smul_eq_mul,density,add_mul]
  rw [integral_add (hd.const_mul a) hg,reciprocal_eq ha hb,integral_const_mul] at he
  have he' : (∫ x in Ioi (0:ℝ), density a b x) =
      exp (2*a*b) * (∫ x in Ioi (0:ℝ), ker (a^2) (b^2) x) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    exact fun _ hx ↦ density_formula ha hb hx
  rw [he'] at he
  rw [show -2*a*b = -(2*a*b) by ring, exp_neg]
  field_simp
  rw [show a*b*2=2*a*b by ring]
  linarith

end A276517.Heat

/-! Extension of the inverse Gaussian formula to two complex parameters. -/
namespace A276517.Heat
open MeasureTheory Set Filter Complex Topology

def right := {z : ℂ | 0 < z.re}
lemma open_right : IsOpen right := isOpen_lt continuous_const continuous_re
lemma convex_right : Convex ℝ right := convex_halfSpace_gt reLm.isLinear 0

lemma from_real {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f right)
    (hg : DifferentiableOn ℂ g right) (he : ∀ t : ℝ, 0 < t → f t = g t) :
    EqOn f g right := by
  have ht : Tendsto ofReal (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    rw [← ofReal_one]
    exact continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx ↦
      fun hh ↦ (show (1:ℝ) < x from hx).ne' (ofReal_injective hh)
  refine (hf.analyticOnNhd open_right).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd open_right) convex_right.isPreconnected
    (by show 0 < (1:ℂ).re; simp) (ht.frequently ?_)
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with x hx using he x (zero_lt_one.trans hx)

def pair (u v : ℝ → ℝ) (p z : ℂ) (x : ℝ) :=
  exp (-z*(u x:ℂ)-p*(v x:ℂ))

lemma pair_norm (u v : ℝ → ℝ) (p z : ℂ) (x : ℝ) :
    ‖pair u v p z x‖ = Real.exp (-z.re*u x-p.re*v x) := by
  simp [pair,norm_exp,mul_re]

lemma deriv_bound {x y a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : a/2 < b) :
    Real.exp (-b*x-y)*x ≤ (4/a)*Real.exp (-(a/4)*x-y) := by
  have hh : a/4*x ≤ Real.exp ((b-a/4)*x) := by
    nlinarith [Real.add_one_le_exp ((b-a/4)*x)]
  have ht := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-b*x-y)).le
  rw [← Real.exp_add,show -b*x-y+(b-a/4)*x = -(a/4)*x-y by ring] at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith

lemma pair_diff {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu0 : ∀ x, 0 ≤ u x) (p : ℂ)
    (hi : ∀ a : ℝ, 0 < a → Integrable (fun x ↦ Real.exp (-a*u x - p.re*v x))) :
    DifferentiableOn ℂ (fun z ↦ ∫ x in Ioi (0:ℝ), pair u v p z x) right := by
  intro z hz
  have hz' : 0 < z.re := hz
  let μ := volume.restrict (Ioi (0:ℝ))
  let F' (w : ℂ) (x : ℝ) := pair u v p w x * -(u x:ℂ)
  let bound (x : ℝ) := (4/z.re) * Real.exp (-(z.re/4)*u x - p.re*v x)
  have hs : {w : ℂ | z.re/2 < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by show z.re/2 < z.re; linarith)
  have hm (w : ℂ) : AEStronglyMeasurable (pair u v p w) μ := by
    unfold pair
    fun_prop
  have hint : Integrable (pair u v p z) μ := by
    rw [← integrable_norm_iff (hm z)]
    simp_rw [pair_norm]
    exact (hi _ hz').integrableOn
  have hd : AEStronglyMeasurable (F' z) μ := by unfold F' pair; fun_prop
  have hb : ∀ᵐ x ∂μ, ∀ w ∈ {w : ℂ | z.re/2 < w.re}, ‖F' w x‖ ≤ bound x := by
    filter_upwards with x
    intro w hw
    rw [show F' w x = _ from rfl,norm_mul,norm_neg,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hu0 x),pair_norm]
    exact deriv_bound (hu0 x) hz' hw
  have hb' : Integrable bound μ :=
    ((hi (z.re/4) (by positivity)).const_mul (4/z.re)).integrableOn
  have hs' : ∀ᵐ x ∂μ, ∀ w ∈ {w : ℂ | z.re/2 < w.re},
      HasDerivAt (fun s ↦ pair u v p s x) (F' w x) w := by
    filter_upwards with x
    intro w _
    have hh := (((hasDerivAt_id' w).neg.mul_const (u x:ℂ)).sub_const
      (p*(v x:ℂ))).cexp
    rw [neg_one_mul] at hh
    exact hh
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall hm) hint hd hb hb' hs'
  exact hh.2.differentiableAt.differentiableWithinAt

def invInt (s p : ℂ) :=
  ∫ x in Ioi (0:ℝ), pair (fun y ↦ y^2) (fun y ↦ (y^2)⁻¹) p s x

lemma invInt_left {p : ℂ} (hp : 0 < p.re) :
    DifferentiableOn ℂ (fun s ↦ invInt s p) right :=
  pair_diff (by fun_prop) (by fun_prop) (fun x ↦ sq_nonneg _) _
    fun a ha ↦ ker_int ha hp

lemma invInt_right {s : ℂ} (hs : 0 < s.re) :
    DifferentiableOn ℂ (fun p ↦ invInt s p) right := by
  have hh := pair_diff (u := fun x ↦ (x^2)⁻¹) (v := fun x ↦ x^2)
    (by fun_prop) (by fun_prop) (fun x ↦ by positivity) s (by
      intro a ha
      simp_rw [show ∀ x : ℝ, -a*(x^2)⁻¹-s.re*x^2 = -s.re*x^2-a*(x^2)⁻¹ by intro x; ring]
      exact ker_int hs ha)
  unfold invInt pair at *
  simp_rw [show ∀ (p : ℂ) (x : ℝ), -p*↑(x^2)⁻¹-s*↑(x^2) =
    -s*↑(x^2)-p*↑(x^2)⁻¹ by intros; ring] at hh
  exact hh

def root (z : ℂ) := z ^ (2⁻¹:ℂ)
def answer (s p : ℂ) :=
  (Real.sqrt Real.pi:ℂ) / (2*root s)*exp (-2*root s*root p)

lemma root_ofReal {a : ℝ} (ha : 0 < a) : root a = Real.sqrt a := by
  rw [root,Real.sqrt_eq_rpow,ofReal_cpow ha.le]
  push_cast
  rw [one_div]

lemma root_ne {s : ℂ} (hs : 0 < s.re) : root s ≠ 0 :=
  cpow_ne_zero_iff.mpr (Or.inl (fun h ↦ by simp [h] at hs))

lemma root_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ root s :=
  DifferentiableAt.cpow_const (f := fun z : ℂ ↦ z) differentiableAt_id (mem_slitPlane_iff.mpr (.inl hs))

lemma answer_left (p : ℂ) : DifferentiableOn ℂ (fun s ↦ answer s p) right := by
  intro s hs
  have hd := root_diff hs
  have hn := root_ne hs
  unfold answer
  apply DifferentiableAt.differentiableWithinAt
  fun_prop (disch := simpa using hn)

lemma answer_right (s : ℂ) : DifferentiableOn ℂ (fun p ↦ answer s p) right := by
  intro p hp
  have hd := root_diff hp
  unfold answer
  apply DifferentiableAt.differentiableWithinAt
  fun_prop

lemma invInt_real {s p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    invInt s p = answer s p := by
  have h := inverse_gaussian (Real.sqrt_pos.mpr hs) (Real.sqrt_pos.mpr hp)
  rw [Real.sq_sqrt hs.le,Real.sq_sqrt hp.le] at h
  calc
    _ = ∫ x in Ioi (0:ℝ), (ker s p x:ℂ) := by
      unfold invInt
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [ker,pair,ofReal_exp,ofReal_sub,ofReal_mul,ofReal_neg]
    _ = _ := by
      rw [integral_complex_ofReal,h,answer,root_ofReal hs,root_ofReal hp]
      push_cast
      rfl

theorem invInt_complex {s p : ℂ} (hs : 0 < s.re) (hp : 0 < p.re) :
    invInt s p = answer s p := by
  refine from_real (invInt_right hs) (answer_right s) ?_ hp
  intro b hb
  exact from_real (invInt_left (p := b) hb) (answer_left b)
    (fun _ ha ↦ invInt_real ha hb) hs

end A276517.Heat

/-! Fourier transform of the inverse Gaussian, extended by zero. -/
namespace A276517.Heat
open MeasureTheory Set Filter Complex Topology
open scoped FourierTransform

def signal (s p : ℂ) (x : ℝ) : ℂ :=
  if 0 < x then ((x*Real.sqrt x:ℝ):ℂ)⁻¹ * exp (-s/(x:ℂ)-p*(x:ℂ)) else 0

def freq (p : ℂ) (b : ℝ) := p+2*Real.pi*(b:ℂ)*I

@[simp] lemma freq_re (p : ℂ) (b : ℝ) : (freq p b).re = p.re := by
  simp [freq,mul_re,mul_im]

@[simp] lemma freq_im (p : ℂ) (b : ℝ) : (freq p b).im = p.im+2*Real.pi*b := by
  simp [freq,mul_re,mul_im]

lemma substitution (s p : ℂ) :
    (∫ v in Ioi (0:ℝ), signal s p v) = 2*invInt s p := by
  let f (x : ℝ) := (x^2)⁻¹
  have hr : f '' Ioi 0 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have h0 : 0 < x := hx
      show 0 < (x^2)⁻¹
      positivity
    · intro hy
      have h0 : 0 < y := hy
      refine ⟨Real.sqrt y⁻¹,Real.sqrt_pos.mpr (by positivity),?_⟩
      unfold f
      rw [Real.sq_sqrt (by positivity),inv_inv]
  have hm : AntitoneOn f (Ioi 0) := by
    intro x hx y hy hxy
    have h0 : 0 < x := hx
    simpa only [f,one_div] using one_div_le_one_div_of_le (by positivity : 0 < x^2)
      (pow_le_pow_left₀ h0.le hxy 2)
  have hd (x : ℝ) (hx : x ∈ Ioi 0) :
      HasDerivWithinAt f (-2/x^3) (Ioi 0) x := by
    have hx0 : 0 < x := hx
    have hh := ((hasDerivAt_id' x).pow 2).inv (by change x^2 ≠ 0; positivity)
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply] at hh
    rw [show -(2*x)/(x^2)^2 = -2/x^3 by field_simp] at hh
    exact hh.hasDerivWithinAt
  have h := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi hd hm
    (signal s p)
  rw [hr] at h
  rw [h,invInt,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx0 : 0 < x := hx
  have hx' : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  simp only [signal,f,if_pos (by positivity : 0 < (x^2)⁻¹),Real.sqrt_inv,
    Real.sqrt_sq hx0.le,pair,real_smul]
  push_cast
  rw [div_inv_eq_mul]
  field_simp

theorem fourier_signal {s p : ℂ} (hs : 0 < s.re) (hp : 0 < p.re) (b : ℝ) :
    𝓕 (signal s p) b =
      (Real.sqrt Real.pi:ℂ)/root s * exp (-2*root s*root (freq p b)) := by
  have he (x : ℝ) : exp ((↑(-2*Real.pi*x*b):ℂ)*I) • signal s p x =
      signal s (freq p b) x := by
    by_cases hx : 0 < x
    · simp only [signal,if_pos hx,smul_eq_mul]
      rw [mul_left_comm,← exp_add]
      congr 2
      unfold freq
      push_cast
      ring
    · simp [signal,hx]
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [he]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ))
    (by intro x hx; exact if_neg hx),substitution,invInt_complex hs (by rwa [freq_re]),answer]
  ring

end A276517.Heat

/-! Decay and continuity needed for the non-Gaussian Poisson transform. -/
namespace A276517.Heat
open MeasureTheory Set Filter Complex Topology Asymptotics
open scoped FourierTransform

lemma norm_signal (s p : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖signal s p x‖ = 1/(x*Real.sqrt x*Real.exp (s.re/x+p.re*x)) := by
  rw [signal,if_pos hx,norm_mul,norm_inv,norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity),norm_exp,sub_re,div_ofReal_re,neg_re,mul_re]
  simp only [ofReal_re,ofReal_im,mul_zero,sub_zero]
  rw [show -s.re/x-p.re*x = -(s.re/x+p.re*x) by ring,Real.exp_neg,one_div]
  simp only [mul_inv]

lemma near_zero {s p : ℂ} (hs : 0 < s.re) (hp : 0 < p.re) (x : ℝ) :
    ‖signal s p x‖ ≤ (2/s.re^2)*Real.sqrt |x| := by
  by_cases hx : 0 < x
  · rw [norm_signal _ _ hx,abs_of_pos hx]
    have hl : (s.re/x)^2/2 ≤ Real.exp (s.re/x+p.re*x) := by
      refine le_trans ?_ (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
      simpa using Real.pow_div_factorial_le_exp (s.re/x) (by positivity) 2
    refine (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ x*Real.sqrt x))).trans ?_
    apply le_of_eq
    field_simp
    rw [Real.sq_sqrt hx.le]
  · rw [signal, if_neg hx,norm_zero]
    positivity

lemma signal_continuous {s p : ℂ} (hs : 0 < s.re) (hp : 0 < p.re) :
    Continuous (signal s p) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · have hh : ContinuousAt
        (fun v : ℝ ↦ ((v*Real.sqrt v:ℝ):ℂ)⁻¹*exp (-s/(v:ℂ)-p*(v:ℂ))) x := by
      have h1 : (↑(x * Real.sqrt x):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
      have h2 : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
      fun_prop (disch := assumption)
    apply hh.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    exact if_pos hy
  · rw [ContinuousAt,show signal s p 0 = 0 by simp [signal]]
    apply squeeze_zero_norm (near_zero hs hp)
    have hh : Continuous (fun x : ℝ ↦ (2/s.re^2)*Real.sqrt |x|) := by fun_prop
    simpa using hh.tendsto 0
  · apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    exact if_neg (not_lt.mpr (le_of_lt hy))

lemma signal_decay {s p : ℂ} (hs : 0 < s.re) (hp : 0 < p.re) :
    signal s p =O[cocompact ℝ] fun x : ℝ ↦ |x| ^ (-(2:ℝ)) := by
  refine isBigO_iff.mpr ⟨1/p.re,?_⟩
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with x hx
  rw [Real.norm_eq_abs] at hx ⊢
  by_cases h0 : 0 < x
  · rw [norm_signal _ _ h0, abs_of_pos h0,Real.rpow_neg h0.le,Real.rpow_two,
      abs_of_pos (by positivity),← one_div,one_div_mul_one_div]
    rw [abs_of_pos h0] at hx
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : 1 ≤ Real.sqrt x := by
      simpa using Real.sqrt_le_sqrt hx
    have h2 : p.re*x ≤ Real.exp (s.re/x+p.re*x) := by
      linarith [Real.add_one_le_exp (s.re/x+p.re*x), show 0 < s.re/x by positivity]
    calc
      _ = x*1*(p.re*x) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h1 h0.le) h2 (by positivity) (by positivity)
  · rw [signal,if_neg h0,norm_zero]; positivity

end A276517.Heat

/-! Effective Fourier decay and Poisson identity for the second transform. -/
namespace A276517.Heat
open MeasureTheory Set Filter Complex Topology Asymptotics
open scoped FourierTransform

lemma root_sq (s : ℂ) : root s ^ 2 = s := by
  rw [root,← one_div]; simp

lemma root_margin {s : ℂ} (hs : 0 < s.re) : |(root s).im| < (root s).re := by
  have h0 : 0 ≤ (root s).re := by rw [root,cpow_inv_two_re]; positivity
  have hh := congrArg Complex.re (root_sq s)
  rw [sq,mul_re] at hh
  nlinarith [sq_abs (root s).im,abs_nonneg (root s).im]

lemma root_lower {s p : ℂ} (_hs : 0 < s.re) (hp : 0 < p.re) :
    ((root s).re - |(root s).im|)*(root p).re ≤ (root s*root p).re := by
  rw [mul_re,sub_mul,sub_le_sub_iff_left]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (root_margin hp).le (abs_nonneg _)

lemma freq_large {p : ℂ} (hp : 0 < p.re) {b : ℝ} (hb : |p.im| ≤ |b|) :
    Real.sqrt |b| ≤ (root (freq p b)).re := by
  have hh := abs_sub (freq p b).im p.im
  rw [freq_im,add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at hh
  have hu := abs_im_le_norm (freq p b)
  rw [freq_im] at hu
  rw [root,cpow_inv_two_re,freq_re]
  apply Real.sqrt_le_sqrt
  nlinarith [abs_nonneg b,mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg b)]

lemma poly_decay {d b : ℝ} (hd : 0 < d) (hb : 0 < |b|) :
    Real.exp (-(d*Real.sqrt |b|)) ≤ (24/d^4)*(|b|^2)⁻¹ := by
  have hh := Real.pow_div_factorial_le_exp (d*Real.sqrt |b|) (by positivity) 4
  rw [mul_pow,show Real.sqrt |b|^4 = |b|^2 by
    rw [show 4=2*2 by rfl,pow_mul,Real.sq_sqrt hb.le]] at hh
  rw [show (Nat.factorial 4:ℝ) = 24 by norm_num] at hh
  rw [Real.exp_neg,← one_div]
  apply (one_div_le_one_div_of_le (by positivity) hh).trans
  apply le_of_eq
  field_simp

lemma fourier_decay {s p : ℂ} (hs : 0 < s.re) (hp : 0 < p.re) :
    𝓕 (signal s p) =O[cocompact ℝ] fun x : ℝ ↦ |x| ^ (-(2:ℝ)) := by
  let d := 2*((root s).re - |(root s).im|)
  have hd : 0 < d := mul_pos two_pos (sub_pos.mpr (root_margin hs))
  refine isBigO_iff.mpr ⟨‖(Real.sqrt Real.pi:ℂ)/root s‖*(24/d^4),?_⟩
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop |p.im|)]
    with b hb
  rw [Real.norm_eq_abs] at hb
  have hb' := (abs_nonneg _).trans_lt hb
  have hh : d*Real.sqrt |b| ≤ 2*(root s*root (freq p b)).re := by
    have h1 := mul_le_mul_of_nonneg_left (freq_large hp hb.le) hd.le
    have h2 := root_lower hs (p := freq p b) (by rwa [freq_re])
    unfold d at *
    linarith
  rw [fourier_signal hs hp,norm_mul,norm_exp,show -2*root s*root (freq p b) =
    -(2:ℂ)*(root s*root (freq p b)) by ring,neg_mul,neg_re,mul_re]
  simp only [re_ofNat,im_ofNat,zero_mul,sub_zero,Real.norm_eq_abs,Real.rpow_neg hb'.le,
    Real.rpow_two,abs_of_pos (by positivity : 0 < (|b|^2)⁻¹)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (Real.exp_le_exp.mpr (neg_le_neg hh)).trans (poly_decay hd hb')

lemma signal_sum {s p : ℂ} (hs : 0 < s.re) (hp : 0 < p.re) :
    Summable (fun n : ℤ ↦ signal s p n) :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((signal_decay hs hp).comp_tendsto Int.tendsto_coe_cofinite)

lemma fourier_sum {s p : ℂ} (hs : 0 < s.re) (hp : 0 < p.re) :
    Summable (fun n : ℤ ↦ 𝓕 (signal s p) n) :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((fourier_decay hs hp).comp_tendsto Int.tendsto_coe_cofinite)

lemma from_positive {f : ℤ → ℂ} (hf : Summable f) (hn : ∀ n : ℤ, n ≤ 0 → f n = 0) :
    (∑' n, f n) = ∑' j : ℕ, f (↑j+1) := by
  have h0 : Summable (fun n : ℕ ↦ f (n:ℤ)) := hf.comp_injective Int.ofNat_injective
  have hn' (n : ℕ) : f (-(n+1:ℤ)) = 0 := hn _ (by omega)
  have hn'' : Summable (fun n : ℕ ↦ f (-(n+1:ℤ))) := by
    simp_rw [hn']
    exact summable_zero
  rw [tsum_of_nat_of_neg_add_one h0 hn'', h0.tsum_eq_zero_add]
  simp only [hn',Nat.cast_add,Nat.cast_one,Nat.cast_zero,hn 0 le_rfl,zero_add,tsum_zero,add_zero]

lemma positive_signal {s p : ℂ} (hs : 0 < s.re) (hp : 0 < p.re) :
    (∑' n : ℤ, signal s p n) = ∑' j : ℕ, signal s p ((j:ℝ)+1) := by
  have h0 (n : ℤ) (hn : n ≤ 0) : signal s p n = 0 := by
    rw [signal, if_neg (not_lt.mpr (by exact_mod_cast hn))]
  simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one] using
    from_positive (signal_sum hs hp) h0

lemma poisson_raw {s p : ℂ} (hs : 0 < s.re) (hp : 0 < p.re) :
    (∑' n : ℤ, signal s p n) = ∑' n : ℤ, 𝓕 (signal s p) n := by
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay (signal_continuous hs hp) one_lt_two
    (signal_decay hs hp) (fourier_decay hs hp) 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero,mul_one] at h
  exact h

theorem poisson {s p : ℂ} (hs : 0 < s.re) (hp : 0 < p.re) :
    (∑' j : ℕ, signal s p ((j:ℝ)+1)) = (Real.sqrt Real.pi:ℂ)/root s *
      ∑' b : ℤ, exp (-2*root s*root (freq p b)) := by
  rw [← positive_signal hs hp,poisson_raw hs hp,← tsum_mul_left]
  exact tsum_congr fun b ↦ fourier_signal hs hp b

end A276517.Heat

/-! Pairing Fourier modes and normalizing the second transformation. -/
namespace A276517.Arc
open Complex

lemma G_even {k : ℕ} (hk : 0 < k) (h : ℕ) (l : ℤ) : G k h (-l) = G k h l := by
  let F := chirp k h l
  have hs : (∑ a ∈ Finset.range k, F (1+a)) = ∑ a ∈ Finset.range k, F a :=
    chirp_shift_sum hk h l 1
  change (k:ℂ)⁻¹ * (∑ a ∈ Finset.range k, chirp k h (-l) a) =
    (k:ℂ)⁻¹ * ∑ a ∈ Finset.range k, F a
  rw [← hs,← Finset.sum_range_reflect (fun a ↦ F (1+a)) k]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  have ha' := Finset.mem_range.mp ha
  unfold F chirp
  rw [show 1+(k-1-a) = k-a by omega,Nat.cast_sub ha'.le,
    show (h:ℤ)*(k-a)^2-l*(k-a) = h*(a:ℤ)^2-(-l)*a+(h*(k-2*a)-l)*k by ring,
    phi_period hk]

lemma G_le_one {k : ℕ} (hk : 0 < k) (m : ℕ) (l : ℤ) : ‖G k m l‖ ≤ 1 := by
  have h0 : ‖∑ a ∈ Finset.range k, phi k (m*(a:ℤ)^2-l*a)‖ ≤ k := by
    refine (norm_sum_le _ _).trans ?_
    simp [phi_norm]
  rw [G,norm_mul,norm_inv,norm_natCast]
  exact (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ (k:ℝ)⁻¹)).trans
    (inv_mul_cancel₀ (by positivity : (k:ℝ) ≠ 0)).le

def positiveMode (k h : ℕ) (T y : ℝ) (j l : ℕ) :=
  G k ((j+1)*h) ((l:ℤ)+1) * lattice (rate k (mode T y j)) ((l:ℤ)+1)

lemma theta_full_sum {k : ℕ} (hk : 0 < k) {T : ℝ} (ht : 0 < T) (h : ℕ) (y : ℝ) (j : ℕ) :
    Summable (fun l : ℤ ↦ G k ((j+1)*h) l * lattice (rate k (mode T y j)) l) := by
  refine (lattice_sum (rate_pos hk (mode_pos ht y j))).norm.of_norm_bounded (fun l ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (G_le_one hk _ _)

lemma positiveMode_sum {k : ℕ} (hk : 0 < k) {T : ℝ} (ht : 0 < T) (h : ℕ) (y : ℝ) (j : ℕ) :
    Summable (positiveMode k h T y j) :=
  (theta_full_sum hk ht h y j).comp_injective (i := fun l : ℕ ↦ (l:ℤ)+1)
    (fun _ _ he ↦ by simpa using he)

lemma theta_pair {k : ℕ} (hk : 0 < k) {T : ℝ} (ht : 0 < T) (h : ℕ) (y : ℝ) (j : ℕ) :
    theta k h T y j = gauss (k,h) (j+1)+2*∑' l : ℕ, positiveMode k h T y j l := by
  let f (l : ℤ) := G k ((j+1)*h) l * lattice (rate k (mode T y j)) l
  have h1 : Summable (fun n : ℕ ↦ f n) :=
    (theta_full_sum hk ht h y j).comp_injective Int.ofNat_injective
  have he (n : ℕ) : f (-(n+1:ℤ)) = positiveMode k h T y j n := by
    simp only [f,G_even hk,lattice,positiveMode,Int.cast_neg,neg_sq]
  have h2 : Summable (fun n : ℕ ↦ f (-(n+1:ℤ))) := by
    simp_rw [he]
    exact positiveMode_sum hk ht h y j
  have hz : f 0 = gauss (k,h) (j+1) := by simp [f,G_zero,lattice]
  change ∑' n : ℤ, f n = _
  rw [tsum_of_nat_of_neg_add_one h1 h2,h1.tsum_eq_zero_add]
  simp only [he,Nat.cast_zero,Nat.cast_add,Nat.cast_one,hz]
  rw [add_assoc,two_mul]
  rfl

def scale (k : ℕ) (T y : ℝ) :=
  ((Real.pi*T/k:ℝ):ℂ) * rightInvSqrt y

def multiplier (k : ℕ) (T y : ℝ) :=
  ((Real.sqrt Real.pi*T/k:ℝ):ℂ) * rightInvSqrt y

def base (k : ℕ) (T y : ℝ) : ℂ := rate k (arg T y)
def heatS (k : ℕ) (T y : ℝ) (l : ℕ) := base k T y * ((l:ℂ)+1)^2
def heatP (k h a : ℕ) (t : ℝ) : ℂ := t-2*Real.pi*I*((h:ℂ)*a^2/k)

@[simp] lemma heatP_re (k h a : ℕ) (t : ℝ) : (heatP k h a t).re = t := by
  simp [heatP,div_re,mul_re,mul_im,sq]

lemma base_pos {k : ℕ} (hk : 0 < k) {T : ℝ} (ht : 0 < T) (y : ℝ) :
    0 < (base k T y).re :=
  rate_pos hk (by rw [arg_re]; positivity)

lemma heatS_re (k : ℕ) (T y : ℝ) (l : ℕ) :
    (heatS k T y l).re = (base k T y).re * ((l:ℝ)+1)^2 := by
  rw [heatS,mul_comm,← ofReal_natCast,← ofReal_one,← ofReal_add,← ofReal_pow,re_ofReal_mul,
    mul_comm]

lemma heatS_pos {k : ℕ} (hk : 0 < k) {T : ℝ} (ht : 0 < T) (y : ℝ) (l : ℕ) :
    0 < (heatS k T y l).re := by
  rw [heatS_re]; exact mul_pos (base_pos hk ht y) (by positivity)

lemma scale_pos {k : ℕ} (hk : 0 < k) {T : ℝ} (ht : 0 < T) (y : ℝ) :
    0 < (scale k T y).re := by
  rw [scale,re_ofReal_mul]
  exact mul_pos (by positivity) (rightInvSqrt_spec y).1

lemma scale_sq {k : ℕ} (hk : 0 < k) {T : ℝ} (ht : 0 < T) (y : ℝ) :
    scale k T y ^ 2 = base k T y := by
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have ht' : (T:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have h1 : 1+(y:ℂ)*I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  unfold scale base rate dual arg
  push_cast
  field_simp
  linear_combination (rightInvSqrt_spec y).2

lemma scale_root {k : ℕ} (hk : 0 < k) {T : ℝ} (ht : 0 < T) (y : ℝ) (l : ℕ) :
    Heat.root (heatS k T y l) = scale k T y * ((l:ℂ)+1) := by
  have hsq : Heat.root (heatS k T y l)^2 = (scale k T y * ((l:ℂ)+1))^2 := by
    rw [Heat.root_sq,mul_pow,scale_sq hk ht,heatS]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · have hr := Heat.root_margin (heatS_pos hk ht y l)
    have hv : 0 < (scale k T y * ((l:ℂ)+1)).re := by
      rw [mul_comm,← ofReal_natCast,← ofReal_one,← ofReal_add,re_ofReal_mul]
      exact mul_pos (by positivity) (scale_pos hk ht y)
    rw [h,neg_re] at hr
    linarith [abs_nonneg (-(scale k T y * ((l:ℂ)+1))).im]

end A276517.Arc

/-! Absolute convergence before interchanging the two infinite indices. -/
namespace A276517.Arc
open Complex

def damp (t : ℝ) := (Real.exp (-t):ℂ)

def wave (k h : ℕ) (T y t : ℝ) (a j l : ℕ) :=
  phi k (-(l+1:ℤ)*a) * Heat.signal (heatS k T y l) (heatP k h a t) ((j:ℝ)+1)

def packet (k h : ℕ) (T y t : ℝ) (j l : ℕ) :=
  multiplier k T y * ∑ a ∈ Finset.range k, wave k h T y t a j l

lemma damp_small {t : ℝ} (ht : 0 < t) : ‖damp t‖ < 1 := by
  rw [damp,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)

lemma spacing {c t x w : ℝ} (hc : 0 < c) (ht : 0 < t) (hx : 0 < x) :
    t/2*x+Real.sqrt (c*t)*w ≤ c*w^2/x+t*x := by
  have hh := sq_nonneg (Real.sqrt (c*t)*x-c*w)
  rw [sub_sq,mul_pow,Real.sq_sqrt (by positivity)] at hh
  apply le_of_mul_le_mul_left _ (show 0 < c*x by positivity)
  field_simp
  nlinarith [sq_nonneg (c*w)]

lemma wave_bound {k : ℕ} (hk : 0 < k) {T t : ℝ} (ht : 0 < T) (he : 0 < t)
    (h : ℕ) (y : ℝ) (a j l : ℕ) :
    ‖wave k h T y t a j l‖ ≤ Real.exp (-(t/2))^(j+1) *
      Real.exp (-Real.sqrt ((base k T y).re*t))^(l+1) := by
  have hx : 0 < (j:ℝ)+1 := by positivity
  have hx' : 1 ≤ Real.sqrt ((j:ℝ)+1) := by
    simp
  have hv := spacing (w := (l:ℝ)+1) (base_pos hk ht y) he hx
  rw [wave,norm_mul,phi_norm,one_mul,Heat.norm_signal _ _ hx,
    heatS_re,heatP_re,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  rw [show ((j:ℝ)+1) * -(t/2) + ((l:ℝ)+1) * -Real.sqrt ((base k T y).re*t) =
    -(t/2*((j:ℝ)+1)+Real.sqrt ((base k T y).re*t)*((l:ℝ)+1)) by ring,
    Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (Real.exp_pos _)
  exact (Real.exp_le_exp.mpr hv).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le (by simp) hx'))

lemma wave_sum {k : ℕ} (hk : 0 < k) {T t : ℝ} (ht : 0 < T) (he : 0 < t)
    (h : ℕ) (y : ℝ) (a : ℕ) :
    Summable (Function.uncurry (wave k h T y t a)) := by
  have h1 := (decay_sum (by positivity : 0 < t/2)).summable
  have h2 := (decay_sum (Real.sqrt_pos.mpr (mul_pos (base_pos hk ht y) he))).summable
  exact (h1.mul_of_nonneg h2 (fun n ↦ by positivity) (fun n ↦ by positivity)).of_norm_bounded
    (fun _ ↦ wave_bound hk ht he _ _ _ _ _)

lemma packet_sum {k : ℕ} (hk : 0 < k) {T t : ℝ} (ht : 0 < T) (he : 0 < t)
    (h : ℕ) (y : ℝ) :
    Summable (Function.uncurry (packet k h T y t)) :=
  (summable_sum (s := Finset.range k) (f := fun a ↦ Function.uncurry (wave k h T y t a))
    (fun a _ ↦ wave_sum hk ht he h y a)).mul_left _

lemma wave_exp (k h : ℕ) (T y t : ℝ) (a j l : ℕ) :
    wave k h T y t a j l =
    phi k (↑((j+1)*h:ℕ)*(a:ℤ)^2-((l:ℤ)+1)*a) *
      lattice (rate k (mode T y j)) ((l:ℤ)+1) *
      damp t ^ (j+1) / (((j:ℂ)+1)*(Real.sqrt ((j:ℝ)+1):ℂ)) := by
  rw [wave,Heat.signal,if_pos (by positivity),damp,ofReal_exp,← exp_nat_mul,
    lattice,ofReal_mul,ofReal_add,ofReal_natCast,ofReal_one,div_eq_mul_inv]
  rw [show ∀ x u y : ℂ, x*(u⁻¹*y) = x*y*u⁻¹ by intros; ring]
  rw [phi,phi,← exp_add,← exp_add,← exp_add]
  congr 2
  unfold heatS base heatP rate dual mode
  push_cast
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma packet_factor (k h : ℕ) (T y t : ℝ) (j l : ℕ) :
    packet k h T y t j l =
      damp t^(j+1)/((j:ℂ)+1) * pref T y j * positiveMode k h T y j l := by
  unfold packet positiveMode G
  simp_rw [wave_exp]
  rw [← Finset.sum_div,← Finset.sum_mul,← Finset.sum_mul]
  unfold multiplier pref
  push_cast
  simp only [div_eq_mul_inv,mul_inv]
  ring

end A276517.Arc

/-! Exact splitting of the damped exponent into the central mode, logarithm and flux. -/
namespace A276517.Arc
open Complex Filter Topology

def leadWeight (k h : ℕ) (t : ℝ) (j : ℕ) :=
  damp t^(j+1) * (Wt.f ((j:ℝ)+1):ℂ) * gauss (k,h) (j+1)

def smoothA (k h : ℕ) (t : ℝ) :=
  -(Real.sqrt Real.pi:ℂ)/2 * ∑' j : ℕ, leadWeight k h t j

def flux (k h : ℕ) (T y t : ℝ) := ∑' l : ℕ, ∑' j : ℕ, packet k h T y t j l

lemma lead_bound {k : ℕ} (hk : 0 < k) (h : ℕ) {t : ℝ} (he : 0 < t) (j : ℕ) :
    ‖leadWeight k h t j‖ ≤ Wt.f ((j:ℝ)+1) := by
  rw [leadWeight,norm_mul,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Wt.positive _)]
  apply (mul_le_of_le_one_right (mul_nonneg (pow_nonneg (norm_nonneg _) _) (Wt.positive _)) (Wt.gauss_bound hk h (j+1))).trans
  exact mul_le_of_le_one_left (Wt.positive _) (pow_le_one₀ (norm_nonneg _) (damp_small he).le)

lemma lead_majorant : Summable (fun j : ℕ ↦ Wt.f ((j:ℝ)+1)) := by
  simpa [add_comm] using Wt.summable_step (by decide : 0 < 1) (by decide : 0 < 1)

lemma lead_value (k h : ℕ) (t : ℝ) (j : ℕ) :
    leadWeight k h t j =
    damp t^(j+1) * (gauss (k,h) (j+1)/(((j:ℂ)+1)*(Real.sqrt ((j:ℝ)+1):ℂ))) := by
  have hv : (Real.sqrt ((j:ℝ)+1):ℂ)^2 = (j:ℂ)+1 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (j:ℝ)+1)
  unfold leadWeight Wt.f
  push_cast
  rw [pow_succ _ 2,hv]
  ring

lemma leading_limit {k : ℕ} (hk : 0 < k) (h : ℕ) :
    Tendsto (smoothA k h) (𝓝[>] 0) (𝓝 (leading (k,h))) := by
  unfold smoothA leading
  apply tendsto_const_nhds.mul
  refine tendsto_tsum_of_dominated_convergence lead_majorant ?_ ?_
  · intro j
    have hc : Continuous (fun t ↦ leadWeight k h t j) := by unfold leadWeight damp; fun_prop
    have he := tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0) (s := Set.Ioi 0)
    rw [lead_value k h 0 j,show damp 0 = 1 by simp [damp],one_pow,one_mul] at he
    exact he
  · filter_upwards [self_mem_nhdsWithin] with t ht using lead_bound hk h ht

lemma split_row {k : ℕ} (hk : 0 < k) {T : ℝ} (ht : 0 < T) (h : ℕ) (y t : ℝ) (j : ℕ) :
    damp t^(j+1)/((j:ℂ)+1) * ((pref T y j*theta k h T y j-1)/2) =
      ((Real.sqrt Real.pi:ℂ)/2*T*rightInvSqrt y)*leadWeight k h t j -
      (damp t^(j+1)/((j:ℂ)+1))/2 + ∑' l : ℕ, packet k h T y t j l := by
  rw [theta_pair hk ht,lead_value]
  simp_rw [packet_factor]
  rw [tsum_mul_left]
  unfold pref
  push_cast
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem split_log {k : ℕ} (hk : 0 < k) {T t : ℝ} (ht : 0 < T) (he : 0 < t)
    (h : ℕ) (y : ℝ) :
    exponent k h T y (damp t) =
      -log (1-damp t)/2 + (T:ℂ)*smoothA k h t*rightInvSqrt y - flux k h T y t := by
  have ha := (lead_majorant.of_norm_bounded (lead_bound hk h he)).mul_left
    ((Real.sqrt Real.pi:ℂ)/2*T*rightInvSqrt y)
  have hlog := hasSum_taylorSeries_neg_log' (damp_small he)
  have hb := hlog.summable.div_const 2
  have hc : Summable (fun j : ℕ ↦ ∑' l : ℕ, packet k h T y t j l) :=
    (packet_sum hk ht he h y).prod
  unfold exponent flux smoothA
  simp_rw [split_row hk ht h y t]
  rw [(ha.sub hb).tsum_add hc,ha.tsum_sub hb,tsum_mul_left,tsum_div_const,
    hlog.tsum_eq,(packet_sum hk ht he h y).tsum_comm]
  ring

end A276517.Arc

/-! Apply the non-Gaussian transform to each positive frequency. -/
namespace A276517.Arc
open Complex Set
open scoped FourierTransform

def vertical (k : ℕ) (t : ℝ) (n : ℤ) := (t:ℂ)+2*Real.pi*I*(n:ℂ)/k

@[simp] lemma vertical_re (k : ℕ) (t : ℝ) (n : ℤ) : (vertical k t n).re = t := by
  simp [vertical,div_re,mul_re,mul_im]

def smoothRoot (k : ℕ) (T y t : ℝ) (n : ℤ) :=
  2*scale k T y * Heat.root (vertical k t n)

def stepIndex (k h a : ℕ) (b : ℤ) := (k:ℤ)*b-h*(a:ℤ)^2

def piece (k h : ℕ) (T y t : ℝ) (l a : ℕ) (n : ℤ) : ℂ :=
  (if (k:ℤ) ∣ h*(a:ℤ)^2+n then phi k (-(l+1:ℤ)*a) else 0) *
    exp (-((l:ℂ)+1)*smoothRoot k T y t n) / ((l:ℂ)+1)

def pieceSum (k h : ℕ) (T y t : ℝ) (l : ℕ) (n : ℤ) :=
  ∑ a ∈ Finset.range k, piece k h T y t l a n

lemma stepIndex_inj {k : ℕ} (hk : 0 < k) (h a : ℕ) :
    Function.Injective (stepIndex k h a) := by
  intro b c he
  exact mul_left_cancel₀ (by positivity : (k:ℤ) ≠ 0) (sub_left_inj.mp he)

lemma piece_support (k h : ℕ) (T y t : ℝ) (l a : ℕ) :
    Function.support (piece k h T y t l a) ⊆ range (stepIndex k h a) := by
  intro n hn
  have hd : (k:ℤ) ∣ h*(a:ℤ)^2+n := by
    by_contra hc
    exact hn (by simp [piece,hc])
  obtain ⟨b,hb⟩ := hd
  exact ⟨b,by unfold stepIndex; rw [← hb]; ring⟩

lemma step_freq {k : ℕ} (hk : 0 < k) (h a : ℕ) (t : ℝ) (b : ℤ) :
    Heat.freq (heatP k h a t) b = vertical k t (stepIndex k h a b) := by
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold Heat.freq heatP vertical stepIndex
  push_cast
  field_simp
  ring

lemma multiplier_cancel {k : ℕ} (hk : 0 < k) {T : ℝ} (ht : 0 < T) (y : ℝ) (l : ℕ) :
    multiplier k T y*((Real.sqrt Real.pi:ℂ)/Heat.root (heatS k T y l)) = 1/((l:ℂ)+1) := by
  have hm : scale k T y ≠ 0 := fun hc ↦ by have := scale_pos hk ht y; simp [hc] at this
  have hπ : (Real.sqrt Real.pi:ℂ)^2 = Real.pi := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have hmul : multiplier k T y * Real.sqrt Real.pi = scale k T y := by
    unfold multiplier scale
    push_cast
    linear_combination ((T:ℂ)/k*rightInvSqrt y) * hπ
  rw [scale_root hk ht,← mul_div_assoc,hmul]
  field_simp

lemma piece_eq {k : ℕ} (hk : 0 < k) {T t : ℝ} (ht : 0 < T) (he : 0 < t)
    (h : ℕ) (y : ℝ) (l a : ℕ) (b : ℤ) :
    piece k h T y t l a (stepIndex k h a b) =
      (multiplier k T y * phi k (-(l+1:ℤ)*a)) *
      𝓕 (Heat.signal (heatS k T y l) (heatP k h a t)) b := by
  have hd : (k:ℤ) ∣ h*(a:ℤ)^2+stepIndex k h a b := ⟨b,by unfold stepIndex;ring⟩
  have hs := heatS_pos hk ht y l
  have hp : 0 < (heatP k h a t).re := by rwa [heatP_re]
  rw [piece,if_pos hd, Heat.fourier_signal hs hp, step_freq hk,
    mul_comm (multiplier _ _ _),mul_assoc,← mul_assoc (multiplier _ _ _),
    multiplier_cancel hk ht,scale_root hk ht]
  rw [show -2*(scale k T y*((l:ℂ)+1))*Heat.root (vertical k t (stepIndex k h a b)) =
      -((l:ℂ)+1)*smoothRoot k T y t (stepIndex k h a b) by unfold smoothRoot;ring]
  ring

lemma piece_summable {k : ℕ} (hk : 0 < k) {T t : ℝ} (ht : 0 < T) (he : 0 < t)
    (h : ℕ) (y : ℝ) (l a : ℕ) : Summable (piece k h T y t l a) := by
  have hf := (Heat.fourier_sum (heatS_pos hk ht y l) (p := heatP k h a t)
    (by rwa [heatP_re])).mul_left (multiplier k T y * phi k (-(l+1:ℤ)*a))
  apply ((stepIndex_inj hk h a).summable_iff
    (fun n hn ↦ by by_contra hc; exact hn (piece_support k h T y t l a hc))).mp
  exact hf.congr fun b ↦ (piece_eq hk ht he h y l a b).symm

lemma pieceSum_summable {k : ℕ} (hk : 0 < k) {T t : ℝ} (ht : 0 < T) (he : 0 < t)
    (h : ℕ) (y : ℝ) (l : ℕ) : Summable (pieceSum k h T y t l) :=
  summable_sum (f := piece k h T y t l) (fun a _ ↦ piece_summable hk ht he h y l a)

lemma piece_value {k : ℕ} (hk : 0 < k) {T t : ℝ} (ht : 0 < T) (he : 0 < t)
    (h : ℕ) (y : ℝ) (l a : ℕ) :
    multiplier k T y*(∑' j : ℕ, wave k h T y t a j l) =
      ∑' n : ℤ, piece k h T y t l a n := by
  rw [← (stepIndex_inj hk h a).tsum_eq (piece_support k h T y t l a)]
  simp_rw [piece_eq hk ht he h y l a,wave]
  rw [tsum_mul_left,tsum_mul_left,← mul_assoc,← Heat.poisson_raw (heatS_pos hk ht y l)
    (p := heatP k h a t) (by rwa [heatP_re]), Heat.positive_signal (heatS_pos hk ht y l)
      (by rwa [heatP_re])]

theorem packet_value {k : ℕ} (hk : 0 < k) {T t : ℝ} (ht : 0 < T) (he : 0 < t)
    (h : ℕ) (y : ℝ) (l : ℕ) :
    (∑' j : ℕ, packet k h T y t j l) = ∑' n : ℤ, pieceSum k h T y t l n := by
  have h1 : ∀ a ∈ Finset.range k, Summable (fun j : ℕ ↦ wave k h T y t a j l) :=
    fun a _ ↦ (wave_sum hk ht he h y a).prod_symm.prod_factor l
  have h2 : ∀ a ∈ Finset.range k, Summable (piece k h T y t l a) :=
    fun a _ ↦ piece_summable hk ht he h y l a
  unfold packet pieceSum
  rw [tsum_mul_left,Summable.tsum_finsetSum h1,Summable.tsum_finsetSum h2,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ piece_value hk ht he h y l a

end A276517.Arc

/-! Branch and monotonicity checks for the shifted dual square root. -/
namespace A276517.Arc
open Complex

variable {k : ℕ} {T t : ℝ}

lemma sector {z : ℂ} (hz : 0 ≤ z.re) (hs : 0 ≤ (z^2).re) :
    |z.im| ≤ z.re := by
  rw [sq,mul_re] at hs
  nlinarith [abs_nonneg z.im,sq_abs z.im]

lemma smoothRoot_nonneg (hk : 0 < k) (ht : 0 < T) (he : 0 ≤ t) (y : ℝ) (n : ℤ) :
    0 ≤ (smoothRoot k T y t n).re := by
  have h1 : |(scale k T y).im| ≤ (scale k T y).re :=
    sector (scale_pos hk ht y).le (by rw [scale_sq hk ht]; exact (base_pos hk ht y).le)
  have h2 : |(Heat.root (vertical k t n)).im| ≤ (Heat.root (vertical k t n)).re :=
    sector (by rw [Heat.root,cpow_inv_two_re]; positivity) (by
      rw [Heat.root_sq,vertical_re];exact he)
  have hh := mul_le_mul h1 h2 (abs_nonneg _) (scale_pos hk ht y).le
  rw [← abs_mul] at hh
  rw [smoothRoot,mul_assoc,mul_re,re_ofNat,im_ofNat,zero_mul,sub_zero,mul_re]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr ((le_abs_self _).trans hh))

lemma smoothRoot_sq (hk : 0 < k) (ht : 0 < T) (y t : ℝ) (n : ℤ) :
    smoothRoot k T y t n ^ 2 = 4*base k T y*vertical k t n := by
  rw [smoothRoot,mul_pow,mul_pow,Heat.root_sq,scale_sq hk ht]
  norm_num

lemma smoothRoot_cont (k : ℕ) (T y : ℝ) (n : ℤ) :
    ContinuousAt (fun t : ℝ ↦ smoothRoot k T y t n) 0 := by
  have hc : ContinuousAt Heat.root (vertical k 0 n) :=
    continuousAt_sqrt (.inl (by rw [vertical_re]))
  exact continuousAt_const.mul (hc.comp (f := fun t : ℝ ↦ vertical k t n)
    (by unfold vertical; fun_prop))

lemma smoothRoot_zero (hk : 0 < k) (ht : 0 < T) (y : ℝ) (s : ℤ) (m : ℕ) :
    smoothRoot k T y 0 (s*(m+1:ℤ)) = dualRoot k T y s m := by
  have hh : smoothRoot k T y 0 (s*(m+1:ℤ))^2 = dualRoot k T y s m ^2 := by
    rw [smoothRoot_sq hk ht]
    change _ = Heat.root ((amp k T m:ℂ)*axis y s)^2
    rw [Heat.root_sq]
    unfold base rate dual arg vertical amp axis
    push_cast
    have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have ht' : (T:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have h1 : 1+(y:ℂ)*I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
    field_simp
    ring
  have ha := smoothRoot_nonneg hk ht (le_refl 0) y (s*(m+1:ℤ))
  have hb : 0 ≤ (dualRoot k T y s m).re := by rw [dualRoot,cpow_inv_two_re]; positivity
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h | h
  · exact h
  · rw [h,neg_re] at ha
    have hr : (smoothRoot k T y 0 (s*(m+1:ℤ))).re = 0 := by rw [h,neg_re];linarith
    have hv := sector (scale_pos hk ht y).le
      (by rw [scale_sq hk ht]; exact (base_pos hk ht y).le)
    have hv' : |(scale k T y).im| < (scale k T y).re := by
      have hg : 0 < (scale k T y ^ 2).re := by rw [scale_sq hk ht];exact base_pos hk ht y
      rw [sq,mul_re] at hg
      apply lt_of_le_of_ne hv
      intro he
      nlinarith [congrArg (fun x : ℝ ↦ x^2) he,sq_abs (scale k T y).im]
    let z := Heat.root (vertical k 0 (s*(m+1:ℤ)))
    have hz : |z.im| ≤ z.re := sector (by unfold z Heat.root; rw [cpow_inv_two_re]; positivity)
      (by unfold z; rw [Heat.root_sq,vertical_re])
    have hz0 : z = 0 := by
      by_cases h0 : z.re = 0
      · exact Complex.ext h0 (abs_nonpos_iff.mp (hz.trans h0.le))
      have hpos : 0 < z.re := (lt_of_le_of_ne ((abs_nonneg _).trans hz) (Ne.symm h0))
      have hle := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hz hv' (abs_nonneg _) hpos
      rw [← abs_mul] at hle
      change (2*scale k T y*z).re = 0 at hr
      rw [mul_assoc,mul_re,re_ofNat,im_ofNat,zero_mul,sub_zero,mul_re] at hr
      linarith [le_abs_self (z.im*(scale k T y).im)]
    have hzero : smoothRoot k T y 0 (s*(m+1:ℤ)) = 0 := by
      change 2*scale k T y*z = 0
      rw [hz0,mul_zero]
    rw [hzero] at h ⊢
    exact (neg_eq_zero.mp h.symm).symm

lemma norm_re_sq (z : ℂ) : z.re^2 = (‖z^2‖+(z^2).re)/2 := by
  rw [norm_pow,← normSq_eq_norm_sq,normSq_apply,sq z,mul_re]
  ring

lemma smoothRoot_mono (hk : 0 < k) (ht : 0 < T) (he : 0 ≤ t) (y : ℝ) (n : ℤ) :
    (smoothRoot k T y 0 n).re ≤ (smoothRoot k T y t n).re := by
  have hv : vertical k t n = vertical k 0 n + (t:ℂ) := by simp [vertical,add_comm]
  have h1 : ‖vertical k 0 n‖ ≤ ‖vertical k t n‖ := by
    rw [hv,norm_eq_sqrt_sq_add_sq,norm_eq_sqrt_sq_add_sq,add_re,add_im,ofReal_re,
      ofReal_im,vertical_re]
    apply Real.sqrt_le_sqrt
    nlinarith
  have h2 : (4*base k T y*vertical k 0 n).re ≤ (4*base k T y*vertical k t n).re := by
    rw [hv,mul_add,add_re,mul_comm _ (t:ℂ),re_ofReal_mul,mul_re (4:ℂ) (base k T y),re_ofNat,im_ofNat,
      zero_mul,sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg he (mul_nonneg (by norm_num) (base_pos hk ht y).le))
  have hh : (smoothRoot k T y 0 n).re^2 ≤ (smoothRoot k T y t n).re^2 := by
    rw [norm_re_sq,norm_re_sq,smoothRoot_sq hk ht,smoothRoot_sq hk ht,norm_mul (4*base k T y),norm_mul (4*base k T y) (vertical k t n)]
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2) (by norm_num)
  nlinarith [smoothRoot_nonneg hk ht he y n]

end A276517.Arc

/-! A single summable majorant controls all nonzero dual modes through t = 0. -/
namespace A276517.Arc
open Complex Filter Topology

def smoothPair (k h : ℕ) (T y t : ℝ) (m l : ℕ) :=
  pieceSum k h T y t l (m+1:ℤ) + pieceSum k h T y t l (-(m+1:ℤ))

def majorant (k : ℕ) (T : ℝ) (m l : ℕ) :=
  2*k*(1/((m:ℝ)+1)^power k)*Real.exp (-C k T)^(l+1)

def smoothB (k h : ℕ) (T y t : ℝ) :=
  -(∑' m : ℕ, ∑' l : ℕ, smoothPair k h T y t m l)

variable {k h : ℕ} {T y t : ℝ}

lemma pieceSum_sign (k h : ℕ) (T y t : ℝ) (l m : ℕ) (s : ℤ) :
    pieceSum k h T y t l (s*(m+1:ℤ)) =
      dualCoef k h m l s * exp (-((l:ℂ)+1)*smoothRoot k T y t (s*(m+1:ℤ))) / ((l:ℂ)+1) := by
  unfold pieceSum piece dualCoef
  rw [← Finset.sum_div,← Finset.sum_mul]

lemma pieceSum_zero {k : ℕ} (hk : 0 < k) {T : ℝ} (ht : 0 < T) (h : ℕ) (y : ℝ)
    (l m : ℕ) (s : ℤ) :
    pieceSum k h T y 0 l (s*(m+1:ℤ)) = dualTerm k h T y m l s / ((l:ℂ)+1) := by
  rw [pieceSum_sign,smoothRoot_zero hk ht,dualTerm]

lemma smoothPair_sign (k h : ℕ) (T y t : ℝ) (m l : ℕ) :
    smoothPair k h T y t m l =
    pieceSum k h T y t l (1*(m+1:ℤ)) + pieceSum k h T y t l ((-1)*(m+1:ℤ)) := by
  rw [one_mul,neg_one_mul,smoothPair]

lemma smoothPair_zero (hk : 0 < k) (ht : 0 < T) (h : ℕ) (y : ℝ) (m l : ℕ) :
    smoothPair k h T y 0 m l = pairTerm k h T y m l := by
  rw [smoothPair_sign,pieceSum_zero hk ht,pieceSum_zero hk ht,← add_div,pairTerm]

lemma pieceSum_cont (k h : ℕ) (T y : ℝ) (l : ℕ) (n : ℤ) :
    ContinuousAt (fun t : ℝ ↦ pieceSum k h T y t l n) 0 := by
  have hc := smoothRoot_cont k T y n
  unfold pieceSum piece
  fun_prop

lemma smoothPair_cont (k h : ℕ) (T y : ℝ) (m l : ℕ) :
    ContinuousAt (fun t : ℝ ↦ smoothPair k h T y t m l) 0 :=
  (pieceSum_cont k h T y l _).add (pieceSum_cont k h T y l _)

lemma pieceSum_bound (hp : (k,h) ∈ charts) (ht : 700 ≤ T) (hy : |y| ≤ 2)
    (he : 0 ≤ t) (l m : ℕ) (s : ℤ) (hs : |(s:ℝ)| = 1) :
    ‖pieceSum k h T y t l (s*(m+1:ℤ))‖ ≤
      k * (Real.exp (-C k T)^(l+1)*(1/((m:ℝ)+1)^power k)) := by
  have hk : 0 < k := by have hb := chart_bounds hp; simp at hb; omega
  have ht' : 0 < T := by linarith
  have hh := smoothRoot_mono hk ht' he y (s*(m+1:ℤ))
  rw [smoothRoot_zero hk ht'] at hh
  have hv : ‖(l:ℂ)+1‖ = (l:ℝ)+1 := by
    rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  rw [pieceSum_sign,Complex.norm_div,hv]
  refine (div_le_self (norm_nonneg _) (by simp)).trans ?_
  rw [norm_mul,norm_exp,neg_mul,neg_re,← ofReal_natCast,
    ← ofReal_one,← ofReal_add,re_ofReal_mul,← neg_mul]
  exact mul_le_mul (dualCoef_bound _ _ _ _ _) (exp_decay (cut_power hp T ht) m l
    ((dualRoot_lower hp ht hy hs m).trans hh)) (Real.exp_pos _).le (by positivity)

lemma smoothPair_bound (hp : (k,h) ∈ charts) (ht : 700 ≤ T) (hy : |y| ≤ 2)
    (he : 0 ≤ t) (m l : ℕ) : ‖smoothPair k h T y t m l‖ ≤ majorant k T m l := by
  rw [smoothPair_sign]
  refine (norm_add_le _ _).trans ((add_le_add (pieceSum_bound hp ht hy he l m 1 (by norm_num))
    (pieceSum_bound hp ht hy he l m (-1) (by norm_num))).trans ?_)
  unfold majorant
  exact le_of_eq (by ring)

lemma majorant_sum (hp : (k,h) ∈ charts) (ht : 700 ≤ T) :
    Summable (Function.uncurry (majorant k T)) :=
  (((zeta_cap hp).1).mul_left (2*(k:ℝ))).mul_of_nonneg (decay_sum (C_pos k ht)).summable
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)

lemma smoothPair_sum (hp : (k,h) ∈ charts) (ht : 700 ≤ T) (hy : |y| ≤ 2) (he : 0 ≤ t) :
    Summable (Function.uncurry (smoothPair k h T y t)) :=
  (majorant_sum hp ht).of_norm_bounded (fun _ ↦ smoothPair_bound hp ht hy he _ _)

theorem smoothB_limit (hp : (k,h) ∈ charts) (ht : 700 ≤ T) (hy : |y| ≤ 2) :
    Tendsto (smoothB k h T y) (𝓝[>] 0) (𝓝 (Bsum k h T y)) := by
  have hk : 0 < k := by have hb := chart_bounds hp; simp at hb; omega
  have ht' : 0 < T := by linarith
  have hi : Summable (fun m : ℕ ↦ ∑' l : ℕ, majorant k T m l) := (majorant_sum hp ht).prod
  unfold smoothB Bsum
  apply Tendsto.neg
  refine tendsto_tsum_of_dominated_convergence hi ?_ ?_
  · intro m
    have hj : Summable (majorant k T m) := (majorant_sum hp ht).prod_factor m
    refine tendsto_tsum_of_dominated_convergence hj ?_ ?_
    · intro l
      rw [← smoothPair_zero hk ht']
      exact tendsto_nhdsWithin_of_tendsto_nhds (smoothPair_cont k h T y m l).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t he using
        smoothPair_bound hp ht hy (le_of_lt he) m
  · filter_upwards [self_mem_nhdsWithin] with t he
    intro m
    exact norm_tsum_major (show Summable (majorant k T m) from (majorant_sum hp ht).prod_factor m)
      (smoothPair_bound hp ht hy (le_of_lt he) m)

end A276517.Arc

/-! The zero-mode product and the exact denominator d(k) on all 84 arcs. -/
namespace A276517.Arc
open Complex

def zeros (k h : ℕ) :=
  (Finset.range k).filter (fun a : ℕ ↦ (k:ℤ) ∣ h*(a:ℤ)^2)

def ratio (k : ℕ) (T y t : ℝ) :=
  exp (-2*scale k T y * (Real.sqrt t:ℂ))

def mate (k : ℕ) (T y t : ℝ) :=
  if k % 2 = 0 then -ratio k T y t else 0

def mainFactor (k : ℕ) (T y : ℝ) := ((2*Real.pi*T/den k:ℝ):ℂ)*rightInvSqrt y

def nullFlux (k h : ℕ) (T y t : ℝ) :=
  ∑' l : ℕ, pieceSum k h T y t l 0

set_option maxHeartbeats 1200000 in
lemma zeros_table {k h : ℕ} (hp : (k,h) ∈ charts) :
    zeros k h = if k%2=0 then {0,k/2} else {0} := by
  have hh : ∀ p ∈ charts, zeros p.1 p.2 = if p.1%2=0 then {0,p.1/2} else {0} := by
    unfold charts zeros
    decide +kernel
  exact hh (k,h) hp

lemma den_eq {k h : ℕ} (hp : (k,h) ∈ charts) :
    den k = if k%2=0 then (k:ℝ)/2 else k := by
  rcases chart_den hp with rfl|rfl|rfl|rfl|rfl <;> norm_num [den]

lemma negative_phase {k : ℕ} (hk : 0 < k) (hd : k%2=0) (l : ℕ) :
    phi k (-(l+1:ℤ)*((k/2:ℕ):ℤ)) = (-1:ℂ)^(l+1) := by
  have h1 : 2*(↑(k/2:ℕ):ℂ) = k := by exact_mod_cast (show 2*(k/2)=k by omega)
  have h2 : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have he : phi k (-((k/2:ℕ):ℤ)) = -1 := by
    unfold phi
    rw [show 2*Real.pi*I*↑(-((k/2:ℕ):ℤ))/k = -((Real.pi:ℂ)*I) by
      rw [div_eq_iff h2,Int.cast_neg,Int.cast_natCast]; linear_combination -(Real.pi:ℂ)*I*h1]
    rw [exp_neg,exp_pi_mul_I,inv_neg,inv_one]
  rw [← he,← phi_mul_nat]
  congr 1
  push_cast
  ring

variable {k h : ℕ} {T t : ℝ}

lemma null_sum (hp : (k,h) ∈ charts) (he : 0 < t) (T y : ℝ) (l : ℕ) :
    pieceSum k h T y t l 0 =
      ratio k T y t^(l+1)/((l:ℂ)+1) + mate k T y t^(l+1)/((l:ℂ)+1) := by
  have hk : 0 < k := by have hb := chart_bounds hp; simp at hb; omega
  have hh : exp (-((l:ℂ)+1)*smoothRoot k T y t 0) = ratio k T y t^(l+1) := by
    rw [ratio,← exp_nat_mul,smoothRoot,show vertical k t 0 = t by simp [vertical],
      Heat.root_ofReal he]
    congr 1;push_cast;ring
  unfold pieceSum piece
  simp only [add_zero,hh]
  rw [← Finset.sum_div,← Finset.sum_mul,← Finset.sum_filter]
  change (∑ a ∈ zeros k h, phi k (-(l+1:ℤ)*a))*_/_ = _
  rw [zeros_table hp,mate]
  split
  · next hd =>
    rw [Finset.sum_insert (by simp;omega),Finset.sum_singleton,negative_phase hk hd]
    rw [Nat.cast_zero,mul_zero,show phi k 0 = 1 by simp [phi]]
    rw [← neg_one_mul (ratio k T y t),mul_pow]
    ring
  · rw [Finset.sum_singleton, Nat.cast_zero,mul_zero,show phi k 0 = 1 by simp [phi]]
    simp

lemma ratio_small (hk : 0 < k) (ht : 0 < T) (he : 0 < t) (y : ℝ) :
    ‖ratio k T y t‖ < 1 := by
  rw [ratio,norm_exp,Real.exp_lt_one_iff,mul_comm _ (Real.sqrt t:ℂ),re_ofReal_mul,
    neg_mul,neg_re,mul_re,re_ofNat,im_ofNat,zero_mul,sub_zero]
  have := scale_pos hk ht y
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

lemma null_hasSum (hp : (k,h) ∈ charts) (ht : 0 < T) (he : 0 < t) (y : ℝ) :
    HasSum (fun l : ℕ ↦ pieceSum k h T y t l 0)
      (-log (1-ratio k T y t) + -log (1-mate k T y t)) := by
  have hk : 0 < k := by have hb := chart_bounds hp; simp at hb; omega
  have h1 := ratio_small hk ht he y
  have h2 : ‖mate k T y t‖ < 1 := by
    unfold mate; split <;> simp [h1]
  simp_rw [null_sum hp he]
  exact (hasSum_taylorSeries_neg_log' h1).add (hasSum_taylorSeries_neg_log' h2)

lemma factor_formula (hp : (k,h) ∈ charts) (T y t : ℝ) :
    (1-ratio k T y t)*(1-mate k T y t) =
      1 - exp (-mainFactor k T y*(Real.sqrt t:ℂ)) := by
  rw [mate]
  split
  · next hd =>
    rw [sub_neg_eq_add,mul_comm,← sq_sub_sq,one_pow,ratio,← exp_nat_mul]
    congr 2
    rw [mainFactor,den_eq hp,if_pos hd,scale]
    push_cast
    simp only [div_eq_mul_inv,mul_inv]
    ring
  · next hd =>
    rw [sub_zero,mul_one,ratio]
    congr 2
    rw [mainFactor,den_eq hp,if_neg hd,scale]
    push_cast
    ring

theorem null_exp (hp : (k,h) ∈ charts) (ht : 0 < T) (he : 0 < t) (y : ℝ) :
    exp (-nullFlux k h T y t) = 1-exp (-mainFactor k T y*(Real.sqrt t:ℂ)) := by
  have hk : 0 < k := by have hb := chart_bounds hp; simp at hb; omega
  have h1 := ratio_small hk ht he y
  have h2 : ‖mate k T y t‖ < 1 := by unfold mate;split <;> simp [h1]
  have ne {z : ℂ} (hz : ‖z‖ < 1) : 1-z ≠ 0 := by
    intro hc
    rw [← sub_eq_zero.mp hc,norm_one] at hz
    exact (lt_irrefl _ hz)
  rw [nullFlux,(null_hasSum hp ht he y).tsum_eq,neg_add,neg_neg,neg_neg,exp_add,
    exp_log (ne h1),exp_log (ne h2),factor_formula hp]

end A276517.Arc

/-! Cancellation of the logarithmic divergence and the zero dual mode. -/
namespace A276517.Arc
open Complex Filter Topology Set

lemma log_half {t : ℝ} (he : 0 < t) :
    exp (-log (1-damp t)/2) = (Real.sqrt (1-Real.exp (-t)):ℂ)⁻¹ := by
  have h0 : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he))
  rw [damp,← ofReal_one,← ofReal_sub,← ofReal_log h0.le,neg_div,exp_neg,
    show (↑(Real.log (1-Real.exp (-t))):ℂ)/2 = ↑(Real.log (1-Real.exp (-t))/2) by push_cast;rfl,
    ← ofReal_exp,Real.exp_half,Real.exp_log h0]

lemma denominator_limit :
    Tendsto (fun t : ℝ ↦ (Real.sqrt (1-Real.exp (-t)):ℂ)/(Real.sqrt t:ℂ)) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun t : ℝ ↦ 1-Real.exp (-t)) 1 0 := by
    have hd := (hasDerivAt_id' (0:ℝ)).neg.exp.const_sub 1
    simpa using hd
  have hh := (hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).sqrt.ofReal
  simp only [zero_add,neg_zero,Real.exp_zero,sub_self,sub_zero,smul_eq_mul,
    Real.sqrt_one,ofReal_one] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  rw [inv_mul_eq_div,Real.sqrt_div' _ hx'.le,ofReal_div]

lemma numerator_limit (z : ℂ) :
    Tendsto (fun t : ℝ ↦ (1-exp (-z*(Real.sqrt t:ℂ)))/(Real.sqrt t:ℂ)) (𝓝[>] 0) (𝓝 z) := by
  have hd : HasDerivAt (fun t : ℝ ↦ 1-exp (-z*(t:ℂ))) z 0 := by
    have hd := (((hasDerivAt_id' ((0:ℝ):ℂ)).const_mul (-z)).cexp.const_sub 1).comp_ofReal
    simpa using hd
  have hh := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  simp only [zero_add,ofReal_zero,mul_zero,exp_zero,sub_self,sub_zero,real_smul,ofReal_inv] at hh
  have hsq : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    have hu : MapsTo Real.sqrt (Ioi 0) (Ioi 0) := fun _ hx ↦ Real.sqrt_pos.mpr hx
    simpa using (Real.continuous_sqrt.continuousWithinAt (x := 0)).tendsto_nhdsWithin hu
  simpa only [Function.comp_def,inv_mul_eq_div] using hh.comp hsq

lemma cancellation (z : ℂ) :
    Tendsto (fun t : ℝ ↦ exp (-log (1-damp t)/2)*(1-exp (-z*(Real.sqrt t:ℂ))))
      (𝓝[>] 0) (𝓝 z) := by
  have hh := (numerator_limit z).div denominator_limit one_ne_zero
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have hn : (Real.sqrt x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  simp only [Pi.div_apply]
  rw [log_half hx',div_div_div_cancel_right₀ hn,inv_mul_eq_div]

lemma int_pairs {f : ℤ → ℂ} (hs : Summable f) :
    (∑' n : ℤ, f n) = f 0 + ∑' m : ℕ, (f (m+1:ℤ)+f (-(m+1:ℤ))) := by
  have h0 : Summable (fun n : ℕ ↦ f n) := hs.comp_injective Int.ofNat_injective
  have h1 : Summable (fun n : ℕ ↦ f (n+1:ℤ)) :=
    hs.comp_injective (i := fun n : ℕ ↦ (n:ℤ)+1) (fun _ _ he ↦ by simpa using he)
  have h2 : Summable (fun n : ℕ ↦ f (-(n+1:ℤ))) :=
    hs.comp_injective (i := fun n : ℕ ↦ -(n+1:ℤ)) (fun _ _ he ↦ by simpa using he)
  rw [tsum_of_nat_of_neg_add_one h0 h2,h0.tsum_eq_zero_add,h1.tsum_add h2]
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,add_assoc]

variable {k h : ℕ} {T y t : ℝ}

theorem flux_split (hp : (k,h) ∈ charts) (ht : 700 ≤ T) (hy : |y| ≤ 2)
    (he : 0 < t) : flux k h T y t = nullFlux k h T y t - smoothB k h T y t := by
  have hk : 0 < k := by have hb := chart_bounds hp; simp at hb; omega
  have ht' : 0 < T := by linarith
  have hh := smoothPair_sum hp ht hy he.le
  have hu : Summable (fun l : ℕ ↦ ∑' m : ℕ, smoothPair k h T y t m l) := hh.prod_symm.prod
  unfold flux nullFlux smoothB
  simp_rw [packet_value hk ht' he h y, int_pairs (pieceSum_summable hk ht' he h y _)]
  rw [sub_neg_eq_add,← hh.tsum_comm,← (null_hasSum hp ht' he y).summable.tsum_add hu]
  rfl

theorem transformed (hp : (k,h) ∈ charts) (ht : 700 ≤ T) (hy : |y| ≤ 2) (he : 0 < t) :
    exp (exponent k h T y (damp t)) =
      (exp (-log (1-damp t)/2)*(1-exp (-mainFactor k T y*(Real.sqrt t:ℂ)))) *
      exp ((T:ℂ)*smoothA k h t*rightInvSqrt y + smoothB k h T y t) := by
  have hk : 0 < k := by have hb := chart_bounds hp; simp at hb; omega
  have ht' : 0 < T := by linarith
  rw [split_log hk ht' he, flux_split hp ht hy he, ← null_exp hp ht' he,
    ← exp_add,← exp_add]
  congr 1
  ring

end A276517.Arc

/-! Unconditional transformation and error bounds on all major arcs. -/
namespace A276517.Arc
open Complex Filter Topology

lemma chart_limit {k h : ℕ} (hp : (k,h) ∈ charts) {T y : ℝ} (ht : 700 ≤ T) (hy : |y| ≤ 2) :
    Tendsto (fun t : ℝ ↦ exp (exponent k h T y (damp t))) (𝓝[>] 0)
      (𝓝 (mainFactor k T y * exp ((T:ℂ)*leading (k,h)*rightInvSqrt y+Bsum k h T y))) := by
  have hk : 0 < k := by have hb := chart_bounds hp; simp at hb; omega
  have h1 := ((tendsto_const_nhds (x := (T:ℂ))).mul (leading_limit hk h)).mul
    (tendsto_const_nhds (x := rightInvSqrt y))
  refine ((cancellation (mainFactor k T y)).mul (h1.add (smoothB_limit hp ht hy)).cexp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t he using (transformed hp ht hy he).symm

theorem second_identity : SecondIdentity := by
  intro T ht p hp a ha
  have hd : 1000 ≤ scaleD T := by
    unfold scaleD
    have h1 : 700^2 ≤ T^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (sq_nonneg T)]
  exact chart_limit hp ht (offset_bound hd ha)

theorem major_formula {T a : ℝ} {p : ℕ × ℕ} (ht : 700 ≤ T) (hp : p ∈ charts)
    (ha : a ∈ window (scaleD T) (center p)) :
    product (rhoT T) a = kernel T p a (Bsum p.1 p.2 T (offset T p a)) := by
  have hk : 0 < p.1 := by have hb := chart_bounds hp; omega
  have ht' : 0 < T := by linarith
  exact tendsto_nhds_unique (remove_smoothing ht' hk p.2 a) (second_identity T ht p hp a ha)

theorem remaining_two (hf : LaterScan) (hn : NearBound) :
    type_of% @OMA.S_oeis_a276517.main :=
  remaining hf second_identity hn

end A276517.Arc

/-! A uniform bound for a Gaussian summed on any translate of a lattice. -/
namespace A276517.Arc
open Complex

def jacobiTotal (b : ℝ) := ∑' n : ℤ, Real.exp (-b*(n:ℝ)^2)

lemma jacobiTotal_sum {b : ℝ} (hb : 0 < b) :
    Summable (fun n : ℤ ↦ Real.exp (-b*(n:ℝ)^2)) := by
  simpa [norm_lattice] using (lattice_sum (z := b) hb).norm

lemma jacobiTotal_dual {b : ℝ} (hb : 0 < b) :
    jacobiTotal b = Real.sqrt (Real.pi/b)*jacobiTotal (Real.pi^2/b) := by
  have ht := Real.tsum_exp_neg_mul_int_sq (div_pos hb Real.pi_pos)
  rw [← Real.sqrt_eq_rpow, one_div,← Real.sqrt_inv,inv_div] at ht
  rw [show -Real.pi*(b/Real.pi) = -b by field_simp,
    show -Real.pi/(b/Real.pi) = -(Real.pi^2/b) by field_simp] at ht
  exact ht

lemma jacobiTotal_shift {b : ℝ} (hb : 0 < b) (c : ℝ) :
    (∑' n : ℤ, Real.exp (-b*((n:ℝ)+c)^2)) ≤ jacobiTotal b := by
  let q := Real.pi/b
  have hq : 0 < q := by unfold q; positivity
  let f (n : ℤ) := exp (-Real.pi*(q:ℂ)*n^2+2*Real.pi*(-I*c)*n)
  have h1 : (∑' n : ℤ, f n) =
      (1/(Real.sqrt q:ℂ)) * ↑(∑' n : ℤ, Real.exp (-b*((n:ℝ)+c)^2)) := by
    have hh := Complex.tsum_exp_neg_quadratic (a := q) hq (-I*c)
    have hr : (q:ℂ)^(1/2:ℂ) = (Real.sqrt q:ℂ) := by
      rw [one_div]; exact Heat.root_ofReal hq
    have hd : -(Real.pi:ℂ)/(q:ℂ) = -(b:ℂ) := by
      unfold q;push_cast;field_simp
    rw [hr,hd,show I*(-I*(c:ℂ))=c by rw [← mul_assoc];simp] at hh
    simpa only [f,ofReal_tsum,ofReal_exp,ofReal_mul,ofReal_pow,ofReal_add,
      ofReal_intCast,ofReal_neg] using hh
  have h2 : ‖∑' n : ℤ, f n‖ ≤ jacobiTotal (Real.pi^2/b) := by
    apply norm_tsum_major (jacobiTotal_sum (by positivity))
    intro n
    rw [show f n = _ from rfl,norm_exp]
    have he : -Real.pi*(q:ℂ)*n^2 =
        ↑(-(Real.pi^2/b)*(n:ℝ)^2) := by unfold q;push_cast;ring
    rw [add_re,he,ofReal_re]
    simp [mul_re,mul_im]
  rw [h1,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg
    (tsum_nonneg (fun _ ↦ (Real.exp_pos _).le)),Complex.norm_div,norm_one,norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity),one_div,inv_mul_le_iff₀ (by positivity)] at h2
  rw [jacobiTotal_dual hb]
  exact h2

lemma jacobiTotal_large {b : ℝ} (hb : Real.pi ≤ b) : jacobiTotal b ≤ 11/10 := by
  have hb0 : 0 < b := Real.pi_pos.trans_le hb
  let f (n : ℤ) := Real.exp (-b*(n:ℝ)^2)
  have h0 : Summable (fun n : ℕ ↦ f n) := (jacobiTotal_sum hb0).comp_injective Int.ofNat_injective
  have h1 : Summable (fun n : ℕ ↦ f (n+1:ℤ)) :=
    (jacobiTotal_sum hb0).comp_injective (i := fun n : ℕ ↦ (n:ℤ)+1) (fun _ _ h ↦ by simpa using h)
  have he (n : ℕ) : f (-(n+1:ℤ)) = f (n+1:ℤ) := by
    unfold f; rw [Int.cast_neg,neg_sq]
  have h2 : Summable (fun n : ℕ ↦ f (-(n+1:ℤ))) := by simp_rw [he];exact h1
  have hl : 21 ≤ Real.exp b := by
    refine (show (21:ℝ) ≤ Real.exp (314/100) from ?_).trans (Real.exp_le_exp.mpr
      (by linarith [Real.pi_gt_d2]))
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 314/100) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hv : (∑' n : ℕ, f (n+1:ℤ)) ≤ 1/20 := by
    have hg := decay_sum hb0
    refine (h1.tsum_le_tsum ?_ hg.summable).trans ?_
    · intro n
      rw [← Real.exp_nat_mul]
      unfold f
      push_cast
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hb0.le (sq_nonneg (n:ℝ)),
        mul_nonneg hb0.le (Nat.cast_nonneg (α := ℝ) n)]
    · rw [hg.tsum_eq]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  change (∑' n : ℤ, f n) ≤ _
  rw [tsum_of_nat_of_neg_add_one h0 h2,h0.tsum_eq_zero_add]
  simp only [he,Nat.cast_zero,Nat.cast_add,Nat.cast_one,show f 0 = 1 by simp [f]]
  linarith

theorem jacobiTotal_global {b : ℝ} (hb : 0 < b) :
    jacobiTotal b ≤ 11/10*max 1 (Real.sqrt (Real.pi/b)) := by
  rcases le_total Real.pi b with h | h
  · exact (jacobiTotal_large h).trans (le_mul_of_one_le_right (by norm_num) (le_max_left _ _))
  have hh : Real.pi ≤ Real.pi^2/b := by rw [le_div_iff₀ hb];nlinarith [Real.pi_pos]
  rw [jacobiTotal_dual hb,mul_comm]
  exact mul_le_mul (jacobiTotal_large hh) (le_max_right _ _) (by positivity) (by norm_num)

end A276517.Arc

/-! Sharp lattice spacing via the full gcd(k,2m), including the translated lattice. -/
namespace A276517.Arc
open Complex Set

lemma weighted_shift {k : ℕ} (hk : 0 < k) (m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ‖∑' l : ℤ, G k m l * lattice z l‖ ≤
      Real.sqrt ((k.gcd (2*m):ℝ)/k) * jacobiTotal (z.re*(k.gcd (2*m):ℝ)^2) := by
  let g := k.gcd (2*m)
  let a : ℤ := m*(k/g:ℕ)
  let i (n : ℤ) := a - g*n
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hk
  have hi : Function.Injective i := by
    intro n m he
    exact mul_left_cancel₀ (by positivity : (g:ℤ) ≠ 0) (sub_right_inj.mp he)
  have hs : Function.support (fun l : ℤ ↦ G k m l * lattice z l) ⊆ range i := by
    intro l hl
    have hn : ‖G k m l‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (left_ne_zero_of_mul hl))
    have hd : (g:ℤ) ∣ a-l := by
      by_contra hc
      exact hn ((G_norm_sq hk m l).trans (if_neg hc))
    obtain ⟨n,hn⟩ := hd
    exact ⟨n,by unfold i; rw [← hn];ring⟩
  have he (n : ℤ) : ‖G k m (i n)‖ = Real.sqrt ((g:ℝ)/k) := by
    have hd : (g:ℤ) ∣ a-i n := ⟨n,by unfold i;ring⟩
    rw [← Real.sqrt_sq (norm_nonneg (G k m (i n))),G_norm_sq hk,if_pos hd]
  have hl (n : ℤ) : -z.re*((i n:ℤ):ℝ)^2 =
      -(z.re*(g:ℝ)^2)*((n:ℝ)+(-(a:ℝ)/g))^2 := by
    unfold i;push_cast;field_simp;ring
  have ht : Summable (fun n : ℤ ↦ ‖lattice z (i n)‖) := (lattice_sum hz).norm.comp_injective hi
  rw [← hi.tsum_eq hs]
  refine (norm_tsum_major (ht.mul_left (Real.sqrt ((g:ℝ)/k))) (fun n ↦ ?_)).trans ?_
  · rw [norm_mul,he]
  · rw [tsum_mul_left]
    simp_rw [norm_lattice,hl]
    exact mul_le_mul_of_nonneg_left (jacobiTotal_shift (by positivity) _) (Real.sqrt_nonneg _)

lemma gcd_mode {k h : ℕ} (hk : 0 < k) (hc : k.Coprime h) (j : ℕ) :
    0 < k.gcd (2*((j+1)*h)) ∧ k.gcd (2*((j+1)*h)) ≤ 2*(j+1) := by
  refine ⟨Nat.gcd_pos_of_pos_left _ hk,?_⟩
  rw [← mul_assoc,Nat.Coprime.gcd_mul_right_cancel_right _ hc.symm]
  exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)

lemma narrow_main {T y : ℝ} {k j g : ℕ} (ht : 700 ≤ T) (hk : 0 < k) (hg : g ≤ 2*(j+1))
    (hv : 760 ≤ V k y) :
    ‖pref T y j‖ * Real.sqrt ((g:ℝ)/k) ≤ 91/1000*T := by
  have hg' : (g:ℝ) ≤ 2*(j+1:ℝ) := by exact_mod_cast hg
  have ht' : 0 < T := by linarith
  have hX := rad_pos y
  have hV := V_pos hk y
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,pref_size,Real.sq_sqrt (by positivity)]
  calc
    _ = Real.pi*T^2/V k y * ((g:ℝ)/(j+1)) := by unfold V;field_simp
    _ ≤ Real.pi*T^2/V k y * 2 := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (by positivity : (0:ℝ)<j+1)).mpr hg') (by positivity)
    _ ≤ (91/1000*T)^2 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hV,mul_pow]
      have hs : 2*Real.pi ≤ (91/1000:ℝ)^2*V k y := by linarith [Real.pi_lt_d4]
      nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg T)]

lemma narrow_dual {T y : ℝ} {k j g : ℕ} (ht : 700 ≤ T) (hk : 0 < k) (hg : 0 < g)
    (hu : V k y ≤ 355/100*T) :
    ‖pref T y j‖ * Real.sqrt ((g:ℝ)/k) *
      Real.sqrt (Real.pi/((rate k (mode T y j)).re*(g:ℝ)^2)) ≤ 91/1000*T := by
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  have ht' : 0 < T := by linarith
  have hX := rad_pos y
  have hV := V_pos hk y
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,pref_size,rate_real hk ht',Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  calc
    _ = V k y/g := by unfold V; field_simp
    _ ≤ V k y := div_le_self hV.le hg'
    _ ≤ (91/1000*T)^2 := by nlinarith

theorem narrow_mode {k h : ℕ} {T y : ℝ} (ht : 700 ≤ T) (hk : 0 < k)
    (hc : k.Coprime h) (hv : 760 ≤ V k y) (hu : V k y ≤ 355/100*T) (j : ℕ) :
    ‖(pref T y j * theta k h T y j - 1)/2‖ ≤ 51/1000*T := by
  have ht' : 0 < T := by linarith
  let g := k.gcd (2*((j+1)*h))
  have hg := gcd_mode hk hc j
  have hz := rate_pos hk (mode_pos ht' y j)
  have h1 := weighted_shift hk ((j+1)*h) hz
  have h2 := jacobiTotal_global (mul_pos hz (pow_pos
    (by exact_mod_cast hg.1 : 0 < (g:ℝ)) 2))
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2
    (Real.sqrt_nonneg _))) (norm_nonneg (pref T y j))
  rw [← mul_assoc,mul_left_comm _ (11/10:ℝ)] at h3
  have h4 := narrow_main ht hk hg.2 hv
  have h5 := narrow_dual (j := j) ht hk hg.1 hu
  have h6 : ‖pref T y j * theta k h T y j‖ ≤ (11/10)*(91/1000*T) := by
    rw [norm_mul]
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [mul_max_of_nonneg _ _ (by positivity),mul_one]
    exact max_le h4 h5
  rw [Complex.norm_div,Complex.norm_ofNat]
  exact (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
    (by rw [norm_one]; linarith)

end A276517.Arc

namespace A276517.Arc
open Complex

theorem narrow_sum {k h : ℕ} {T y : ℝ} (ht : 700 ≤ T) (hk : 0 < k)
    (hc : k.Coprime h) (hv : 760 ≤ V k y) (hu : V k y ≤ 355/100*T) :
    (exponent k h T y (↑(93/100:ℝ))).re + 59/100*(1-93/100)*T ≤ 18/100*T := by
  let u : ℝ := 93/100
  have hp : 0 ≤ u := by unfold u; norm_num
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (by unfold u; norm_num : |u|<1)
  have hg := (hs.mul_right (51/1000*T)).summable
  have he (j : ℕ) :
      ‖(u:ℂ)^(j+1)/((j:ℂ)+1) * ((pref T y j * theta k h T y j-1)/2)‖ ≤
      u^(j+1)/((j:ℝ)+1)*(51/1000*T) := by
    have h1 : ‖(j:ℂ)+1‖ = (j:ℝ)+1 := by
      rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add,norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    rw [norm_mul,Complex.norm_div,norm_pow,norm_real,Real.norm_eq_abs,
      abs_of_nonneg hp,h1]
    exact mul_le_mul_of_nonneg_left (narrow_mode ht hk hc hv hu j) (by positivity)
  have hb := norm_tsum_major hg he
  rw [(hs.mul_right (51/1000*T)).tsum_eq] at hb
  have hn : ‖exponent k h T y u‖ ≤ -(Real.log (1-u))*(51/1000*T) := by
    rw [exponent,norm_neg]
    exact hb
  have hr := (re_le_norm _).trans hn
  unfold u at hr
  linarith [mul_le_mul_of_nonneg_right log_control (show 0 ≤ 51/1000*T by linarith)]

/-- The residual small-denominator estimate involves only k<760, 0≤h≤k, V<760. -/
def CompactBound : Prop :=
  ∀ T : ℝ, 700 ≤ T → ∀ a ∈ unitInterval,
    (∀ p ∈ charts, a ∉ window (scaleD T) (center p)) →
    ∀ k h : ℕ, Approx T a k h → k < 760 → V k (offset T (k,h) a) < 760 →
    ∃ u : ℝ, 93/100 ≤ u ∧ u ≤ 1 ∧
      (exponent k h T (offset T (k,h) a) u).re + 59/100*(1-u)*T ≤ 18/100*T

theorem near_of_compact (hn : CompactBound) : NearBound := by
  intro T ht a ha hm k h hp _ _
  rcases lt_or_ge (V k (offset T (k,h) a)) 760 with hv | hv
  · have hk : (k:ℝ) < 760 :=
      lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg k) (one_le_rad _)) hv
    exact hn T ht a ha hm k h hp (by exact_mod_cast hk) hv
  · exact ⟨93/100,le_rfl,by norm_num,narrow_sum ht hp.pos hp.prim hv hp.bound⟩

theorem remaining_compact (hf : LaterScan) (hn : CompactBound) :
    type_of% @OMA.S_oeis_a276517.main :=
  remaining_two hf (near_of_compact hn)

end A276517.Arc

/-! A fourth-power moment bound for all nonzero first-transform frequencies. -/
namespace A276517.Arc
open Complex Set

def gain (k : ℕ) : ℝ := if 4 ∣ k then 8 else 1
lemma gain_pos (k : ℕ) : 0 < gain k := by unfold gain;split <;> norm_num

lemma even_support {k m : ℕ} (hk : 0 < k) (hk4 : 4 ∣ k) (hc : k.gcd m = 1)
    {l : ℤ} (hg : G k m l ≠ 0) : (2:ℤ) ∣ l := by
  have hc' : k.Coprime m := hc
  have h2 : k.gcd (2*m) = 2 := by
    rw [Nat.Coprime.gcd_mul_right_cancel_right _ hc'.symm]
    exact Nat.gcd_eq_right (by omega)
  have h0 := G_norm_sq hk m l
  rw [h2] at h0
  split at h0
  · next h =>
    have hd : (2:ℤ) ∣ (↑(k/2:ℕ):ℤ) := by exact_mod_cast (show 2 ∣ k/2 by omega)
    exact (dvd_sub_right (dvd_mul_of_dvd_right hd (m:ℤ))).mp (by simpa using h)
  · exact False.elim ((pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)) h0)

lemma positive_spacing {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ∃ d : ℕ, 0 < d ∧ (4 ∣ k → 2 ≤ d) ∧
      (∀ l : ℤ, G k m l ≠ 0 → (d:ℤ) ∣ l) ∧
      (∀ l : ℤ, ‖G k m l‖ ≤ (d:ℝ)*Real.sqrt (2/(k:ℝ))) := by
  have aux (d : ℕ) (hd : k.gcd m ≤ d) (l : ℤ) :
      ‖G k m l‖ ≤ (d:ℝ)*Real.sqrt (2/(k:ℝ)) := by
    refine (G_bound hk m l).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    have hh : (k.gcd m:ℝ) ≤ (d:ℝ)^2 := by
      exact_mod_cast hd.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    field_simp
    linarith
  by_cases h : 4 ∣ k ∧ k.gcd m = 1
  · exact ⟨2,by decide,fun _ ↦ le_rfl,fun _ ht ↦ by simpa using even_support hk h.1 h.2 ht,
      aux 2 (by rw [h.2];omega)⟩
  · have hg := Nat.gcd_pos_of_pos_left m hk
    exact ⟨k.gcd m,hg,by omega,fun _ ↦ G_support hk,aux _ le_rfl⟩

lemma exp_inverse_sq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ (55/100)/x^2 := by
  have he : 27/10 ≤ Real.exp 1 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg zero_le_one 6)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hx' : (27/10)*(x/2) ≤ Real.exp (x/2) := by
    have h1 : x/2 ≤ Real.exp (x/2-1) := by simpa using Real.add_one_le_exp (x/2-1)
    refine (mul_le_mul he h1 (by positivity) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,show 1+(x/2-1)=x/2 by ring]
  have h2 := pow_le_pow_left₀ (by positivity) hx' 2
  rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(x/2)=x by push_cast;ring] at h2
  rw [Real.exp_neg]
  field_simp
  nlinarith only [h2,sq_nonneg x]

lemma positive_fourth {k : ℕ} (hk : 0 < k) (m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ‖∑' l : ℕ, G k m (l+1:ℤ) * lattice z (l+1:ℤ)‖ ≤
    Real.sqrt (2/(k:ℝ)) * (55/100) / (z.re^2*gain k) * (Real.pi^4/90) := by
  obtain ⟨d,hd,he,hs,hg⟩ := positive_spacing hk m
  let i (n : ℕ) := d*(n+1)-1
  have hi (n : ℕ) : i n + 1 = d*(n+1) := Nat.sub_add_cancel (by
    have hh : 0 < d*(n+1) := by positivity
    exact hh)
  have hinj : Function.Injective i := by
    intro n m h
    have heq : d*(n+1)=d*(m+1) := by rw [← hi,← hi,h]
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hd heq)
  have hsup : Function.support (fun l : ℕ ↦ G k m (l+1:ℤ)*lattice z (l+1:ℤ)) ⊆ range i := by
    intro l hl
    have hv : d ∣ l+1 := by exact_mod_cast hs (l+1:ℤ) (left_ne_zero_of_mul hl)
    obtain ⟨n,hn⟩ := hv
    cases n with
    | zero => simp at hn
    | succ n => exact ⟨n,by unfold i;rw [← hn];omega⟩
  have hd1 : gain k ≤ (d:ℝ)^3 := by
    unfold gain
    split
    · next hh =>
      exact_mod_cast (show 8 ≤ d^3 from Nat.pow_le_pow_left (he hh) 3)
    · exact one_le_pow₀ (by exact_mod_cast hd)
  have hp := gain_pos k
  rw [← hinj.tsum_eq hsup]
  refine (norm_tsum_major ((zeta4shift.mul_left
    (Real.sqrt (2/(k:ℝ))*(55/100)/(z.re^2*gain k))).summable) (fun n ↦ ?_)).trans
    (zeta4shift.mul_left _).tsum_eq.le
  rw [norm_mul,norm_lattice,Int.cast_add,Int.cast_natCast,Int.cast_one,
    show (i n:ℝ)+1=d*((n:ℝ)+1) by exact_mod_cast hi n, neg_mul]
  refine (mul_le_mul (hg _) (exp_inverse_sq (by positivity)) (Real.exp_pos _).le
    (by positivity)).trans ?_
  have h0 : 0 < Real.sqrt (2/(k:ℝ)) := by positivity
  field_simp
  exact hd1

end A276517.Arc

/-! The noncentral contribution admits a simple rational fourth-moment envelope. -/
namespace A276517.Arc
open Complex

def fourthFactor (k : ℕ) (T V : ℝ) :=
  (16/1000)*V^3*Real.sqrt V / (T^4*gain k)

def moment (u : ℝ) := u/((1-u)*Real.sqrt (1-u))

def upperWeight (u : ℝ) (j : ℕ) :=
  (u^(j+1) + ((j:ℝ)+1)*u^(j+1)*(1-u))/(2*Real.sqrt (1-u))

lemma moment_sum {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    HasSum (upperWeight u) (moment u) := by
  have h0 := sub_pos.mpr hu'
  have h1 := (hasSum_geometric_of_lt_one hu.le hu').mul_right u
  have hm := hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_eq_abs,abs_of_pos hu] : ‖u‖ < 1)
  have h2 : HasSum (fun j : ℕ ↦ ((j:ℝ)+1)*u^(j+1)) (u/(1-u)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (hasSum_nat_add_iff (f := fun j : ℕ ↦ (j:ℝ)*u^j) (g := u/(1-u)^2) 1).mpr
      (by simpa using hm)
  have he := (h1.add (h2.mul_right (1-u))).div_const (2*Real.sqrt (1-u))
  convert! he using 1
  unfold moment;field_simp;ring

lemma upperWeight_le {u : ℝ} (hu : 0 < u) (hu' : u < 1) (j : ℕ) :
    u^(j+1)*Real.sqrt ((j:ℝ)+1) ≤ upperWeight u j := by
  have h0 := sub_pos.mpr hu'
  have hv : 2*Real.sqrt (1-u)*Real.sqrt ((j:ℝ)+1) ≤ 1+((j:ℝ)+1)*(1-u) := by
    have hh := sq_nonneg (1-Real.sqrt (1-u)*Real.sqrt ((j:ℝ)+1))
    rw [sub_sq,mul_pow,Real.sq_sqrt h0.le,Real.sq_sqrt (by positivity)] at hh
    linarith
  rw [upperWeight,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ u^(j+1))]

lemma pref_lattice {k : ℕ} (hk : 0 < k) {T : ℝ} (ht : 0 < T) (y : ℝ) (j : ℕ) :
    ‖pref T y j‖ * Real.sqrt (2/(k:ℝ)) =
      Real.sqrt (2*Real.pi)*T/(Real.sqrt ((j:ℝ)+1)*Real.sqrt (V k y)) := by
  have hx := rad_pos y
  have hv := V_pos hk y
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,pref_size,Real.sq_sqrt (by positivity),div_pow,mul_pow,mul_pow,
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt hv.le]
  unfold V
  field_simp

lemma fourth_row {k : ℕ} (hk : 0 < k) {T t : ℝ} (ht : 0 < T) (h : ℕ) (y : ℝ) (j : ℕ) :
    ‖∑' l : ℕ, packet k h T y t j l‖ ≤
      T*fourthFactor k T (V k y)*(Real.exp (-t)^(j+1)*Real.sqrt ((j:ℝ)+1)) := by
  have hg := gain_pos k
  have hv := V_pos hk y
  have hh : ‖∑' l : ℕ, positiveMode k h T y j l‖ ≤
      Real.sqrt (2/(k:ℝ)) * (55/100) / ((rate k (mode T y j)).re^2*gain k) *
        (Real.pi^4/90) := positive_fourth hk _ (rate_pos hk (mode_pos ht y j))
  have he : ‖(j:ℂ)+1‖ = (j:ℝ)+1 := by
    rw [← ofReal_natCast,← ofReal_one,← ofReal_add,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  simp_rw [packet_factor]
  rw [tsum_mul_left,norm_mul,norm_mul,Complex.norm_div,he,norm_pow,damp,norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [rate_real hk ht]
  let r := Real.sqrt (2/(k:ℝ))
  have hr : (0:ℝ) < r := by unfold r; positivity
  have hq : ‖pref T y j‖ =
      (Real.sqrt (2*Real.pi)*T/(Real.sqrt ((j:ℝ)+1)*Real.sqrt (V k y)))/r :=
    (eq_div_iff hr.ne').mpr (pref_lattice hk ht y j)
  rw [hq]
  change _ * (r * _ / _ * _) ≤ _
  have hc : Real.sqrt (2*Real.pi) ≤ 13/5 := by
    rw [Real.sqrt_le_iff];exact ⟨by norm_num,by linarith [Real.pi_lt_d2]⟩
  unfold fourthFactor
  field_simp
  simp only [Real.sq_sqrt hv.le,Real.sq_sqrt (by positivity : 0 ≤ (j:ℝ)+1)]
  have hu : 0 < ((j:ℝ)+1)*V k y := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left hc hu.le,hu]

theorem flux_bound {k : ℕ} (hk : 0 < k) {T t : ℝ} (ht : 0 < T) (he : 0 < t)
    (h : ℕ) (y : ℝ) :
    ‖flux k h T y t‖ ≤ T*fourthFactor k T (V k y)*moment (Real.exp (-t)) := by
  have h1 := Real.exp_pos (-t)
  have h2 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  have h3 := (moment_sum h1 h2).mul_left (T*fourthFactor k T (V k y))
  have h4 : 0 ≤ T*fourthFactor k T (V k y) := by
    have := gain_pos k; have := V_pos hk y; unfold fourthFactor; positivity
  rw [flux,(packet_sum hk ht he h y).tsum_comm]
  exact (norm_tsum_major h3.summable (fun j ↦ (fourth_row hk ht h y j).trans
    (mul_le_mul_of_nonneg_left (upperWeight_le h1 h2 j) h4))).trans h3.tsum_eq.le

end A276517.Arc

/-! The continuous-smoothing estimate with a finite principal sum. -/
namespace A276517.Arc
open Complex

def leadCut (k h : ℕ) (u : ℝ) :=
  -(Real.sqrt Real.pi:ℂ)/2 * ∑ j ∈ Finset.range 2700,
    (u:ℂ)^(j+1) * (Wt.f ((j:ℝ)+1):ℂ) * gauss (k,h) (j+1)

def fee (k : ℕ) (v u : ℝ) :=
  59/100*(1-u) + (-Real.log (1-u))/1400 +
    fourthFactor k 700 v * moment u + 1/1000000

lemma lead_small {k : ℕ} (hk : 0 < k) (h : ℕ) {t : ℝ} (_he : 0 < t) (j : ℕ) :
    ‖leadWeight k h t j‖ ≤ Real.exp (-t)^(j+1) := by
  have hs : 1 ≤ Real.sqrt ((j:ℝ)+1) := by simp
  have hf : Wt.f ((j:ℝ)+1) ≤ 1 := by
    rw [Wt.f,one_div];exact inv_le_one_of_one_le₀ (one_le_pow₀ hs)
  rw [leadWeight,norm_mul,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Wt.positive _),damp,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_right (mul_nonneg (by positivity) (Wt.positive _))
    (Wt.gauss_bound hk h (j+1))).trans ?_
  exact mul_le_of_le_one_right (by positivity) hf

lemma upper_geometric {u : ℝ} (hu : 0 < u) (hu' : u ≤ 992/1000) :
    u^2701*(1-u)⁻¹ ≤ 1/1000000 := by
  have hm : u < 1 := by linarith
  have h0 : (992/1000:ℝ)^100 ≤ 45/100 := by norm_num
  have h1 : u^100 ≤ (45/100:ℝ) := (pow_le_pow_left₀ hu.le hu' _).trans h0
  have h2 := pow_le_pow_left₀ (pow_nonneg hu.le 100) h1 27
  rw [← pow_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 hu.le
  rw [← pow_succ] at h3
  rw [← div_eq_mul_inv,div_le_iff₀ (sub_pos.mpr hm)]
  norm_num at h3
  linarith

lemma lead_cut_bound {k : ℕ} (hk : 0 < k) (h : ℕ) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 992/1000) :
    ‖smoothA k h (-Real.log u) - leadCut k h u‖ ≤ 1/1000000 := by
  have hm : u < 1 := by linarith
  have he := neg_pos.mpr (Real.log_neg hu hm)
  have hv := lead_majorant.of_norm_bounded (lead_bound hk h he)
  have h1 := (hasSum_geometric_of_lt_one hu.le hm).mul_left (u^2701)
  have he' : Real.exp (-(-Real.log u)) = u := by rw [neg_neg,Real.exp_log hu]
  have h2 : ‖∑' j : ℕ, leadWeight k h (-Real.log u) (j+2700)‖ ≤ 1/1000000 := by
    refine (norm_tsum_major h1.summable (fun j ↦ ?_)).trans
      (h1.tsum_eq.trans_le (upper_geometric hu hu'))
    refine (lead_small hk h he (j+2700)).trans ?_
    rw [he',← pow_add,show 2701+j=j+2700+1 by omega]
  have h3 : ‖-(Real.sqrt Real.pi:ℂ)/2‖ ≤ 1 := by
    rw [Complex.norm_div,norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
      Complex.norm_ofNat,div_le_one (by norm_num),Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith [Real.pi_lt_d2]⟩
  have h4 :
      ∑ j ∈ Finset.range 2700, leadWeight k h (-Real.log u) j =
      ∑ j ∈ Finset.range 2700, (u:ℂ)^(j+1)*(Wt.f ((j:ℝ)+1):ℂ)*gauss (k,h) (j+1) := by
    simp only [leadWeight,damp,he']
  rw [smoothA,leadCut,← h4,← mul_sub,← hv.sum_add_tsum_nat_add 2700,
    add_sub_cancel_left,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans h2

lemma normalized_log {u : ℝ} (_hu : 0 < u) (hu' : u < 1) :
    (-log (1-(u:ℂ))/2).re = -Real.log (1-u)/2 := by
  rw [← ofReal_one,← ofReal_sub,← ofReal_log (sub_pos.mpr hu').le,← ofReal_neg,
    show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,← ofReal_div,ofReal_re]

lemma fourth_mono {T v w : ℝ} (k : ℕ) (ht : 700 ≤ T) (hv : 0 < v) (hw : v ≤ w) :
    fourthFactor k T v ≤ fourthFactor k 700 w := by
  have hh := gain_pos k
  have ht' : 0 < T := by linarith
  have hw' : 0 < w := hv.trans_le hw
  unfold fourthFactor
  gcongr

lemma minor_principal {k : ℕ} (hk : 0 < k) (h : ℕ) {T y u w : ℝ} (ht : 700 ≤ T)
    (hu : 93/100 ≤ u) (hu' : u ≤ 992/1000) (hw : V k y ≤ w) :
    (exponent k h T y (u:ℂ)).re + 59/100*(1-u)*T ≤
      ((leadCut k h u * rightInvSqrt y).re + fee k w u)*T := by
  have ht' : 0 < T := by linarith
  have hu0 : 0 < u := by linarith
  have hu1 : u < 1 := by linarith
  have he := neg_pos.mpr (Real.log_neg hu0 hu1)
  have he' : Real.exp (-(-Real.log u)) = u := by rw [neg_neg,Real.exp_log hu0]
  have hd : damp (-Real.log u) = (u:ℂ) := by rw [damp,he']
  have hs := split_log hk ht' he h y
  rw [hd] at hs
  have hf := flux_bound hk ht' he h y
  rw [he'] at hf
  have hm : 0 ≤ moment u := by have := sub_pos.mpr hu1;unfold moment;positivity
  have hf' : -(flux k h T y (-Real.log u)).re ≤ T*fourthFactor k 700 w*moment u := by
    refine ((neg_le_abs _).trans (abs_re_le_norm _)).trans (hf.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (fourth_mono k ht (V_pos hk y) hw) ht'.le) hm
  have ha : (smoothA k h (-Real.log u)*rightInvSqrt y).re -
      (leadCut k h u*rightInvSqrt y).re ≤ 1/1000000 := by
    rw [← sub_re,← sub_mul]
    refine (re_le_norm _).trans ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_rightInvSqrt_le _)).trans
      (lead_cut_bound hk h hu0 hu')
  have hl := mul_le_mul_of_nonneg_left ht (neg_nonneg.mpr
    (Real.log_nonpos (sub_nonneg.mpr hu1.le) (by linarith)))
  rw [hs,sub_re,add_re,normalized_log hu0 hu1,mul_assoc,re_ofReal_mul,fee]
  linarith only [hf',mul_le_mul_of_nonneg_left ha ht'.le,hl]

end A276517.Arc

/-! Three finite inequalities suffice for each unit band of V. -/
namespace A276517.Arc
open Complex

def smoothers : Finset ℕ := {930,960,980,992}
def credit (k v p : ℕ) :=
  let u := (p:ℝ)/1000
  18/100 - (59/100*(1-u)+5/1400+fourthFactor k 700 ((v:ℝ)+1)*moment u+1/1000000)
def realCap (k h : ℕ) : ℝ := if (k,h) ∈ charts then 57/100 else 1
def straight (k h : ℕ) (z : ℂ) :=
  max 0 z.re * realCap k h + max 0 (min 0 z.re + |z.im|)*(354/1000:ℝ)
def parabola (z : ℂ) (l m : ℕ) :=
  let L := (l:ℝ)/1000000
  let M := (m:ℝ)/1000000
  z.re^2/(4*L)+z.im^2/(4*M)+(L+M)^2/(8*(M-L))

def cell (k h v p : ℕ) : Prop :=
  let z := leadCut k h ((p:ℝ)/1000)
  let c := credit k v p
  0 ≤ c ∧ (‖z‖^2 * k ≤ c^2*v ∨ straight k h z ≤ c ∨
    ∃ l m : ℕ, 0 < l ∧ l < m ∧ m ≤ 1000000000 ∧ parabola z l m ≤ c)

/-- Finite indices only. Each center consists of four possible 2700-term sums.
There is no residual real parameter, product, limiting process or integral. -/
def FiniteArcs : Prop :=
  ∀ k : ℕ, 0 < k → k < 760 → ∀ h : ℕ, h ≤ k → k.Coprime h →
    ∀ v : ℕ, k ≤ v → v < 760 → ((k,h) ∈ charts → 5*k^2 < (v+1)^2) →
      ∃ p ∈ smoothers, cell k h v p

lemma smoother_range {p : ℕ} (hp : p ∈ smoothers) :
    93/100 ≤ (p:ℝ)/1000 ∧ (p:ℝ)/1000 ≤ 992/1000 := by
  simp only [smoothers,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> norm_num

lemma log_budget {u : ℝ} (hu : u ≤ 992/1000) : -Real.log (1-u) ≤ 5 := by
  have hh : 125 ≤ Real.exp 5 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5) 10)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h0 : 0 < 1-u := by linarith
  rw [← Real.log_inv,Real.log_le_iff_le_exp (by positivity),← one_div]
  exact le_trans ((div_le_iff₀ h0).mpr (by linarith : 1 ≤ 125*(1-u))) hh

lemma radius_outside {T a : ℝ} (ht : 700 ≤ T) {k h : ℕ}
    (ha : a ∉ window (scaleD T) (center (k,h))) :
    5 ≤ (rad (offset T (k,h) a))^2 := by
  have h0 : 0 < T := by linarith
  have hd : 0 < scaleD T := by unfold scaleD; positivity
  rw [rad_sq]
  suffices hlarge : 2 ≤ |offset T (k,h) a| by
    nlinarith [sq_abs (offset T (k,h) a)]
  by_contra! hh
  apply ha
  unfold offset at hh
  rw [abs_mul,abs_neg,abs_of_pos hd,mul_comm,← lt_div_iff₀ hd,abs_lt] at hh
  exact ⟨by linarith,by linarith⟩

lemma real_cap_ok {k h : ℕ} {y : ℝ} (ho : (k,h) ∈ charts → 5 ≤ (rad y)^2) :
    ar y ≤ realCap k h := by
  unfold realCap
  split
  · next hp =>
    have hh := ho hp
    have hr := rad_pos y
    have hr' : 2236/1000 ≤ rad y := by nlinarith
    apply le_of_sq_le_sq _ (by norm_num)
    rw [ar_sq,div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (rad y-2236/1000)]
  · exact ar_le_one y

lemma straight_ok {k h : ℕ} {y : ℝ} (ho : (k,h) ∈ charts → 5 ≤ (rad y)^2) (z : ℂ) :
    (z*rightInvSqrt y).re ≤ straight k h z := by
  have hb : |br y| ≤ 354/1000 := by
    have hv : br y ^ 2 ≤ 1/8 := by
      rw [br_sq,div_le_div_iff₀ (by have := rad_pos y;positivity) (by norm_num)]
      nlinarith [sq_nonneg (rad y - 2)]
    nlinarith [sq_abs (br y),abs_nonneg (br y)]
  refine (Wt.linear_cap (z := z) le_rfl le_rfl y).trans ?_
  unfold straight
  rcases le_total 0 z.re with hh | hh
  · rw [max_eq_right hh,min_eq_left hh,zero_add,max_eq_right (abs_nonneg _)]
    exact add_le_add (mul_le_mul_of_nonneg_left (real_cap_ok ho) hh)
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  · rw [max_eq_left hh,min_eq_right hh,zero_mul,zero_add]
    calc
      _ ≤ (z.re+|z.im|)*|br y| := by
        rw [add_mul];exact add_le_add_left (mul_le_mul_of_nonpos_left (Wt.abs_br y).1 hh) _
      _ ≤ _ := mul_le_mul (le_max_right _ _) hb (abs_nonneg _) (le_max_left _ _)

lemma norm_cap_ok {k v : ℕ} {c y : ℝ} {z : ℂ} (hk : 0 < k) (hc : 0 ≤ c)
    (hv : (v:ℝ) ≤ V k y) (hz : ‖z‖^2*k ≤ c^2*v) :
    (z*rightInvSqrt y).re ≤ c := by
  have hr : ‖rightInvSqrt y‖^2 = 1/rad y := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    have hy : (rightInvSqrt y).re = ar y := by simp [rightInvSqrt]
    have hj : (rightInvSqrt y).im = -br y := by simp [rightInvSqrt]
    rw [hy,hj,neg_mul_neg,← sq,← sq,ar_sq,br_sq]
    have := rad_pos y
    field_simp;ring
  refine (re_le_norm _).trans (le_of_sq_le_sq ?_ hc)
  rw [norm_mul,mul_pow,hr,mul_one_div,div_le_iff₀ (rad_pos y)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<k)
  unfold V at hv
  nlinarith only [hz,mul_le_mul_of_nonneg_left hv (sq_nonneg c)]

lemma cell_ok {k h v p : ℕ} {y : ℝ} (hk : 0 < k) (ho : (k,h) ∈ charts → 5 ≤ (rad y)^2)
    (hv : (v:ℝ) ≤ V k y) (hc : cell k h v p) :
    (leadCut k h ((p:ℝ)/1000)*rightInvSqrt y).re ≤ credit k v p := by
  rcases hc with ⟨h0,hz|hz|⟨l,m,hl,hm,_,hz⟩⟩
  · exact norm_cap_ok hk h0 hv hz
  · exact (straight_ok ho _).trans hz
  · refine (Wt.linear_cap le_rfl le_rfl y).trans ?_
    have h1 : (0:ℝ) < l/1000000 := by positivity
    have h2 : (l:ℝ)/1000000 < m/1000000 := by gcongr
    refine (Wt.quadratic_cap _ _ _ _ y h1 h2).trans ?_
    rw [sq_abs]
    exact hz

end A276517.Arc

/-! All remaining hypotheses are finite. -/
namespace A276517.Arc

lemma band_bound {k h p v : ℕ} {T y : ℝ} (hk : 0 < k) (ht : 700 ≤ T)
    (ho : (k,h) ∈ charts → 5 ≤ (rad y)^2) (hv : (v:ℝ) ≤ V k y)
    (hv' : V k y < (v:ℝ)+1) (hp : p ∈ smoothers) (hc : cell k h v p) :
    (exponent k h T y (↑((p:ℝ)/1000):ℂ)).re + 59/100*(1-(p:ℝ)/1000)*T ≤ 18/100*T := by
  have hf := cell_ok hk ho hv hc
  obtain ⟨hu,hu'⟩ := smoother_range hp
  refine (minor_principal hk h ht hu hu' hv'.le).trans
    (mul_le_mul_of_nonneg_right ?_ (by linarith))
  unfold credit at hf
  unfold fee
  linarith [log_budget hu']

theorem finite_to_compact (hf : FiniteArcs) : CompactBound := by
  intro T ht a _ hm k h hq hk hv
  let y := offset T (k,h) a
  let v := ⌊V k y⌋₊
  have hk0 := hq.pos
  have h0 := V_pos hk0 y
  have h1 : (v:ℝ) ≤ V k y := Nat.floor_le h0.le
  have h2 : V k y < (v:ℝ)+1 := Nat.lt_floor_add_one _
  have h3 : k ≤ v := Nat.le_floor (le_mul_of_one_le_right (by positivity) (one_le_rad _))
  have h4 : v < 760 := by exact_mod_cast (h1.trans_lt hv)
  have h5 (hp : (k,h) ∈ charts) : 5 ≤ (rad y)^2 :=
    radius_outside ht (hm (k,h) hp)
  have h6 (hp : (k,h) ∈ charts) : 5*k^2 < (v+1)^2 := by
    have hl : 5*(k:ℝ)^2 ≤ V k y ^ 2 := by
      rw [V,mul_pow,mul_comm]
      exact mul_le_mul_of_nonneg_left (h5 hp) (sq_nonneg _)
    exact_mod_cast hl.trans_lt (pow_lt_pow_left₀ h2 h0.le (by decide : 2 ≠ 0))
  obtain ⟨p,hp,hc⟩ := hf k hk0 hk h hq.less hq.prim v h3 h4 h6
  have hs := smoother_range hp
  exact ⟨(p:ℝ)/1000,hs.1,hs.2.trans (by norm_num),band_bound hk0 ht h5 h1 h2 hp hc⟩

theorem remaining_finite (hf : LaterScan) (ha : FiniteArcs) :
    type_of% @OMA.S_oeis_a276517.main :=
  remaining_compact hf (finite_to_compact ha)

end A276517.Arc

/-! A kernel-evaluable triangle bound for almost all denominators. -/
namespace A276517.Arc

def triRoot (g j : ℕ) :=
  Nat.sqrt ((10^16*31416*93^(2*j)*g) / (40000*j^3*100^(2*j))) + 1

def triTerm (k j : ℕ) :=
  let g := Nat.gcd k (2*j)
  if j*(k/g)%g = 0 then triRoot g j else 0

def triMass (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => triMass k j + triTerm k (j+1)

lemma triMass_sum (k n : ℕ) :
    (triMass k n:ℝ) = ∑ j ∈ Finset.range n, (triTerm k (j+1):ℝ) := by
  induction n with
  | zero => simp [triMass]
  | succ n ih => rw [triMass,Finset.sum_range_succ,Nat.cast_add,ih]

lemma triRoot_ineq {j : ℕ} (hj : 0 < j) (g : ℕ) :
    Real.pi/4 * ((93:ℝ)/100)^(2*j) / (j:ℝ)^3 * g ≤
      ((triRoot g j:ℝ)/10^8)^2 := by
  have hh : 10^16*31416*93^(2*j)*g <
      (triRoot g j)^2 * (40000*j^3*100^(2*j)) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mp
    exact Nat.lt_succ_sqrt' _
  have hw : (10:ℝ)^16*31416*93^(2*j)*g <
      (triRoot g j:ℝ)^2 * (40000*(j:ℝ)^3*100^(2*j)) := by exact_mod_cast hh
  have hp : Real.pi ≤ 31416/10000 := by linarith [Real.pi_lt_d4]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ)≤4))
      (by positivity)) (by positivity)) (by positivity)).trans ?_
  rw [div_pow]
  field_simp
  linarith

lemma gauss_square {k h : ℕ} (hk : 0 < k) (hc : k.Coprime h) (j : ℕ) :
    ‖gauss (k,h) j‖^2 * k =
      if j*(k/k.gcd (2*j))%k.gcd (2*j) = 0 then (k.gcd (2*j):ℝ) else 0 := by
  have hd := hc.of_dvd_left (Nat.gcd_dvd_left k (2*j))
  have he : ((k.gcd (2*j):ℕ):ℤ) ∣ (↑(j*h:ℕ):ℤ)*↑(k/k.gcd (2*j):ℕ)-0 ↔
      j*(k/k.gcd (2*j))%k.gcd (2*j) = 0 := by
    rw [sub_zero,← Nat.cast_mul,Int.natCast_dvd_natCast,
      mul_right_comm,hd.dvd_mul_right,Nat.dvd_iff_mod_eq_zero]
  rw [← G_zero,G_norm_sq hk,← mul_assoc,Nat.Coprime.gcd_mul_right_cancel_right _ hc.symm,
    if_congr he rfl rfl]
  split
  · exact div_mul_cancel₀ _ (by positivity)
  · rw [zero_mul]

def cutTerm (k h j : ℕ) : ℂ := (-(Real.sqrt Real.pi:ℂ)/2) *
  (((93/100:ℝ):ℂ)^j * (Wt.f (j:ℝ):ℂ) * gauss (k,h) j)

lemma cutTerm_size (k h : ℕ) {j : ℕ} (hj : 0 < j) :
    ‖cutTerm k h j‖^2 =
      Real.pi/4 * ((93:ℝ)/100)^(2*j) / (j:ℝ)^3 * ‖gauss (k,h) j‖^2 := by
  have h0 : Wt.f (j:ℝ)^2 = 1/(j:ℝ)^3 := by
    rw [Wt.f,div_pow,one_pow,← pow_mul,mul_comm 3 2,pow_mul,Real.sq_sqrt (by positivity)]
  rw [cutTerm,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_div,norm_neg,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,mul_pow,mul_pow,div_pow,sq_abs,sq_abs,
    Real.sq_sqrt Real.pi_pos.le,h0,← pow_mul,mul_comm j 2,abs_of_pos (by norm_num : (0:ℝ)<93/100)]
  ring

lemma triTerm_bound {k h j : ℕ} (hk : 0 < k) (hc : k.Coprime h) (hj : 0 < j) :
    ‖cutTerm k h j‖ ≤ (triTerm k j:ℝ)/10^8/Real.sqrt k := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [cutTerm_size _ _ hj,div_pow _ (Real.sqrt (k:ℝ)),Real.sq_sqrt (by positivity),
    le_div_iff₀ (by positivity : 0 < (k:ℝ)),mul_assoc _ (‖gauss (k,h) j‖^2),
    gauss_square hk hc,triTerm]
  split
  · exact triRoot_ineq hj _
  · simp

end A276517.Arc

/-! Verified triangle-only alternative for the finite bands. -/
namespace A276517.Arc

lemma cutTerm_rough {k : ℕ} (hk : 0 < k) (h : ℕ) {j : ℕ} (hj : 0 < j) :
    ‖cutTerm k h j‖ ≤ (93/100:ℝ)^j := by
  have hd : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hw : Wt.f (j:ℝ) ≤ 1 := by
    rw [Wt.f,one_div]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by simpa using Real.sqrt_le_sqrt hd))
  have hc : ‖-(Real.sqrt Real.pi:ℂ)/2‖ ≤ 1 := by
    rw [Complex.norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
      Complex.norm_ofNat,div_le_one (by norm_num),Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith [Real.pi_lt_d2]⟩
  rw [cutTerm,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Wt.gauss_bound hk h j)).trans ?_
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<93/100),
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Wt.positive _)]
  exact mul_le_of_le_one_right (by positivity) hw

lemma finite_tail {k : ℕ} (hk : 0 < k) (h : ℕ) :
    ‖∑ j ∈ Finset.range 2500, cutTerm k h (200+j+1)‖ ≤ 1/100000 := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤93/100)
    (by norm_num)).mul_left ((93/100:ℝ)^201)
  refine (norm_sum_le _ _).trans (le_trans (b :=
    ∑ j ∈ Finset.range 2500, (93/100:ℝ)^201 * (93/100:ℝ)^j) ?_ ?_)
  · apply Finset.sum_le_sum
    intro j _
    rw [← pow_add,show 201+j=200+j+1 by omega]
    exact cutTerm_rough hk h (by omega)
  · refine (hg.summable.sum_le_tsum _ (by intros;positivity)).trans (hg.tsum_eq.trans_le ?_)
    norm_num

lemma triMass_bound {k h : ℕ} (hk : 0 < k) (hc : k.Coprime h) :
    ‖leadCut k h (93/100)‖ ≤ (triMass k 200:ℝ)/10^8/Real.sqrt k + 1/100000 := by
  have hh : leadCut k h (93/100) =
      ∑ j ∈ Finset.range 2700, cutTerm k h (j+1) := by
    rw [leadCut,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [cutTerm,Nat.cast_add,Nat.cast_one]
  rw [hh,show 2700=200+2500 by decide,Finset.sum_range_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ (finite_tail hk h))
  rw [triMass_sum,Finset.sum_div,Finset.sum_div]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ triTerm_bound hk hc (by omega))

lemma moment_930 :
    moment (930/1000) ≤ (93/100) / ((7/100)*(26457/100000)) := by
  have hh : 26457/100000 ≤ Real.sqrt (1-930/1000) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)];norm_num
  unfold moment
  rw [show 930/1000=(93/100:ℝ) by norm_num,
    show (1:ℝ)-93/100=7/100 by norm_num]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (mul_le_mul_of_nonneg_left (by rw [show (7:ℝ)/100=1-930/1000 by norm_num];exact hh) (by norm_num))

lemma fee_major {k v : ℕ} {g w r : ℝ} (hg : 0 < g) (hg' : g ≤ gain k)
    (hw : (v:ℝ)+1 ≤ w) (hr : Real.sqrt w ≤ r) :
    fourthFactor k 700 ((v:ℝ)+1)*moment (930/1000) ≤
      ((16/1000)*w^3*r/(700^4*g)) * ((93/100) / ((7/100)*(26457/100000))) := by
  have hv : 0 < w := by linarith [Nat.cast_nonneg (α := ℝ) v]
  have hr' := lt_of_lt_of_le (Real.sqrt_pos.mpr hv) hr
  have hq := gain_pos k
  have h1 := (Real.sqrt_le_sqrt hw).trans hr
  apply mul_le_mul _ moment_930 (by unfold moment;positivity) (by positivity)
  unfold fourthFactor
  gcongr

lemma credit_wide (k : ℕ) {v : ℕ} (hv : v < 760) :
    (9461000:ℝ)/10^8+1/100000 ≤ credit k v 930 := by
  have hf := fee_major (k := k) (v := v) (by norm_num : (0:ℝ)<1)
    (by unfold gain;split <;> norm_num) (by exact_mod_cast hv : (v:ℝ)+1 ≤ 760)
    (by rw [Real.sqrt_le_iff];norm_num : Real.sqrt 760 ≤ 27569/1000)
  norm_num [credit] at hf ⊢
  linarith

lemma credit_even {k v : ℕ} (hd : 4 ∣ k) (hv : v < 760) :
    (13004000:ℝ)/10^8+1/100000 ≤ credit k v 930 := by
  have hf := fee_major (k := k) (v := v) (by norm_num : (0:ℝ)<8)
    (by simp [gain,hd]) (by exact_mod_cast hv : (v:ℝ)+1 ≤ 760)
    (by rw [Real.sqrt_le_iff];norm_num : Real.sqrt 760 ≤ 27569/1000)
  norm_num [credit] at hf ⊢
  linarith

lemma credit_close (k : ℕ) {v : ℕ} (hv : v < 480) :
    (12699000:ℝ)/10^8+1/100000 ≤ credit k v 930 := by
  have hf := fee_major (k := k) (v := v) (by norm_num : (0:ℝ)<1)
    (by unfold gain;split <;> norm_num) (by exact_mod_cast hv : (v:ℝ)+1 ≤ 480)
    (by rw [Real.sqrt_le_iff];norm_num : Real.sqrt 480 ≤ 2191/100)
  norm_num [credit] at hf ⊢
  linarith

lemma triangle_cell {k h v b : ℕ} (hk : 0 < k) (hc : k.Coprime h) (hv : k ≤ v)
    (he : triMass k 200 ^ 2 ≤ b^2*v)
    (hb : (b:ℝ)/10^8+1/100000 ≤ credit k v 930) :
    cell k h v 930 := by
  have ht : (0:ℝ) ≤ credit k v 930 := le_trans (by positivity) hb
  refine ⟨ht,Or.inl ?_⟩
  rw [show (↑(930:ℕ):ℝ)/1000 = 93/100 by norm_num]
  have h1 : (triMass k 200:ℝ) ≤ (b:ℝ)*Real.sqrt v := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact_mod_cast he
  have h2 : ‖leadCut k h (93/100)‖ * Real.sqrt k ≤ credit k v 930 * Real.sqrt v := by
    refine (mul_le_mul_of_nonneg_right (triMass_bound hk hc) (by positivity)).trans ?_
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    have h3 : Real.sqrt k ≤ Real.sqrt v := Real.sqrt_le_sqrt (by exact_mod_cast hv)
    nlinarith only [h1,h3,mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg v)]
  have hh := pow_le_pow_left₀ (by positivity) h2 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at hh
  exact hh

end A276517.Arc

/-! Each group carries an independent kernel proof. No generated numeric result
is assumed correct. -/
namespace A276517.Arc

def bandCode : ℕ := 0x2f877dde775dc76dda765d875dd6755d474dd2745d073dce735cc72dca725c871dc6715c470dc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c6f86bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d92646f863d8e6358c62d8a6258861d866158460d82606f85fd7e5f57c5ed7a5e5785dd765d5745cd725c6f85bd6e5b56c5ad6a5a6f859d66be16458d62586f8be15e5755c56d5abe15855d565555454d52546f853d4ebe14c52d4a52548be1465154450d42be2f84fd3e4f53cbe13a4e6f84dd36be1344cd32be2f8be12e4b52c4ad2abe2f8be12649524be122486f8be11ebe11c46d1a466f8be11645514be112be2f8be10ebe10cbe10abe2f8be106be104be102be2f8be0febe2f8be0fabe2f8be0f6be0f4be0f2be2f8be0eebe0ecbe0eabe2f8be0e6be2f8be0e2be2f8be0debe2f8be0dabe2f8be0d6be0d4be0d2be2f8be0cebe2f8be0cabe2f8be0c6be2f8be0c2306f8be0bebe2f8be0babe2f8be0b6be2f8be0b2be2f8be0aebe2f8be0aabe2f8be0a6be2f8be0a2be2f8be09ebe2f8be09abe2f8be096be2f8be092712f8be08ebe2f8be08abe2f8be086be2f8be0826f2f8be07ebe2f8be07abe1b8be076be2f8be0726d1b4be06ebe2f8be06a6c1b0be066be2f8be0626b2f8be05ebe2f8be05a6a1a8be056699a6be052be2f8be04ebe2f8be04a27af8be046be2f8be042be2f8be03e6699abe03a711babe2f8be196be2f8be2f8be2f8be192be2f869af8be2f863af8be2f8682f8be2f8628d3be2f8be2f8be2f861af8be2f863ef860ef8be182be2f8be2f85fef85faf8be2f8be2f8
def bandTop (k : ℕ) := if k < 481 then (bandCode >>> (10*k)) % 1024 else k

def TriOK (k : ℕ) : Prop :=
  760 ≤ bandTop k ∨
  (triMass k 200)^2 ≤ (if k%4=0 then 13004000 else 9461000)^2*bandTop k ∨
  ((triMass k 200)^2 ≤ 12699000^2*bandTop k ∧ (triMass k 200)^2 ≤ 9461000^2*480)

instance (k : ℕ) : Decidable (TriOK k) := by unfold TriOK; infer_instance

def triBlock (i : ℕ) : Prop := ∀ j ∈ Finset.range 20, TriOK (20*i+j)
instance (i : ℕ) : Decidable (triBlock i) := by unfold triBlock;infer_instance

section Batch

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group0 : PLift (triBlock 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group1 : PLift (triBlock 1) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group2 : PLift (triBlock 2) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group3 : PLift (triBlock 3) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group4 : PLift (triBlock 4) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group5 : PLift (triBlock 5) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group6 : PLift (triBlock 6) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group7 : PLift (triBlock 7) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group8 : PLift (triBlock 8) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group9 : PLift (triBlock 9) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group10 : PLift (triBlock 10) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group11 : PLift (triBlock 11) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group12 : PLift (triBlock 12) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group13 : PLift (triBlock 13) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group14 : PLift (triBlock 14) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group15 : PLift (triBlock 15) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group16 : PLift (triBlock 16) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group17 : PLift (triBlock 17) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group18 : PLift (triBlock 18) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group19 : PLift (triBlock 19) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group20 : PLift (triBlock 20) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group21 : PLift (triBlock 21) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group22 : PLift (triBlock 22) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group23 : PLift (triBlock 23) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group24 : PLift (triBlock 24) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group25 : PLift (triBlock 25) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group26 : PLift (triBlock 26) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group27 : PLift (triBlock 27) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group28 : PLift (triBlock 28) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group29 : PLift (triBlock 29) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group30 : PLift (triBlock 30) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group31 : PLift (triBlock 31) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group32 : PLift (triBlock 32) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group33 : PLift (triBlock 33) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group34 : PLift (triBlock 34) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group35 : PLift (triBlock 35) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group36 : PLift (triBlock 36) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
def group37 : PLift (triBlock 37) := ⟨by decide +kernel⟩

theorem tri_checked (k : ℕ) (hk : k < 760) : TriOK k := by
  have h : ∀ i : ℕ, i < 38 → triBlock i := by
    intro i hi
    interval_cases i
    · exact group0.down
    · exact group1.down
    · exact group2.down
    · exact group3.down
    · exact group4.down
    · exact group5.down
    · exact group6.down
    · exact group7.down
    · exact group8.down
    · exact group9.down
    · exact group10.down
    · exact group11.down
    · exact group12.down
    · exact group13.down
    · exact group14.down
    · exact group15.down
    · exact group16.down
    · exact group17.down
    · exact group18.down
    · exact group19.down
    · exact group20.down
    · exact group21.down
    · exact group22.down
    · exact group23.down
    · exact group24.down
    · exact group25.down
    · exact group26.down
    · exact group27.down
    · exact group28.down
    · exact group29.down
    · exact group30.down
    · exact group31.down
    · exact group32.down
    · exact group33.down
    · exact group34.down
    · exact group35.down
    · exact group36.down
    · exact group37.down
  have h0 := h (k/20) (by omega) (k%20) (Finset.mem_range.mpr (by omega))
  rw [Nat.div_add_mod] at h0
  exact h0

end Batch
end A276517.Arc

/-! The only outstanding minor-arc computations involve genuine phases. -/
namespace A276517.Arc

lemma above_band {k h v : ℕ} (hk : 0 < k) (hk' : k < 760) (hc : k.Coprime h)
    (hv : k ≤ v) (hv' : v < 760) (hb : bandTop k ≤ v) : cell k h v 930 := by
  rcases tri_checked k hk' with h1 | h1 | ⟨h1,h2⟩
  · omega
  · split at h1
    · next hd =>
      exact triangle_cell hk hc hv (h1.trans (Nat.mul_le_mul_left _ hb))
        (credit_even (Nat.dvd_iff_mod_eq_zero.mpr hd) hv')
    · exact triangle_cell hk hc hv (h1.trans (Nat.mul_le_mul_left _ hb)) (credit_wide _ hv')
  · rcases lt_or_ge v 480 with hl | hl
    · exact triangle_cell hk hc hv (h1.trans (Nat.mul_le_mul_left _ hb)) (credit_close _ hl)
    · exact triangle_cell hk hc hv (h2.trans (Nat.mul_le_mul_left _ hl)) (credit_wide _ hv')

def PhaseBands : Prop :=
  ∀ k : ℕ, 0 < k → k < 481 → ∀ h : ℕ, h ≤ k → k.Coprime h →
    ∀ v : ℕ, k ≤ v → v < 760 → v < bandTop k →
      ((k,h) ∈ charts → 5*k^2 < (v+1)^2) →
      ∃ p ∈ smoothers, cell k h v p

theorem fill_triangle (hf : PhaseBands) : FiniteArcs := by
  intro k hk hk' h hh hc v hv hv' ho
  rcases lt_or_ge v (bandTop k) with hl | hl
  · have hu : k < 481 := by
      by_contra hge
      rw [bandTop,if_neg hge] at hl
      omega
    exact hf k hk hu h hh hc v hv hv' hl ho
  · exact ⟨930,by simp [smoothers],above_band hk hk' hc hv hv' hl⟩

theorem remaining_phases (hf : LaterScan) (ha : PhaseBands) :
    type_of% @OMA.S_oeis_a276517.main :=
  remaining_finite hf (fill_triangle ha)

end A276517.Arc

/-! Reduce the remaining numerator tests to the least unit-square representatives. -/
namespace A276517.Arc

def rep (k h : ℕ) : Prop :=
  h < k ∧ k.Coprime h ∧ ∀ u ∈ Finset.range k, k.Coprime u → h ≤ (h*u^2)%k

instance (k h : ℕ) : Decidable (rep k h) := by unfold rep; infer_instance

lemma unit_square_rep {k h : ℕ} (hk : 0 < k) (hc : k.Coprime h) :
    ∃ u : ℕ, k.Coprime u ∧ rep k ((h*u^2)%k) := by
  classical
  have he : ∃ n : ℕ, ∃ u : ℕ, k.Coprime u ∧ (h*u^2)%k = n :=
    ⟨(h*1^2)%k,1,by simp,rfl⟩
  obtain ⟨u,hu,hq⟩ := Nat.find_spec he
  refine ⟨u,hu,Nat.mod_lt _ hk,?_,?_⟩
  · have h1 := hc.mul_right (hu.pow_right 2)
    change k.gcd _ = 1
    rw [Nat.gcd_comm,← Nat.gcd_rec]
    exact h1
  · intro v _ hv
    rw [hq]
    exact Nat.find_min' he ⟨u*v,hu.mul_right hv,by
      rw [← hq,Nat.mod_mul_mod,mul_pow,← mul_assoc]⟩

lemma unit_square_gauss {k u : ℕ} (hk : 0 < k) (hu : k.Coprime u) (h j : ℕ) :
    gauss (k,(h*u^2)%k) j = gauss (k,h) j := by
  let e (a : Fin k) : Fin k := ⟨u*a.val%k,Nat.mod_lt _ hk⟩
  have hi : Function.Injective e := by
    intro a b he
    have hc : (u*a.val) ≡ (u*b.val) [MOD k] := congrArg Fin.val he
    have hq := Nat.ModEq.cancel_left_of_coprime hu hc
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt a.isLt,
      Nat.mod_eq_of_lt b.isLt] using hq)
  have he := (Fintype.bijective_iff_injective_and_card e).mpr ⟨hi,rfl⟩
  rw [Wt.gauss_eval hk,Wt.gauss_eval hk,Wt.z,Wt.z,
    ← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Fintype.sum_bijective e he _ _ (fun a ↦ ?_)
  congr 1
  change (j*((h*u^2)%k)%k*a.val^2)%k = (j*h%k*((u*a.val)%k)^2)%k
  rw [Nat.mod_mul_mod,Nat.mod_mul_mod]
  refine (((Nat.mod_modEq (h*u^2) k).mul_left j).mul_right (a.val^2)).trans ?_
  have ht : ((u*a.val)%k)^2 ≡ (u*a.val)^2 [MOD k] := (Nat.mod_modEq _ _).pow 2
  rw [show j*(h*u^2)*a.val^2 = j*h*(u*a.val)^2 by ring]
  exact ht.symm.mul_left (j*h)

lemma unit_square_lead {k u : ℕ} (hk : 0 < k) (hu : k.Coprime u) (h : ℕ) (x : ℝ) :
    leadCut k ((h*u^2)%k) x = leadCut k h x := by
  unfold leadCut
  simp_rw [unit_square_gauss hk hu]

def special (k : ℕ) : Prop := k ∈ ({17,24,33,40,56} : Finset ℕ)
instance (k : ℕ) : Decidable (special k) := by unfold special; infer_instance

lemma chart_special {k h : ℕ} (hh : h ≤ k) (hc : k.Coprime h) :
    (k,h) ∈ charts ↔ special k := by
  constructor
  · intro hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro hp
    have hb : 1 < k ∧ k ≤ 56 := by
      simp only [special,Finset.mem_insert,Finset.mem_singleton] at hp
      omega
    have h1 : 0 < h := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0,Nat.coprime_zero_right] at hc
      omega
    have h2 : h < k := by
      by_contra! h0
      rw [le_antisymm hh h0,Nat.coprime_self] at hc
      omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp,Finset.mem_range.mpr (by omega)⟩,h1,h2,hc⟩

lemma cell_unit {k h u v p : ℕ} (hk : 0 < k) (hh : h ≤ k) (hc : k.Coprime h)
    (hu : k.Coprime u) (hr : rep k ((h*u^2)%k)) :
    cell k ((h*u^2)%k) v p ↔ cell k h v p := by
  unfold cell straight realCap
  simp only [unit_square_lead hk hu,chart_special hh hc,chart_special hr.1.le hr.2.1]

end A276517.Arc

/-! A compact finite certificate target, one or two bands per unit orbit. -/
namespace A276517.Arc

def bandLow (k : ℕ) : ℕ := if special k then Nat.sqrt (5*k^2) else k

def bandSplit (k : ℕ) : ℕ :=
  if k=13 then 199 else if k=20 then 205 else if k=24 then 229 else
  if k=40 then 256 else if k=41 then 85 else if k=48 then 404 else
  if k=57 then 144 else if k=65 then 238 else if k=80 then 420 else bandTop k

def firstChoice (k : ℕ) : ℕ :=
  if k ∈ ({5,21,44,48,52,56,60,65,80,84,97,104,112,136} : Finset ℕ) then 960 else
  if k ∈ ({12,57,73,88,120} : Finset ℕ) then 980 else
  if k ∈ ({13,20,24,28,40,41} : Finset ℕ) then 992 else 930

lemma firstChoice_mem (k : ℕ) : firstChoice k ∈ smoothers := by
  unfold firstChoice;split_ifs <;> decide

def bandCell (k h lo hi p : ℕ) : Prop :=
  let z := leadCut k h ((p:ℝ)/1000)
  let c := credit k (hi-1) p
  0 ≤ c ∧ (‖z‖^2 * k ≤ c^2*lo ∨ straight k h z ≤ c ∨
    ∃ l m : ℕ, 0 < l ∧ l < m ∧ m ≤ 1000000000 ∧ parabola z l m ≤ c)

lemma credit_mono {p : ℕ} (hp : p ∈ smoothers) (k : ℕ) {v w : ℕ} (hv : v ≤ w) :
    credit k w p ≤ credit k v p := by
  have h1 := fourth_mono (v := (v:ℝ)+1) (w := (w:ℝ)+1) k (le_refl 700) (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hv 1)
  have h2 : 0 < 1-(p:ℝ)/1000 := by linarith [(smoother_range hp).2]
  have h3 : 0 ≤ moment ((p:ℝ)/1000) := by unfold moment; positivity
  unfold credit
  linarith [mul_le_mul_of_nonneg_right h1 h3]

lemma bandCell_cell {k h l r v p : ℕ} (hb : bandCell k h l r p) (hp : p ∈ smoothers)
    (hl : l ≤ v) (hr : v < r) : cell k h v p := by
  have h1 := credit_mono hp k (show v ≤ r-1 by omega)
  rcases hb with ⟨h0,hz⟩
  refine ⟨h0.trans h1,?_⟩
  rcases hz with hz | hz | ⟨x,y,hx,hy,hm,hz⟩
  · exact Or.inl (hz.trans (mul_le_mul (pow_le_pow_left₀ h0 h1 2)
      (by exact_mod_cast hl) (by positivity) (sq_nonneg _)))
  · exact Or.inr (Or.inl (hz.trans h1))
  · exact Or.inr (Or.inr ⟨x,y,hx,hy,hm,hz.trans h1⟩)

/-- For every residual denominator and least representative one fixed band,
plus a second band at nine specified denominators. -/
def OrbitChecks : Prop :=
  ∀ k : ℕ, 0 < k → k < 481 → bandLow k < bandTop k →
    ∀ h : ℕ, rep k h →
      bandCell k h (bandLow k) (bandSplit k) (firstChoice k) ∧
      (bandSplit k < bandTop k → bandCell k h (bandSplit k) (bandTop k) 930)

theorem fill_orbits (ho : OrbitChecks) : PhaseBands := by
  intro k hk hu h hh hc v hv _ ht hs
  have h0 : bandLow k ≤ v := by
    unfold bandLow
    split
    · next hp =>
      exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (hs ((chart_special hh hc).mpr hp)))
    · exact hv
  obtain ⟨u,hu',hr⟩ := unit_square_rep hk hc
  have hb := ho k hk hu (h0.trans_lt ht) _ hr
  rcases lt_or_ge v (bandSplit k) with h1 | h1
  · exact ⟨firstChoice k,firstChoice_mem k,(cell_unit hk hh hc hu' hr).mp
      (bandCell_cell hb.1 (firstChoice_mem k) h0 h1)⟩
  · have hp : 930 ∈ smoothers := by decide
    exact ⟨930,hp,(cell_unit hk hh hc hu' hr).mp
      (bandCell_cell (hb.2 (h1.trans_lt ht)) hp h1 ht)⟩

theorem remaining_orbits (hf : LaterScan) (ho : OrbitChecks) :
    type_of% @OMA.S_oeis_a276517.main :=
  remaining_phases hf (fill_orbits ho)

end A276517.Arc

/-! A shorter truncation for the finite, smoothed complex sums. -/
namespace A276517.Arc
open Complex

def terms (p : ℕ) := if p=930 then 128 else if p=960 then 224 else if p=980 then 448 else 1024

def termSize (p : ℕ) := if p=930 then 1000 else if p=960 then 2400 else if p=980 then 7000 else 28000

lemma terms_le (p : ℕ) : terms p ≤ 1024 := by unfold terms;split_ifs <;> decide

lemma terms_large (p : ℕ) : 0 < termSize p ∧ termSize p ^ 2 ≤ (terms p+1)^3 := by
  unfold terms termSize
  split_ifs <;> decide

set_option maxHeartbeats 500000 in
lemma terms_tail {p : ℕ} (hp : p ∈ smoothers) :
    (((p:ℝ)/1000)^(terms p + 1) / (termSize p:ℝ))*(1-(p:ℝ)/1000)⁻¹ ≤ 2/1000000 := by
  simp only [smoothers,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> norm_num [terms,termSize]
  · have hu : (49/50:ℝ)^112 ≤ 11/100 := by norm_num
    have hv := pow_le_pow_left₀ (by positivity) hu 4
    rw [show 449=112*4+1 by decide,pow_succ,pow_mul]
    linarith
  · have hu : (124/125:ℝ)^128 ≤ 36/100 := by norm_num
    have hv := pow_le_pow_left₀ (by positivity) hu 8
    rw [show 1025=128*8+1 by decide,pow_succ,pow_mul]
    linarith

def factor (p j : ℕ) : ℝ := Wt.realC * (((p:ℝ)/1000)^j * Wt.f j)

def atom (k h p j : ℕ) : ℂ := (factor p j:ℂ) * gauss (k,h) j

def short (k h p : ℕ) := -(∑ i ∈ Finset.range (terms p), atom k h p (i+1))

lemma lead_eq (k h p : ℕ) :
    leadCut k h ((p:ℝ)/1000) = -(∑ i ∈ Finset.range 2700, atom k h p (i+1)) := by
  rw [leadCut,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [atom,factor,Wt.realC,Nat.cast_add,Nat.cast_one]
  push_cast
  ring

lemma atom_size {k p : ℕ} (hk : 0 < k) (h j : ℕ) :
    ‖atom k h p j‖ ≤ ((p:ℝ)/1000)^j * Wt.f j := by
  have hv := Wt.positive j
  obtain ⟨hc,hc',_⟩ := Wt.pi_interval
  rw [atom,norm_mul,Complex.norm_real,Real.norm_eq_abs,factor,abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_right (by positivity) (Wt.gauss_bound hk _ _)).trans ?_
  exact mul_le_of_le_one_left (by positivity) hc'

lemma late_f {p j : ℕ} (hm : terms p+1 ≤ j) :
    Wt.f j ≤ 1/(termSize p:ℝ) := by
  have h0 := (terms_large p).1
  unfold Wt.f
  apply one_div_le_one_div_of_le (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,mul_comm (3:ℕ),pow_mul,Real.sq_sqrt (by positivity)]
  exact_mod_cast (terms_large p).2.trans (Nat.pow_le_pow_left hm _)

theorem short_bound {k p : ℕ} (hk : 0 < k) (hp : p ∈ smoothers) (h : ℕ) :
    ‖leadCut k h ((p:ℝ)/1000) - short k h p‖ ≤ 2/1000000 := by
  have hu : (p:ℝ)/1000 < 1 := by linarith [(smoother_range hp).2]
  have hv := hasSum_geometric_of_lt_one (by positivity : 0 ≤ (p:ℝ)/1000) hu
  have hg := hv.mul_left (((p:ℝ)/1000)^(terms p + 1) / (termSize p:ℝ))
  have hj : 2700 = terms p + (2700-terms p) := by have := terms_le p;omega
  rw [lead_eq,short,hj,Finset.sum_range_add,neg_add,sub_neg_eq_add,add_right_comm,
    neg_add_cancel,zero_add,norm_neg]
  refine (norm_sum_le _ _).trans (le_trans (b :=
    ∑ j ∈ Finset.range (2700-terms p),
      ((p:ℝ)/1000)^(terms p+1)/(termSize p:ℝ) * ((p:ℝ)/1000)^j) ?_ ?_)
  · apply Finset.sum_le_sum
    intro j _
    refine (atom_size hk _ _).trans ((mul_le_mul_of_nonneg_left
      (late_f (p:=p) (by omega)) (by positivity)).trans ?_)
    rw [show terms p+j+1=terms p+1+j by omega,pow_add]
    exact le_of_eq (by ring)
  · exact (hg.summable.sum_le_tsum _ (by intros;positivity)).trans
      (hg.tsum_eq.trans_le (terms_tail hp))

end A276517.Arc

/-! Compute the nonnegative approximate weights using one integer square root. -/
namespace A276517.Arc
open Wt

def wt (p j : ℕ) := Wt.isqrt (intC^2*p^(2*j)) (D^2*j^3*1000^(2*j))

lemma wt_range (p : ℕ) {j : ℕ} (hj : 0 < j) :
    let v := approxC * (((p:ℝ)/1000)^j * Wt.f j)
    (wt p j:ℝ) ≤ (D:ℝ)*v ∧ (D:ℝ)*v ≤ (wt p j:ℝ)+1 := by
  have h0 := D_pos
  have ha := Wt.pi_interval.2.2.1
  have hf := Wt.positive j
  have h2 : Wt.f (j:ℝ)^2 = 1/(j:ℝ)^3 := by
    rw [Wt.f,div_pow,one_pow,← pow_mul,mul_comm 3 2,pow_mul,Real.sq_sqrt (by positivity)]
  dsimp only
  refine isqrt_bound _ _ (by positivity) (by positivity) ?_
  rw [mul_pow,mul_pow,h2,← pow_mul,mul_comm j 2,approxC]
  rw [div_pow (p:ℝ)]
  push_cast
  ring

lemma wt_error {p j : ℕ} (hp : p ∈ smoothers) (hj : 0 < j) :
    |factor p j - (wt p j:ℝ)/D| ≤ 2/(D:ℝ) ∧ (wt p j:ℝ)/D ≤ 1 := by
  obtain ⟨_,_,ha,ha',hc⟩ := Wt.pi_interval
  have hf := Wt.positive j
  have hu : ((p:ℝ)/1000)^j * Wt.f j ≤ 1 := by
    refine mul_le_one₀ (pow_le_one₀ (by positivity) (by linarith [(smoother_range hp).2])) hf ?_
    have hv : (1:ℝ) ≤ j := by exact_mod_cast hj
    rw [Wt.f,one_div]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by simpa using Real.sqrt_le_sqrt hv))
  have hd := D_real
  obtain ⟨h1,h2⟩ := wt_range p hj
  have h3 : |factor p j - approxC * (((p:ℝ)/1000)^j * Wt.f j)| ≤ 1/(D:ℝ) := by
    rw [factor,← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((p:ℝ)/1000)^j * Wt.f j)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hc
  have h4 : |approxC * (((p:ℝ)/1000)^j * Wt.f j) - (wt p j:ℝ)/D| ≤ 1/(D:ℝ) := by
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  constructor
  · exact (abs_sub_le _ _ _).trans ((add_le_add h3 h4).trans (le_of_eq (by ring)))
  · exact ((div_le_iff₀' hd).mpr h1).trans (mul_le_one₀ ha' (by positivity) hu)

end A276517.Arc

/-! Deterministic seed for every root of unity with denominator at least 17. -/
namespace A276517.Arc
open Wt Complex

def xr : ℤ := 6283185307179586
def yq (k : ℕ) : ℤ := 10^15*k
def xden (q : ℤ) := 39916800*q^11
def xreal (p q : ℤ) := 39916800*q^11-19958400*p^2*q^9+1663200*p^4*q^7-
  55440*p^6*q^5+990*p^8*q^3-11*p^10*q
def ximag (p q : ℤ) := 39916800*p*q^10-6652800*p^3*q^8+332640*p^5*q^6-
  7920*p^7*q^4+110*p^9*q^2-p^11

def seed (k : ℕ) : Pt :=
  let q := yq k
  (D*xreal xr q/xden q, D*ximag xr q/xden q)

lemma ediv_error (x : ℤ) {y : ℤ} (hy : 0 < y) :
    |x-y*(x/y)| ≤ y := by
  rw [← Int.emod_def,abs_of_nonneg (Int.emod_nonneg x hy.ne')]
  exact (Int.emod_lt_of_pos _ hy).le

lemma ediv_real (x : ℤ) {y : ℤ} (hy : 0 < y) :
    |(x:ℝ)/(y:ℝ)-((x/y:ℤ):ℝ)| ≤ 1 := by
  have hh : |(x:ℝ)-(y:ℝ)*((x/y:ℤ):ℝ)| ≤ (y:ℝ) := by exact_mod_cast ediv_error x hy
  have hp : 0 < (y:ℝ) := by exact_mod_cast hy
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  exact hh

lemma seed_coord (n : ℤ) {q : ℤ} (hq : 0 < q) :
    |(n:ℝ)/q-((D*n/q:ℤ):ℝ)/D| ≤ 1/(D:ℝ) := by
  have hh := ediv_real ((D:ℤ)*n) hq
  rw [Int.cast_mul,Int.cast_natCast] at hh
  have hd := D_real
  rw [show (n:ℝ)/q-((D*n/q:ℤ):ℝ)/D =
    ((D:ℝ)*n/q-((D*n/q:ℤ):ℝ))/D by field_simp,abs_div,abs_of_pos hd]
  exact div_le_div_of_nonneg_right hh hd.le

lemma seed_poly (p q : ℤ) (hq : 0 < q) :
    (poly ((p:ℝ)/q)).re = (xreal p q:ℝ)/xden q ∧
    (poly ((p:ℝ)/q)).im = (ximag p q:ℝ)/xden q := by
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  rw [poly_real,poly_imag,xreal,ximag,xden]
  push_cast
  constructor <;> field_simp <;> ring

lemma seed_start {k : ℕ} (hk : 17 ≤ k) : RootStart k (seed k) := by
  have hk' : 0 < k := by omega
  have hq : 0 < yq k := by unfold yq;positivity
  have hd : 0 < xden (yq k) := by unfold xden;positivity
  have hx : x0 k = (xr:ℝ)/yq k := by
    unfold x0 xr yq
    push_cast
    ring
  unfold RootStart seed
  dsimp only
  rw [hx,(seed_poly _ _ hq).1,(seed_poly _ _ hq).2]
  exact ⟨seed_coord _ hd,seed_coord _ hd⟩

end A276517.Arc

/-! Certified repeated complex multiplication. -/
namespace A276517.Arc
open Wt Complex

def rot (a b : Pt) : Pt :=
  ((a.1*b.1-a.2*b.2)/(D:ℤ), (a.1*b.2+a.2*b.1)/(D:ℤ))

def turns (a : Pt) : ℕ → Pt
  | 0 => ((D:ℤ),0)
  | i+1 => rot a (turns a i)

lemma rot_error (a b : Pt) : ‖Wt.point a * Wt.point b - Wt.point (rot a b)‖ ≤ 2/(D:ℝ) := by
  have hd := D_real
  have hp : 0 < (D:ℤ) := by exact_mod_cast D_pos
  have hx := ediv_real (a.1*b.1-a.2*b.2) hp
  have hy := ediv_real (a.1*b.2+a.2*b.1) hp
  change |((a.1*b.1-a.2*b.2:ℤ):ℝ)/(D:ℤ)-((rot a b).1:ℝ)| ≤ 1 at hx
  change |((a.1*b.2+a.2*b.1:ℤ):ℝ)/(D:ℤ)-((rot a b).2:ℝ)| ≤ 1 at hy
  push_cast at hx hy
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simp only [sub_re, sub_im, mul_re, mul_im, point_re, point_im]
  rw [show (a.1:ℝ)/D * (b.1/D) - a.2/(D:ℝ) * (b.2/D) - (rot a b).1/(D:ℝ) =
      (((a.1:ℝ)*b.1-a.2*(b.2:ℝ))/D-(rot a b).1)/D by ring,
    show (a.1:ℝ)/D * (b.2/D) + a.2/(D:ℝ) * (b.1/D) - (rot a b).2/(D:ℝ) =
      (((a.1:ℝ)*b.2+a.2*(b.1:ℝ))/D-(rot a b).2)/D by ring,
    abs_div,abs_div,abs_of_pos hd,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

lemma turns_close {k : ℕ} (hk : 17 ≤ k) (j : ℕ) (hj : j ≤ 480) :
    ‖oneRoot k ^ j - Wt.point (turns (seed k) j)‖ ≤ 8*j/(D:ℝ) := by
  induction j with
  | zero => norm_num [turns,Wt.point,D]
  | succ j ih =>
    have ht := ih (by omega)
    have hs : ‖Wt.point (turns (seed k) j)‖ ≤ 2 := by
      have hc := norm_sub_norm_le (Wt.point (turns (seed k) j)) (oneRoot k ^ j)
      rw [norm_sub_rev,norm_pow,norm_oneRoot,one_pow] at hc
      have hq : (j:ℝ) ≤ 480 := by exact_mod_cast Nat.le_of_succ_le hj
      unfold D at ht
      push_cast at ht
      linarith
    have ha := start_error hk (seed_start hk)
    have hb := rot_error (seed k) (turns (seed k) j)
    have he : oneRoot k ^ (j+1) - Wt.point (turns (seed k) (j+1)) =
        oneRoot k * (oneRoot k ^ j - Wt.point (turns (seed k) j)) +
        (oneRoot k - Wt.point (seed k)) * Wt.point (turns (seed k) j) +
        (Wt.point (seed k)*Wt.point (turns (seed k) j)-Wt.point (rot (seed k) (turns (seed k) j))) := by
      rw [turns]; ring
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hb).trans ?_)
    rw [norm_mul,norm_oneRoot,one_mul,norm_mul]
    have hm := mul_le_mul ha hs (norm_nonneg _) (by positivity)
    push_cast
    refine (add_le_add (add_le_add ht hm) le_rfl).trans ?_
    exact le_of_eq (by ring)

def jump (k : ℕ) : ℕ := if k < 17 then 17 else 1
def unitAt (k j : ℕ) := turns (seed (k*jump k)) (jump k*j)

theorem unit_bound {k : ℕ} (hk : 0 < k) (hu : k ≤ 480) {j : ℕ} (hj : j < k) :
    ‖oneRoot k^j-Wt.point (unitAt k j)‖ ≤ 4000/(D:ℝ) := by
  have ha : 0 < jump k := by unfold jump;split <;> decide
  have hb : 17 ≤ k*jump k := by unfold jump;split <;> omega
  have hc : jump k*j ≤ 480 := by unfold jump;split <;> omega
  have hr : oneRoot k = oneRoot (k*jump k)^jump k := by
    rw [oneRoot,oneRoot,← exp_nat_mul]
    congr 1
    push_cast
    have h0 : (jump k:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
  rw [unitAt,hr,← pow_mul]
  refine (turns_close hb _ hc).trans (div_le_div_of_nonneg_right ?_ D_real.le)
  have hv : ((jump k*j:ℕ):ℝ) ≤ 480 := by exact_mod_cast hc
  linarith

end A276517.Arc

/-! Replace each smoothed Gauss factor by a fixed-point sum on its orbit. -/
namespace A276517.Arc
open Wt Complex

def lookupPt (f : ℕ → Pt) : ℕ → Pt
  | 0 => f 0
  | j+1 => f (j+1)

lemma lookupPt_eq (f : ℕ → Pt) (j : ℕ) : lookupPt f j = f j := by cases j <;> rfl

def mover (c k m : ℕ) :=
  let w := (c >>> (8*m))%256
  if k.gcd w = 1 then w else 1

lemma mover_unit (c k m : ℕ) : k.Coprime (mover c k m) := by
  unfold mover
  dsimp only
  split
  · exact ‹_›
  · simp

def representative (c k m : ℕ) := (m*(mover c k m)^2)%k

/- Encode the two coordinates of a phase in one natural number. The bias
   makes both entries nonnegative, and the low coordinate still fits after
   adding all k terms of a Gauss sum. -/
def size1 : ℕ := 35184372088832
def size2 : ℕ := 72057594037927936
def biased (z : Pt) : ℕ :=
  (z.1+size1).toNat + size2 * (z.2+size1).toNat
def pointN (k : ℕ) : ℕ → ℕ
  | 0 => biased (unitAt k 0)
  | x+1 => biased (unitAt k (x+1))
def countN (k r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => Nat.add (countN k r j) (pointN k (Nat.mod (Nat.mul r (Nat.mul j j)) k))
/- A quadratic phase repeats after k/gcd(k,r). Inside one period,
   opposite indices give the same phase. -/
def periodTotal (k r : ℕ) : ℕ :=
  let g := Nat.gcd k r
  let t := k/g
  g * (countN k r (t/2+1) + countN k r (t-t/2) - pointN k 0)

def entryN (k r i : ℕ) := pointN k (r*i^2%k)

theorem countN_sum (k r t : ℕ) :
    countN k r t = ∑ i ∈ Finset.range t, entryN k r i := by
  induction t with
  | zero => simp [countN]
  | succ n ih =>
    rw [countN,Nat.add_eq,ih,Finset.sum_range_succ,entryN,pow_two]
    rfl

theorem add_period {k r t : ℕ} (ht : k ∣ r*t) (a b : ℕ) :
    entryN k r (t*b+a) = entryN k r a := by
  obtain ⟨c,hc⟩ := ht
  unfold entryN
  rw [show r*(t*b+a)^2 = r*a^2 + k*(c*(b*(t*b+2*a))) by
    rw [← mul_assoc k c,← hc];ring,Nat.add_mul_mod_self_left]

theorem reflect_entry {k r t : ℕ} (ht : k ∣ r*t) {a b : ℕ} (hab : a+b=t) :
    entryN k r a = entryN k r b := by
  have ha : k ∣ r*a^2 + r*a*b := by
    rw [show r*a^2+r*a*b=r*t*a by rw [← hab];ring]
    exact dvd_mul_of_dvd_left ht _
  have hb : k ∣ r*b^2 + r*a*b := by
    rw [show r*b^2+r*a*b=r*t*b by rw [← hab];ring]
    exact dvd_mul_of_dvd_left ht _
  have he : r*a^2 + r*a*b ≡ r*b^2 + r*a*b [MOD k] := by
    rw [Nat.ModEq,Nat.mod_eq_zero_of_dvd ha,Nat.mod_eq_zero_of_dvd hb]
  exact congrArg (pointN k) (Nat.ModEq.add_right_cancel' _ he)

theorem period_total_eq {k : ℕ} (hk : 0 < k) (r : ℕ) : periodTotal k r = countN k r k := by
  let g := Nat.gcd k r
  let t := k/g
  have h0 : 0 < t := Nat.div_gcd_pos_of_pos_left r hk
  have hgt : t*g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k r)
  have hd : k ∣ r*t := by
    obtain ⟨c,hc⟩ := Nat.gcd_dvd_right k r
    exact ⟨c,by change r = g*c at hc; rw [hc,mul_comm g c,mul_assoc,mul_comm g t,hgt,mul_comm]⟩
  have hr (m : ℕ) : countN k r (t*m) = m * countN k r t := by
    induction m with
    | zero => simp [countN]
    | succ m ih =>
      rw [Nat.mul_succ,Nat.succ_mul,countN_sum,Finset.sum_range_add,← countN_sum,ih,
        countN_sum k r t]
      exact congrArg (_ + ·) (Finset.sum_congr rfl (fun a _ ↦ add_period hd a m))
  have hw : countN k r k = g * countN k r t := hgt ▸ hr g
  let a := t/2+1
  let b := t-a
  have h : a+b=t := by unfold a b;omega
  have hb : b+1=t-t/2 := by unfold b a;omega
  have he : countN k r t + pointN k 0 = countN k r a + countN k r (b+1) := by
    rw [countN_sum,← h,Finset.sum_range_add,countN_sum k r a,countN_sum k r (b+1),
      Finset.sum_range_succ' (entryN k r) b,add_assoc]
    apply congrArg ((∑ i ∈ Finset.range a, entryN k r i) + ·)
    rw [← Finset.sum_range_reflect (fun i ↦ entryN k r (i+1)) b]
    rw [show entryN k r 0 = pointN k 0 by simp [entryN]]
    apply congrArg (· + pointN k 0)
    · apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      exact reflect_entry hd (by omega)
  rw [hb] at he
  change g * (countN k r a + countN k r (t-t/2) - pointN k 0) = _
  rw [← he,Nat.add_sub_cancel,hw]

def fromN (k a : ℕ) : Pt :=
  (Int.subNatNat (a % size2) (k*size1),Int.subNatNat (a / size2) (k*size1))
def compressed (k r : ℕ) : Pt :=
  fromN k (periodTotal k r)

open Complex
theorem coord_aux (z : Pt) (p : ℂ) (hp : ‖p‖ = 1) (h : ‖p-Wt.point z‖ ≤ 4000/(D:ℝ)) :
    |z.1| ≤ (size1 : ℤ) ∧ |z.2| ≤ (size1 : ℤ) := by
  have hn : ‖Wt.point z‖ ≤ 2 := by
    rw [norm_sub_rev] at h
    have he := (norm_sub_norm_le (Wt.point z) p).trans h
    rw [hp] at he
    have h' : 4000/(D:ℝ) ≤ 1 := by norm_num [D]
    linarith only [he,h']
  have a := (abs_re_le_norm (Wt.point z)).trans hn
  have b := (abs_im_le_norm (Wt.point z)).trans hn
  rw [Wt.point_re,abs_div,abs_of_pos D_real,div_le_iff₀ D_real] at a
  rw [Wt.point_im,abs_div,abs_of_pos D_real,div_le_iff₀ D_real] at b
  have hb : (2:ℝ)*D ≤ size1 := by norm_num [D,size1]
  exact ⟨by exact_mod_cast a.trans hb,by exact_mod_cast b.trans hb⟩

theorem coord_limit {k j : ℕ} (hk : 0 < k) (hu : k ≤ 480) (hj : j < k) :
    |(unitAt k j).1| ≤ (size1 : ℤ) ∧ |(unitAt k j).2| ≤ (size1 : ℤ) :=
  coord_aux _ (oneRoot k^j) (by rw [norm_pow,norm_oneRoot,one_pow]) (unit_bound hk hu hj)

theorem pointN_eq (k j : ℕ) : pointN k j = biased (unitAt k j) := by
  cases j <;> rfl

theorem compressed_eq {k : ℕ} (hk : 0 < k) (hu : k ≤ 480) (r : ℕ) :
    compressed k r = samples k (unitAt k) r := by
  let f := fun j ↦ unitAt k (r*j^2%k)
  have hh (n : ℕ) : ∃ x y : ℕ, countN k r n = x+size2*y ∧ x ≤ n*(2*size1) ∧
      (acc f n).1 + (n:ℤ)*size1 = x ∧ (acc f n).2 + (n:ℤ)*size1 = y := by
    induction n with
    | zero => exact ⟨0,0,by simp [countN,acc]⟩
    | succ n ih =>
      obtain ⟨x,y,hx,hb,ha,hc⟩ := ih
      have hp : |(f n).1| ≤ (size1:ℤ) ∧ |(f n).2| ≤ (size1:ℤ) :=
        coord_limit hk hu (Nat.mod_lt _ hk)
      simp only [abs_le] at hp
      refine ⟨x+((f n).1+size1).toNat,y+((f n).2+size1).toNat,?_,?_,?_,?_⟩
      · rw [countN,Nat.add_eq,pointN_eq,show Nat.mod (Nat.mul r (Nat.mul n n)) k = r*(n*n)%k from rfl,
          ← pow_two,hx,biased]
        unfold f
        ring
      · rw [Nat.succ_mul]
        omega
      · rw [acc]
        dsimp only
        push_cast
        rw [add_mul,one_mul]
        omega
      · rw [acc]
        dsimp only
        push_cast
        rw [add_mul,one_mul]
        omega
  obtain ⟨x,y,hx,hb,ha,hc⟩ := hh k
  have hl : x < size2 := by unfold size1 size2 at *; omega
  rw [compressed,period_total_eq hk]
  change fromN k (countN k r k) = acc f k
  rw [hx,fromN,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt hl,zero_add]
  apply Prod.ext <;> simp only [Int.subNatNat_eq_coe, Nat.cast_mul] <;> omega

def sampleZ (c k m : ℕ) :=
  lookupPt (compressed k) (representative c k m)

def sampleG (c k m : ℕ) := (k:ℂ)⁻¹*Wt.point (sampleZ c k m)

lemma orbit_sample {k : ℕ} (hk : 0 < k) (c h j : ℕ) :
    gauss (k,h) j = (k:ℂ)⁻¹*Wt.z k (representative c k (j*h%k)) := by
  have ht := unit_square_gauss hk (mover_unit c k (j*h%k)) (j*h%k) 1
  rw [gauss_eval hk,gauss_eval hk,one_mul,one_mul,Nat.mod_mod,Nat.mod_mod] at ht
  rw [gauss_eval hk]
  exact ht.symm

lemma samples_error {k : ℕ} (hk : 0 < k) (hu : k ≤ 480) (m : ℕ) :
    ‖Wt.z k m-Wt.point (Wt.samples k (unitAt k) m)‖ ≤ (k:ℝ) * (4000/(D:ℝ)) := by
  rw [Wt.samples,point_acc,Wt.z,← Finset.sum_sub_distrib]
  have h (a : ℕ) : ‖oneRoot k ^ (m*a^2%k) - Wt.point (unitAt k (m*a^2%k))‖ ≤ 4000/(D:ℝ) :=
    unit_bound hk hu (Nat.mod_lt _ hk)
  simpa using norm_sum_le_of_le (Finset.range k) (fun a _ ↦ h a)

lemma sample_error {k : ℕ} (hk : 0 < k) (hu : k ≤ 480) (c h j : ℕ) :
    ‖gauss (k,h) j - sampleG c k (j*h%k)‖ ≤ 4000/(D:ℝ) := by
  rw [sampleG,sampleZ,lookupPt_eq,compressed_eq hk hu,orbit_sample hk c,← mul_sub,norm_mul,norm_inv,norm_natCast]
  exact (mul_le_mul_of_nonneg_left (samples_error hk hu _) (by positivity : 0 ≤ (k:ℝ)⁻¹)).trans
    (inv_mul_cancel_left₀ (show (k:ℝ) ≠ 0 by positivity) _).le

def simAtom (c k h p j : ℕ) := ((wt p j:ℂ)/D)*sampleG c k (j*h%k)

lemma sim_error {k p j : ℕ} (hk : 0 < k) (hu : k ≤ 480) (hp : p ∈ smoothers)
    (hj : 0 < j) (c h : ℕ) :
    ‖atom k h p j - simAtom c k h p j‖ ≤ 4002/(D:ℝ) := by
  have he : atom k h p j - simAtom c k h p j =
      ((factor p j-(wt p j:ℝ)/D:ℝ):ℂ) * gauss (k,h) j +
      (((wt p j:ℝ)/D:ℝ):ℂ) * (gauss (k,h) j - sampleG c k (j*h%k)) := by
    unfold atom simAtom
    push_cast
    ring
  obtain ⟨h1,h2⟩ := wt_error hp hj
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ)≤(wt p j:ℝ)/D)]
  refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (gauss_bound hk h j)).trans h1)
    ((mul_le_of_le_one_left (norm_nonneg _) h2).trans (sample_error hk hu _ _ _))).trans ?_
  exact le_of_eq (by ring)

def totalZ (c k h p : ℕ) : Pt :=
  Wt.acc (fun i ↦ Wt.mult (wt p (i+1)) (sampleZ c k ((i+1)*h%k))) (terms p)

def simLead (k : ℕ) (z : Pt) := -(Wt.point z / D / (k:ℂ))

lemma simLead_eq (c k h p : ℕ) :
    simLead k (totalZ c k h p) = -(∑ i ∈ Finset.range (terms p), simAtom c k h p (i+1)) := by
  rw [simLead,totalZ,point_acc,Finset.sum_div,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [point_mult,simAtom,sampleG]
  ring

theorem simLead_error {k p : ℕ} (hk : 0 < k) (hu : k ≤ 480) (hp : p ∈ smoothers) (c h : ℕ) :
    ‖leadCut k h ((p:ℝ)/1000) - simLead k (totalZ c k h p)‖ ≤ 10/1000000 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (short k h p) _).trans
    ((add_le_add (short_bound hk hp h) le_rfl).trans ?_)
  rw [simLead_eq,short,norm_sub_rev,← neg_sub_neg,neg_neg,neg_neg,← Finset.sum_sub_distrib]
  have hs := norm_sum_le_of_le (Finset.range (terms p))
    (fun i _ ↦ sim_error hk hu hp (Nat.succ_pos i) c h)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  have hn : (terms p:ℝ) ≤ 1024 := by exact_mod_cast terms_le p
  unfold D at hs
  push_cast at hs
  linarith

end A276517.Arc

/-! A lower bound for the credit, in millionths. -/
namespace A276517.Arc

def adjustment (k : ℕ) : ℕ := if k%4=0 then 8 else 1
def feeNum (r p : ℕ) := 16*r^3*p
def feeDen (k p : ℕ) := 1000*700^4*adjustment k*(1000-p)
def feeRoot (r p : ℕ) := Nat.sqrt (10^12*1000*r/(1000-p))+1
def feeNat (k r p : ℕ) := feeNum r p * feeRoot r p / feeDen k p
def totalFee (k r p : ℕ) := 590*(1000-p)+feeNat k r p
def allowance (k r p : ℕ) := 176426-totalFee k r p

lemma adj_eq (k : ℕ) : (adjustment k:ℝ) = gain k := by
  simp [adjustment,gain,Nat.dvd_iff_mod_eq_zero,apply_ite]

lemma feeRoot_ceil {p : ℕ} (hp : p < 1000) (r : ℕ) :
    1000000*Real.sqrt ((1000:ℝ)*r/(1000-p)) ≤ (feeRoot r p:ℝ) := by
  have hq : 0 < 1000-(p:ℝ) := sub_pos.mpr (by exact_mod_cast hp)
  have he : 10^12*1000*r < (feeRoot r p)^2 * (1000-p) :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hp)).mp (Nat.lt_succ_sqrt' _)
  have ht : (10:ℝ)^12*1000*r < (feeRoot r p:ℝ)^2 * (1000-(p:ℝ)) := by
    have hf : (10:ℝ)^12*1000*r < (feeRoot r p:ℝ)^2 * ((1000-p:ℕ):ℝ) := by exact_mod_cast he
    rwa [Nat.cast_sub hp.le,Nat.cast_ofNat] at hf
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ hq]
  linarith

lemma feeDen_pos {p : ℕ} (hp : p < 1000) (k : ℕ) : 0 < feeDen k p := by
  have ha : 0 < adjustment k := by unfold adjustment;split <;> decide
  have : 0 < 1000-p := Nat.sub_pos_of_lt hp
  unfold feeDen
  positivity

lemma fee_eq {p : ℕ} (hp : p < 1000) (k : ℕ) {r : ℕ} (hr : 0 < r) :
    fourthFactor k 700 (((r-1:ℕ):ℝ)+1)*moment ((p:ℝ)/1000) =
      feeNum r p * Real.sqrt ((1000:ℝ)*r/(1000-p))/feeDen k p := by
  have ht : (p:ℝ)<1000 := by exact_mod_cast hp
  have hf : 0 < 1-(p:ℝ)/1000 := by linarith
  have hg := gain_pos k
  have hs : Real.sqrt ((1000:ℝ)*r/(1000-p)) =
      Real.sqrt r / Real.sqrt (1-(p:ℝ)/1000) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  have hv : ((r-1:ℕ):ℝ)+1 = r := by exact_mod_cast Nat.sub_add_cancel hr
  rw [hv,hs,moment,fourthFactor,feeNum,feeDen]
  push_cast [Nat.cast_sub hp.le]
  rw [adj_eq]
  have hu : 0 < 1000-(p:ℝ) := by linarith
  have hh := Real.sqrt_pos.mpr hf
  field_simp
  ring

lemma fee_rounded {p : ℕ} (hp : p < 1000) (k : ℕ) {r : ℕ} (hr : 0 < r) :
    1000000*(fourthFactor k 700 (((r-1:ℕ):ℝ)+1)*moment ((p:ℝ)/1000)) ≤
      (feeNat k r p:ℝ)+1 := by
  have hd := feeDen_pos hp k
  have hh : feeNum r p * feeRoot r p < (feeNat k r p+1) * feeDen k p :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  rw [fee_eq hp k hr,← mul_div_assoc,div_le_iff₀ (by positivity),mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (feeRoot_ceil hp _) (by positivity)).trans
    (by exact_mod_cast hh.le)

lemma allowance_credit {k p r : ℕ} (hp : p ∈ smoothers) (hr : 0 < r)
    (hq : totalFee k r p ≤ 176426) :
    (allowance k r p:ℝ)/1000000 ≤ credit k (r-1) p := by
  have ht : p < 1000 := by
    simp only [smoothers,Finset.mem_insert,Finset.mem_singleton] at hp
    omega
  have hb := fee_rounded ht k hr
  rw [allowance,Nat.cast_sub hq,totalFee,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub ht.le,credit]
  push_cast
  linarith

end A276517.Arc

/-! From the simulated sum to outward-rounded decimal coordinates. -/
namespace A276517.Arc
open Wt Complex

def integerPart (k : ℕ) (x : ℤ) := (-x)/((k:ℤ)*10^18)
def decimal (x : ℤ) := (x:ℝ)/1000000

lemma simLead_re {k : ℕ} (hk : 0 < k) (s : Pt) :
    (simLead k s).re = -(s.1:ℝ)/((k:ℝ)*10^18)/1000000 := by
  simp [simLead,div_eq_mul_inv,mul_re,mul_im,Wt.point_re,Wt.point_im,D]
  field_simp
  ring

lemma simLead_im {k : ℕ} (hk : 0 < k) (s : Pt) :
    (simLead k s).im = -(s.2:ℝ)/((k:ℝ)*10^18)/1000000 := by
  simp [simLead,div_eq_mul_inv,mul_re,mul_im,Wt.point_re,Wt.point_im,D]
  field_simp
  ring

lemma integerPart_bound {k : ℕ} (hk : 0 < k) (x : ℤ) :
    |-(x:ℝ)/((k:ℝ)*10^18)/1000000 - decimal (integerPart k x)| ≤ 1/1000000 := by
  have hh := ediv_real (-x) (by positivity : 0 < (k:ℤ)*10^18)
  rw [Int.cast_neg,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat] at hh
  rw [decimal,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<1000000)]
  exact div_le_div_of_nonneg_right hh (by norm_num)

def within (z : ℂ) (x y : ℤ) : Prop :=
  |z.re - decimal x| ≤ 11/1000000 ∧ |z.im - decimal y| ≤ 11/1000000

lemma sim_within {k : ℕ} (hk : 0 < k) {s : Pt} {z : ℂ}
    (hs : ‖z - simLead k s‖ ≤ 10/1000000) :
    within z (integerPart k s.1) (integerPart k s.2) := by
  have hr := (abs_re_le_norm _).trans hs
  have hi := (abs_im_le_norm _).trans hs
  rw [sub_re,simLead_re hk] at hr
  rw [sub_im,simLead_im hk] at hi
  exact ⟨(abs_sub_le _ _ _).trans ((add_le_add hr (integerPart_bound hk _)).trans (by norm_num)),
    (abs_sub_le _ _ _).trans ((add_le_add hi (integerPart_bound hk _)).trans (by norm_num))⟩

def margin (x : ℤ) := |x|+11

lemma margin_abs {t : ℝ} {x : ℤ} (ht : |t - decimal x| ≤ 11/1000000) :
    |t| ≤ (margin x:ℝ)/1000000 := by
  have hh := abs_add_le (t-decimal x) (decimal x)
  rw [sub_add_cancel,decimal,abs_div,abs_of_pos (by norm_num : (0:ℝ)<1000000)] at hh
  unfold decimal at ht
  unfold margin
  push_cast
  linarith

lemma upper_re {z : ℂ} {x y : ℤ} (ht : within z x y) :
    z.re ≤ ((x:ℝ)+11)/1000000 := by
  have hr := (abs_le.mp ht.1).2
  rw [decimal] at hr
  linarith

lemma margin_sq {t : ℝ} {x : ℤ} (ht : |t - decimal x| ≤ 11/1000000) :
    t^2 ≤ ((margin x:ℝ)/1000000)^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (margin_abs ht) _

end A276517.Arc

/-! Three integer comparisons suffice to certify each phase band. -/
namespace A276517.Arc

def circleTest (k lo a : ℕ) (x y : ℤ) : Prop :=
  (margin x^2+margin y^2)*k ≤ (a:ℤ)^2*lo

def factor1000 (k : ℕ) : ℤ := if special k then 570 else 1000

def lineTest (k a : ℕ) (x y : ℤ) : Prop :=
  max 0 (x+11)*factor1000 k + max 0 (min 0 (x+11)+margin y)*354 ≤ 1000*(a:ℤ)

def quadTest (a l m : ℕ) (x y : ℤ) : Prop :=
  0 < l ∧ l < m ∧ m ≤ 1000000000 ∧
  2*(margin x^2*(m:ℤ)+margin y^2*l)*((m:ℤ)-l)+((l:ℤ)+m)^2*l*m ≤
    8*(a:ℤ)*l*m*((m:ℤ)-l)

def formTest (k lo a l m : ℕ) (x y : ℤ) : Prop :=
  circleTest k lo a x y ∨ lineTest k a x y ∨ quadTest a l m x y

instance (k lo a l m : ℕ) (x y : ℤ) : Decidable (formTest k lo a l m x y) := by
  unfold formTest circleTest lineTest quadTest; infer_instance

variable {z : ℂ} {x y : ℤ} {k h lo a l m : ℕ}

lemma circle_ok (hw : within z x y) (ht : circleTest k lo a x y) :
    ‖z‖^2*k ≤ ((a:ℝ)/1000000)^2*lo := by
  have hh : ((margin x:ℝ)^2+(margin y:ℝ)^2)*k ≤ (a:ℝ)^2*lo := by
    unfold circleTest at ht
    exact_mod_cast ht
  rw [Complex.sq_norm,Complex.normSq_apply,← sq,← sq]
  refine (mul_le_mul_of_nonneg_right (add_le_add (margin_sq hw.1)
    (margin_sq hw.2)) (by positivity : 0 ≤ (k:ℝ))).trans ?_
  linarith only [hh]

lemma factor1000_ok (hh : h ≤ k) (hc : k.Coprime h) :
    realCap k h = (factor1000 k:ℝ)/1000 := by
  simp only [realCap,chart_special hh hc,factor1000]
  split <;> norm_num

lemma line_ok (hw : within z x y) (hh : h ≤ k) (hc : k.Coprime h)
    (ht : lineTest k a x y) : straight k h z ≤ (a:ℝ)/1000000 := by
  have hb : max 0 ((x:ℝ)+11)*(factor1000 k:ℝ) +
      max 0 (min 0 ((x:ℝ)+11)+(margin y:ℝ))*354 ≤ 1000*(a:ℝ) := by
    unfold lineTest at ht
    exact_mod_cast ht
  have ha : max 0 z.re ≤ max 0 ((x:ℝ)+11)/1000000 := by
    rw [← max_div_div_right (by norm_num : (0:ℝ)≤1000000),zero_div]
    exact max_le_max le_rfl (upper_re hw)
  have hi : max 0 (min 0 z.re + |z.im|) ≤
      max 0 (min 0 ((x:ℝ)+11)+(margin y:ℝ))/1000000 := by
    rw [← max_div_div_right (by norm_num : (0:ℝ)≤1000000),zero_div,add_div,
      ← min_div_div_right (by norm_num : (0:ℝ)≤1000000),zero_div]
    exact max_le_max le_rfl (add_le_add (min_le_min le_rfl (upper_re hw)) (margin_abs hw.2))
  have hf : 0 ≤ realCap k h := by unfold realCap;split <;> norm_num
  unfold straight
  refine (add_le_add (mul_le_mul_of_nonneg_right ha hf)
    (mul_le_mul_of_nonneg_right hi (by norm_num : (0:ℝ)≤354/1000))).trans ?_
  rw [factor1000_ok hh hc]
  linarith only [hb]

lemma quad_ok (hw : within z x y) (ht : quadTest a l m x y) :
    parabola z l m ≤ (a:ℝ)/1000000 := by
  obtain ⟨hl,hm,_,ht⟩ := ht
  have hf : 2*((margin x:ℝ)^2*m+(margin y:ℝ)^2*l)*((m:ℝ)-l)+((l:ℝ)+m)^2*l*m ≤
      8*(a:ℝ)*l*m*((m:ℝ)-l) := by exact_mod_cast ht
  have hl' : (0:ℝ) < l := by positivity
  have hm' : (l:ℝ) < m := by exact_mod_cast hm
  have ht' := sub_pos.mpr hm'
  have h0 : 0 < m := hl.trans hm
  unfold parabola
  dsimp only
  refine (add_le_add (add_le_add
    (div_le_div_of_nonneg_right (margin_sq hw.1) (by positivity))
    (div_le_div_of_nonneg_right (margin_sq hw.2) (by positivity))) le_rfl).trans ?_
  rw [← sub_div]
  field_simp
  linarith only [hf]

end A276517.Arc

/-! A uniform integer verifier for all residual phase tests. -/
namespace A276517.Arc

def checkBand (c k h lo hi p l m : ℕ) : Prop :=
  let z := totalZ c k h p
  0 < hi ∧ totalFee k hi p ≤ 176426 ∧
    formTest k lo (allowance k hi p) l m (integerPart k z.1) (integerPart k z.2)

instance (c k h lo hi p l m : ℕ) : Decidable (checkBand c k h lo hi p l m) := by
  unfold checkBand;infer_instance

theorem checkBand_valid {c k h lo hi p l m : ℕ} (hk : 0 < k) (hu : k ≤ 480)
    (hr : rep k h) (hp : p ∈ smoothers)
    (ht : checkBand c k h lo hi p l m) : bandCell k h lo hi p := by
  obtain ⟨h1,h2,h3⟩ := ht
  have ha := allowance_credit hp h1 h2
  have hv := sim_within hk (simLead_error hk hu hp c h)
  refine ⟨le_trans (by positivity) ha,?_⟩
  rcases h3 with hh|hh|hh
  · exact Or.inl ((circle_ok hv hh).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha _) (by positivity)))
  · exact Or.inr (Or.inl ((line_ok hv hr.1.le hr.2.1 hh).trans ha))
  · exact Or.inr (Or.inr ⟨l,m,hh.1,hh.2.1,hh.2.2.1,(quad_ok hv hh).trans ha⟩)

abbrev PairChoice := ℕ → ℕ → ℕ × ℕ

def checkRow (k c : ℕ) (f : PairChoice) : Prop :=
  0 < k → bandLow k < bandTop k →
  ∀ h ∈ Finset.range k, k.gcd h = 1 → h ≤ representative c k h →
    (let lm := f (firstChoice k) h
     checkBand c k h (bandLow k) (bandSplit k) (firstChoice k) lm.1 lm.2) ∧
    (bandSplit k < bandTop k →
      let lm := f 930 h
      checkBand c k h (bandSplit k) (bandTop k) 930 lm.1 lm.2)

instance (k c : ℕ) (f : PairChoice) : Decidable (checkRow k c f) := by
  unfold checkRow;infer_instance

lemma rep_min {k h : ℕ} (hk : 0 < k) (hr : rep k h) (c : ℕ) :
    h ≤ representative c k h := by
  have hm := mover_unit c k h
  have h1 : k.Coprime (mover c k h%k) := by
    change k.gcd _ = 1
    rw [Nat.gcd_comm,← Nat.gcd_rec]
    exact hm
  have h2 := hr.2.2 _ (Finset.mem_range.mpr (Nat.mod_lt _ hk)) h1
  unfold representative
  exact h2.trans_eq (((Nat.mod_modEq _ k).pow 2).mul_left h)

lemma checks_suffice (hc : ∀ k : ℕ, k < 481 → ∃ c f, checkRow k c f) : OrbitChecks := by
  intro k hk hu h0 h hr
  obtain ⟨c,f,he⟩ := hc k hu
  have hb := he hk h0 h (Finset.mem_range.mpr hr.1) hr.2.1 (rep_min hk hr c)
  exact ⟨checkBand_valid hk (by omega) hr (firstChoice_mem k) hb.1,
    fun hs ↦ checkBand_valid hk (by omega) hr (by decide) (hb.2 hs)⟩

end A276517.Arc

/-! Each block has a separate checked proof. -/
namespace A276517.Arc

section ComputeBands

def sectionCheck (a b : ℕ) (data : ℕ → ℕ × PairChoice) : Prop :=
  ∀ i ∈ Finset.range b, checkRow (a+i) (data (a+i)).1 (data (a+i)).2

instance (a b : ℕ) (data : ℕ → ℕ × PairChoice) : Decidable (sectionCheck a b data) := by
  unfold sectionCheck;infer_instance

def covered (n : ℕ) : Prop := ∀ k : ℕ, k < n → ∃ c f, checkRow k c f

theorem coveredZero : covered 0 := by intro k hk; omega

lemma cover_more {a b : ℕ} {data : ℕ → ℕ × PairChoice}
    (h : covered a) (ht : sectionCheck a b data) : covered (a+b) := by
  intro k hk
  by_cases he : k < a
  · exact h k he
  · have hf := ht (k-a) (Finset.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le (by omega : a ≤ k)] at hf
    exact ⟨_,_,hf⟩

def rows0 (k : ℕ) : ℕ × PairChoice :=
  if k=1 then (0x1,fun _ _ ↦ (0,0)) else
  if k=2 then (0x101,fun _ _ ↦ (0,0)) else
  if k=3 then (0x10101,fun _ _ ↦ (0,0)) else
  if k=4 then (0x1010101,fun _ _ ↦ (0,0)) else
  if k=5 then (0x202010101,fun _ _ ↦ (0,0)) else
  if k=6 then (0x10101010101,fun _ _ ↦ (0,0)) else
  if k=7 then (0x2030301020101,fun _ _ ↦ (0,0)) else
  if k=8 then (0x101010101010101,fun _ _ ↦ (0,0)) else
  if k=9 then (0x40201020401010101,fun _ _ ↦ (0,0)) else
  if k=10 then (0x3030303010101010101,fun _ _ ↦ (0,0)) else
  if k=11 then (0x304050402030502010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel0 : PLift (sectionCheck 0 12 rows0) := ⟨by decide +kernel⟩
theorem done0 : covered 12 := cover_more coveredZero kernel0.down

def rows1 (k : ℕ) : ℕ × PairChoice :=
  if k=12 then (0x10101010101010101010101,fun p h ↦ if p=980 ∧ h=7 then (57628,330488) else if p=980 ∧ h=5 then (57628,330487) else (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel1 : PLift (sectionCheck 12 1 rows1) := ⟨by decide +kernel⟩
theorem done1 : covered 13 := cover_more done0 kernel1.down

def rows2 (k : ℕ) : ℕ × PairChoice :=
  if k=13 then (0x5050204060203040603010101,fun _ _ ↦ (0,0)) else
  if k=14 then (0x505030305030101030501010101,fun _ _ ↦ (0,0)) else
  if k=15 then (0x20202010102020101010201010101,fun p h ↦ if p=930 ∧ h=7 then (25924,390995) else if p=930 ∧ h=2 then (25924,390997) else (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel2 : PLift (sectionCheck 13 3 rows2) := ⟨by decide +kernel⟩
theorem done2 : covered 16 := cover_more done1 kernel2.down

def rows3 (k : ℕ) : ℕ × PairChoice :=
  if k=16 then (0x3010301030103010101010101010101,fun _ _ ↦ (0,0)) else
  if k=17 then (0x405040208050606070703020801030101,fun _ _ ↦ (0,0)) else
  if k=18 then (0x70501070501050701050701010101010101,fun _ _ ↦ (0,0)) else
  if k=19 then (0x6030503070504080206090704020908010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel3 : PLift (sectionCheck 16 4 rows3) := ⟨by decide +kernel⟩
theorem done3 : covered 20 := cover_more done2 kernel3.down

def rows4 (k : ℕ) : ℕ × PairChoice :=
  if k=20 then (0x303030301030103010103010301010101010101,fun p h ↦ if p=992 ∧ h=13 then (71994,345592) else if p=992 ∧ h=3 then (71994,345593) else (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel4 : PLift (sectionCheck 20 1 rows4) := ⟨by decide +kernel⟩
theorem done4 : covered 21 := cover_more done3 kernel4.down

def rows5 (k : ℕ) : ℕ × PairChoice :=
  if k=21 then (0x40402020204010204020101040102010401010101,fun p h ↦ if p=960 ∧ h=10 then (71322,222278) else if p=960 ∧ h=2 then (71322,222279) else (0,0)) else
  if k=22 then (0x9030707050505070309010307050109030109010101,fun _ _ ↦ (0,0)) else
  if k=23 then (0x8030b040307060a050405060908070202010b0a090101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel5 : PLift (sectionCheck 21 3 rows5) := ⟨by decide +kernel⟩
theorem done5 : covered 24 := cover_more done4 kernel5.down

def rows6 (k : ℕ) : ℕ × PairChoice :=
  if k=24 then (0x10101010101010101010101010101010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel6 : PLift (sectionCheck 24 1 rows6) := ⟨by decide +kernel⟩
theorem done6 : covered 25 := cover_more done5 kernel6.down

def rows7 (k : ℕ) : ℕ × PairChoice :=
  if k=25 then (0x707040902020809060203020b0401080c060b010c03010101,fun _ _ ↦ (0,0)) else
  if k=26 then (0x5050b05050b09090707030b01030b0909070703010103010101,fun _ _ ↦ (0,0)) else
  if k=27 then (0x50b040b04020a0801040702020504080a010d0201070d01010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel7 : PLift (sectionCheck 25 3 rows7) := ⟨by decide +kernel⟩
theorem done7 : covered 28 := cover_more done6 kernel7.down

def rows8 (k : ℕ) : ℕ × PairChoice :=
  if k=28 then (0x5050305030301030305050305010301010305050101010101010101,fun p h ↦ if p=992 ∧ h=11 then (79734,307490) else if p=992 ∧ h=5 then (79734,307489) else (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel8 : PLift (sectionCheck 28 1 rows8) := ⟨by decide +kernel⟩
theorem done8 : covered 29 := cover_more done7 kernel8.down

def rows9 (k : ℕ) : ℕ × PairChoice :=
  if k=29 then (0xc0c0306090d020604090a0d070205030b04080a0e050b080e07010101,fun _ _ ↦ (0,0)) else
  if k=30 then (0x70707070107070107010707010701010701010101070101010101010101,fun _ _ ↦ (0,0)) else
  if k=31 then (0xb0d0e0a070602090e030d07090808050c060f0c0b0a020304050f01040101,fun _ _ ↦ (0,0)) else
  if k=32 then (0x503030105030301070307010703070103010501030105010101010101010101,fun _ _ ↦ (0,0)) else
  if k=33 then (0x80408040504020205040104050402020808080805010202050101010501010101,fun _ _ ↦ (0,0)) else
  if k=34 then (0xd0d0d05090d0b0f07090305090b030b010705070f03050f0b0907010f0301010101,fun _ _ ↦ (0,0)) else
  if k=35 then (0x804090402080202090303080402030202080901010903040202030101010301010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel9 : PLift (sectionCheck 29 7 rows9) := ⟨by decide +kernel⟩
theorem done9 : covered 36 := cover_more done8 kernel9.down

def rows10 (k : ℕ) : ℕ × PairChoice :=
  if k=36 then (0x50701050701050701050701070501070501070501070501010101010101010101010101,fun _ _ ↦ (0,0)) else
  if k=37 then (0x606070309070d03020e0b0f100d08110a020c0e090b040f10080a0c120405111205010101,fun _ _ ↦ (0,0)) else
  if k=38 then (0xf0d05030b05090305070d050f0f090b0711010d03091107030f0b110d09070b110101010101,fun _ _ ↦ (0,0)) else
  if k=39 then (0x50405040a050a02020a070401050702040202050a070a0401010705020a070101040701010101,fun p h ↦ if p=930 ∧ h=7 then (22965,281061) else if p=930 ∧ h=2 then (22965,281062) else (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel10 : PLift (sectionCheck 36 4 rows10) := ⟨by decide +kernel⟩
theorem done10 : covered 40 := cover_more done9 kernel10.down

def rows11 (k : ℕ) : ℕ × PairChoice :=
  if k=40 then (0x3030303010303030101030303010103030101010303010101030101010103010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel11 : PLift (sectionCheck 40 1 rows11) := ⟨by decide +kernel⟩
theorem done11 : covered 41 := cover_more done10 kernel11.down

def rows12 (k : ℕ) : ℕ × PairChoice :=
  if k=41 then (0x90f0910070f080d03021210050e0708060511110b0b040d0a1303041402120e060a0c1314010c0101,fun _ _ ↦ (0,0)) else
  if k=42 then (0xb0b050b050501050b050b0b050105050b0b0b0501010501050b0b0101050101010b0101010101010101,fun _ _ ↦ (0,0)) else
  if k=43 then (0x10080a08130a070409130b0512070d040f11030c021014050e090b120d0f0602140e15110603150c010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel12 : PLift (sectionCheck 41 3 rows12) := ⟨by decide +kernel⟩
theorem done12 : covered 44 := cover_more done11 kernel12.down

def rows13 (k : ℕ) : ℕ × PairChoice :=
  if k=44 then (0x909050305070507030501050905070707030909050103030707090503010109010307010109030101010101,fun p h ↦ if p=960 ∧ h=13 then (66369,300924) else if p=960 ∧ h=3 then (66369,300924) else (0,0)) else
  if k=45 then (0xd08020b04020804020202010b0401080d02040202020b01040801040b010202020101010d0101010d01010101,fun _ _ ↦ (0,0)) else
  if k=46 then (0xf0f0b03030b1113050305070911070d15050b13090501110309130f07070d15131511010f0b150d01090d010101,fun _ _ ↦ (0,0)) else
  if k=47 then (0x121016090d110a080616080b150c05130e1512110713070f0d03170509060c040f02020314100a0b0e011704140101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel13 : PLift (sectionCheck 44 4 rows13) := ⟨by decide +kernel⟩
theorem done13 : covered 48 := cover_more done12 kernel13.down

def rows14 (k : ℕ) : ℕ × PairChoice :=
  if k=48 then (0x50105010501050105010501050105010501050105010501010101010101010101010101010101010101010101010101,fun p h ↦ if p=960 ∧ h=17 then (72524,291543) else if p=960 ∧ h=7 then (72524,291544) else (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel14 : PLift (sectionCheck 48 1 rows14) := ⟨by decide +kernel⟩
theorem done14 : covered 49 := cover_more done13 kernel14.down

def rows15 (k : ℕ) : ℕ × PairChoice :=
  if k=49 then (0xc0b04061714021304110d02080317030b14130d03100a0a16090f010911120f0c06020218030810160105121801050101,fun _ _ ↦ (0,0)) else
  if k=50 then (0x707070703150b09130303170d11030915130b030d031117010b131509011711030d0113090b1501110d1703010101010101,fun _ _ ↦ (0,0)) else
  if k=51 then (0x70504050b050e0b040502020e05080b0105040e0b04080b020707070707080e0e0104020202080b040108010e010801010101,fun _ _ ↦ (0,0)) else
  if k=52 then (0x7050b05030b09050b05030b01090b09030707070b03030b09010503050b05090509070707070103090109010103010101010101,fun p h ↦ if p=960 ∧ h=7 then (74614,251129) else if p=960 ∧ h=5 then (74614,251129) else (0,0)) else
  if k=53 then (0x1717150f19100b0f0a0e1110020b1613090a050e0d1118080602071519161413040912050d180c07031404121a0c03081a06010101,fun _ _ ↦ (0,0)) else
  if k=54 then (0x705070b17050d0b01170707131105131101191705070d07171901050b051113071113010b0d011905010507010d1901010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel15 : PLift (sectionCheck 49 6 rows15) := ⟨by decide +kernel⟩
theorem done15 : covered 55 := cover_more done14 kernel15.down

def rows16 (k : ℕ) : ℕ × PairChoice :=
  if k=55 then (0x709060903030e0c06040203020e060c040309040c020e0402020207060311060104060307090e02020c11010107110401011101010101,fun _ _ ↦ (0,0)) else
  if k=56 then (0x505030503030105030305030501050303030505010503030105010105030301050101030305010501010301010105010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel16 : PLift (sectionCheck 55 2 rows16) := ⟨by decide +kernel⟩
theorem done16 : covered 57 := cover_more done15 kernel16.down

def rows17 (k : ℕ) : ℕ × PairChoice :=
  if k=57 then (0xd100d100d10040805100510020207080a05011004070808050202020d0d0d040a0504070a010408050207070a0401080a0701010a01010101,fun _ _ ↦ (0,0)) else
  if k=59 then (0x17120e12190705090c110407031b0d0918060b1115040a1a13030f1b02170e19050c08060d180b1514130f021c0a081a16141d1c10161d10010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel17 : PLift (sectionCheck 57 3 rows17) := ⟨by decide +kernel⟩
theorem done17 : covered 60 := cover_more done16 kernel17.down

def rows18 (k : ℕ) : ℕ × PairChoice :=
  if k=60 then (0x70707070107070707010707070701010707070101070707010101070701010107070101010107010101010701010101010101010101010101010101,fun p h ↦ if p=960 ∧ h=23 then (71482,287087) else if p=960 ∧ h=13 then (71482,287087) else (0,0)) else
  if k=61 then (0xb0b091910091c1918100c1a150e0212051804081b06111a0a15030e0f0216121d1c0d0c130405081b1114060f161d0d130a07141e0317071e17010101,fun _ _ ↦ (0,0)) else
  if k=63 then (0xb0b041305040413020514020b02020d0a040d14010a0402051304020202020d010a0401140b04140d01040a02020201010504130101040101010401010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel18 : PLift (sectionCheck 60 4 rows18) := ⟨by decide +kernel⟩
theorem done18 : covered 64 := cover_more done17 kernel18.down

def rows19 (k : ℕ) : ℕ × PairChoice :=
  if k=64 then (0xb050d030503030107050903070309010d070b03030705010f070f030f070f01050303010b050d010903070109050701030105010d010b010101010101010101,fun _ _ ↦ (0,0)) else
  if k=65 then (0x808080408080304060811040215020210061504030b0c04060206150b020202101003030c1101040715030b060c110210030c0107060111070b01010701010101,fun _ _ ↦ (0,0)) else
  if k=67 then (0x140a190a181920051d181a15062007051b13090c0d1a081504060e10171e0b1f02141113031d0f0c071b090d08041c17160211030f0e12101c16211e120b211f010101,fun _ _ ↦ (0,0)) else
  if k=68 then (0xb0d0f0d090d03050f09070d050b030f0107050903030b050909050b0f03090b07010d070d050d070b0f07030305090f0d0b010901070f01050f0b030701010101010101,fun p h ↦ if p=930 ∧ h=5 then (55462,220571) else if p=930 ∧ h=3 then (55462,220572) else (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel19 : PLift (sectionCheck 64 5 rows19) := ⟨by decide +kernel⟩
theorem done19 : covered 69 := cover_more done18 kernel19.down

def rows20 (k : ℕ) : ℕ × PairChoice :=
  if k=69 then (0x80a0804141407050b1405040e08140202070e0a1105010a1411050808040a0e0502141111070e0a0b08040e070104020b020207110105040b11070a0b010e010b01010101,fun _ _ ↦ (0,0)) else
  if k=71 then (0x81714040d1609181507160a1d11030205101a1d0d0a1a0b1e20111f0f12040c101e0c191b0e22201407230b1c0e1c0509211715021f121b06131322081803010f192321060101,fun _ _ ↦ (0,0)) else
  if k=72 then (0x70501070501070501070501070501070501070501070501050701050701050701050701050701050701050701050701010101010101010101010101010101010101010101010101,fun _ _ ↦ (0,0)) else
  if k=73 then (0x1b061e171b1f19030906160f21231e1902020d171d0d1a1514110a18051f1c23082005200c0b0c03041a220b0916151d111c0e14240e13131207040f210a1018081222012407100101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel20 : PLift (sectionCheck 69 6 rows20) := ⟨by decide +kernel⟩
theorem done20 : covered 75 := cover_more done19 kernel20.down

def rows21 (k : ℕ) : ℕ × PairChoice :=
  if k=75 then (0x81607040207080b040216100b04020202021001081604100107130410020d07160b020202130b010804130b01160d0813010d07101302020b10130107080d0101160d0101010d01010101,fun _ _ ↦ (0,0)) else
  if k=76 then (0xf0f050d0b050303050b11050d09090307050107050d0705030f0b0f0909070b03070d110b01050d1103090909110b070d030f0f0f0b0f11010d03091107010b07110d010101110101010101,fun p h ↦ if p=930 ∧ h=13 then (61810,224346) else if p=930 ∧ h=7 then (61810,224346) else (0,0)) else
  if k=77 then (0xf1805180d08030c050a02080f040d0c0308020a05031a04030f1804130a0c060303020802020f050d030501130d0604051a0318110c020202131a0a130601061101041a110101041101010101,fun _ _ ↦ (0,0)) else
  if k=79 then (0x200e25101e1f1307251722151b210a080c1f020f1305191826030e1e072214240f1903152409091c11210d110a060b1d120d0c1a201016171b080205260b14041d1c2706121a161823042701230101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel21 : PLift (sectionCheck 75 5 rows21) := ⟨by decide +kernel⟩
theorem done21 : covered 80 := cover_more done20 kernel21.down

def rows22 (k : ℕ) : ℕ × PairChoice :=
  if k=80 then (0x7030703030303030b0107030703030303010b0107030b0303030b010b0107030b0303010b010b0103030303010107010101030303010101070101010303010101010101010103010101010101010101,fun p h ↦ if p=960 ∧ h=17 then (70489,290082) else if p=960 ∧ h=7 then (70490,290087) else (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel22 : PLift (sectionCheck 80 1 rows22) := ⟨by decide +kernel⟩
theorem done22 : covered 81 := cover_more done21 kernel22.down

def rows23 (k : ℕ) : ℕ × PairChoice :=
  if k=81 then (0x160b050b040b11230404220b1d2004230a020e020a220d081c1a012026041017070a13021f07020216050811040d1d08140e0a1a1c0105100d261f0225080117140719050d132501281901072801010101,fun _ _ ↦ (0,0)) else
  if k=83 then (0x925272526160f1703260e1624221d1718281f131207060b23240d22111d041e210c08281b1f0a13020927070f030e0b1918151206230d110421101b1402051e1c19150c1a081014051c291a200a2920010101,fun _ _ ↦ (0,0)) else
  if k=84 then (0xb0b050b0505010b0b050b0505010b050b0b0505010b050b05050b010b050b05050b010b010b050501010b010b0505010105010b050b010105010b050b0101010101050b01010101010101010101010101010101,fun p h ↦ if p=960 ∧ h=13 then (72502,261064) else if p=960 ∧ h=11 then (72502,261065) else (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel23 : PLift (sectionCheck 81 4 rows23) := ⟨by decide +kernel⟩
theorem done23 : covered 85 := cover_more done22 kernel23.down

def rows24 (k : ℕ) : ℕ × PairChoice :=
  if k=85 then (0xd0d0d13040d0613180c12130e06041202181d0202090c13080718031d0c17120602060c041d0e0602020909070c03120e070107041803031d170602080e0209080317010401070c08040317080701010801010101,fun _ _ ↦ (0,0)) else
  if k=87 then (0xd0d1108141107081a1417170a071404050d080a021a0b17140a040b011411040a110d0d1704070a0202021a050b0e1a17140b050804070b0801110a1a170e0202050e110b0d0708051a0e0401070e0501010e01010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel24 : PLift (sectionCheck 85 3 rows24) := ⟨by decide +kernel⟩
theorem done24 : covered 88 := cover_more done23 kernel24.down

def rows25 (k : ℕ) : ℕ × PairChoice :=
  if k=88 then (0x9090509070505030305010709050907050303050501070507090905030705070107050303090309070507010503030305070907090901050303070107010909090103030107010101010109010307010101010101010101,fun p h ↦ if p=980 ∧ h=17 then (77459,278201) else if p=980 ∧ h=15 then (77459,278201) else (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel25 : PLift (sectionCheck 88 1 rows25) := ⟨by decide +kernel⟩
theorem done25 : covered 89 := cover_more done24 kernel25.down

def rows26 (k : ℕ) : ℕ × PairChoice :=
  if k=89 then (0x221422111f14050a290d271125121f242317181d1c02150a0b1b292a070d26052725131806212a261606191928281a242b04231a0f170c09082b031d041e1c121002151b070f1321160e0b0c2c09031e1008200e2c01200101,fun _ _ ↦ (0,0)) else
  if k=91 then (0x130f0b1d060b05190b03100c02050b1204050f030202190c16030804050313131d04060c1d19030512021008020916060303040106080f041206100c131d06090212020216032016090f1019010120050809200104012001010101,fun _ _ ↦ (0,0)) else
  if k=92 then (0x130f0b0f150b11030903050b0711071309050b03110501070d0913110f070d0d051511050d0b15130b090d0507010f11110303091313050f0b070907030d15150f13091501110301150f070b0515130d03010f09010d010101010101,fun _ _ ↦ (0,0)) else
  if k=93 then (0x131c0b19040d050e0e080d0a0a16071c13191602020d02160a050e0d041c01070d1313070e0a16041008191608021905100d13050a19070b1004051308010b0e0e0a02190207081c0b07040b08051c0110010b01101c04161001010101,fun _ _ ↦ (0,0)) else
  if k=95 then (0x92115210615171a0303041206150e1a120b02030302101207060715060e070d1009040b08021c0821031a02020802091706170304070912010610070e070e0d04101c091a0202170b0809010d0e0e080121040b010d1c0104011c08010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel26 : PLift (sectionCheck 89 7 rows26) := ⟨by decide +kernel⟩
theorem done26 : covered 96 := cover_more done25 kernel26.down

def rows27 (k : ℕ) : ℕ × PairChoice :=
  if k=96 then (0xd0505010d0505010d0505010d0505010d0505010d05050107050701070507010705070107050701070507010705070105010d0105010d0105010d0105010d0105010d0105010d01010101010101010101010101010101010101010101010101,fun p h ↦ if p=930 ∧ h=17 then (61572,233568) else if p=930 ∧ h=7 then (61572,233569) else (0,0)) else
  if k=97 then (0x1628290b16041e141928171c2110292b1813230b032102020f252e0f1b04050a0c1a0624222e0d1412150325190e120e11081120261f17082d052a1c10230a1b1a0d090c272a26272c2c2f1f30061e2b181d242f221507202d130901301d070101,fun _ _ ↦ (0,0)) else
  if k=99 then (0xe07080710040d2308070404110705230804190802020202111705221004221701081a04041105230d04040202101a02020e080e0e080423081022081711051722011904021a05020202051a01010504010d1901081905010d01050101010501010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel27 : PLift (sectionCheck 96 4 rows27) := ⟨by decide +kernel⟩
theorem done27 : covered 100 := cover_more done26 kernel27.down

def rows28 (k : ℕ) : ℕ × PairChoice :=
  if k=100 then (0x11071707030715070b0303150d0b030915130b0303030d17010d09111503170903150113090b1503170d030301110b171301070b071303150b091301071707110303130d09010d131109010b131509010d11110d01170103010111011701010101010101,fun _ _ ↦ (0,0)) else
  if k=101 then (0xa0a1d050b240c05250b03242b062a300e25282d17312112022b1806111523301f0e072026282f2d081710311e2113120d02141d160c1b030f2a1c152e230418111f2707192f082029261a14161b0f1c2e0422271910291a2c1e092232132c09320d010101,fun _ _ ↦ (0,0)) else
  if k=103 then (0xa101f050c1d15081f163224270d0c310b1d230607171e250214182919160e0432031024082f0d0b121e141904302f121c2626202d2c1a2d2e282c06092b071b0f17112e0a0515252731232202292a0318212b301c201a28091b330f0e222a2113113301130101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel28 : PLift (sectionCheck 100 4 rows28) := ⟨by decide +kernel⟩
theorem done28 : covered 104 := cover_more done27 kernel28.down

def rows29 (k : ℕ) : ℕ × PairChoice :=
  if k=104 then (0x9070505090b05050303030b010909050b0b07050703030b07010709050b030905030b0705070107090b030303030b0b0509090107050b030305090b0b05070901050b09030701070b07010709010503010905010b09070107010103010109010101010101010101,fun p h ↦ if p=960 ∧ h=33 then (68345,268709) else if p=960 ∧ h=7 then (68345,268709) else (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel29 : PLift (sectionCheck 104 1 rows29) := ⟨by decide +kernel⟩
theorem done29 : covered 105 := cover_more done28 kernel29.down

def rows30 (k : ℕ) : ℕ × PairChoice :=
  if k=105 then (0x111008100404020810041004040202081108040202020202020210011104080411100108110404020802100804020202020202021108010110040401110801040410081011010404100202020202010111080101040101011001010111010101110101011101010101,fun _ _ ↦ (0,0)) else
  if k=107 then (0x1f261c26080e20132e08340e182030131e171904161a1407310c2d100f302f2c091e12172a2925041516281a210a0507231d220c021f1c102b2e34180b2f192c14312d0f0d09122a25151b2905232702332b030b3228110d24211b0a273303321124351d06223506010101,fun _ _ ↦ (0,0)) else
  if k=108 then (0x1707050519070d0b01170705070d070b0501191705070d071113011113051113071113010d1907170b050507010d19070b1705190d010705070b1705131101131107131105131101050b010d0701171901050b011905010717010b0d01190501010101010101010101010101,fun _ _ ↦ (0,0)) else
  if k=109 then (0x212106260e0618260b0e1f0305182f13080b2d072c2711032534020c302f0f1322041e3112200907172c1027292e32352a25333428022b0c1c30161f050f082d151123040d1e2231120917201b321933282b1c160a1015230d29242e1b191d350a2a1a24361d141a3614010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel30 : PLift (sectionCheck 105 6 rows30) := ⟨by decide +kernel⟩
theorem done30 : covered 111 := cover_more done29 kernel30.down

def rows31 (k : ℕ) : ℕ × PairChoice :=
  if k=111 then (0xa071f05081f2216070b0b22101c1c100d0719040d0b112202080211100e050b0b040516011f100d220d070d081c0e11191f0a081102020e1916130e16101c08190b1319040705160e01101f07081c020a2202191f16130d22040a0a050e1c11040113010a05130401111301010101,fun _ _ ↦ (0,0)) else
  if k=112 then (0x905110511030305030309030501090511030903030503030d050d01090511030903030303050d050d0111050d03090303010d050d010d010505030303030101110505010901050303030505010111050101010105030301050101011105010101010301010105010101010101010101,fun p h ↦ if p=960 ∧ h=17 then (70343,254402) else if p=960 ∧ h=15 then (70343,254403) else (0,0)) else
  if k=113 then (0xf0d0f31130d043205182b31220b2c20242a232f04170732032505021e081b192b0e0a36142d220c180b11232c0906200e140c11092a33331a1a30161d2e27101c171612281d34152e37032713251021242f07021e260a2d290806351b2830191c1234373821152629351f3638011f0101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel31 : PLift (sectionCheck 111 4 rows31) := ⟨by decide +kernel⟩
theorem done31 : covered 115 := cover_more done30 kernel31.down

def rows32 (k : ℕ) : ℕ × PairChoice :=
  if k=115 then (0x200d0610081207291a031203101f0b080d0b0b04201202090302021f290711201a29060d110b1f0d1b20040912021b24150403081006121b021a240607162404090d162901080c11151a0711120904021607061002020c0924011601040b0b07081f060d0303150109080c0115010c1b010101,fun _ _ ↦ (0,0)) else
  if k=116 then (0xf111b1119111b11050903030d1b0d170f190f091b0b0b0d0307091b01091517070f0d1905031709171b0b130b0b070d1b0f05071319051b17011105111309031117190b0b0d0719090511150307131315170f0f191501051303170b090d19150713010f150503070d1513010101150101010101,fun _ _ ↦ (0,0)) else
  if k=117 then (0x2211051110040a290510130404050a29110529080a1317020e020205020a0719071113040e1901082b05041707171c020a0704020802022b02022205200a0a19040722290a130e04040701190e010504072b0a0510020217200a0122071c04011c0501071004010107081c012001012b2001010101,fun _ _ ↦ (0,0)) else
  if k=119 then (0xf17061227100414050f140308051b090220051704092708032c0202021e1b0a10030806042008120905160a0d0f092c060803040b0b0f06050b0b27201e0a0d120319010d0a1e1016161906032c0314040a14020202270d02050817250a1b042501102c12011e160301190106171b0125201901250101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel32 : PLift (sectionCheck 115 5 rows32) := ⟨by decide +kernel⟩
theorem done32 : covered 120 := cover_more done31 kernel32.down

def rows33 (k : ℕ) : ℕ × PairChoice :=
  if k=120 then (0x70707070107070707010707070701070707070107070707010701070701070107070107010707010701070701070107010107010701010701070101070107010107010701010701070101010107010101010701010101070101010107010101010101010101010101010101010101010101010101010101,fun p h ↦ if p=980 ∧ h=73 then (76672,285136) else if p=980 ∧ h=23 then (76672,285137) else (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel33 : PLift (sectionCheck 120 1 rows33) := ⟨by decide +kernel⟩
theorem done33 : covered 121 := cover_more done32 kernel33.down

def rows34 (k : ℕ) : ℕ × PairChoice :=
  if k=121 then (0x133332330d192723223603193b27042308112a360c0434301c3b39290502152b05082511072a2f1b2e0c1704241a0630140e311f2d2002290f05120213320d2b22030304102518341c390a15052f071b1d2e240614172d021e12261a35031018380a010e1d31281f1e26352038013a283c0f093a3c09010101,fun _ _ ↦ (0,0)) else
  if k=123 then (0xb1a201a071a040d20070a10171a070d111a1d11081a040d232326020202130e170507101d040511010e200507041308102623201705070d11260511020b0b0e0b0b0b1d040a080d08230a231313141d260120041010140d20020a021708140e110823260e0a17261d0e0a1313101401170114011d051401010101,fun _ _ ↦ (0,0)) else
  if k=124 then (0xb0b110b0711150d11070d11031d17151b110d07110d1d191b090f1d091701090d1313111d0f1103030b070d171d1907191b1d09070f0317131b0517150107050f0d1b131d1517191919090f0d0913130f030b0b0b070b1505171b1d010503031519191b09130f051715090f050301011305151b0101050101010101,fun _ _ ↦ (0,0)) else
  if k=125 then (0x39393622071b212213071c1b3d2e04110d132409251c18310220122e290202113b3808353024040908252c0e060c16311a020720150903173a2906022f020b360b2126383d040d35331801122b043b083008102c0c16340e15063a0c1f0b0b26031a33012b071d100c342a091f030317271d012a3e0627013e2f010101,fun _ _ ↦ (0,0)) else
  if k=127 then (0x273a0d2c2817301d0d3d0e391903281623171514300f1e342b362618113d02312f1a32391f2922213e033a071d0e09233c2536333132293e070925143b10100b2e05062e1e1305342d061c351b12200a260c2418272c11381916150f2b37021a1f1c2f2a3c33041b3b0b12132d35200c0a383f37222a042108243f01080101,fun _ _ ↦ (0,0)) else
  if k=128 then (0xb0b0d05050d1d03190509030703170113070b051d091b030f0711030f0911011b0d1d070b0b130309031907170507011d0f05070d0f0b031f0f1f071f0f1f01150513031b030301070b1705190d09010d0915030307050111090f0511070f010503030115050d01170d0701090b190103011b01130115010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel34 : PLift (sectionCheck 121 8 rows34) := ⟨by decide +kernel⟩
theorem done34 : covered 129 := cover_more done33 kernel34.down

def rows35 (k : ℕ) : ℕ × PairChoice :=
  if k=129 then (0x10081008130819040a131f08190813040b0a141f07080e040e2222220d1325020b071305281c191f050701250d0528040a071c2222111304280d141f0d28020210100510141019050e0d0e0a0e2211250b0b111916010d040a1c1f07250202020b051407160e1c1116250a11141925110b281c1c1601141f160101281601010101,fun _ _ ↦ (0,0)) else
  if k=131 then (0x1c0e310e18293307350c20292e282a073027120c09101b2d3a173c2803150d3e3830192723120f06133d2610081b3f2d041d2f17341e0a14220316152b0d113e021c31183335202e2a232409363a3c061a38193d0f132608050425340a3f162b1102211d402f24360b1a321e370525142c2221403b0b3237392c413b1f39411f010101,fun _ _ ↦ (0,0)) else
  if k=132 then (0x13070d13050d0d0705050113070d05070d071305050113070505130d0705050d0113070507130d0705050701070d05070d130705131301070d05070d1305050d1301071313070d13050d0713010705130d0d13050d0713010d01130d0107050d0101010501130d0107130d0101010101070d010513010101010101010101010101010101,fun p h ↦ if p=930 ∧ h=23 then (54269,198518) else if p=930 ∧ h=13 then (54269,198518) else (0,0)) else
  if k=133 then (0x17081824321806041819060c0f03181225090219051f110c160f080303191f02021d0c0c1d030f102b051e031717240604192411050812080304030c161f02090f02101d3206122b1e322501090b3210082b040c0516092c172404251f1202061602020b051d1e11092c060425090b080a012c1e050301100a0b2b2c0a0111010a01010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel35 : PLift (sectionCheck 129 6 rows35) := ⟨by decide +kernel⟩
theorem done35 : covered 135 := cover_more done34 kernel35.down

def rows36 (k : ℕ) : ℕ × PairChoice :=
  if k=135 then (0x17080d1d16081104020b070b1d31041c1602310b08072204041c02310b02020202131101172c0b081604132c01161c080b040d1c0e020726040b04020817020e0202020b0b1611010e1d042607082c080116130411170b2c13010d1102220d02083102020201220e01110d0104070d261d010d080104220107260d0101010d0101010d01010101,fun _ _ ↦ (0,0)) else
  if k=136 then (0xb0b0f0d090f0d0d0f09070d03030305010f0b090507090d0905050b0f03050f07010f070d050b090d030503030b09050d0901090d050f0b090f03030709070b05070901070d03070b0d0305090d0f07050b070f0107050303030b050f09010f070d090b0b010d0903010d070b0f07010f050d0f010b01030107010105010b010101010101010101,fun p h ↦ if p=960 ∧ h=41 then (66994,239469) else if p=960 ∧ h=7 then (66994,239470) else (0,0)) else
  if k=137 then (0x252b2532422b362f3a403032240f16193e3c0621363b102f140a3a1b17433d2d30023f1d292c0c20150f0b18161a0d1940243e12283c383d060e200b1a3712380e3b1f1f3333091e1113140304311e3441111c1b13232627224303084204072d3121100a17023f0515410d1d282e29372a2c09390c341c23220807264405272e2a3935184401350101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel36 : PLift (sectionCheck 135 4 rows36) := ⟨by decide +kernel⟩
theorem done36 : covered 139 := cover_more done35 kernel36.down

def rows37 (k : ℕ) : ℕ × PairChoice :=
  if k=139 then (0x32191219131233393f3c3409082c44390726103c0f1a3b090a04062c3e440b29300727260d100e1e140f2b1a283b36411b052d0425062a16381f3722434011292f30174202322413333f3408030e201e150a0c3e0b2b270d1c143528361b2d412a381d05112f17022425230320150c163d1c351f31371d222e432340183d21313a2e4518213a4542010101,fun _ _ ↦ (0,0)) else
  if k=140 then (0xb0b090d0917030b0d0903090303030b090d09090309170d03030303030303170d0901090b090b0317030d0303030d0d0109170b0d0b090309030b0303030117090d0b1709010d0d170b030903170901090d0b01011717090b0303030301090b0b0101090d010117010d090317010d0117090101010b01010117030301010101010117010101010101010101,fun _ _ ↦ (0,0)) else
  if k=141 then (0x1d1d1d260d100a26160d0826290a0d13041120110a0807080d2c290526160a130802020b14101a110e23140405070113100d0e2c161a08051d2611112305070e2913160207020b201a140d10292c0420170e1a051d0a260407291314230120041610201117022916020b1a2c2308141a1d1007130a202c0b17230e0523010b0e172c0104170b14011701010101,fun _ _ ↦ (0,0)) else
  if k=143 then (0x2b1c351c1420090e1d0a05200309120e1e1f130a2805151014041e361c092007021e071f2813050529282b0429111110080a1b04040f0636051c1d09131003070202080f0207022b3514121d030312051b2915141e2b20040e2805111f2911083604060a1d1b06020802020f1203031b2a05350e011f1536011306100403032a350115010104060f2a01062a010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel37 : PLift (sectionCheck 139 5 rows37) := ⟨by decide +kernel⟩
theorem done37 : covered 144 := cover_more done36 kernel37.down

def rows38 (k : ℕ) : ℕ × PairChoice :=
  if k=144 then (0xb07050505010b07050505010b07050505010b0705050501170705050701170705050701170705050701170705050701130505071301130505071301130505071301130505071301070501071701070501071701070501071701070501071701050101010b01050101010b01050101010b01050101010b01010101010101010101010101010101010101010101010101,fun _ _ ↦ (0,0)) else
  if k=145 then (0xc0c1a060c0d0c06040c0c0d100e030312041f06121c151509261c06020d03032409020217181806210d1f060430211513093508130e13071702290d08070410070d350929020702181a181c081f0b0312301a090b1c010e1a041721091f0821261304132b350b130e02020e1818080324240b012b291508262629100e353010240717120b0101302b010b012b07010101,fun _ _ ↦ (0,0)) else
  if k=147 then (0x11112510170b04100417142b1f0417080b142b0d020a0b1317280402051110080d0b0202222e080d16042e0a1713052e01170b280d1404021316110d140804041f1025130a02020a0222162e0128141f22162b010b2e2805101104131f052b220a01250d042b2214021f190202021901282e2516081104102b0a1608220119040528251f012519130101190105011901010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel38 : PLift (sectionCheck 144 4 rows38) := ⟨by decide +kernel⟩
theorem done38 : covered 148 := cover_more done37 kernel38.down

def rows39 (k : ℕ) : ℕ × PairChoice :=
  if k=148 then (0x151f071f15070d1f071f0b07190d07030b231d090d0b0f0713171b0d050709030b130d23011d21171d09110b070f170f03151515211b0b0d1d19051d23091d110513211b0f0d05230f011f191f211f171b0323091111170b1f2313210917090f030f15152315191d0d11131b1b0b01191703031321052321191b0f05131d11111119031301211b05090119011705010101010101,fun _ _ ↦ (0,0)) else
  if k=149 then (0x2c2c07163e473616233e3b472636180b42230e1f382d2f271513341b220c3c0b03423139020e291f301c372d1d3343270f154013241a201b0922410c353c124528030d213f3110390a023d071929463b2618111c382f2a34441d0633044330373a0f1e40482009412b24281a1710143d19464911252a440604353a1e48122b4517143249250d0821053f2e324a08052e4a0a010101,fun _ _ ↦ (0,0)) else
  if k=151 then (0x410f482b28053f44480e3424473d25362d053c143f0c10490d1c182c3937332221163e2402154707093d191a254204124a030f284434202d143043392223151b1a04033510432349352e2e1e0a1c1d0a1838292c2a1d13062f374608113b38273a292145412b260e3e363c0c0d1333160207192f4a1f2030311b0932081e40112a06463b3a45260b27424b1f31324012170b4b01170101,fun _ _ ↦ (0,0)) else
  if k=152 then (0x110f070f0b050d0d070b1105090309030d05010b111105050b0d0f090f09070303070d05070109071105090d090703050303110f0d0b0b0f01090b091107110b070303070b0d1111090b09010f05050d0f11030305090f090d090511070b0107050d0703030f0b0f090f0d0b050f07110b01050d0303010905110b070d010f0b0f070f11010d03010101010101110d010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel39 : PLift (sectionCheck 148 5 rows39) := ⟨by decide +kernel⟩
theorem done39 : covered 153 := cover_more done38 kernel39.down

def rows40 (k : ℕ) : ℕ × PairChoice :=
  if k=153 then (0x291d071d0b050e1c041d1305141d0b1c040504250e37190b130a04070a05080e0202370202020e1c260508320810190b1032010a2e05051c0425170e05200b0e2e040b0208370e0b2608020229072929071914070404072013070b370819100e32080e3210010705042e1702140b022e020225050817010b261404043b012007080a07013b250e0126011320081704013b0101013b01010101,fun _ _ ↦ (0,0)) else
  if k=155 then (0x392c132c0b251d16130d0d25151d0e16032504152a0d102207391b200406020b0d0e022511021509072a06090e081a220e0303392c1d0d201604270720022a0b090d180e10080c220b1808020239131a1b131a150c03040910061b08011a10111507060c340e032c0b16271d091511100c0b0202071b1a0308202701042a0c34061a2f0911181007340827010c062f2204342f1801012f01010101,fun _ _ ↦ (0,0)) else
  if k=156 then (0x11170705170511110b17050501111711050b07171107170507010b171105050b1711070b05070117111105070b170711050b170117071105070b0b0717050b0b01170b111707170b0717110b0b011705051111170b050507070b0117050b11111707050107110b0107050b07111107050107170b010501170b0111070b01070111010501010b01110517010701010101010101010101010101010101,fun _ _ ↦ (0,0)) else
  if k=157 then (0x1c1c2c0e262c3a0e2b1322160d1d1e074d2b461315222e16250d431d3b0f09071f4d49393546024529443c114117120b04252448194342402f312d0f0609214b101f2028054937391435362330023845263a47441a1e0311152e4a173b123e0b3304293c4124084819423f2d06211040052f143130384c471a032a4a273e334b1b08323f0c200a283d4c342a27371b320c0a3d344e3618234e18010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel40 : PLift (sectionCheck 153 6 rows40) := ⟨by decide +kernel⟩
theorem done40 : covered 159 := cover_more done39 kernel40.down

def rows41 (k : ℕ) : ℕ × PairChoice :=
  if k=159 then (0x1920170e2c172310202f1126100d19072c1005160b11262605290a2c190e1408112c0210021d0232230b2023160a321304112c08010a17140519100e260a0d170a110b161d1307080e192f1d0802020b07291a20131d192305161413143214132632041d052c2f2f2301170520260d160b1d1a0e291002071113320a17140d04040b2f2307201a160e290401320d0d0829071a01042f1a2901081a01010101,fun _ _ ↦ (0,0)) else
  if k=160 then (0x110707030b071b030b03110307030303030b1301110713030b0713030b0311030b0303010b0b13011b071b03070b110309030303030b0701110b09011b070903070b090309030301090b0701090b090107031103030303031301070111070b011b010b0107030b0303030b011301070113070b0113010b01030303030101070101011b011b01010107010101030301010101010101011b010101010101010101,fun p h ↦ if p=930 ∧ h=17 then (58167,211146) else if p=930 ∧ h=7 then (58167,211146) else (0,0)) else
  if k=161 then (0x1f1430131a05080a2904221821031a30192f0c0d0b1002371a19100427040605132903200a27020213102f111803200c060419291b111a0a0c060d0d103605181f0a062f030403223e30120605121212280a080619201b082137090108220c271408130d1429052f1021030837042202282702360b0202023e1121031b0111371f141f300b3618203e01090a0b1b0310282809050b0109363e0109010b01090101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel41 : PLift (sectionCheck 159 4 rows41) := ⟨by decide +kernel⟩
theorem done41 : covered 163 := cover_more done40 kernel41.down

def rows42 (k : ℕ) : ℕ × PairChoice :=
  if k=163 then (0x120927092527104d0625143e0510394d1503443f0f141e3e1d050d084235402b16153d0330444c3f244a0c0a2a1e3a1f2c43484f4b0d2e0817423b350440312b460b2f47213338503430492237260e3202124e4a2006280a392a1b0f3c1d1a1f23163d434c240c4f3a2c484b2e172d0441464521383b11371c024e2028311b3c1a23290b182f13472d414533111c0750363429181349192207365126190e5132010101,fun _ _ ↦ (0,0)) else
  if k=164 then (0x1f0921090f09270f1107190905211d19230323072317250f27050b211507170d0723030325111d27010b0f1705251b19131f27051903111b171505070d170d210d230f23251d15050b1517111d1d1f112101090b090f070b21190325170f090d070d131f11270b1309191f03031b0525152123151d0515271b110117030b191b0f0d0d231913251f1b25211d012711130b1b0715131f010127131b1d1f01130101010101,fun _ _ ↦ (0,0)) else
  if k=165 then (0x1f080717081f10041004021f07170810110817040e021f17100e100810040e020202020807100202020e1701101f07171104041f0e0801101f100804041717081002080e0e040404111f02100202020202021007081f10011108041711070810171f010807040407100e070811010704041f02080e0202020202020710170e01110117010e04010111070801110101041001011f0e01010811010101110101011101010101,fun _ _ ↦ (0,0)) else
  if k=167 then (0x320950190a133d4f27410b283615104726034b05240c0e4a0a111d35443f042c33504f40034635334643144e3b4c48141f41061b313e45492f3b16083c1a4c30365132130b4724520440102e1e493c510d2e0d1226252a06182229071b210f252b3134051927154b4a4442454e1f3e3930370e22121821342938370202072d1620111c3a08093d28170c1d2c0f4348202f1a53521e3f2a232b1c42394d382d3a170153234d0101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel42 : PLift (sectionCheck 163 5 rows42) := ⟨by decide +kernel⟩
theorem done42 : covered 168 := cover_more done41 kernel42.down

def rows43 (k : ℕ) : ℕ × PairChoice :=
  if k=168 then (0xb0b050b0505010b0b050b0505010b0b050b0505010b0b0505050b010b0b0505050b010b0b0505050b010b0b0505050b01050b05050b0b01050b05050b0b01050b05050b0b01050b0501010b01050b0501010b01050b0501010b01050b0501010b0105050b01010b0105050b01010b0105050b01010b0105010b0101010105010b0101010105010b0101010105010b01010101010101010101010101010101010101010101010101,fun p h ↦ if p=930 ∧ h=73 then (62315,231521) else if p=930 ∧ h=23 then (62315,231521) else (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel43 : PLift (sectionCheck 168 1 rows43) := ⟨by decide +kernel⟩
theorem done43 : covered 169 := cover_more done42 kernel43.down

def rows44 (k : ℕ) : ℕ × PairChoice :=
  if k=169 then (0x46460f233b0f4b232137264d052f49432b2129370413174d0e05052f32300743102b47443540023915021e134c17522e0a0e1b043c05363d2d323e300651193306081f3f11471844093a034028022c390b4a48021d1e3b4b422603495329042e1c0a4507101b3504153c4c521436313d2d3e0c19061f22180906505116481d33420353081c45203f2a1114314f0c01221250163a250338202a284f01122c2538540b244a5424010101,fun _ _ ↦ (0,0)) else
  if k=171 then (0xd100d100d1035080d102b1011280d080a100410041a31083e11052819102c04050535101d02020805021a1a072214081d1f0a3a0a053a1401191610232c04040b07230508281108311d050216021f0802050202020d0d0d350d2b220d0a0404313e0a1f0705353a040a1a07141d0a143a012c2304161908223105163e020202070b430701230a070b042b2801112c0819220a3e04074301010b2b01071f0a040101430701014301010101,fun _ _ ↦ (0,0)) else
  if k=172 then (0xd0d211b1f21072321131921170721231f2103130711152125170b070f132927211f0709030315131907010b271b110523252719290b0507030d0d0d0d151f2723171b0f110919111d2529030715171f0b1927291501091b05231317190f03051123251d1327050917290f0b1b0513191b030d0d151d170f091125250b1f1d29011b23170f270b1d2909231513191f111d0f112525291b03271d091509050f1f010b1d010501010101010101,fun _ _ ↦ (0,0)) else
  if k=173 then (0x50501828160c36281f0b4d0c2f1b0e142d1f030b3c301306102f081b480e19143140374723554251393c023041131c062610323f290438493d4824072a19120a1a3153401737154734234a55432109514439051e11020d1816363e4d4f1c2d03352620081d324b3f46423b0441384c49293d33242a121a071715454a2709250a220d2c3e4f5335201d4b463b2b4c523354342e452725222c0f433a212b52542e4e440f3a56054e1e5611010101,fun _ _ ↦ (0,0)) else
  if k=175 then (0xd1f361f081b122f3604341b0b12092f0c1b3d04041a111802441209060834242206021b3b3d0b020802021a0911161808030c442b0903093d031f082f34062404111d06240208181a3b032b0344130212083b020202020d36080b36340b090c0304220112061d22012b0b09040916080c3d03030d1f0c04212f081a020613123b0202110b1d030322241d0116041318010d0c210901262b0403034421161301010926040121260101012601010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel44 : PLift (sectionCheck 169 7 rows44) := ⟨by decide +kernel⟩
theorem done44 : covered 176 := cover_more done43 kernel44.down

def rows45 (k : ℕ) : ℕ × PairChoice :=
  if k=176 then (0xd0911091d05050919070305090509031103030505011d0707090d051909110703050503030303051d0507011107190505070d090d09030503031d07070509070901190715051503150315090303070915071505150715010905050307031103030501070d090d0705091909110107051d03090303070501010711011909190907091d01050303031101090709010101190107011d010d090d010303010701010101010101011d010101010101010101,fun p h ↦ if p=930 ∧ h=17 then (55864,216786) else if p=930 ∧ h=15 then (55864,216786) else (0,0)) else
  if k=177 then (0x17291729172905320e290429232019322c070b2905040a3213232f2010113519041605070e233832112002020d0a08321614232f0a3504100b0801111a35261907040d160a20381a140e1323353811322c261a2038020202171717050e080b192c0b0514132f102f08051c3511040d1016230a080b0107260e1a143813132f112c0738020d0d1c0b1d0a2620081c191a2c1416070e14132f1d350d1c1d2610192c161c261d1a01101d1c01011d01010101,fun _ _ ↦ (0,0)) else
  if k=179 then (0x4e272b27454457461a37554411574f46140d58370e55292238514a2e313254233d0a0f0d472c303e4c0e202f17293422281c435139251b2e50411332192a1d234d3d040a150f0b534b473f2c4818123e334c49073b100c2f024e2b45051a09114f14581c52384a3154391e25301b201734284341365013193a4d042a161d3f482433493b0c025605091503521f0b1e53404b2d36263a0816352421185612031f3c402d2608352107063c591042065942010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel45 : PLift (sectionCheck 176 4 rows45) := ⟨by decide +kernel⟩
theorem done45 : covered 180 := cover_more done44 kernel45.down

def rows46 (k : ℕ) : ℕ × PairChoice :=
  if k=180 then (0xd0d070d0d070711070707071107010b0d070d0d07071107071f071107010b1f070d0d070b1f07071f070b07010b1f010b0d070b1f07071f070b1f011107011107070d0d070d11070711011f07011107010d0d070d0b070711011f0b011107011f0b070d0b071f11011f0b011f07011f0b010d0b071f0b01071101070101110701010d070d0d010111010701011107010101010d0d01010101070101010101010101010d01010101010101010101010101010101,fun _ _ ↦ (0,0)) else
  if k=181 then (0x13131c51061c37513606570e173f42321d3614033e57450e2817333f56422232344c411b0f0a4803101f3d2f0238470731282b4f4433253b27564a2154112a195834524c233a151b200f4e0a35482c5912081a1f303d292f160226380c3749072e311d143e45504f09224d411e25103b0447532b444a2721542a0511231540193558241a305216260c492e3a3950094d1e2004532d4e0d0546404b24552c185939123c082d0d464b5518433c5a290b435a0b010101,fun _ _ ↦ (0,0)) else
  if k=183 then (0x13250b28100b1c31341004193a0e101416342b081c221a191007250e051016373104101a13132808220e140202171d2b3711051d0a25170704311408010b220a1937340b110e2e1a05280a342b2825043a22370e1a0a2e111902020d161d1c2b070e1d08171c2e220d2516311c13130714043a1c050d17081a01220b34110b3a14192537311a2e02021605081d19340d111d13283a0a2e28072b1f140d311f04053a1f1117372e07160d1f0a2b171f0101011f01010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel46 : PLift (sectionCheck 180 4 rows46) := ⟨by decide +kernel⟩
theorem done46 : covered 184 := cover_more done45 kernel46.down

def rows47 (k : ℕ) : ℕ × PairChoice :=
  if k=184 then (0x13130b0f150b110f0915070b0d110703030903031105010b0d07131105070f13110911050d0b03030b11090507010b07110d050913131311130f0907030d150d05050f1501110705150d070b11151313030b15090f0d0d050f071101090f051107110d03030305090713131309050b0f150b01070b0911070f030d0d051509150b0f151313090d150d010f11150303010915050f0b07150b01050b150f13090d01030301070f01090501010d01010f010101010101010101,fun p h ↦ if p=930 ∧ h=31 then (55072,198189) else if p=930 ∧ h=17 then (55072,198188) else (0,0)) else
  if k=185 then (0x2b2b2b22062b402227063022104007111b2745031c300422090827200b07261130450d2602351003031c2c18020231113b0e1b0821270b20170d361603131c4010300e45040d202616020835060818110d03070e1b1635180902020231310c11213b100e1b45130409210b263b0b0110062c040d071b1d1617360313101c04402c080c180b0e1b350902310c2120361312163b010604071d090620082c0c0b11120d1d3612070c0e09201716121d010c121701011201010101,fun _ _ ↦ (0,0)) else
  if k=187 then (0x291d291d361d4a392b1b041d1a4a123903262e1b20050439311a2b251309063604040426182e1a3f17200a02120247392334050d152608252e130f090703203610054a041b040a13080c3117061a143f25170310020a0c063f091e0202292936052b07341203070d04312b2606070818342e14124723051503070f030d204a1b0a10310228250602183f1e02470508130708230c0834141701011e0d0514152806183c470303231028011e05150c3c010f283c09010f3c01010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel47 : PLift (sectionCheck 184 4 rows47) := ⟨by decide +kernel⟩
theorem done47 : covered 188 := cover_more done46 kernel47.down

def rows48 (k : ℕ) : ℕ × PairChoice :=
  if k=188 then (0x291d191d0f19251f2d0d2719112505090b291d0d1d2707111b1517252105232727212d29091d25191b0717270507010b150d0915251727231d090b052b231313070f1121072d0f150b1b051d19252b110f2103072b170b131f1b2b0723011d0f171f0d0d130929032d1115170d27210513190709250b0d292723092303130f2b17151b0f1511212d29131b2d010f1f030303111b0d05191f23292325192b150b1f2d132105030301211f2917110b2d2b01011f1b092b010101010101,fun _ _ ↦ (0,0)) else
  if k=189 then (0x4a4a0b25170b052504171d13190b05160a040d1d04350413171a020b2f051016140a04022b4a0b1d160220350202020d0a170a1a080420080d4004144008010b190a130504041a02282b054a1413323504162b020a2002281302020202020d0d2e05011d190a140d04042e012f101408050b254004040a1408200d084001190b041a280a0d13020514020b02020d2e013214012e43050525041410132f3201350d01140b042b3201430a01102f01012804130101430101014301010101,fun _ _ ↦ (0,0)) else
  if k=191 then (0x273d464c475531410d1219233a2405265154223c0a2c4d352e425747232f423f094f5c59370e5209455e16532802104e311a4b1d145c46125135505d281d5013561e32372b345a2a0f380e11192d301e442741054a3659161a0613392d4a394515244817583b5e211c03043407553a3c574f5a4e530c2b4849061521180c18400f201b5b22583e384c10542e3f5202335d320a4425113b071b2c2029331f1f5b0b1c5f3d0d264d2f03084b0b562a30364317041449403e0125295f08430101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel48 : PLift (sectionCheck 188 4 rows48) := ⟨by decide +kernel⟩
theorem done48 : covered 192 := cover_more done47 kernel48.down

def rows49 (k : ℕ) : ℕ × PairChoice :=
  if k=192 then (0xd0d0b051d0505010d0d0b051d0505010d0d0b051d050501170d070517050701170d070517050701170d0705170507010b070d0505071d010b070d0505071d010b070d0505071d011107110511071101110711051107110111071105110711011d0505010d0d0b011d0505010d0d0b011d0505010d0d0b0107051701070d170107051701070d170107051701070d170105011d010b010d0105011d010b010d0105011d010b010d01010101010101010101010101010101010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel49 : PLift (sectionCheck 192 3 rows49) := ⟨by decide +kernel⟩
theorem done49 : covered 195 := cover_more done48 kernel49.down

def rows50 (k : ℕ) : ℕ × PairChoice :=
  if k=195 then (0x1f1108110808170b08040404021f080b26081004172604041002131f0b0811261113100426100202131f1f0202020202171010010b1307111f0b260413111726010b081326081f0404130708170208021308101f04100b131102020202020202021f100817100b0110260717040726111f111026011007040417070b011f07131701080b0404071708260708110202020202101308100708261f0701170407010b1310170110071101040711010b070101011001010107010101070101010701010101,fun _ _ ↦ (0,0)) else
  if k=196 then (0x25252d25192d050b2d172f2d13052d2b1d2d1317030d2b1d1b290f0509171f132d0b032d191305110903030d2927052f011b0d292b0f1d0313091117111f03030325250b2505271d0d19091305291d0d0f1b2b032f0503210b1905271f0513272101111b0f0b1709032b1b0f0d1d290117130b0927110111272f171f0503190f2b032525051d0f2b290d1b050521192f1f2701190b09210317011f291b112f21010f291b1d2b0d01212f27050303011f112109192f010b01011f21050101010101010101,fun _ _ ↦ (0,0)) else
  if k=197 then (0xe0e260720130f073d1054133a0f295f093d2410612a30594c1d355b2c294d5f535e164438243e082832272a37304159024c1e1d5248605b2b2c494e433c05330a53395e4a0b464434382f125a3e250856285d322e2723151747221806411a363b021c26201e4b543a52094861602d35584d1f165549504e3743043c21052b333f0a14394a46342f5a25190b5c2317220c1a4f1c404b5112032d581f5550570421563f14315d11195c2e0c4f405103151b57424731110d1845061b42620d4536623b010101,fun _ _ ↦ (0,0)) else
  if k=199 then (0xe3b47071a561946473d3c4055334b603456180d3a030b2b25365a570c2e50233c4d1240152926451f11431e4b595820021c34391d5f534a184f2a3e31043a3062033b1a4613332b0d0b360c23124c5d5a581c1d4a4904624e2e215e5d54494e5e1414511b4d611b065b5c2d522215380929080626162417355c1f282d1144522c0f221e0e07193d55604809255750203f4543590239324f3130161327244c41175f21545351615b2f3808423528050f2a10483e3f4432372741632c2f4205100a3763010a0101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel50 : PLift (sectionCheck 195 5 rows50) := ⟨by decide +kernel⟩
theorem done50 : covered 200 := cover_more done49 kernel50.down

def rows51 (k : ℕ) : ℕ × PairChoice :=
  if k=200 then (0xd11170703170d07150311070d150307170b150303030b15010d090b150317090b150313090b150303030303010d11170901170d0709031107150903071715090303131509010d131509010b131509030717110d030303030b010d11170b01170d130b011107130b030715130b030315130b010915130b0111070d1701071711130303030313010d11091301170d091301110b091301070b091303150b091301170d07110111070d0101071711010103030101010d11010101170101010111010101010101010101,fun _ _ ↦ (0,0)) else
  if k=201 then (0x140a140a2b0a1405192b1a0a0d0a2b052e193a37201a1f0504281d0a402b201f1a2e2b2e401d3d3707200e0d071f080516022828341331053a4013371c100d1f1d1a0117082b162e1920041d1a3d373d0e070b102507170d11252e310b08101f020b02021414131411340d13193a4005041d3d20341340370e0e0710162825313a1d1c0d3a010817190434371c162517222e162002022813111a1940083d343d0e0e1725310b3a1011341c0722160428221108251c173131110b010422101c1f2201010b2201010101,fun _ _ ↦ (0,0)) else
  if k=203 then (0x2d0a1a25090d0c050f09450d160c093e280d08300303224209163b06020d0c2917140950180416302d0d2526030f3e420202370b1e2c50060b0311303706041f16172c140a090a42052145040a341f1805250f0d21450310290316111b1f22212602173002141a0b051a062c1a2808031e043b010c110b42292d33063e042834500822370810030a1b05450a263b1e2802290f0c082602023405330b10131b180b2c2d25170f22083b14333e1e010f1311340c101b1649501306331f010449213713490118014901010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel51 : PLift (sectionCheck 200 4 rows51) := ⟨by decide +kernel⟩
theorem done51 : covered 204 := cover_more done50 kernel51.down

def rows52 (k : ℕ) : ℕ × PairChoice :=
  if k=204 then (0xd0d0b070b0d1f05130b1f0d191f1905010d0d0b1f1305050b19131f0719190b07010d0d0b0505050d0b19131f1919131f0b011f0d07050505070b1913191f0b051f0b010b0d0d050513190d1919071f050d1f0b0107130d051f0b191919070b1f1f07130b0107070d05190719130d0713051f070d0b010705050b191913131f0705131f07011f010705130d191f0b13070d0d131f0b0113010705191307010b1307050d131f0101010105191f130d010b13071f0d0b07010101011901011301010101010101010101010101,fun _ _ ↦ (0,0)) else
  if k=205 then (0x20202010092031102c1a16104d310908062c2710340b0e10074d2c251d1a1208150608160c2a1d0d0234090b03071a083602023b392c12250d2f241011123404244813030e0e07163106072a4d1d18082a020b1a0639254336240307121a11082236151102023b3b0b392f161f0b0c27130e042f1d24150d0c1101091f34430409130d48221303030e0731044d18270b1525360624021b15023b122f1f0c130e112a18010643091a221f0d391f270c43241b04133e03111815121b0d1f0148043e220c1b3e4801013e01010101,fun _ _ ↦ (0,0)) else
  if k=207 then (0x260a0813310a350508314a04251f14432c140e38074a040531280b1f08140a53052c310428070e380b081325140213022302024c11074a410e11070a2316112f0b052f16011f0d0a411414074a111a1c055326082c4308250a0405020a1a1d0e081f053825020214141135110d2311410e0704040e0b2c0a35280b0513081d35040b2f0e162307162f01083804041a024c1c0b1405020e0802020207530d111c01011411052626040d0e0b431a111d4c070a3a0a04530b0141013a430e071d011c040b284c013a0101013a01010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel52 : PLift (sectionCheck 204 4 rows52) := ⟨by decide +kernel⟩
theorem done52 : covered 208 := cover_more done51 kernel52.down

def rows53 (k : ℕ) : ℕ × PairChoice :=
  if k=208 then (0x23091f07090505051709170b030509050b0313030703030b070113091f091705050b0f0b1f0703050907030303030f0b0507090113070b091705090b0f03070903050b03030b1b070f051b0709011f071b09050b0f031303070303031b0b090b1b051b091b091b0109070505230b1f03030303050109230b0f0b07051307170913010705050b03091f030b0705010107230b170717010b071f09230107050f03030123090b051301010b0f09170701010b0701012301050301011f010b09070113010101010123010101010101010101,fun _ _ ↦ (0,0)) else
  if k=209 then (0x194919491f492f2e15200649042f1f2e072703203603032e0504153e06201017050714271804041018361b035054112e09453d023227073e05062a20280836174105540d03140a2f3a0c050404043e1007181d1b2b1b060812284554143a02173d2b0245233d020219191f271506081f0e030d0305150c10092818081d36501109413207052a500d2354030a1105042f073a090c124514023d023302323e2a080e0d0a0c091d1d1b122b0150230611080e0924284133322a1c0a013a120133170e24412b1c0124331c2301241c01010101,fun _ _ ↦ (0,0)) else
  if k=211 then (0x5d3b503b3950244c1f4d152809240f4c165a564d515f682867656112310f212632162e5a592b45430641255f136844142f36386519613e122c31056264210c265e32580b172e1d2d5b3d102b534504433c064f414b57303a0860553454223f1440520736471c1a37025d3339481f15091e2c56510367116242645c59490c2513442f38193e58050b185e23171d5b202d043c4f3d301029543f5307471a0233482a1e270311425c494a4b63570a18233a2008356029550e34662a27221b4a630a464035520e664e1b0d46691c4e0d6937010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel53 : PLift (sectionCheck 208 5 rows53) := ⟨by decide +kernel⟩
theorem done53 : covered 213 := cover_more done52 kernel53.down

def rows54 (k : ℕ) : ℕ × PairChoice :=
  if k=213 then (0x1d1708320d17222f1413160407110d190516291d3e161a2f142032113807173b16053b0a350e1d1a14112f0b441a1c02412605200210442c1a0b131d192f0d17380a41261a3b010b201429381620103211140a1f3e44380b10351c0d041c0b3b1d11100a352908103b02191926222c2c070e0a1c221305201617142f1f071f412338220b04441c26190e29411c01080522043e3e3e260e0717111d320202020d1a1f0e0a351f292c231f413b0413322913072c223520080d232f050e442c3e01083238443519041323010826230141102301010101,fun _ _ ↦ (0,0)) else
  if k=215 then (0xe1f1c0710290b253e08470e3d21213d1c2f2e080913422a1334511b3821102e0d0e071f092e15041a4202390921080702132f34131c0b5107381226111a12341204260e090712292a1b0d1715150c04334c1f111c021b0c4c113e21200403152039260c062f471a020c023e2f104233263d171c25034226381134080e0b2a170109084733130b0706091612261224250d2e04111f1c1b1751170620100247020238160d17250321200e2a0110331524244c2411133e0b51064c0d040303033d2910150139080b0c0d0106290139161a0601160c010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel54 : PLift (sectionCheck 213 3 rows54) := ⟨by decide +kernel⟩
theorem done54 : covered 216 := cover_more done53 kernel54.down

def rows55 (k : ℕ) : ℕ × PairChoice :=
  if k=216 then (0x191707070d050b0501191707070d050b0501191707070d050507010d1907170b050507010d1907170b050507010d19071311051311011311071311051311011311071311051311010b0d051905070717010b0d051905070717010b0d051905070d0b011707050519070d0b011707050519070d0b011707051113071113011113051113071113011113051113071113010705010b1701190d010705010b1701190d010705010b1701171901050b010d0701171901050b010d0701171901050b01010101010101010101010101010101010101010101010101,fun _ _ ↦ (0,0)) else
  if k=217 then (0x331211293c060b0911081056160d11434a06351e113c2b031b050f0a18060214113018562424160417060b08144f032b02104a0b0202220920220d561e03112c1606372505034f03123309330d05290f0f2014184a0d291e102c0919032b0d4f2508433c3730270d08272727240c10050c1b0a0c41480c03200425010c06350a1d0543560f410f18170b080c0a19162b33290b12044341121b0a020b300919020202351b222c3703173022482e0904041d3c2c0a24051e3720014a4f0f4818191d183a012e143508174104252e013a481d013a012e013a0101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel55 : PLift (sectionCheck 216 3 rows55) := ⟨by decide +kernel⟩
theorem done55 : covered 219 := cover_more done54 kernel55.down

def rows56 (k : ℕ) : ℕ × PairChoice :=
  if k=219 then (0x3d432e43234319462b433a1728432e46081f1613190d1a461105403114431c231620053a130b28460423221d2b1a0b19281c0214020231460d07101722281d23080d07041a051034012e140b17112b2e0a0431311f0e052b191f400d1c1d34233a14081c17201f2205083720023d3d3d3d0b1a0a3d4016463411040e071a0a1322081c0b3a284010311637223410071d2001112e2b1c2e1f0e174014163a25231a0e020213172b131d3437110a0705160419203a0e20280d190a371f100b2531341d08141137250e22133701040d250a4007250110012501010101,fun _ _ ↦ (0,0)) else
  if k=220 then (0x27271107091d17090d0903270d1311091d0d090303030303110d09131d070717031d11271709130711170903030927030711110d13110113092727110d091d170903131d171103030317070901131d07130d271707110d0311030d132707091d030701091711070d1113070d130117071d09032713031d03030313110717112727071701090d091d11172711091d030303031d0709010d0911010113071d13090713170d0107031703030311172707010d1109011d010107012701110109111d070303012701010101070d1101010101010107010101010101010101,fun _ _ ↦ (0,0)) else
  if k=221 then (0x1515155715063057071b0a570421123205075957164c0c0328050718460908321705481d2435042e250b3d0507233032032802020502022a39142409180e1019081f39040448131d263f28351b0514324c10210b063d2e260c09060646180a2c21031914100226064805081d1f022a0c25350e230712035916463f04280b17193d07131f123006040a04592437160339082c031225092321061b0c0246590517134c161b022a2a0e08032c3f372e484a0e060a1d3001084c2523011837351319174a032c3f1f24143b104a01372604013b0b394a3b2e3d013b01010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel56 : PLift (sectionCheck 219 4 rows56) := ⟨by decide +kernel⟩
theorem done56 : covered 223 := cover_more done55 kernel56.down

def rows57 (k : ℕ) : ℕ × PairChoice :=
  if k=223 then (0x4f2330485556395e30500918295d55244d564045132c372b691b105366501c2f09141d182d222928161f216b2e4e650c4b07645b5467024135605245260d13125a2c5c49376a4c2b6e0323205e1b5d4d103a51662f5722166265075441170d5a4905033b085157621d270508470f0f46333f253358363f28443e430e111f1a580b06366b31152e0a3d4e1e616c633e0c2a4319594f4839116424405b69531c142d67210b4b3202606d12355f6e20383a52421517043b26274746253d440e1a06310a1e4a6159346c5c3c63326d5f3842046a6f2a4c4a343c68196f01680101,fun _ _ ↦ (0,0)) else
  if k=224 then (0x21091105191105050b1109031303210511030903030903030d051b0121091105091105030b091b030d0319050d030903030d1b050d0d1b0113090b050b110903110913030903050303031305090d1105290d290113110b05050d09031109290329030301290d1305090d2901290d2901090519051103030303032103050109011911210505050b011b090d01090519032103030303050d051b0111011b11210505010d011b010d01050503030303010119050501210113010b110505010119010101010105030301130101011905010101010b01010105010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel57 : PLift (sectionCheck 223 2 rows57) := ⟨by decide +kernel⟩
theorem done57 : covered 225 := cover_more done56 kernel57.down

def rows58 (k : ℕ) : ℕ × PairChoice :=
  if k=225 then (0x3a1c081d0d16080e07082f040b0402491707290b082f1d0b04520404100226071640081017130b043a04134002162502380202522902020210101f01523a08310b16264a04042510314a01532f072e08133a40040d1610402e0217490d1004071c041602070b1d29022520020e02020238130b080b1f0b012f2608130404205b1308170b5b13012008164a040d2531080b26134a310108160d040207530b10021c130e1d020202025b010b162e100120132e5b010d52070b0d08491f0d015301380e011c0d161f010d0710010d490129380107530d0101010d0101010d01010101,fun _ _ ↦ (0,0)) else
  if k=227 then (0xf6a176a6066123505601c6636090b35636f5930490e6e3303364409460b51573f63156f294508305a4d480e20370d3343703d1b67222b6d1e230a6c1d51065765522f405d153c3a192932454f0821184a5a134d04242c0761201a370c6b4258255055702d3d281b683e62224b2b4e6d020f172312051c6c161d59496e034446413f2a52102f48400d436967561e0a3a06655e5d3c19324f214a26042c6134185f25552d28131f4b47022e24381631075b412a10531a6956140c5e6b64422658345f39501f472e38315b5453111427644c68393e5c625411274c715c3b4e713b010101,fun _ _ ↦ (0,0)) else
  if k=228 then (0xd23170d23171123051d110d1d110b230505010d23110723051105171d0b0d0b11170d0507010d23111d0d051d070b231d07071117051d11010d2307230d050b070d231d070d11050b1d23010b1707230b052317110d1d070d1d050b070b010b110523050d0717110d1d0711051d0b110b01230d05231d0d170b110d072311171d0b171d01231d05171107170b110d070b170d1d11231d01170505170707170b1d0b050517231d1101010107050d0b0723170b1d17051117230717010101050b230b071d011101070d0117010d17010101010b1d11070101010101010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel58 : PLift (sectionCheck 225 4 rows58) := ⟨by decide +kernel⟩
theorem done58 : covered 229 := cover_more done57 kernel58.down

def rows59 (k : ℕ) : ℕ × PairChoice :=
  if k=229 then (0x6b6b3f3d633f0e3d70632c535d0735546d7057411a2c4a537144150717356e54316d5a38665759415e0d1e162125244930715c4420154d6f02671c586a37512a0931333c482d4b3843664f4728461452272f230d131e0a160621292508125f490c305b3a565c612245206c681b4d696f1d020f671f0e05585d6a0b371a4a032a176e625a19595e3c4224602d404b041c11510933484f434728144e46260a06520827182f5623456c1b131d0f1f052b0b34032e621929426040041112555f504e260c1018395b363a3e2b342e3261652255504c1039363e6832653b4c7269643b7264010101,fun _ _ ↦ (0,0)) else
  if k=231 then (0x1a0a1d0d131f08050517041f04040d0a19080d1d08040a17080505041a0a1708021905081f191d320d0404020d050217020219021d0802020219110a0832050519041d1a1a0413040532190a011d321f1f0d080419041302170a050517131d320a04040404191d08021f11081a0202020202020d1d1f0805010a0d3232080a04053217010817131a080d1108321d04041d0d05171f1a131a1901171f053211190217110a02081d0202190202021305011a1a0d0a1f011308043204010113113217051101130113010404051a0d1f11010101111f01011304011a11010101110101011101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel59 : PLift (sectionCheck 229 3 rows59) := ⟨by decide +kernel⟩
theorem done59 : covered 232 := cover_more done58 kernel59.down

def rows60 (k : ℕ) : ℕ × PairChoice :=
  if k=232 then (0xf0f0f110f1b1b11051915111b1b0d1109050b091b030b03030d051b010d1517070f1b19050f1709151b130b050b070d1b0303071709051b17010d091115091711070f0f0b0d071911050303031713091517091b190b0113170b150b1107190d131b070f150503071b1317190b05151b0b170b0109111b0519110713030903030d1119170f190f0b070b050d1907091901091b0513110d1503030d0717130b130b150917070f050f13191715150111050d1311030d17190b0509130d091911151907111301010f0f0f15010513031707090d011507130101010119010d1513010101010101010101,fun _ _ ↦ (0,0)) else
  if k=233 then (0x593e5948263e2a1f301047485e4f41245a3907132a69091f6f2230153f5363653661561832345e081d4f7051412150242e3b1e2f14392c4d070237545b670e1260233d2d09493c586e1c6f710b22116b10316c1569643f4061530870635f5c65065b363d496e6a11315240185f06326a523455556d6d204b7217444327684b427372041b465738446221432b330d450c680f2e19053b421a1e73032f265d47045a131b662c46564d1d5150381402374c602d35540b6b6c643a675c280e3329120d16201727230c57622b450f054e035d2566190a3c4c35583a282916741c1a4e250a4a7174014a0101,fun _ _ ↦ (0,0)) else
  if k=235 then (0x35273a2c1225592b3110081d06041616360d1d09120831590d033b4409110c310b4f2530541d540821184a040630022615160303201308020d093b0b2b0c210b1512161b130c2a4015272a262a544013202116090e25110410152b30360212440b1c22111c040345070c353559133a224f40071c023f4a20081510060d113a3031032612180b173f1b134a2a01090818090d4f2a2206162612150c2a0e073604114a2736201b440c0e023525024f0202452510033a2b17181b1b0701061017132c54250d2c22270b44063b450e0720451d010710112c17213f593b0420010e011b3f17400e01171c010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel60 : PLift (sectionCheck 232 5 rows60) := ⟨by decide +kernel⟩
theorem done60 : covered 237 := cover_more done59 kernel60.down

def rows61 (k : ℕ) : ℕ × PairChoice :=
  if k=237 then (0x434920493a0e0d4c253a0810142e314c431f131d13081607220a252e0717202622434c3a0831341d112e26040a160b080d11430a201f1c17020702401a10132623054049194c163717042631234c01190e1134312513070437221f0b140b1a2b3d2e40112b193a054c20313a0a0e2b171946022b4602431c250d1110142e37130d2322110e200a49084922260b160d1d401c3d041a0d46404323171a4601201925101f1f16343d17073a34130a081d02023725052837260b0e0b1022141a400434461d2e461c051f282b0749141d3d05281a1c10163134373d05230e1404011c28193d012801232b2801010101,fun _ _ ↦ (0,0)) else
  if k=239 then (0x5e70372f391a59386f49515c191066601875615b2a42430d1d4d624b291e0a1c06071a405b6207532e48114f135a682e59766c6b034748084e02093372113230543a520c395c263d06530b47720c0b4a25715a15650541213f6819562d6e14716d101b6945582f51751d1c3157153352672521635857630f345d20056b553c0e2b5f3b03610422743749180d0a1f13203f3a2a4a41354531085d3e746a356a4e43271217555644242c64706f60091e504f6c026e3d4d232d692b14340e221f175f12644b4c16163b6d3228365e386642294077764430265465731b24670f3c0446283e272c5023014c367773460101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel61 : PLift (sectionCheck 237 3 rows61) := ⟨by decide +kernel⟩
theorem done61 : covered 240 := cover_more done60 kernel61.down

def rows62 (k : ℕ) : ℕ × PairChoice :=
  if k=240 then (0xd0707070b070d0707010d0707070b070d0707010d0707070b070b0707010d0707070b070b0707010d0707070b070b070b010d0707010b070b070b010d0707010b070b070b010d0707010b070b070b010b0707010b070b070b010b0707010b070b010b010b070b010b070b010b010b070b010b070b010b0107070d01010707010d0107070d01010707010d0107070d01010701010d0107010d01010701010d0107010d0101070101010107010d0101070101010107010d0101070101010107010d0101010101010101010d0101010101010101010d010101010101010101010101010101010101010101010101010101,fun p h ↦ if p=930 ∧ h=73 then (55794,207507) else if p=930 ∧ h=23 then (55794,207507) else (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel62 : PLift (sectionCheck 240 1 rows62) := ⟨by decide +kernel⟩
theorem done62 : covered 241 := cover_more done61 kernel62.down

def rows63 (k : ℕ) : ℕ × PairChoice :=
  if k=241 then (0x40134620112f406f3b365b23421304103f4a0570462518613d0339205f2c4c415c1e115b24371b1b172f0e4b561766674e341d216e602b6f0d51070265713b080a30725922361c253a560e760d381c38640c3223645706664912190c35536748146a325a3e4e4d770405035c3409331059625449164d0916265e6c265d4a06583c6e5e2e68314f0f606c45701843244b1d550a122d57355d1562196b47432d6b1f691f6d514427612a69520758423d531e50022b7122766d7365773339482e4555151a271444741a29295f6a287508683f2c4c37782131303a5a2a633e4f54413c0f0b72472852507301747578630b0101,fun _ _ ↦ (0,0)) else
  if k=243 then (0x160b160b4d0b4074054d2f0b1d2004740a0b4353112f0d23356b04207704413a220a130b70581d5367204962040d3423655f0a6b1c0256100e7732022c590a3a14226a050d13250829381c58281a525001675c20465526622e040473103471172347075f4f0a2244131c3702312b1f1017075b3e023207020216165940055e1d081443111a350405410d26701d25490868651438560e642c0a286a1a4a291c5052013b46055c041011230d5522266e311f2e5b020e0225735e086d1a017126176168144764071f4a194f3b0508110d446e133d0e25376d014c61282b1f19760801173d07194c283e7601791901077901010101,fun _ _ ↦ (0,0)) else
  if k=245 then (0x160b090b0c4e0844090b114e1f0404440c4e130609105827173a0304291d12224706024e18131f1316085d100458302702110c3a2b1a0d02133542020212092208261d0624030d2733181753033a1a0303160b080b5d4408101d042c1218135d5802470d3506221d032b041a42100802171327352b42022702021609160809111f090c26091d220329244701301f2c270930010c3d1126530409123a170d3322031a030b0c441104240658472922020842102e022b02022c18120d180303215d302c08013d260410173501061611241d2901532e3d042c0d0321331249082e01181721533d010133492e2c21490101014901010101,fun _ _ ↦ (0,0)) else
  if k=247 then (0x480b1824071817351865420c06151812582f05651b21280c160308153f652c3b380e250c0a05053c321531210f041106196535032f081f38023f1e0c021b0e090721292c4515142b1e324b040405053c08034848244f3f5824280414122506062e45160b4f351b082c2f3204122131381402194f023b1f3c0a2202160907174b4206071c0317080703452942172b09063f0f11050b4b420435310e072e052f1e3b620a1948243e3804120622161f29582b1c312819021f0202092e2509030f0358110962220b3e3c1c52283b0a1b4508012c292b62323e042e0e03520122251c4b14550152623e4f1e01550f0552550611015501010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel63 : PLift (sectionCheck 241 7 rows63) := ⟨by decide +kernel⟩
theorem done63 : covered 248 := cover_more done62 kernel63.down

def rows64 (k : ℕ) : ℕ × PairChoice :=
  if k=248 then (0x1b0b090b0711170b09070f111315170d1b110d07190d1d110703031d051701150f1b1311170d05070d110b0d171d0b19051b1d09030f031d1309051709010d090f0d1b131d131911191d170f1511130303031b0b0d070f0d0517071d011915071d19051b091d13091707090f0503071715131d1b1b050517191519010b0711050b0f150d111b0d13031d11150f171d19111913191b090f0f090d01090d1309131d0f1103030b070b110b1907190b111507050d17111b1b1d150107051d030303131517190719091b0d0915130f0f0b050b170b150b091b0f010503031501190117130f050115011b01010101130515010101010101010101,fun _ _ ↦ (0,0)) else
  if k=249 then (0x4a254a25262544172c2613252322261750160e1344251417232550221d2604350e10081638232f133e221f201d040e17193b3b3b4d2826111f2c02131402413526071c284d08100b3e1c2307042f38200d1d01224d2f1117161d500a040e41350a1d323b28473517084d0b282f4738110e1f28380a1105131f0a02024a4a07442c4a4a07200d4408235005040e10380b190b191c193b473b3e221441411a4d201623441f0d0135112c44041a3232501010162f380b2214021f024107050d4d350d191c1d291932473e28074729081a472c081450100b1c143e4105130d1c3232292f2c1a051120163e0a1a0129010520291a010a2901010101,fun _ _ ↦ (0,0)) else
  if k=251 then (0x5b5079500a412c2872052541751656286c3962051b255f5d20437c160f2b421411363c394d62307b7470516b574e045d0d101943653e120b6f0f2d2b0c21451417112336401e2261134d1a311d182e7b263a4c7038517a6b1c52334e5504584f3d7760104871735c0e65153e29126e0b646f3576272d6968530c5e21025b790a2c724a75566c371b5f207c1e42223c6130745957080d1931241d5a184517234044131a3a2e264c38071c33554b7a3b48730e2a521f64352769535e0209584a4f373d03777860590832245a714644345c6307664b3b152a1f6a293f09676e03784932474634636676546a3f67064947682f547d066d2f7d6d010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel64 : PLift (sectionCheck 248 4 rows64) := ⟨by decide +kernel⟩
theorem done64 : covered 252 := cover_more done63 kernel64.down

def rows65 (k : ℕ) : ℕ × PairChoice :=
  if k=252 then (0x1f0b0b0b2f0b050b05051f0b2f0b05131f050505011f130b132f0b050b050b130b110b050d1f05051d011f1d0b132f0505050b0b130b0d0b050d1f05111d010d1d0b131105051d0b0d1d050d0b050d1d0b0d1d010b1f0b1105050b1f0b2f110513050505110b2f13010b2f0b0505010b1f0b112f051f05051d11012f0d010b0d0b0505010b130b112f051d05051d11011f0d011d0d05050b010b0d0b1d0d051d050b1d0d011d0d011111051f130101110b130b0505010b2f0b01132f011105012f13010111011f05050b010b010b011301011101012f1301012f011f0501010101010b010b01010101012f1f01010101010101010101010101010101,fun _ _ ↦ (0,0)) else
  if k=253 then (0x2a311d151f4c06240e4108143c06515d19182341200303263b624703354b29120c1906071d2315472f200a042904040a0641311e4c3b0303121a4c4b1e02023a0c072f460541520c2a140862060904472b100810190a460a132505041b2b231336070540053130312026352f15040e3b5d120236143a192b051e52251a0262091f0c300623511b4640031f033404091f1d122014294b0e624c08245d3c04182f0508245107081010573c1305341e3602183051252a0e5d02131a02021a0f0705571b400325013a47520c09243c18010f0c4b1b2636350a402a151d0a3407463b683a52095701090d68300f26340d292b5701350f68010d01680d010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel65 : PLift (sectionCheck 252 3 rows65) := ⟨by decide +kernel⟩
theorem done65 : covered 255 := cover_more done64 kernel65.down

def rows66 (k : ℕ) : ℕ × PairChoice :=
  if k=255 then (0x160b0d0b070d13250d1616130e040425020d13160b0e1a130b0729341a16072934020e1329340e0b070b1a0b042504341a160207172902021d020b02020202290e1a170116163413250e08341d07040b290b0725010d1d071316340d170404341d0d0b0e3402291d0b1717161a04041a131d080d0e0b020b0225021d020202161a07081a170e070113160b072504043407170e161a07081a011d0807160b040e1729081d0e0716250e011d0d0e1704250b1329020d070829020e02020202021a0d29080d34250e0b173408010416041d1301080e07130816251d0801010404010e160817010108012907082501010401170108010101080101010801010101,fun _ _ ↦ (0,0)) else
  if k=256 then (0x350b0d0b3b0d1d051905370d391d170313190b051d0925030f072f03311711011b131d07350b1305091d1909171b07031d0f05070d110b031f0f21091f112101151b2d0d251d3d07070b170b191309033309150303193b072f170f05110731013b1d3d0f15050d07170d390f370b1903031f250f131f15073f1f3f0f3f1f3f010b15330505132303271b0903070329012d07350b23171b053119110d0f092f01250d23090b152d03370327072905390123113b09330f350521111f07210f1f012b0513031b03030139152905270d37010d172b0d3d0705011109310b2f190f01050303012b1b330129130701091527013d011b012d012b010101010101010101,fun _ _ ↦ (0,0)) else
  if k=257 then (0x102210087d224f115b691d084a392c0451610942706312116a5d5b59182328781d756853730d4a4c051335722c1a3e04276051257b61526403330e163755700220633a5812244b50316d6a7c5f5d1c21746b2d385a30184f69230c09283d59785e734c354e756f52685c06536c6e7c546b5a140c3d5e626f5c6c541419133c3c44442f723f3b4746171a2634413f66573b4827472b60467a1b1749254d4529267976347e71412e77157f03667d3357390e4236164867370d05553e1f7b642a0220074b6d5f212d303a1b0a584e0b066e40246243194d2f50456531292b7a4932797e2e7f765636670f1f2a071c710a0b40437465803277560f151e3880011e0101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel66 : PLift (sectionCheck 255 4 rows66) := ⟨by decide +kernel⟩
theorem done66 : covered 259 := cover_more done65 kernel66.down

def rows67 (k : ℕ) : ℕ × PairChoice :=
  if k=259 then (0x1029430853430627433c1459350643042f1a3e3c1e200f5937521b03193c054b13450959021f211e221e110a286817300d3c5a52291b270303181a590f5a02022013614511174b0d2603441f0b52061e1b224c0f360310100814100b08170d30040d132e0a45372908260b203d4b0311041f0344680d0a1e190b225a18022137025261530c341b35532f3e171753363005260901354406282e0b2f4c273e1a0f04356811134c190f3d45212f100810053e04091437081834025a06680a1f14180202610c28613d1e360a122d222e052934040927190c2120051a264b0f010611442d09363d03120c1134170d2d0512300c28090b010a122d4c0c12012e011201010101,fun _ _ ↦ (0,0)) else
  if k=261 then (0x10100d08310d1608113134080a16140435113261071a2808310a1a0b041446041729471717190a611f07591a14282b0423310505080d160b0802290a1a230202021a2c290b475017053d14193b0a2c3504582b0b583b010d47144f14115032046b230a6107113e050d080a0d3d0b176b440428020729190a110d02233e0244020202201a622c0534140b35320e50621a0446173d17141f590b2b4605101608351a040458072b050b3b2c083b5801470d11326b0a074f1a14171744500e1922024f440220620514610e620111113e0b46100d3404070a59081f3d050b0e1a176b0e224f0407280101110720340e591f050e11010d070122200e3e01010e2201010e01010101,fun _ _ ↦ (0,0)) else
  if k=263 then (0x1c267f0e2f747313612d4d440b0d4e077d4b5f6c051b143a2f4f824a6252157a6f25735327235b6d2a0c645d48302022042d067e2631447d1b827a273c677e8067385e45160d0a5e43294e5477084c3678392c81191732763b0f110a66515f1d7c2b3e6c7b43345c050e6141333a24255b5d04315480162975773b793e5c333d6e796e4c1f5a1a713669634a4618605a620339701a5210722e1e6556811c744d07194f1553353006633c38326a7817551d5946241275421871570f1056233511551257020209216d6b4928032a21513f400c7f130b4b146b6f586422497c684548082c76662b34414772203d1f6960702e7b831e6a5942506509283f3758684047018350370101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel67 : PLift (sectionCheck 259 5 rows67) := ⟨by decide +kernel⟩
theorem done67 : covered 264 := cover_more done66 kernel67.down

def rows68 (k : ℕ) : ℕ × PairChoice :=
  if k=264 then (0xd130d07070d05130505010d130d07070d05130505010d130707130d05050507010d130707130d05050507010d130707050505050d13010d130707050505050d13010d130707050505070713010d07070d050505070713010d07070d05050507130d011307070d05051307130d011307070d05051307130d011307051305130d07130d011307051305130d07130d01130705050d13070d130d01130705050d13070d130d01130705010d13070d130101070d05010d13070d130101070d05010d13010d010101070513010d13010d010101070513010d13010d010101050113010107010d010101050113010107010d01010101010101010101010101010101010101010101010101,fun p h ↦ if p=930 ∧ h=73 then (54514,201472) else if p=930 ∧ h=23 then (54514,201473) else (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel68 : PLift (sectionCheck 264 1 rows68) := ⟨by decide +kernel⟩
theorem done68 : covered 265 := cover_more done67 kernel68.down

def rows69 (k : ℕ) : ℕ × PairChoice :=
  if k=265 then (0x1717155b1725175b6017112509171548436039261511183d1c09075b5110104804430b3020333426422547472b0c0d3d1a0e1f16024c115b0c5110102908602402022a2e130b3d300e201633111a3e1320211f2509473e47652b4d0c650d30391c1a290e242a06160d024d4c261156484c0c184303103308162f0e0806600d2402022f022e15072e21131215513915181c07031004160b344211211a341f011318202921042a263d0e09133e0b1f123e2b652b30384d24060d65265607180639091c0c0d02292e072112512a0303080b1b213401184d04261c130b122b2b38481a4c0706090c0443420303081b3330081c16562f1a0e120442060130385601121b0138011b2f010101,fun _ _ ↦ (0,0)) else
  if k=267 then (0x281422141f14280a221f32111d141f0a23140e1d0532350a083b29144d0d250532231f112907251d194716191f351a350704233b4a17380a414d381d201a1c050202503e441f130a10410b07323e0e3b2919042f200b0719010d2247261a2f05112932045025224a134a17410d1c530a443826532f3823263510161a4153562f190253190228283e28280b1d1a130e3511082b4125043e292332161a25074a3b381717204d0450502610080b0e2b08205601221d05110447223b2b0d1c2f26471335102956024d0244500b3e1c11074a3e4a2c25131717384726161c080e44050b442b4d0d132c534d50161c56232c3b2b4710104408560d2041160e012b2c2f56012c0120532c01010101,fun _ _ ↦ (0,0)) else
  if k=269 then (0x52527a29163d79297516243d544a2e723275260b082430687c54314a851742722f197d4c6213140b5308051261303c687f7c462a3f6e73256b445d176c218239596f02191b485c4c60628413280a78812753090455051d123a615618453c2b34407f0c3e3b46642a5e3f1e6e577371250d6b1a441c58207b116c4721704106390e591f6f3302697a2c792348652e32261060153185422f7d4914670a4b780f817e27375d35825b041b5c4d84281d4e09553a7456832b80183b45511e57710d34384022472d0c0e3e66692c2365641015035e49674b0f7e37355b364d504e6374838076515f1a38222d1c66584320037b77116a36506307765f705a414306776a6d074f5a861f6d4f8633010101,fun _ _ ↦ (0,0)) else
  if k=271 then (0x391a136b33633c0d1309077e6a6511522b63516e14416656613d541e1d03278158687d7e4b5e6a83697c5c841112823f6c314c352a2108555125807f5b1914290570027266263b56284d3a5f793d2237546d590a43501d6786031a330d07652b6e235857817d0b698477312a5571190f725e4d7937591f86762023742c7c71475c1f202c4760603449124549827a063f53172462424a322f4c757a356f060e4615212d535d40173e4f241b2e7b250c4280484a7f396b3c092f521c41611e27684b8305366c70086f5b290226780e226d43674e153b570b77100f28047674445d3a34455f166232753e462d404f850c48641b1c5a2e36187b78384e0a1004447316508785645a183830738701300101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel69 : PLift (sectionCheck 265 7 rows69) := ⟨by decide +kernel⟩
theorem done69 : covered 272 := cover_more done68 kernel69.down

def rows70 (k : ℕ) : ℕ × PairChoice :=
  if k=272 then (0x170b130b2b0f2f0d1309070f1f0d1f0d030f17090507090d2b0327030f03050507010f0f0d0b17092f0505071f09090d2f0903050d05130b090f030307051b0f050709011b0f1f07170d1f05090b1309270d0703030505030303170b0f0923051b0d2b090b010d091f0d2f05170f070b13092f0f23030303230723092707170b23052307230923010b070f0d09030d070f0b1b0d0303030501090b0d270f2b070905050b1307270f1b0113072f050b030d032703030b2b050d0f01092f010f0f2b071f0d1b09070b270b2b01070d03090b0303012b0d0f07050b1b0f010727011f0f0b05130d010f0701090b17012f0303010d070b011b010f050d01010b01010101010105010b010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel70 : PLift (sectionCheck 272 1 rows70) := ⟨by decide +kernel⟩
theorem done70 : covered 273 := cover_more done69 kernel70.down

def rows71 (k : ℕ) : ℕ × PairChoice :=
  if k=273 then (0x101413081629050a0b053d1d04041404040b290b05281f1929040b04280a130510040a281d190216190505290b3d141f0a040402160519022914020a1d1d020202020202190a1f283d1d161913040a2808290404041d0514080a013d132829130b051d190a041402130b1928051d1d0210192814040404051f3d1f1d200213161002050802020202283d0a05160b011408290a1f080a2813041313013d13140b0a08161329081f0404041f163d14011910100828200113290b1d140a13190a3d10280205201f0202020a020220051601080a3d0b2013291613053d1304291f01100810191614010a20011d0120040b051010081f133d011f20011601200104011001010120050101200101012001010101,fun _ _ ↦ (0,0)) else
  if k=275 then (0x251f471f07340e4e470907340d0e064e043440090c074a1a030d39071003522704040e343040600c2a0c1b0906251c1a220452381522020740102e0303290c2702023f024a0e431a0818062008603b0c392a6706041b1009720303251f0e090d4e110604075204380c1b59223802300927400e086017310403032a29020c516b0902170229510202022547071c470e1a060867184a03392052041130113b15061c22591501672e0618043f4a431006086b3913032072031f074e0c0e0409350d30270e1131063b023f072e290202431c0e0c671b72591111153859015c183109016b132006070c08356011173b3f2e0443031372012a355c310126060151116b5c09130135172601015c265101012601010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel71 : PLift (sectionCheck 273 6 rows71) := ⟨by decide +kernel⟩
theorem done71 : covered 279 := cover_more done70 kernel71.down

def rows72 (k : ℕ) : ℕ × PairChoice :=
  if k=279 then (0x323b1319231c1a4f0b176a193435041c130d165f056a5f0e0a1a0e0d610804370d132b0a0e290a612e162535075f441c102c131a0a19566816611a020802020e4f0d02440237461668070a0b17051c3d0e200b0d103b04352e1c203d012b1c0725610d050e13460d130a73073b2b0e73400a2c40162958046a04100207083232194f0a162310084473020225192e6a0505341007490d2358131704054f0e0a4025195617070b560b4908103b20043d68052e1c131610083d200113220b44040e58110e082c0a2916022232193502020d02073405082c231c01560b2b1307113404044d0b1916084019054d0d1c582901370b1004050146010b1111015f191007081c4937046846162201100149014d2201734d01010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel72 : PLift (sectionCheck 279 1 rows72) := ⟨by decide +kernel⟩
theorem done72 : covered 280 := cover_more done71 kernel72.down

def rows73 (k : ℕ) : ℕ × PairChoice :=
  if k=280 then (0x170b090b0909030d0b0917170d03030b090d170903030b09030303030303030b0d09010d0b090b0909030d090317170d03030d030d0309030303030303030117090d0b0909010d09170b0909030b09030d170b03030d030303030303030d090d0b010b090d17090b010d090b17090d030b090303090b030303030303010117170d09090d010b011717090d010b0d0b0d0917030b0d030309030303170b0909010109170d090b0d0109010b17171701090d0b09031703090303030d010109170b090b010109010b090b0d010101010d171701030d0309030303170101090d0101011717090b0101010101090b0101010101010117010303030101010117010101010101010117010101010101010117010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel73 : PLift (sectionCheck 280 1 rows73) := ⟨by decide +kernel⟩
theorem done73 : covered 281 := cover_more done72 kernel73.down

def rows74 (k : ℕ) : ℕ × PairChoice :=
  if k=285 then (0x1d2b1d2b0d2b171a3b10072b0e3b0d1a043b02101708071a0d25163b2c10080d042c04250d022c082b3b1a2c0e250b1a17102507040b0e25022c10100e1d160d02020202100202250b0e07010e2c1008072b163b1c0d2c04040e0d2c071a010d253b10100d1d1d1d0404250b0e0708250b0208161c1010082c072b040e162b101a022b02020b02161a08020202021d1d0d1717103b0d0701173b0d16072504041c071d1a1c2b1725080e010d0e2c041610040b07173b0e1d1c0708170e01080d0b04043b101016081c172c1d0e021a2c02020202022507171c080b0707081a1d1c0b08011c040d161c0e01080e3b1a081c1601071c2b012b0407170b0e0101101c0d0b011c160d011c0104010e0101011c0101081c0101011c01010101,fun _ _ ↦ (0,0)) else
  if k=287 then (0x585c392c4b36092e2b27404a170f4b16553a3563091e471b4b0b13103d2712172f0522511b142128020f0a2019095f2508270f3239124b0d3c582e633a47030b5f0a163c0202021d6d252e2f126d5135360332100955740f040d0543120824743a1b2f631d101e1a22362247552733083540585c58160628085103090f0503320d083655111719401b1108111111113d434e0b743c164e0a280b124e241d1314044a0d012f1a100d20434e052c2b0a102e2222212c133a390b4725440313032b14514004040a06283d3d145f0220331939021a4a5f02020912056d631303241b19140f1e6d5c062c045c2b171b0a33353c44661d0c010643321022132124031a20211444744a06050c01660b040d331e0c2566010c4406010c0166010c0101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel74 : PLift (sectionCheck 281 7 rows74) := ⟨by decide +kernel⟩
theorem done74 : covered 288 := cover_more done73 kernel74.down

def rows75 (k : ℕ) : ℕ × PairChoice :=
  if k=288 then (0x1d0b0d070d050b05050505011d0b0d070d050b0505050501170b0d070705170505050701170b0d07070517050505070125170d07250513050507130125170d0725051305050713012f1707071f052f0507071f012f1707071f052f0507071f010d1307051d05050707130b010d1307051d05050707130b013713070537053707071337013713070537053707071337010b07050505011d070d170d010b07050505011d070d170d011f0705052f011f070d172f011f0705052f011f070d172f0113050501130125010d0b250113050501130125010d0b25010705010117010701010b17010705010117010701010b1701050101010b010d0101011d01050101010b010d0101011d01010101010101010101010101010101010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel75 : PLift (sectionCheck 288 3 rows75) := ⟨by decide +kernel⟩
theorem done75 : covered 291 := cover_more done74 kernel75.down

def rows76 (k : ℕ) : ℕ × PairChoice :=
  if k=291 then (0x11281628372843142928170b402816142504234c43170514102c19521328460a171a5b1c224f401434103725290e4f2b2c084920261317142305080b43235e0a1a405843025b0202220d521f172520262e1d0752584c462534041d2e054f070a011655080b1a29165b265e3d042222292b2e193a0d5e40141c524f230b4c04055e1a20251355190d2f0e4c5e4f19230e0211111111082e5811343d201c10260a461f551a173a37083d2c344c1d055b433734491c2f221007202313580a071d460e011a16290d1604580b19551f1c3a102b374913260b293a02022c252e2c460a2f2b551f0d3d312e105b4f0443400e2b3a0e49525b1d2f1f3d08402f37462205194c490d07553120263a342c2f133152582b49013d1c315e1f1d310107013101010101,fun _ _ ↦ (0,0)) else
  if k=295 then (0x11150e151707714e0e123f0721560e4e53073812713f081a22216756510749273f473607221c0b092b560c3d0c081d1a0611532e1051042b3a30020712492927033f13474c1b121a02220d1c420b310967334456180c1b3d24065d04491d0b0d1f0315114e47162e1508215127041c2b351d31300b024c1a1712224213440c6c0403033d2e132c35304c361b6c09131a020202110e17710e33420e533871102267511f333644162b180c3a065310083a01242906265d12040d49316729181b0d091f0b0311152c15214e384727164c1722130c08062e2c3036271302021c31331c35101d1f3116183a0b08011726241a6229360916112c4238275d4418061d6c2604311c1b032c3d10172462361658355d181d26621b2c100d6c58090162580d01015801010101,fun _ _ ↦ (0,0)) else
  if k=296 then (0x1115111f17070d1f131505071d0d1b1f0b071d1f0d0b05072119130d09070303170b0d23011d0b091b0d110b110f17070d131517211b150d1d0505070b091d03030b0f131b0d05230901211d1f2123171f1d0b091111110b1f07130f1f17090f03031715231521150d21191b130b010d171d23190f050d1d0f231b09191d1111110503130d21091b230f1d0d170519231d0f0d01151f0719151f1521071f0b17191b070305230f0907110f1113171b0b051f09230b131d21010921171d09130f0703030f0315071505230b150719171d230d07110513211b0f1b090b0f011f190b171f031b0323131921170521231f2109191f1b230f15051513191d151113111b1101190303031321012321191b0f05130901010119010101171b05090119010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel76 : PLift (sectionCheck 291 6 rows76) := ⟨by decide +kernel⟩
theorem done76 : covered 297 := cover_more done75 kernel76.down

def rows77 (k : ℕ) : ℕ × PairChoice :=
  if k=297 then (0x71460e4653070d2308460507744610235b0419500d1014231c43082210072b17045b3e040411112356073b1005531a23140e083a0e04042319103808437402172202193b023e05020202111a0a17322805567c225b1910081f04320a22590517590a010e1d08073d1a1f3504070404111d114008057c5b2307610d742004385304224302501a023b7410401f1a28020210250202710e71710805350e3d220e171c08202b047c04232532086114103e0822053b080d1917502f110a0d050559170a32220a59013a07191d10045640021d0d1a1c07053550022f08020202021117052b3d1a382001082501281c05350d040407013d3e0d613a190e3a010d4008532b192011054338012f280d1a5e011461052501015e04011f2f01087c050156015e0101015e01010101,fun _ _ ↦ (0,0)) else
  if k=303 then (0x2e3b0a170b0a59501d0b3505105f0b3e0e415338591144050b13255f1f0b2928620e0b4107222b384a5f0d4d3b44133550200e0831254a62281d2c382e2e171f11313e07445f08532902025c162b201c4d163e5f0e2f113b62505c2223132c351c5f1f38010e0a29070a412005252662472844232f4d0e380517084753172b1410115031351f4707204428381308415331470d2f560202111416591d2226161c445923254a2b5c625904562c073b26591c144a50352e2e223e231029042c194d560811285c1f0d103e010a071d0519040a2f311a08412b203b352925282619311a0202144d051641234a1316561a261c2f0d2e171004251722530d3e141d19231c10563b29501d1a044d2c1f5347192f5c2032221a143262561332042c26195c4a1a32472b0d320101013201010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel77 : PLift (sectionCheck 297 7 rows77) := ⟨by decide +kernel⟩
theorem done77 : covered 304 := cover_more done76 kernel77.down

def rows78 (k : ℕ) : ℕ × PairChoice :=
  if k=304 then (0x11112d0f0b070d0f2d0b15051d0d090d1907030b111105050b090f0335090703030d190507011d0b11111d1109052905290b150d190f0b09030f3109110711032d030307310d15051d0709010f0921070f1129050509350d19092107070303050503070303110b0f090d190b050b070f0b012109290b250905110b0719110f0b35070f0303030307250b250d251119112509250b25092501150f07053105190d070f111109031d030d050109150f2109310d35090f052d1129070d0b2d0109071505090d1d0703030303110f0d0b310f01090b0f150d150b0705290f0b071111090b1d013505050d3503030321010f090d0505112d0b0107210d2d01290f310b1d0f0d07210f2d113101050d03030101210131010d0135010f013511010d29010101010101010d010101010101010101,fun _ _ ↦ (0,0)) else
  if k=305 then (0x484848240b481c24180b57246b0e0912751804241c4a2c24106b180e3b0907121d591c0c2a0438241b0e294a18163112131075541f180c07043e451a02220b09154d34592c0e430c6115020227380912081b0d0e3870522533184d164f3104121a131d0803592f541b6b360c4a062a071704113e3839541a3e021b22336106092915254d311a032f1016150e394022062e611315400202022727161c0d571f1275081c2c1d0d3b071d1c2a7036290d2517751f0c0845010b13342c430b041109101a3852334d4f08341d03591b2f572a2e11706b3b36290c294a3106201545222e17430227160d1f33381d390354360d173e0801131b0b1110336661340607572e703b29522520451f43111a3303032f2e10171620664f075c3952401f1166062e17204f5c1301665c4001015c01010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel78 : PLift (sectionCheck 304 5 rows78) := ⟨by decide +kernel⟩
theorem done78 : covered 309 := cover_more done77 kernel78.down

def rows79 (k : ℕ) : ℕ × PairChoice :=
  if k=309 then (0x2b2b0a495b1017491f5b32051c175b58431d046152323d085b1c1f28231611583255104305044061100d40195b522f31265b0b0e3a1d322823222961312b072c58171c55491052252831020202142e644f081329222019195e1664520e2f3d040b2632611364010e103a07431f320814162f1d220d1f370b2031552b1749432c145819191d0e045e25370a082f520b5507141c311a262502260211204f2e3a642f2c43081a3d4f3a23112e20052810402c5e4c610d645e29052b491c073d284c040b5813221755611113162e26010a071f052c1d523740252e4340193a312514231607221a2502114f292f1f3d4f46640a204f4c0d4605492b17043723551c162620292c1a402e283a1d5e0e344c375e34460a581a0a0e0823224c293d0b0d46343713141a11464c340d0101344613013401010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel79 : PLift (sectionCheck 309 3 rows79) := ⟨by decide +kernel⟩
theorem done79 : covered 312 := cover_more done78 kernel79.down

def rows80 (k : ℕ) : ℕ × PairChoice :=
  if k=312 then (0x111111170b0717050517050501111111170b07170505170507011711111707111705050b05070117111117071117050505070b01170b111707110b050505070b01170b111707110b050507070b011717071111110b050507070b0117170711111105050b07170b010b170707111105050b07170b010b17070b171105170b070b17010b17070b171105170b070b17010b170705170511110b110b17010b170705170511110b110b17010b170505050b071107110b17010b170505050b071107110b170107070505010b070711110b170107070505010b070717110b1101070505010117070717110b1101070505010117070b010111110107050b010117070b010111110107050b010101070b0101011101050117010101070b01010111010501010101010101010101010101010101010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel80 : PLift (sectionCheck 312 1 rows80) := ⟨by decide +kernel⟩
theorem done80 : covered 313 := cover_more done79 kernel80.down

def rows81 (k : ℕ) : ℕ × PairChoice :=
  if k=315 then (0x115611560b100d2b080b10100b08042b26040413021725081725100b26042b2e10130404110404130d021008022517080817112526081d0404040402112b022e0b020d1302022e025602020202021d0d100d29011129111d13040b29081d0d041104111d26101d2901261008131111080804041304040d020d11082e17022517101317080411040d0402100202260b02022b02560d020202020202020211110d0b082e0b012608010b1110085604040404132501170811291d08081d010b1d04295604041d10291d08260b100d1111291d01201304100404020d101156022e02020820020b0202020202020201012001080b11560108202e01170801132b041725010d13011720010101100b2e01200d010404012b1011010b01101701250d010101112b0101040101011001010111010101200101012001010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel81 : PLift (sectionCheck 313 7 rows81) := ⟨by decide +kernel⟩
theorem done81 : covered 320 := cover_more done80 kernel81.down

def rows82 (k : ℕ) : ℕ × PairChoice :=
  if k=320 then (0x111117070b071b033b0b1107071b0d030d0b1d03111113031b071d030b0311033b03030b0b1313012b111b0707132103270b0d070d130903210b09031b110903070b090327030301270b090b27130901171b11070d1b0d031d07070b11110b031b093b0317030b0303033b0b130707011d111b0b13090b010d1b0d071109170331072b0b1b09110307093103030331011109310b31071b013109110b31093101210707031b112b030b032103170303030313130121071d010b1113073b0b21010b1b0d013b0b1d011b072b03090b110309030303030b0701111327012b07270109132707090b0d0109130701090b270107032103030303031301170121071b012b010b01071b3b010d1b0b011d01170113070b011d013b01030303030101070101011b012b010101170101010d1b01010101010101012b010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel82 : PLift (sectionCheck 320 1 rows82) := ⟨by decide +kernel⟩
theorem done82 : covered 321 := cover_more done81 kernel82.down

def rows83 (k : ℕ) : ℕ × PairChoice :=
  if k=321 then (0x1f261f26082634131c082326532608134d0e190420266813315f2e1a1d082c2c344d080e412953043e2041473b2b1a13231d4d5f0b170813193b34040b62162c141a4a5c141c590714563129055f44023e68251032655c13103b17342f10682c2947621d4a4d2e65595c0117232f410d0e29474425344d04203b561617162f162814071a22144a5c320a590405592207502b23560e1d1a4a22055c5f072202021f1f101f1c1f53102f192b56312e0b5934384153655f0b20232f4d0d19680b2c2828144756310a443e3e325c05530d655062113b59010a411c05250420562e2c500e19291d3805531723621a440202023e10383b2f2b62316817110b251632162828280a1107200d192947251c4a2b2e5044070a351c440e3e380d62685f25325041110a3547382b35312e1d110d654a5022323835011165350101223501010101,fun _ _ ↦ (0,0)) else
  if k=327 then (0x46464c230e4c2923670e6a2605290e253267400755354f260e340b223d0e61251f194f6a5b2005072f5564352f5e28130a0e0834200b2b22403d1a0704612c4905462319114f226a3a6425201634193a021f1c610a643d1c0d2f495e5e144013080a22072c04141a4f105831014c5b1126206755640d4c072e041767132c0b49103446466a252943612e2f5e322204353d3a436426252c103a0b2e341743283a0202021f2b1c52616a051c32403d4f1c160d551f315b052f5b5e281408202b401a0858052311290723161904350a0d1a494f4010222c143158015b4c67644c1117260b201f6a52552f32080d19262c3a112e2802022b52671c13311655310a5b1d1017345846292332350d251329284349612b2e161f525e081958111d043735313d0a1d174352321a1328492b163710581d370b142e521a1d1737430114371d01013701010101,fun _ _ ↦ (0,0)) else
  if k=333 then (0x79430a4f080747341f550b05101c08353d1f3104220b11162308075e3a0b4f1a0b6b4f22042b103d281c2c621c8b581019500d0811074c0e1934130459350d67190b383e112c74220e02022b43081c02022802112b161062220e797905588b0b6b260b702f043804051113167026012f2c1f741d1028160d0b552235410d3a0d07196b0d1a14084c1d1c14350e740b11040519021f1f62470a433d08410e113e2b02671402027d0e5938191610161d311313190e434f16580410502c1c8b4c08224c1950590b0d28132f0a197d1c04047007267905136b165e380e2670010a071005671f2259071a1a083a8b1c1062023e460a555e2202670211101905551f4674160150130d220d070d221c7d04311f0a1d5e0a23580516820e343a1c083e118231040705017d01131f070141230a4723051f34133d47040a2f010e4111460113010a01824601148201010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel83 : PLift (sectionCheck 321 15 rows83) := ⟨by decide +kernel⟩
theorem done83 : covered 336 := cover_more done82 kernel83.down

def rows84 (k : ℕ) : ℕ × PairChoice :=
  if k=336 then (0x110b170b1705050b11050b050501110b170b1705050b110505050b01110b170b1705050b110505050b01110b170b170505051105050b0b01170b170b0b0505051105050b0b01170b170b0d05050511050d0b0b01170b170b0d05050511050d0b0b011705110b0d050505050b0d0b0b011705110b0d0505050d0b0d0b0d011705110b0d0505050d0b0d0b0d011705110b0d0505010d010d0b0d010d050d0b0d0505010d010d0b0d010b05050b050501010b01110b17010b05050b050501010b01170b11010b050505050b01010b01170b11010b050505050b01010b01170b110105050505110b01010b01170b110105050501010b01010b010101110105050501010b01010b010101110105050b01010b010117010101110105050b01010b010101010101010105010b010101010101010101010105010b01010101010101010101010101010101010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel84 : PLift (sectionCheck 336 1 rows84) := ⟨by decide +kernel⟩
theorem done84 : covered 337 := cover_more done83 kernel84.down

def rows85 (k : ℕ) : ℕ × PairChoice :=
  if k=345 then (0x200d2010080d07291d0d1c102c1f08080b1c1f04071c02291a1a1a1f491a11201c0b072b1149101c1d1f040e0b0249082c1a0d160d0b1c490b0e08042b1620040e1c16110208290e1d1a1a491c0229020202021f0202290e38070701110b0e20081f1a0d10292c0d110d040d0e1c1149080b012c1f29160d1c38491a1a20201004110b0e380b1c111d020e0849111c38080e2c1a29040d2c2b1f0d082020100e021d102b1c0208491d0202021a1a1a0738381111161f070111161c2c3807110404040e16070d1a0d160d2b290b16010b1c0807293a0404112b072c0e081a1a2c07080e1110011c071d0e0404041f07023a2b16380b070d0b1d02201002020202020229073a49160e111f380b3a01491a161d1c013a3804042b0b10200b1c10073811082b3a1f070d1d29010d3a112b2c0b2b080e2c0138011d100e203a0801013a0104010b012c011d012b013a0101493a0101013a01010101,fun _ _ ↦ (0,0)) else
  if k=351 then (0x462322231d110a32051d4711050510321104296d0a4744290e0b05050b106119131113044d8e046d2b0504310a441c290a07110b6d050b2b290b5308203e0a190413534c171367025f6e0e8e0e027a5f022b3e05100202313a0a0a22071c1619590507071d114008136d1c0420740e2b3a1940740153110852102b3e4c05588804047a172952074c081713171c6707021f730a6e26072347040e19022c3d085f44023159023e6e2b020802023d020246223a0a058e052022290a880e0a166119264d04050407380a221d0b2917200a085313255f0e1c7a04611004740a072c59013a401938200e74400122520511580437290710132b0e1f0a4c2305322c108831024d02027a0217078e2052880a67260108382216170717251c376104072c0173381c732205953701260e07463210474d040407011967011f16073d370858731c449501014620590401251f016e582b0101200825019501013d9501010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel85 : PLift (sectionCheck 337 15 rows85) := ⟨by decide +kernel⟩
theorem done85 : covered 352 := cover_more done84 kernel85.down

def rows86 (k : ℕ) : ℕ × PairChoice :=
  if k=352 then (0x350d27091d113d09191d050509051f09111945073d031d050f090d052f09270303113d03030303051d050701111d2f073d073509350d050545191d090f111f07090319052d0515032d031503030307052d1d15052d0715011f113d070719110545050707350d35093d0d190927030f051d031f03031d3d070707110519092f0707091d013d194507271509051f1507032f150f031d15350935030303170717091715170707151d0517151707171517010d091105250505032f0703031f1109032703030505012507070d3509190d1107050505094519450925110f0127071905051d0d030d09030303032507070509011f012f0715112d0115192d0905190f0915072d09151d2d01090505030f032703031101010d090d0705092f01110107012519090145070501011d27012f0d19090f0d25010503030311011f07090101011901070125010d010d014501011d010101010101010125010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel86 : PLift (sectionCheck 352 5 rows86) := ⟨by decide +kernel⟩
theorem done86 : covered 357 := cover_more done85 kernel86.down

def rows87 (k : ℕ) : ℕ × PairChoice :=
  if k=357 then (0x2e1753172f170a143e5308341f052e1404100d5304042014102c05051753290a14040b1f532008341405040429101a1a1408022c0b202e0b05140b172029040a1f1a25022e05050816531f20022c2934020a140202020202022f1410291a0d0a2505100834042916080b0a3e2517040b1a202514080b013453201a2e3e053405162c100a04290d02205317141a3e1f2c08160b342f081a1004043e0405290b1a080b160a5314080b1f020502020b02020b022e2e2f0a20081f2f010d0a20100d1725340a2f1f140419340a01162e0d160d0a1f252f052c100825161704160414190d0b3e5329140a0b2c1a251f0153143e340410040a0d2e141f0802191a02050502022c2e081f0d0202022919053e0108202e172f17250b160a0d3e292c04040404250b53010b34102f052c080d341019010a012f3e0416193e142e19012c1a190101012f163e050817010a29040101192c25012f20010119010101190125011901010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel87 : PLift (sectionCheck 357 3 rows87) := ⟨by decide +kernel⟩
theorem done87 : covered 360 := cover_more done86 kernel87.down

def rows88 (k : ℕ) : ℕ × PairChoice :=
  if k=360 then (0x110d070d0707070d070d1107070701110d070d0707070d070d1107070701110b070d07071f0d070d1107070701110b071f07071f0d070d1107070b01110b071f07071f0d070d1107070b011f0b071f07011f0d070d0b07070b011f0b071f07011f0b070d0b071f0b011f0b071f07011f0b070d0b071f0b010d1107070d01111107070707110d010d1107070d01111107070701110d010d1f07070d010b1107070701110d010d1f070b0d010b1107070701111f010d1f070b0d010b1107070701111f010b1f070b0d010b1107071f01111f010b1f070b0d010b1f07071f010b1f010b1f010b0d010b1f07071f010b1f010707011101010d0707010d010d11010707011101010d0707010d010d1101070101110101010707010d010d1101070101010101010701010d010d0101070101010101010701010d010d01010101010101010107010101010d0101010101010101010101010101010101010101010101010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel88 : PLift (sectionCheck 360 1 rows88) := ⟨by decide +kernel⟩
theorem done88 : covered 361 := cover_more done87 kernel88.down

def rows89 (k : ℕ) : ℕ × PairChoice :=
  if k=368 then (0x13130b13150b1d0f0915350b0d11070f310931151d07030b210d411105070f0311031d090d030303391125050701390b1d0d29071313131113050907310f191329110f0903113505190d070b1d034103030b19110f090d053d071d01250b29070711210d3105050907131313091339111913030f39091d070f03210d2915090d39051505410f0d150d010f11150731050915050d0b07150b2d110b150f1309130303030b07152d09290f2d0d2d0d0f052d0f2d072d112d014109390f1905111125070711210d350303030303110501090d07131329133d131d091105210b310f0b15090b35010b07110b050941114107410f2503030d150d05053d1501090715150b350f11151313311315093d0d21150f0d1101090f051135150d03030329013509411525050b0f150b01070b15110b3d010d05050b25150b0f19131309210d21013d03190303012507290f39011909010539013d01250d01013101350f01010501010101013d010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel89 : PLift (sectionCheck 361 23 rows89) := ⟨by decide +kernel⟩
theorem done89 : covered 384 := cover_more done88 kernel89.down

def rows90 (k : ℕ) : ℕ × PairChoice :=
  if k=384 then (0x130d0b0d1d0b25050d1d2b053d050501130d0b0d1d0b2505371d190517050701370d190d170b0705371d1905170507012b17130d25073d050b170d0505071d012b17130d25073d0511173105110731011117310d1107310511173105110731013d0b2507130d2b051d0505070d1d0b013d0b2507130d2b0519053707071d1701190b3707070d170519053707071d170125111d070b11130505113d072b110d0125111d070b1113051f111f071f111f011f111f071f111f051f111f071f111f010d1d2b053d050501130d0b0d1d0b25010d1d2b053d050501170d070d370b1901171d070537051901170d070d370b19010b070d0505171d012b07130d25173d010b070d0505171d013107110d3117110131071105311711013107110d311711011d0505010d1d0b013d0b2501130d2b011d0505010d1d0b01070b1701190d370107051701191d3701070b1701190d370105013d012b010d0125011d010b01130105013d012b010d01010101010101010101010101010101010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel90 : PLift (sectionCheck 384 1 rows90) := ⟨by decide +kernel⟩
theorem done90 : covered 385 := cover_more done89 kernel90.down

def rows91 (k : ℕ) : ℕ × PairChoice :=
  if k=400 then (0x3f0d171107170d07150311173f0d07071b1515032f110b07030d3b15150317070b17030b3b151503030303030b0b111509011b0d2b09070b071509032b174709070b1f1509030d134709030b1f15090307031103030303030b013f0d17110b170d090b011117130d070715090b032f1113070b1515090b0343070d17031517091f03030303130b1511091f011b0d09130b1527091f012b0b0913071527091f03170707170b112b0d3303070311030303030b33013f0d33110b17330b33011117330d0b13330b33010d111b0703133f0b470343070d150313170b4703030327150113090b47011b0927150713090b47012f112f07010d43173b011707071703112b133b0307031503030313133b013f0d1511010913133b012b17430d07092f1327010d111b0b01093f13270143071f0b03094713270303151f0b01094713270111173f0d01071b1113012f112f07010d4301130117073b1701110b01130107033b0303010b0113011b0d2b110101070101012b17430101012f0101010d11010101010101010143010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel91 : PLift (sectionCheck 385 24 rows91) := ⟨by decide +kernel⟩
theorem done91 : covered 409 := cover_more done90 kernel91.down

def rows92 (_k : ℕ) : ℕ × PairChoice :=
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel92 : PLift (sectionCheck 409 23 rows92) := ⟨by decide +kernel⟩
theorem done92 : covered 432 := cover_more done91 kernel92.down

def rows93 (k : ℕ) : ℕ × PairChoice :=
  if k=432 then (0x1d190b170d070b07050d4d053d0b050505011d190b170d073107050d1905170b0505070129190b1741073107050d1905130505072501130d0b1925071317050b2505130505072501410d171931070717050b2905190507071701410d171931070d1305113d05051307110b014d1317111d070d1305113d051113071149011113171149071113051149051113071149013d0b130d4d051d19050505070b0713170d013d0b130d4d05171905054107290713171901310b130d0705171905054107350d130b3501351713073505350505193507350d130b3501191707072905410501191707070d170b3101191707072905051101131d074d1117133d010d1107130b05051101131d074911171311014911071311054911011311074911171311010b07050505013d0b01170d011d190b0d4d010b0705050501290b0117070131190b0d4101170705051901290b0117070125170b1913012505050b1301250d0107130125170b1913010705010b1701190d010731014117011929010705010b17014d0101010b010d0101011d01050101013d014d0101010b01010101010101010101010101010101010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel93 : PLift (sectionCheck 432 1 rows93) := ⟨by decide +kernel⟩
theorem done93 : covered 433 := cover_more done92 kernel93.down

def rows94 (_k : ℕ) : ℕ × PairChoice :=
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel94 : PLift (sectionCheck 433 24 rows94) := ⟨by decide +kernel⟩
theorem done94 : covered 457 := cover_more done93 kernel94.down

def rows95 (_k : ℕ) : ℕ × PairChoice :=
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel95 : PLift (sectionCheck 457 23 rows95) := ⟨by decide +kernel⟩
theorem done95 : covered 480 := cover_more done94 kernel95.down

def rows96 (k : ℕ) : ℕ × PairChoice :=
  if k=480 then (0x250d11070d072507070b0d07110d0b070d070701250d11070d070b07070b0d07110d0b0713070701250d11070d070b07130b0d07110b0b0713070b01250d11070d070b07130b0d07110b0b0713070b01130d11070d070b07130b0b07110b0b07130b0b01130d0b070d070b01130b0b07130b0b07130b0b01110d250707070701250b11070d0b0707070b0d01110d250707072901250b11070d0b0707290b0d01110b250707072901290b11070d0b0707290b2901110b250707072901290b11070d0b0701290b2901290b2507070b2901290b29070d0b0701290b2901290b2907070b2901290b2907290b0701290b29010d0707070b0d0d011101250707070d01250d11010d0707070b0d13011101250707070d010b0d11010d0707070b0d13010b01250707010d010b0d13010d0707010b0d13010b01250707010d010b0d13010b0707010b0d13010b01130707010d010b0113010b0713010b0d13010b0113070b010d010b01130107070d01010d11010d010707250101011101250107070d01010d01010d010701250101010101250107010d01010d010101010701250101010101010107010d01010d010101010701250101010101010101010d01010101010101010125010101010101010101010101010101010101010101010101010101,fun _ _ ↦ (0,0)) else
  (0,fun _ _ ↦ (0,0))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
def kernel96 : PLift (sectionCheck 480 1 rows96) := ⟨by decide +kernel⟩
theorem done96 : covered 481 := cover_more done95 kernel96.down

theorem orbit_verified : OrbitChecks := checks_suffice done96

theorem remaining_scan (hf : LaterScan) : type_of% @OMA.S_oeis_a276517.main :=
  remaining_orbits hf orbit_verified

end ComputeBands
end A276517.Arc

/-! Unconditional tail and exact outstanding finite interval. -/
namespace A276517.Arc
open OMA.S_oeis_a276517

theorem analytic_verified : AnalyticInputs :=
  from_remaining (arcs_of_gaussian (remaining_gaussian second_identity
    (near_of_compact (finite_to_compact (fill_triangle (fill_orbits orbit_verified))))))

theorem tail_verified {i : ℕ} (hi : 36000000 < i) : c i ≠ 0 :=
  tail_nonzero analytic_verified hi

end A276517.Arc

end
noncomputable section

/-! Formal coefficient and modular-computation bridges for A276517.
The imported statement is used only for its definition of c. -/

/-! Independent arithmetic route. Certify a candidate coefficient vector
by a single logarithmic derivative convolution at increased precision. -/
namespace A276517.Conv
open PowerSeries OMA.S_oeis_a276517

def scale (f : PowerSeries ℤ) := derivative ℤ f * X

lemma scale_coeff (n : ℕ) (f : PowerSeries ℤ) :
    coeff n (scale f) = (n:ℤ)*coeff n f := by
  cases n with
  | zero => simp [scale]
  | succ n =>
    rw [scale,show X=(X:PowerSeries ℤ)^1 by simp,coeff_mul_X_pow,coeff_derivative]
    push_cast
    ring

lemma scale_mul (f g : PowerSeries ℤ) : scale (f*g) = scale f*g + scale g*f := by
  simp only [scale,Derivation.leibniz,smul_eq_mul]
  ring

def geom (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n ↦ if 0 < n ∧ d ∣ n then (d:ℤ) else 0)

lemma geom_coeff (d n : ℕ) :
    coeff n (geom d) = if 0 < n ∧ d ∣ n then (d:ℤ) else 0 := by rw [geom,coeff_mk]

lemma geom_product {d : ℕ} (hd : 0 < d) :
    geom d * (1-X^d) = C (d:ℤ)*X^d := by
  ext n
  rw [mul_sub,mul_one,map_sub,geom_coeff,coeff_mul_X_pow',coeff_C_mul_X_pow]
  rcases lt_trichotomy n d with hn|hn|hn
  · have hm : ¬ (0 < n ∧ d ∣ n) := fun ⟨h,h'⟩ ↦ (not_le.mpr hn) (Nat.le_of_dvd h h')
    simp [hm,not_le.mpr hn,hn.ne]
  · rw [hn]
    simp [hd,geom_coeff]
  · have h1 : 0 < n-d := by omega
    have h2 : 0 < n := by omega
    simp only [if_pos hn.le,geom_coeff,Nat.dvd_sub_iff_left hn.le (dvd_refl d),h1,h2,
      true_and,if_neg hn.ne',sub_self]

lemma scale_factor {d : ℕ} (hd : 0 < d) :
    scale (1-X^d) + geom d * (1-X^d) = 0 := by
  rw [geom_product hd]
  ext n
  rw [map_add,scale_coeff,map_sub,coeff_one,coeff_X_pow,coeff_C_mul_X_pow,map_zero]
  by_cases h : n=d
  · subst n
    simp [hd.ne']
  · by_cases h0 : n=0
    · simp [h0,hd.ne]
    · simp [h,h0]

def sigma : ℕ → PowerSeries ℤ
  | 0 => 0
  | m+1 => sigma m + geom ((m+1)^2)

lemma sigma_coeff (m n : ℕ) : coeff n (sigma m) =
    ∑ i ∈ Finset.range m, if 0 < n ∧ (i+1)^2 ∣ n then (((i+1)^2:ℕ):ℤ) else 0 := by
  induction m with
  | zero => simp [sigma]
  | succ m ih => rw [sigma,map_add,ih,geom_coeff,Finset.sum_range_succ]

theorem log_identity (m : ℕ) : scale (partialSeries m)+sigma m*partialSeries m = 0 := by
  induction m with
  | zero => simp [sigma,scale]
  | succ m ih =>
    rw [sigma,partialSeries_succ,scale_mul]
    have hh := scale_factor (show 0 < (m+1)^2 by positivity)
    linear_combination (1-X^((m+1)^2))*ih + (partialSeries m)*hh

lemma product_unit (m : ℕ) : constantCoeff (partialSeries m) = 1 := by
  induction m with
  | zero => simp
  | succ m ih => simp [partialSeries_succ,ih]

def divisible (q : ℤ) (n : ℕ) (f : PowerSeries ℤ) : Prop := ∀ i ≤ n, q ∣ coeff i f

lemma mul_right {q : ℤ} {n : ℕ} {f : PowerSeries ℤ} (h : divisible q n f)
    (g : PowerSeries ℤ) : divisible q n (f*g) := by
  intro i hi
  rw [coeff_mul]
  exact Finset.dvd_sum (fun p hp ↦ dvd_mul_of_dvd_left
    (h p.1 ((Finset.HasAntidiagonal.antidiagonal.fst_le hp).trans hi)) _)

lemma quotient_eq {m : ℕ} (r h : PowerSeries ℤ) (hr : h * partialSeries m = r) :
    scale h * partialSeries m = scale r + sigma m * r := by
  rw [← hr,scale_mul]
  linear_combination -h * log_identity m

end A276517.Conv

/-! A single loss of t bits suffices through every index below 2^(t+1). -/
namespace A276517.Conv
open PowerSeries OMA.S_oeis_a276517

theorem loss_nat {i t b y : ℕ} (hi : 0 < i) (hu : i < 2^(t+1))
    (h : 2^(t+b) ∣ i*y) : 2^b ∣ y := by
  let q := 2^(t+b)
  have hg : q ∣ q.gcd i * y := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (dvd_mul_right q y) h
  have hq : q.gcd i ∣ 2^t := by
    obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_left q i)
    have hi' : 2^e < 2^(t+1) := by
      rw [← he]
      exact (Nat.le_of_dvd hi (Nat.gcd_dvd_right _ _)).trans_lt hu
    have ht : e < t+1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hi'
    rw [he]
    exact pow_dvd_pow 2 (by omega)
  have hm := hg.trans (Nat.mul_dvd_mul_right hq y)
  unfold q at hm
  rw [pow_add] at hm
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity) hm

theorem loss_int {i t b : ℕ} {y : ℤ} (hi : 0 < i) (hu : i < 2^(t+1))
    (h : (2:ℤ)^(t+b) ∣ i*y) : (2:ℤ)^b ∣ y := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow] at h
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  exact loss_nat hi hu h

theorem solve_mod {r : PowerSeries ℤ} {n m t b : ℕ} (hn : n < 2^(t+1))
    (h0 : constantCoeff r = 1)
    (hv : divisible ((2:ℤ)^(t+b)) n (scale r + sigma m*r)) :
    divisible ((2:ℤ)^b) n (r-partialSeries m) := by
  let f := partialSeries m
  let g := f.invOfUnit 1
  have hg : g*f = 1 := invOfUnit_mul f 1 (by simpa [f] using product_unit m)
  let h := r*g
  have hh : h*f = r := by rw [show h=r*g from rfl,mul_assoc,hg,mul_one]
  have ht : scale h = (scale r + sigma m*r)*g := by
    rw [← quotient_eq r h hh,mul_assoc,show partialSeries m*g = 1 from (mul_comm _ _).trans hg,
      mul_one]
  have hd : divisible ((2:ℤ)^(t+b)) n (scale h) := ht.symm ▸ mul_right hv g
  have hz : divisible ((2:ℤ)^b) n (h-1) := by
    intro i hi
    rw [map_sub,coeff_one]
    by_cases h1 : i=0
    · rw [h1,coeff_zero_eq_constantCoeff]
      simp [h,g,h0,constantCoeff_invOfUnit]
    · rw [if_neg h1,sub_zero]
      exact loss_int (Nat.pos_of_ne_zero h1) (hi.trans_lt hn) (by rw [← scale_coeff];exact hd i hi)
  change divisible _ n (r-f)
  rw [← hh,← one_mul f,← mul_assoc,mul_one,← sub_mul]
  exact mul_right hz f

def response (u : ℕ → ℤ) (m n : ℕ) :=
  (n:ℤ)*u n + ∑ v ∈ Finset.HasAntidiagonal.antidiagonal n, coeff v.1 (sigma m) * u v.2

theorem response_eq (u : ℕ → ℤ) (m n : ℕ) :
    coeff n (scale (PowerSeries.mk u)+sigma m*PowerSeries.mk u) = response u m n := by
  simp only [response,map_add,scale_coeff,coeff_mul,coeff_mk]

theorem verify_vector {u : ℕ → ℤ} (h0 : u 0=1)
    (hv : ∀ i ≤ 36000000, (2:ℤ)^52 ∣ response u 6000 i)
    (hz : ∀ i, 7169 < i → i ≤ 36000000 → ¬(2:ℤ)^27 ∣ u i)
    {i : ℕ} (hi : 7169 < i) (hu : i ≤ 36000000) : c i ≠ 0 := by
  have ht := solve_mod (t:=25) (b:=27) (m:=6000) (r:=PowerSeries.mk u)
    (by decide : 36000000 < 2^(25+1)) h0 (fun j hj ↦ by rw [response_eq]; exact hv _ hj) i hu
  rw [map_sub,coeff_mk,coefficient_stable (by omega)] at ht
  intro h
  rw [h,sub_zero] at ht
  exact hz i hi hu ht

end A276517.Conv

/-! A single product certificate for the convolution, modulo the packed length. -/
namespace A276517.Conv

abbrev seq := ℕ → ℕ

def B : ℕ := 2^90
lemma Bpos : 0 < B := by decide

def digit (x i : ℕ) := x / B^i % B

def code (n : ℕ) (u : seq) := ∑ i ∈ Finset.range n, u i * B^i

def conv (u v : seq) (n : ℕ) :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, u p.1 * v p.2

lemma code_step (n : ℕ) (u : seq) :
    code (n+1) u = u 0 + B * code n (fun i ↦ u (i+1)) := by
  simp only [code,Finset.sum_range_succ' _ n,pow_zero,mul_one,Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

lemma code_cut (n : ℕ) (u : seq) :
    code (n+1) u ≡ code n u [MOD B^n] := by
  simp [Nat.ModEq,code,Finset.sum_range_succ]

lemma code_add (n : ℕ) (u v : seq) :
    code n (fun i ↦ u i + v i) = code n u + code n v := by
  simp [code,add_mul,Finset.sum_add_distrib]

lemma code_times (n : ℕ) (u : seq) (a : ℕ) :
    code n (fun i ↦ a*u i) = a*code n u := by
  simp [code,mul_assoc,Finset.mul_sum]

lemma conv_step (n : ℕ) (u v : seq) :
    code (n+1) (conv u v) =
      u 0 * code (n+1) v + B*code n (conv (fun i ↦ u (i+1)) v) := by
  have h0 : conv u v 0 = u 0 * v 0 := by simp [conv]
  have hs (i : ℕ) : conv u v (i+1) = u 0 * v (i+1) + conv (fun i ↦ u (i+1)) v i := by
    rw [conv,Finset.Nat.sum_antidiagonal_succ]
    rfl
  rw [code_step,code_step n v,h0]
  simp_rw [hs]
  rw [code_add,code_times]
  ring

theorem code_product (n : ℕ) (u v : seq) :
    code n u * code n v ≡ code n (conv u v) [MOD B^n] := by
  induction n generalizing u with
  | zero => simp [code,Nat.ModEq]
  | succ n ih =>
    rw [code_step n u,conv_step,add_mul,mul_assoc B,pow_succ']
    apply Nat.ModEq.add_left
    exact Nat.ModEq.mul_left' B (((code_cut n v).mul_left _).trans (ih _))

lemma code_digit {n : ℕ} {u : seq} (h : ∀ i < n, u i < B) (i : ℕ) (hi : i < n) :
    digit (code n u) i = u i := by
  induction n generalizing u i with
  | zero => omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    rw [code_step,digit]
    cases i with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ Bpos,
        Nat.div_eq_of_lt h0,zero_add]
      exact ih (u:=fun j ↦ u (j+1)) (fun j hj ↦ h _ (by omega)) _ (by omega)

lemma digit_eq {x y i n : ℕ} (hi : i < n) (he : x ≡ y [MOD B^n]) :
    digit x i = digit y i := by
  have ht := he.of_dvd (pow_dvd_pow B (show i+1 ≤ n from hi))
  have hh := ht.of_dvd (pow_dvd_pow B (Nat.le_succ i))
  unfold Nat.ModEq at ht hh
  rw [pow_succ,Nat.mod_mul,Nat.mod_mul,hh] at ht
  exact Nat.eq_of_mul_eq_mul_left (pow_pos Bpos i) (Nat.add_left_cancel ht)

def selectMask (n : ℕ) := code n (fun _ ↦ 2^52-1)

lemma mask_checked {x n : ℕ} {u : seq} (he : x ≡ code n u [MOD B^n])
    (hu : ∀ i < n, u i < B) (ht : x &&& selectMask n = 0) (i : ℕ) (hi : i < n) :
    2^52 ∣ u i := by
  have hd : digit (x &&& selectMask n) i = digit x i &&& digit (selectMask n) i := by
    simp only [digit,B,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]
  have hm : digit (selectMask n) i = 2^52-1 :=
    code_digit (u:=fun _ ↦ 2^52-1) (by intros;decide) i hi
  rw [ht,digit_eq hi he,code_digit hu _ hi,hm,Nat.and_two_pow_sub_one_eq_mod] at hd
  exact Nat.dvd_iff_mod_eq_zero.mpr (by rw [← hd];simp [digit])

end A276517.Conv

/-! One natural-number product, one sum and one mask certify all residuals. -/
namespace A276517.Conv
open PowerSeries OMA.S_oeis_a276517

def squareSum (n : ℕ) :=
  ∑ i ∈ Finset.range 6000, if 0 < n ∧ (i+1)^2 ∣ n then (i+1)^2 else 0

def diagonal (u : seq) (i : ℕ) := i * u i

def accum (u : seq) (i : ℕ) := diagonal u i + conv squareSum u i

lemma squareSum_eq (n : ℕ) : (squareSum n:ℤ) = coeff n (sigma 6000) := by
  rw [sigma_coeff,squareSum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

lemma squareSum_le (n : ℕ) : squareSum n ≤ 6000*36000000 := by
  unfold squareSum
  have h1 (i : ℕ) (hi : i ∈ Finset.range 6000) :
      (if 0 < n ∧ (i+1)^2 ∣ n then (i+1)^2 else 0) ≤ 36000000 := by
    split
    · exact Nat.pow_le_pow_left (show i+1 ≤ 6000 from Finset.mem_range.mp hi) 2
    · simp
  simpa using Finset.sum_le_card_nsmul _ _ _ h1

lemma accum_eq (u : seq) (n : ℕ) : (accum u n:ℤ) = response (fun i ↦ u i) 6000 n := by
  simp only [accum,response,diagonal,conv,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,squareSum_eq]

lemma sum_hits {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (∑ i ∈ Finset.range n, if 0 < i ∧ d ∣ i then d else 0) ≤ n := by
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  let S := (Finset.range n).filter fun i ↦ 0 < i ∧ d ∣ i
  have h1 : S.card ≤ (Finset.Icc 1 (n/d)).card := by
    apply Finset.card_le_card_of_injOn (fun i ↦ i/d)
    · intro a ha
      obtain ⟨h,hp,hq⟩ := Finset.mem_filter.mp ha
      have hda := Nat.le_of_dvd hp hq
      exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by simpa),
        Nat.div_le_div_right (Finset.mem_range.mp h).le⟩
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2.2
      have hb' := (Finset.mem_filter.mp hb).2.2
      exact (Nat.div_mul_cancel ha').symm.trans
        ((congrArg (· * d) hab).trans (Nat.div_mul_cancel hb'))
  rw [Nat.card_Icc] at h1
  exact (Nat.mul_le_mul_right d (show S.card ≤ n/d by simpa using h1)).trans (Nat.div_mul_le_self _ _)

lemma sigma_total (n : ℕ) : (∑ a ∈ Finset.range n, squareSum a) ≤ 6000*n := by
  unfold squareSum
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun j (_ : j ∈ Finset.range 6000) ↦
    sum_hits (d:=(j+1)^2) (by positivity) n)).trans ?_
  simp

lemma accum_bound {u : seq} (hu : ∀ i ≤ 37748735, u i < 2^52)
    (i : ℕ) (hi : i < 37748736) : accum u i < B := by
  have h1 : conv squareSum u i ≤ 6000*37748736*2^52 := by
    rw [conv,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ squareSum a * u b)]
    calc
      _ ≤ ∑ a ∈ Finset.range (i+1), squareSum a * 2^52 :=
        Finset.sum_le_sum (fun a _ ↦ Nat.mul_le_mul_left _ (hu _ (by omega)).le)
      _ = (∑ a ∈ Finset.range (i+1), squareSum a)*2^52 := by rw [Finset.sum_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ ((sigma_total (i+1)).trans
        (Nat.mul_le_mul_left _ (by omega)))
  exact lt_of_le_of_lt (add_le_add (Nat.mul_le_mul (by omega : i ≤ 37748736)
    (hu i (by omega)).le) h1) (by decide)

end A276517.Conv

/-! Read and check the whole packed vector with guard bits. -/
namespace A276517.Conv

def low (n : ℕ) := (1 <<< n : ℕ)-1
def fill (n a : ℕ) := a * (low (90*n) / (B-1))

lemma fill_code (n a : ℕ) : fill n a = code n (fun _ ↦ a) := by
  have hs : ((∑ i ∈ Finset.range n, B^i)*(B-1)) = B^n-1 :=
    geom_sum_mul_of_one_le (by decide : 1 ≤ B) _
  have hh : 0 < B-1 := by decide
  rw [fill,low,Nat.shiftLeft_eq,one_mul,pow_mul,show (2:ℕ)^90=B from rfl,← hs,
    Nat.mul_div_cancel _ hh,code,Finset.mul_sum]

lemma fill_digit {a i n : ℕ} (ha : a < B) (hi : i < n) : digit (fill n a) i = a := by
  rw [fill_code]
  exact code_digit (u:=fun _ ↦ a) (fun _ _ ↦ ha) _ hi

lemma digit_and (x y i : ℕ) : digit (x &&& y) i = digit x i &&& digit y i := by
  simp only [digit,B,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

lemma code_read (n x : ℕ) : code n (digit x) = x % B^n := by
  induction n generalizing x with
  | zero => simp [code,Nat.mod_one]
  | succ n ih =>
    have hh (j : ℕ) : digit x (j+1) = digit (x/B) j := by
      rw [digit,digit,Nat.div_div_eq_div_mul,pow_succ']
    rw [code_step,pow_succ',Nat.mod_mul]
    simp_rw [hh]
    rw [ih]
    simp [digit]

lemma under {x n : ℕ} (he : x &&& fill n (2^52-1) = x)
    (i : ℕ) (hi : i < n) : digit x i < 2^52 := by
  have h := congrArg (fun y ↦ digit y i) he
  rw [digit_and,fill_digit (by decide : 2^52-1<B) hi,Nat.and_two_pow_sub_one_eq_mod] at h
  exact (h.symm.trans_lt (Nat.mod_lt _ (by decide : 0 < 2^52)))

def marks (x n : ℕ) :=
  let m := fill n (2^27-1)
  ((x &&& m)+m) &&& fill n (2^27)

def lit (x start n : ℕ) : Prop :=
  (marks x n >>> (90*start)) = fill n (2^27) >>> (90*start)

instance (x start n : ℕ) : Decidable (lit x start n) := by unfold lit;infer_instance

lemma lit_digit {x start n : ℕ} (h : lit x start n) {i : ℕ} (hl : start ≤ i) (hu : i < n) :
    digit (marks x n) i = 2^27 := by
  have hh (y : ℕ) : digit (y >>> (90*start)) (i-start) = digit y i := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul,show (2:ℕ)^90=B from rfl,
      digit,digit,Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le hl]
  rw [← hh,show _ = _ from h,hh,fill_digit (by decide : 2^27<B) hu]

lemma marks_value (x : ℕ) {i n : ℕ} (hi : i < n) :
    digit (marks x n) i = (digit x i % 2^27 + (2^27-1)) &&& 2^27 := by
  let m := fill n (2^27-1)
  have hl (j : ℕ) (hj : j < n) : digit (x &&& m) j = digit x j%2^27 := by
    rw [digit_and,show digit m j=2^27-1 from fill_digit (by decide) hj,
      Nat.and_two_pow_sub_one_eq_mod]
  have hs : (x &&& m)+m ≡ code n (fun j ↦ digit (x &&& m) j + (2^27-1)) [MOD B^n] := by
    rw [code_add,code_read,← fill_code]
    exact ((Nat.mod_modEq _ _).symm.add_right _)
  have hb : ∀ j < n, digit (x &&& m) j + (2^27-1) < B := by
    intro j hj
    rw [hl j hj]
    have := Nat.mod_lt (digit x j) (by decide : 0 < 2^27)
    unfold B
    omega
  change digit (((x &&& m)+m) &&& fill n (2^27)) i = _
  rw [digit_and,digit_eq hi hs,code_digit hb _ hi,hl i hi,fill_digit (by decide : 2^27<B) hi]

lemma nonzero_digits {x start n : ℕ} (h : lit x start n) {i : ℕ} (hl : start ≤ i) (hu : i < n) :
    ¬2^27 ∣ digit x i := by
  intro he
  have hh := lit_digit h hl hu
  rw [marks_value x hu,Nat.dvd_iff_mod_eq_zero.mp he] at hh
  exact (by decide : ¬ (0+(2^27-1)) &&& 2^27 = (2^27:ℕ)) hh

end A276517.Conv

/-! Verify index weights by logarithmically many bit masks per block. -/
namespace A276517.Conv

lemma code_split (a b : ℕ) (u : seq) :
    code (a+b) u = code a u + B^a * code b (fun i ↦ u (a+i)) := by
  rw [code,Finset.sum_range_add,code,code,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]
  ring

lemma code_congr {u v : seq} {n : ℕ} (h : ∀ i < n, u i=v i) : code n u = code n v :=
  Finset.sum_congr rfl (fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)])

lemma code_lt {u : seq} {n : ℕ} (h : ∀ i < n, u i < B) : code n u < B^n := by
  induction n generalizing u with
  | zero => simp [code]
  | succ n ih =>
    have hh := ih (u:=fun i ↦ u (i+1)) (fun j hj ↦ h _ (by omega))
    have hm := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hh)
    rw [Nat.mul_succ] at hm
    rw [code_step,pow_succ']
    have hh0 := h 0 (by omega)
    omega

def bit (r i : ℕ) := i / 2^r % 2
def top : ℕ := 2^52-1
def stripe (r : ℕ) : ℕ → ℕ
  | 0 => fill (2^r) top <<< (90*2^r)
  | j+1 =>
    let w := stripe r j
    w + (w <<< (90*2^(r+1+j)))

lemma bit_add (r j i : ℕ) : bit r (2^(r+1+j)+i) = bit r i := by
  unfold bit
  rw [Nat.add_comm,pow_add,pow_succ,Nat.mul_assoc,Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_mod_self_left]

lemma bit_lt (r i : ℕ) : bit r i < 2 := Nat.mod_lt _ (by decide)

lemma bit_high {r i : ℕ} (hi : i < 2^r) : bit r (2^r+i) = 1 := by
  unfold bit
  rw [Nat.add_comm,Nat.add_div_right _ (by positivity),Nat.div_eq_of_lt hi]

lemma stripe_eq (r j : ℕ) :
    stripe r j = code (2^(r+1+j)) (fun i ↦ bit r i*top) := by
  induction j with
  | zero =>
    have h0 : code (2^r) (fun i ↦ bit r i*top) = 0 := by
      rw [code_congr (v:=fun _ ↦ 0) (by
        intro i hi
        simp [bit,Nat.div_eq_of_lt hi]),code]
      simp
    rw [Nat.add_zero,pow_succ,Nat.mul_two,code_split,h0,zero_add,stripe,
      Nat.shiftLeft_eq,pow_mul,show 2^90 = B from rfl,mul_comm,fill_code]
    congr 1
    apply code_congr
    intro i hi
    rw [bit_high hi,one_mul]
  | succ j ih =>
    rw [← Nat.add_assoc,pow_succ,Nat.mul_two,code_split,stripe,ih,Nat.shiftLeft_eq,
      pow_mul,show 2^90 = B from rfl]
    simp_rw [bit_add]
    rw [mul_comm]

lemma bit_filter {x q : ℕ} (hx : x < B^q) (hu : ∀ i < q, digit x i < 2^52)
    (r j : ℕ) (hq : q = 2^(r+1+j)) :
    x &&& stripe r j = code q (fun i ↦ bit r i * digit x i) := by
  rw [← Nat.mod_eq_of_lt (show x &&& stripe r j < B^q from Nat.and_le_left.trans_lt hx),
    ← code_read]
  apply code_congr
  intro i hi
  have hbit (s : ℕ) : bit r s = 0 ∨ bit r s = 1 := by have := bit_lt r s; omega
  have hb : ∀ s < q, bit r s*top < B := by
    intro s _
    rcases hbit s with h|h <;> rw [h] <;> decide
  rw [digit_and,stripe_eq,← hq,code_digit hb _ hi]
  rcases hbit i with h|h
  · simp [h]
  · rw [h,one_mul,one_mul,top,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (hu i hi)]

def grad (x e : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => grad x e r + ((x &&& stripe r (e-r-1)) <<< r)

lemma grad_eq {x e : ℕ} (hx : x < B^(2^e))
    (hu : ∀ i < 2^e, digit x i < 2^52) {r : ℕ} (hr : r ≤ e) :
    grad x e r = code (2^e) (fun i ↦ (i%2^r)*digit x i) := by
  induction r with
  | zero => simp [grad,code,Nat.mod_one]
  | succ r ih =>
    have hb := bit_filter hx hu r (e-r-1) (by congr 1;omega)
    rw [grad,hb,ih (by omega),Nat.shiftLeft_eq,mul_comm _ (2^r),← code_times,← code_add]
    apply code_congr
    intro i _
    rw [Nat.mod_pow_succ,bit]
    ring

theorem grad_valid {x e : ℕ} (hx : x < B^(2^e)) (hu : ∀ i < 2^e, digit x i < 2^52) :
    grad x e e = code (2^e) (diagonal (digit x)) := by
  rw [grad_eq hx hu le_rfl]
  exact code_congr (fun i hi ↦ by rw [Nat.mod_eq_of_lt hi,diagonal])

end A276517.Conv

/-! The code of the square-divisor weights by geometric series on a block.
The block starts at index a+1 and has length w. -/
namespace A276517.Conv

def repunit (s : ℕ) : ℕ → ℕ → ℕ
  | 0, m => if m=0 then 0 else 1
  | j+1, m =>
      if m≤1 then m else
        let q := m/2
        let x := repunit s j q
        let y := x + (x <<< (s*q))
        if m%2=0 then y else y+(1 <<< (s*(m-1)))

lemma repunit_eq (d j m : ℕ) (hm : m ≤ 2^j) :
    repunit (90*d) j m = ∑ i ∈ Finset.range m, (B^d)^i := by
  induction j generalizing m with
  | zero =>
    rw [pow_zero] at hm
    interval_cases m <;> simp [repunit]
  | succ j ih =>
    by_cases h1 : m ≤ 1
    · interval_cases m <;> simp [repunit]
    have hq : m/2 ≤ 2^j := by rw [pow_succ] at hm;omega
    let q := m/2
    have he : repunit (90*d) j q + (repunit (90*d) j q <<< (90*d*q)) =
        ∑ i ∈ Finset.range (q+q), (B^d)^i := by
      rw [ih _ hq,Nat.shiftLeft_eq,pow_mul,pow_mul,show 2^90=B by rfl,
        Finset.sum_range_add,mul_comm _ ((B^d)^q),Finset.mul_sum]
      simp_rw [pow_add]
      rfl
    rw [repunit,if_neg h1]
    dsimp only
    rw [he]
    split
    · next h =>
      rw [show q+q=m by unfold q;omega]
    · next h =>
      rw [Nat.shiftLeft_eq,one_mul,pow_mul,pow_mul,show 2^90=B by rfl,
        show q+q=m-1 by unfold q;omega,← Finset.sum_range_succ,Nat.sub_add_cancel (by omega)]

def offset (a d : ℕ) := d-1-a%d

lemma offset_lt (a : ℕ) {d : ℕ} (hd : 0 < d) : offset a d < d := by
  unfold offset
  omega

lemma offset_dvd (a : ℕ) {d : ℕ} (hd : 0 < d) : d ∣ a+1+offset a d := by
  have h := Nat.mod_add_div a d
  have hm := Nat.mod_lt a hd
  refine ⟨a/d+1,?_⟩
  rw [Nat.mul_add,Nat.mul_one]
  unfold offset
  omega

lemma offset_spec (a i : ℕ) {d : ℕ} (hd : 0 < d) :
    d ∣ a+1+i ↔ ∃ q, i = offset a d + d*q := by
  have hh := offset_dvd a hd
  constructor
  · intro h
    have hl : offset a d ≤ i := by
      by_contra! ht
      have hc := Nat.dvd_sub hh h
      have hb := Nat.le_of_dvd (show 0 < a+1+offset a d-(a+1+i) by omega) hc
      have := offset_lt a hd
      omega
    obtain ⟨q,hq⟩ := Nat.dvd_sub h hh
    exact ⟨q,by omega⟩
  · rintro ⟨q,rfl⟩
    rw [← Nat.add_assoc]
    exact dvd_add hh (dvd_mul_right d q)

def count (w d r : ℕ) := (w-r+d-1)/d

lemma count_spec (w r i : ℕ) {d : ℕ} (hd : 0 < d) :
    i < count w d r ↔ r + d*i < w := by
  rw [count,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le hd,Nat.add_mul,Nat.one_mul,mul_comm i]
  omega

def slot (a w d : ℕ) : ℕ :=
  let r := offset a d
  if w≤r then 0 else if w≤r+d then d <<< (90*r) else
    (repunit (90*d) 17 (count w d r) * d) <<< (90*r)

lemma slot_eval (a : ℕ) {w d : ℕ} (hw : w ≤ 2^17) (hd : 0 < d) :
    slot a w d =
      (∑ i ∈ Finset.range (count w d (offset a d)), (B^d)^i)*d*B^(offset a d) := by
  let r := offset a d
  have h0 := count_spec w r 0 hd
  have h1 := count_spec w r 1 hd
  rw [Nat.mul_zero,Nat.add_zero] at h0
  rw [Nat.mul_one] at h1
  change slot a w d = (∑ i ∈ Finset.range (count w d r), (B^d)^i)*d*B^r
  unfold slot
  change (if w≤r then _ else if w≤r+d then _ else _) = _
  split
  · next h => simp [show count w d r=0 by omega]
  · split
    · next h =>
      rw [show count w d r=1 by omega,Nat.shiftLeft_eq,pow_mul,show 2^90=B by rfl]
      simp [r]
    · have hc : count w d r ≤ 2^17 := by
        by_contra! hh
        have hv := (count_spec _ _ _ hd).mp hh
        have ht := Nat.mul_le_mul_right (2^17) hd
        omega
      rw [Nat.shiftLeft_eq,pow_mul,show 2^90=B by rfl,repunit_eq d _ _ hc]

lemma slot_eq (a : ℕ) {w d : ℕ} (hw : w ≤ 2^17) (hd : 0 < d) :
    slot a w d = code w (fun i ↦ if d ∣ a+1+i then d else 0) := by
  rw [slot_eval a hw hd,code,Finset.sum_mul,Finset.sum_mul]
  simp only [ite_mul,zero_mul,← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ ↦ offset a d + d*j) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((count_spec _ _ _ hd).mp (Finset.mem_range.mp hj)),(offset_spec a _ hd).mpr ⟨j,rfl⟩⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  · intro i hi
    obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hi
    obtain ⟨q,rfl⟩ := (offset_spec a _ hd).mp hv
    exact ⟨q,Finset.mem_range.mpr ((count_spec _ _ _ hd).mpr (Finset.mem_range.mp hu)),rfl⟩
  · intro i _
    rw [pow_add,pow_mul]
    ring

end A276517.Conv

/-! Deterministic block constructors for the two auxiliary vectors. -/
namespace A276517.Conv

def colsum (a w : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let z := slot a w ((j+1)^2)
    if z=0 then colsum a w j else colsum a w j + z

lemma colsum_formula (a : ℕ) {w : ℕ} (hw : w ≤ 2^17) (m : ℕ) :
    colsum a w m = code w (fun i ↦
      ∑ j ∈ Finset.range m, if (j+1)^2 ∣ a+1+i then (j+1)^2 else 0) := by
  induction m with
  | zero => simp [code,colsum]
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    rw [code_add,← ih,←slot_eq a hw (by positivity)]
    rw [colsum]
    split
    · next hz => rw [hz,add_zero]
    · rfl

theorem colsum_ok (a : ℕ) {w : ℕ} (hw : w ≤ 2^17) :
    colsum a w 6000 = code w (fun i ↦ squareSum (a+1+i)) := by
  rw [colsum_formula a hw]
  apply code_congr
  intro i _
  simp [squareSum,show 0 < a+1+i by omega]

def chunk (x a w : ℕ) := (x >>> (90*a)) &&& low (90*w)

lemma chunk_eq (x a w : ℕ) : chunk x a w = x / B^a % B^w := by
  rw [chunk,low,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,
    Nat.and_two_pow_sub_one_eq_mod,pow_mul,pow_mul]
  rfl

lemma chunk_lt (x a w : ℕ) : chunk x a w < B^w := by
  rw [chunk_eq]
  exact Nat.mod_lt _ (pow_pos Bpos _)

lemma chunk_digit (x a : ℕ) {i w : ℕ} (hi : i < w) :
    digit (chunk x a w) i = digit x (a+i) := by
  rw [chunk_eq,digit_eq hi (Nat.mod_modEq _ _),digit,digit,Nat.div_div_eq_div_mul,pow_add]

def gradient (x a e : ℕ) : ℕ :=
  let r := chunk x a (2^e)
  grad r e e + a*r

theorem gradient_ok (x a e : ℕ) (hu : ∀ i < 2^e, digit x (a+i) < 2^52) :
    gradient x a e = code (2^e) (fun i ↦ diagonal (digit x) (a+i)) := by
  let r := chunk x a (2^e)
  have hh : ∀ i < 2^e, digit r i < 2^52 := by
    intro i hi
    rw [show r = _ from rfl,chunk_digit x a hi]
    exact hu i hi
  have hr : r = code (2^e) (digit r) := by
    rw [code_read,Nat.mod_eq_of_lt (chunk_lt _ _ _)]
  change grad r e e + a*r = _
  rw [grad_valid (chunk_lt x a _) hh]
  conv_lhs => rhs;rhs;rw [hr]
  rw [← code_times,← code_add]
  apply code_congr
  intro i hi
  rw [diagonal,diagonal,show digit r i = digit x (a+i) from chunk_digit _ _ hi]
  ring

theorem join {x y a b start : ℕ} {f : seq}
    (hx : x = code a (fun i ↦ f (start+i))) (hy : y = code b (fun i ↦ f (start+a+i))) :
    x + (y <<< (90*a)) = code (a+b) (fun i ↦ f (start+i)) := by
  rw [hx,hy,Nat.shiftLeft_eq,pow_mul,show (2:ℕ)^90=B from rfl,code_split]
  simp only [Nat.add_assoc]
  rw [mul_comm]

end A276517.Conv
end

/-! Untrusted candidate producer. Every coefficient must be checked separately. -/
namespace A276517.Fast

def low (n : ℕ) := ((1:ℕ) <<< n)-1
def mask (n w b : ℕ) := low b * (low (w*n) / low w)

def spread (d a b : ℕ) (src : Array ℕ) : Array ℕ := Id.run do
  let mut xs := src
  for i in [:d] do
    let n := 1 <<< (d-i-1)
    let shift := n*(b-a)
    let mut high := low (a*n) <<< (a*n)
    for j in [:i] do
      high := high ||| (high <<< ((2*n*b) <<< j))
    for k in [:xs.size] do
      let x := xs[k]!
      let z := x &&& high
      xs := xs.set! k (x-z+(z <<< shift))
  return xs

def combine (xs : Array ℕ) (d : ℕ) : ℕ := Id.run do
  let mut buf := xs
  let mut width := 90 <<< d
  for _ in [:Nat.log2 xs.size+1] do
    let k := (buf.size+1)/2
    let mut joined := #[]
    for i in [:k] do
      joined := joined.push (buf[2*i]! + ((buf[2*i+1]?.getD 0) <<< width))
    buf := joined
    width := width*2
  return buf[0]!

end A276517.Fast

namespace A276517.Fast

def partialSweep (xs : Array ℕ) (a count skip sh sh' keep safe : ℕ) (odd : Bool) :
    Array ℕ := Id.run do
  let mut out := Array.emptyWithCapacity count
  for i in [a:a+count] do
    let b := i-skip
    let src := (xs[b]! <<< sh) ||| (if b=0 then 0 else xs[b-1]! >>> sh')
    let v := xs[i]!
    out := out.push (if odd then (v+src) &&& keep else (v+safe-(src &&& keep)) &&& keep)
  return out

def parSweep (nt : ℕ) (src : Array ℕ) (d count : ℕ) (odd : Bool) : Array ℕ := Id.run do
  let n := 1 <<< d
  let width := 53*n
  let keep := mask n 53 52
  let safe := mask n 53 1 <<< 52
  let mut xs := src
  for j in [:count] do
    let k := if odd then 2*j+1 else j+1
    let q := k*k
    let skip := q >>> d
    let sh := 53*(q &&& (n-1))
    let sh' := width-sh
    let m := xs.size-skip
    let batch := max 8 ((m+nt-1)/nt)
    let mut jobs := #[]
    let current := xs
    for q in [:(m+batch-1)/batch] do
      let t := q*batch
      let b := min batch (m-t)
      jobs := jobs.push (Task.spawn fun _ ↦
        partialSweep current (skip+t) b skip sh sh' keep safe odd)
    let mut zs := xs.extract 0 skip
    for z in jobs do zs := zs ++ z.get
    xs := zs
  return xs

def parMake (nt d n j : ℕ) : Array ℕ := Id.run do
  let m := (n+(1 <<< d)-1) >>> d
  let k := (m+3)/4
  let even := parSweep nt ((Array.replicate k 0).set! 0 1) d (j/2) false
  let expanded := spread d 53 212 even
  let mut slots := #[]
  let size := 53 <<< d
  let all := low size
  for i in [:m] do
    slots := slots.push ((expanded[i/4]! >>> (size*(i%4))) &&& all)
  let mut final := parSweep nt slots d ((j+1)/2) true
  let neg := mask (1 <<< (d-1)) 106 52 <<< 53
  let one := mask (1 <<< (d-1)) 106 1 <<< 53
  let keep := mask (1 <<< d) 53 52
  for i in [:m] do
    final := final.set! i (((final[i]! ^^^ neg) + one) &&& keep)
  return spread d 53 90 final

end A276517.Fast

namespace A276517.Conv

def sigmaWindow (a : ℕ) : ℕ :=
  if a = 0 then colsum 0 65535 6000 <<< 90
  else colsum (a-1) 65536 6000

def derivative (x j b : ℕ) : ℕ :=
  let y := chunk x (b*65536) 65536
  grad y 16 16 + ((j*4194304 + b*65536)*y)

def frameOK (x s d j b : ℕ) : Prop :=
  chunk s (b*65536) 65536 = sigmaWindow ((64*j+b)*65536) ∧
  chunk d (b*65536) 65536 = derivative x j b

instance (x s d j b : ℕ) : Decidable (frameOK x s d j b) := by unfold frameOK;infer_instance

structure Frames (x s d j t : ℕ) : Type where
  valid : ∀ b < t, frameOK x s d j b

def fastS (j : ℕ) : ℕ := Id.run do
  let w := 4096
  let n := 4194304
  let start := n*j
  let endN := start+n
  let mut r := Array.replicate 1024 (0 : ℕ)
  let pad := low (90*w)
  for nv in [:64] do
    let q := (nv+1)^2
    let line := repunit (90*q) 13 ((w+q-1)/q) * q
    for i in [:1024] do
      let z := start + w*i
      let k := if z=0 then q else (q-z%q)%q
      r := r.set! i (r[i]! + ((line <<< (90*k)) &&& pad))
  for nv in [64:6000] do
    let q := (nv+1)^2
    for k in [max 1 ((start+q-1)/q) : (endN+q-1)/q] do
      let i := k*q-start
      let h := i >>> 12
      r := r.set! h (r[h]! + (q <<< (90*(i &&& 4095))))
  return A276517.Fast.combine r 12

def fastD (x j : ℕ) : ℕ := Id.run do
  let mut masks := #[]
  let mut r := #[]
  for i in [:16] do masks := masks.push (stripe i (16-i-1))
  for b in [:64] do
    let y := chunk x (b*65536) 65536
    let mut v := (j*4194304 + b*65536)*y
    for i in [:16] do v := v + ((y &&& masks[i]!) <<< i)
    r := r.push v
  return A276517.Fast.combine r 16

end A276517.Conv

namespace A276517.Conv

def wide (w n : ℕ) (u : seq) := ∑ i ∈ Finset.range n, u i * (B^w)^i

lemma wide_step (w n : ℕ) (u : seq) :
    wide w (n+1) u = u 0 + B^w * wide w n (fun i ↦ u (i+1)) := by
  simp only [wide,Finset.sum_range_succ' _ n,pow_zero,mul_one,Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

lemma wide_cut (w n : ℕ) (u : seq) :
    wide w (n+1) u ≡ wide w n u [MOD (B^w)^n] := by
  simp [Nat.ModEq,wide,Finset.sum_range_succ]

lemma wide_add (w n : ℕ) (u v : seq) :
    wide w n (fun i ↦ u i + v i) = wide w n u + wide w n v := by
  simp [wide,add_mul,Finset.sum_add_distrib]

lemma wide_times (w n : ℕ) (u : seq) (a : ℕ) :
    wide w n (fun i ↦ a*u i) = a*wide w n u := by
  simp [wide,mul_assoc,Finset.mul_sum]

lemma wide_conv (w n : ℕ) (u v : seq) :
    wide w (n+1) (conv u v) =
      u 0 * wide w (n+1) v + B^w * wide w n (conv (fun i ↦ u (i+1)) v) := by
  have h0 : conv u v 0 = u 0 * v 0 := by simp [conv]
  have hs (i : ℕ) : conv u v (i+1) = u 0 * v (i+1) + conv (fun i ↦ u (i+1)) v i := by
    rw [conv,Finset.Nat.sum_antidiagonal_succ]
    rfl
  rw [wide_step,wide_step w n v,h0]
  simp_rw [hs]
  rw [wide_add,wide_times]
  ring

theorem wide_product (w n : ℕ) (u v : seq) :
    wide w n u * wide w n v ≡ wide w n (conv u v) [MOD (B^w)^n] := by
  induction n generalizing u with
  | zero => simp [wide,Nat.ModEq]
  | succ n ih =>
    rw [wide_step w n u,wide_conv,add_mul,mul_assoc (B^w),pow_succ']
    apply Nat.ModEq.add_left
    exact Nat.ModEq.mul_left' (B^w) (((wide_cut w n v).mul_left _).trans (ih _))

theorem wide_code {w n : ℕ} {a u : seq}
    (h : ∀ i < n, a i = code w (fun k ↦ u (w*i+k))) :
    wide w n a = code (w*n) u := by
  induction n with
  | zero => simp [wide,code]
  | succ n ih =>
    rw [wide,Finset.sum_range_succ,Nat.mul_succ,code_split,h n (by omega),pow_mul,
      mul_comm _ ((B^w)^n)]
    exact congrArg (· + _) (ih fun i hi ↦ h _ (by omega))

def blockTerm (x s d c : seq) (i : ℕ) := d i + conv s x i + c i

lemma residue {x s d c : seq} {w n : ℕ} (h0 : c 0 = 0)
    (h : ∀ i < n, c (i+1) = blockTerm x s d c i / B^w) :
    wide w n (fun i ↦ blockTerm x s d c i % B^w) + (B^w)^n*c n =
    wide w n (fun i ↦ d i + conv s x i) := by
  induction n with
  | zero => simp [wide,h0]
  | succ n ih =>
    have hp := ih (fun i hi ↦ h _ (by omega))
    have he : blockTerm x s d c n % B^w + B^w*c (n+1) = d n + conv s x n + c n := by
      rw [h n (by omega),Nat.mod_add_div]
      rfl
    have hr (u : seq) : wide w (n+1) u = wide w n u + u n * (B^w)^n := by
      rw [wide,wide,Finset.sum_range_succ]
    rw [hr,hr,← hp,pow_succ]
    linear_combination (norm := ring) (B^w)^n * he

theorem full_residue {x s d c u : seq} {w n : ℕ}
    (hx : ∀ i < n, x i = code w (fun k ↦ u (w*i+k)))
    (hs : ∀ i < n, s i = code w (fun k ↦ squareSum (w*i+k)))
    (hd : ∀ i < n, d i = code w (fun k ↦ diagonal u (w*i+k)))
    (h0 : c 0 = 0)
    (h : ∀ i < n, c (i+1) = blockTerm x s d c i / B^w) :
    wide w n (fun i ↦ blockTerm x s d c i % B^w) ≡ code (w*n) (accum u) [MOD (B^w)^n] := by
  have hc := residue h0 h
  rw [wide_add] at hc
  calc
    _ ≡ wide w n d + wide w n (conv s x) [MOD (B^w)^n] := by
      rw [←hc]
      exact Nat.ModEq.symm (by simp [Nat.ModEq])
    _ ≡ wide w n d + wide w n s * wide w n x [MOD (B^w)^n] :=
      (wide_product w n s x).symm.add_left _
    _ ≡ _ [MOD (B^w)^n] := by
      rw [wide_code hx,wide_code hs,wide_code hd,←pow_mul]
      unfold accum
      rw [code_add]
      exact (code_product _ _ _).add_left _

theorem residual_digit {x s d c u : seq} {w n : ℕ}
    (hx : ∀ i < n, x i = code w (fun k ↦ u (w*i+k)))
    (hs : ∀ i < n, s i = code w (fun k ↦ squareSum (w*i+k)))
    (hd : ∀ i < n, d i = code w (fun k ↦ diagonal u (w*i+k)))
    (h0 : c 0 = 0)
    (h : ∀ i < n, c (i+1) = blockTerm x s d c i / B^w)
    (hu : ∀ i < w*n, accum u i < B)
    (hz : ∀ i < n, blockTerm x s d c i &&& fill w (2^52-1) = 0)
    {i j : ℕ} (hi : i < n) (hj : j < w) : 2^52 ∣ accum u (w*i+j) := by
  have hw := full_residue hx hs hd h0 h
  let t := fun a b ↦ digit (blockTerm x s d c a) b
  let q := fun k ↦ t (k/w) (k%w)
  have hsplit (a b) (hb : b < w) : q (w*a+b) = t a b := by
    unfold q
    rw [Nat.add_comm (w*a),Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hb,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
  have he (a) (_ha : a < n) :
      blockTerm x s d c a % B^w = code w (fun k ↦ q (w*a+k)) := by
    rw [←code_read]
    exact code_congr (fun k hk ↦ (hsplit a k hk).symm)
  rw [wide_code he,←pow_mul] at hw
  have ht (k) (_hk : k < w*n) : q k < B := Nat.mod_lt _ Bpos
  have hl : w*i+j < w*n := by
    have hh := Nat.mul_le_mul_left w hi
    rw [Nat.mul_succ] at hh
    omega
  have hm := digit_eq hl hw
  rw [code_digit ht _ hl,code_digit hu _ hl,hsplit _ _ hj] at hm
  have hc := congrArg (fun z ↦ digit z j) (hz i hi)
  change digit (_ &&& _) _ = digit 0 j at hc
  rw [digit_and,fill_digit (by decide : 2^52-1 < B) hj,Nat.and_two_pow_sub_one_eq_mod] at hc
  exact Nat.dvd_iff_mod_eq_zero.mpr (by rw [←hm];change digit _ _ % _ = 0;simpa [digit] using hc)

end A276517.Conv

namespace A276517.Conv

abbrev W : ℕ := 65536
abbrev L : ℕ := 4194304

def normal (x s d j : ℕ) : Prop :=
  x &&& fill L (2^52-1) = x ∧ lit x (if j=0 then 7170 else 0) L ∧
    (s >>> (90*L)) = 0 ∧ (d >>> (90*L)) = 0 ∧ (j=0 → x%B = 1)

instance (x s d j : ℕ) : Decidable (normal x s d j) := by unfold normal;infer_instance

lemma sw_first (w : ℕ) (hw : w ≤ 2^17) :
    colsum 0 w 6000 <<< 90 = code (w+1) squareSum := by
  have h0 : squareSum 0 = 0 := by simp [squareSum]
  rw [Nat.shiftLeft_eq,show (2:ℕ)^90=B from rfl,colsum_ok 0 hw,code_step w squareSum,
    h0,zero_add,mul_comm]
  have hh : (fun i : ℕ ↦ squareSum (0+1+i)) = (fun i ↦ squareSum (i+1)) := by
    funext i
    rw [Nat.zero_add,Nat.add_comm]
  rw [hh,zero_add]

theorem sigmaWindow_eq (a : ℕ) :
    sigmaWindow a = code W (fun i ↦ squareSum (a+i)) := by
  rw [sigmaWindow]
  split
  · next ha =>
    subst a
    simp only [Nat.zero_add]
    exact sw_first 65535 (by decide)
  · next ha =>
    rw [colsum_ok _ (by decide),Nat.sub_add_cancel (by omega : 1 ≤ a)]

lemma digit_deriv {x j b : ℕ} (hj : j < 9) (hb : b < 64)
    (hx : x &&& fill L (2^52-1) = x) (t : ℕ) (ht : t < W) :
    digit (derivative x j b) t = (L*j+(b*W+t)) * digit x (b*W+t) := by
  let y := chunk x (b*W) W
  have hy : y < B^W := chunk_lt _ _ _
  have hL (i) (hi : i < W) : b*W+i < L := by unfold W L at *;omega
  have hu (i) (hi : i < W) : digit y i < 2^52 := by
    unfold y
    rw [chunk_digit _ _ hi]
    exact under hx _ (hL _ hi)
  have hr : y = code W (digit y) := by rw [code_read,Nat.mod_eq_of_lt hy]
  let f (i : ℕ) := diagonal (digit y) i + (j*L+b*W)*digit y i
  have hv : derivative x j b = code W f := by
    change grad y 16 16 + (j*L+b*W)*y = _
    rw [grad_valid (e:=16) hy hu]
    conv_lhs => rhs;rhs;rw [hr]
    rw [show (2:ℕ)^16=W by decide,← code_times,← code_add]
  have hbnd (i) (hi : i < W) : f i < B := by
    unfold f diagonal
    have hlt := hu i hi
    rw [←add_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hlt.le) (by
      unfold L W B at *
      omega)
  rw [hv,code_digit hbnd _ ht]
  unfold f diagonal y
  rw [chunk_digit _ _ ht]
  ring

lemma small_of_shr {x l : ℕ} (h : x >>> (90*l) = 0) : x < B^l := by
  rw [Nat.shiftRight_eq_div_pow,pow_mul,show (2:ℕ)^90=B from rfl] at h
  exact (Nat.div_eq_zero_iff.mp h).resolve_left (pow_pos Bpos _).ne'

lemma small_of_mask {x l : ℕ} (h : x &&& fill l (2^52-1) = x) : x < B^l := by
  have ht : x ≤ fill l (2^52-1) := h ▸ Nat.and_le_right
  rw [fill_code] at ht
  exact ht.trans_lt (code_lt (u:=fun _ ↦ 2^52-1) (by intros;decide))

lemma rebuild {x l : ℕ} (h : x < B^l) : x = code l (digit x) := by
  rw [code_read,Nat.mod_eq_of_lt h]

def vals (x : seq) (i : ℕ) := digit (x (i/L)) (i%L)

lemma val_at (x : seq) (j b : ℕ) (hb : b < L) :
    vals x (L*j+b) = digit (x j) b := by
  rw [vals,Nat.add_comm (L*j),Nat.add_mul_div_left _ _ (by decide : 0<L),
    Nat.div_eq_of_lt hb,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]

theorem equal_codes {x s d : seq} {j : ℕ} (hj : j < 9)
    (hn : normal (x j) (s j) (d j) j) (hf : Frames (x j) (s j) (d j) j 64) :
    x j = code L (fun k ↦ vals x (L*j+k)) ∧
    s j = code L (fun k ↦ squareSum (L*j+k)) ∧
    d j = code L (fun k ↦ diagonal (vals x) (L*j+k)) := by
  obtain ⟨hm,_,hs,hd,_⟩ := hn
  have local_dig (k : ℕ) (hk : k < L) : digit (s j) k = squareSum (L*j+k) ∧
      digit (d j) k = diagonal (vals x) (L*j+k) := by
    let b := k/W
    let t := k%W
    have hb : b<64 := by unfold b W; unfold L at hk;omega
    have ht : t<W := Nat.mod_lt _ (by decide)
    have he : b*W+t = k := by rw [Nat.mul_comm];exact Nat.div_add_mod k W
    obtain ⟨hs',hd'⟩ := hf.valid b hb
    have hbnd (a i : ℕ) (_hi : i<W) : squareSum (a+i) < B :=
      (squareSum_le _).trans_lt (by decide)
    constructor
    · rw [← he,←chunk_digit _ _ ht,hs',sigmaWindow_eq,code_digit (hbnd _) _ ht]
      apply congrArg squareSum
      unfold W L
      ring
    · rw [diagonal,val_at _ _ _ hk,← he,←chunk_digit (d j) _ ht,hd',digit_deriv hj hb hm _ ht]
  refine ⟨?_,?_,?_⟩
  · calc
      _ = code L (digit (x j)) := rebuild (small_of_mask hm)
      _ = _ := code_congr fun k hk ↦ (val_at _ _ _ hk).symm
  · calc
      _ = code L (digit (s j)) := rebuild (small_of_shr hs)
      _ = _ := code_congr fun k hk ↦ (local_dig k hk).1
  · calc
      _ = code L (digit (d j)) := rebuild (small_of_shr hd)
      _ = _ := code_congr fun k hk ↦ (local_dig k hk).2

end A276517.Conv

namespace A276517.Conv
open OMA.S_oeis_a276517

def piece (s x : seq) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => piece s x i j + s j*x (i-j)

def term (x s d c : seq) (i : ℕ) := d i + piece s x i (i+1) + c i

def carryOK (x s d c : seq) (i : ℕ) : Prop :=
  c (i+1) = (term x s d c i >>> (90*L)) ∧ term x s d c i &&& fill L (2^52-1) = 0

instance (x s d c : seq) (i : ℕ) : Decidable (carryOK x s d c i) :=
  by unfold carryOK;infer_instance

lemma term_eq (x s d c : seq) (i : ℕ) : term x s d c i = blockTerm x s d c i := by
  have hp (t) : piece s x i t = ∑ j ∈ Finset.range t, s j*x (i-j) := by
    induction t with
    | zero => simp [piece]
    | succ t ih => rw [piece,ih,Finset.sum_range_succ]
  rw [term,hp,blockTerm,conv,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ s a * x b)]

lemma shr_eq (x i : ℕ) : x >>> (90*i) = x / B^i := by
  rw [Nat.shiftRight_eq_div_pow,pow_mul,show (2:ℕ)^90=B by rfl]

structure Certificate (x s d c : seq) (j : ℕ) : Prop where
  frames : ∀ b < 64, frameOK (x j) (s j) (d j) j b
  norm : normal (x j) (s j) (d j) j
  carry : carryOK x s d c j

theorem completed {x s d c' : seq} (h0 : c' 0 = 0)
    (h : ∀ j < 9, Certificate x s d c' j) {i : ℕ} (hi : 7169 < i) (he : i ≤ 36000000) :
    c i ≠ 0 := by
  have hm (j) (hj : j < 9) := (h j hj).norm
  have hp (j) (hj : j < 9) := equal_codes (x:=x) (s:=s) (d:=d) hj (hm _ hj) ⟨(h _ hj).frames⟩
  have hq (j) (hj : j < 9) : c' (j+1) = blockTerm x s d c' j / B^L := by
    rw [←shr_eq,←term_eq]
    exact (h _ hj).carry.1
  have hz (j) (hj : j < 9) : blockTerm x s d c' j &&& fill L (2^52-1) = 0 := by
    rw [←term_eq]
    exact (h _ hj).carry.2
  have hu (k) (hk : k ≤ 37748735) : vals x k < 2^52 :=
    under (hm (k/L) (by unfold L;omega)).1 _ (Nat.mod_lt _ (by decide))
  have hx : vals x 0 = 1 := by
    have hc : x 0 % B = 1 := (hm 0 (by decide)).2.2.2.2 rfl
    simpa [vals,digit] using hc
  refine verify_vector (u:=fun j ↦ vals x j) (by simp [hx]) ?_ ?_ hi he
  · intro k hk
    have hh := residual_digit (w:=L) (n:=9) (u:=vals x)
      (fun j hj ↦ (hp _ hj).1) (fun j hj ↦ (hp _ hj).2.1) (fun j hj ↦ (hp _ hj).2.2)
      h0 hq (fun a ha ↦ accum_bound hu a ha) hz (i:=k/L) (j:=k%L)
      (by unfold L;omega) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at hh
    rw [←accum_eq]
    exact_mod_cast hh
  · intro k hk hv
    have hl : (if k/L=0 then 7170 else 0) ≤ k%L := by unfold L;split <;>omega
    have ht := nonzero_digits (hm (k/L) (by unfold L;omega)).2.1 hl (Nat.mod_lt _ (by decide))
    unfold vals
    exact_mod_cast ht

def fetch (xs : List ℕ) (j : ℕ) := xs[j]?.getD 0

end A276517.Conv

namespace A276517.Conv

def hit (a d : ℕ) : ℕ :=
  let q := Nat.mul d d
  let r := Nat.sub (Nat.sub q 1) (Nat.mod a q)
  match Nat.ble 4096 r with
  | true => 0
  | false => Nat.shiftLeft q (Nat.mul 90 r)

theorem hit_eq (a d : ℕ) (hd : 65 ≤ d) : hit a d = slot a 4096 (Nat.mul d d) := by
  have hw : 4096 ≤ Nat.mul d d := le_trans (by decide : 4096 ≤ 65*65) (Nat.mul_le_mul hd hd)
  let r := offset a (Nat.mul d d)
  change (match Nat.ble 4096 r with
    | true => 0
    | false => Nat.shiftLeft (Nat.mul d d) (Nat.mul 90 r)) = _
  unfold slot
  have h : 4096 ≤ r + Nat.mul d d := by omega
  by_cases hr : 4096 ≤ r
  · rw [Nat.ble_eq_true_of_le hr,if_pos hr]
  · have he : Nat.ble 4096 r = false := Bool.eq_false_iff.mpr (fun hc ↦ hr (Nat.le_of_ble_eq_true hc))
    rw [he,if_neg hr,if_pos h]
    rfl

/- Precompute the dense columns once. The kernel checks the table and
   truncates each shifted column at the right end of the current window. -/
def template (q : ℕ) := slot (q-1) 65536 q

def templates : ℕ → List ℕ
  | 0 => []
  | n+1 => template ((n+1)^2) :: templates n

def memo : List ℕ := eval% templates 64

theorem memo_ok : memo = templates 64 := by decide +kernel

def useMemo (a : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | z::zs, j =>
    let q := Nat.mul j j
    let r := Nat.sub (Nat.sub q 1) (Nat.mod a q)
    Nat.add (Nat.land (Nat.shiftLeft z (Nat.mul 90 r)) (low (90*65536))) (useMemo a zs (j-1))

def lowMemo (a : ℕ) := useMemo a memo 64

theorem template_eq (a q : ℕ) (hq : 0 < q) (hu : q ≤ 65536) :
    (template q <<< (90*offset a q)) &&& low (90*65536) = slot a 65536 q := by
  let r := offset a q
  let v := fun i ↦ if q ∣ q+i then q else 0
  let u := fun i ↦ if q ∣ a+1+i then q else 0
  have hr : r ≤ 65536 := (offset_lt a hq).le.trans hu
  have hv : template q = code 65536 v := by
    rw [template,slot_eq _ (by decide) hq,Nat.sub_add_cancel hq]
  have h0 : code r u = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hn : ¬q ∣ a+1+i := by
      intro h
      obtain ⟨b,e⟩ := (offset_spec _ _ hq).mp h
      have ht := Finset.mem_range.mp hi
      change i = r + q*b at e
      omega
    simp [u,hn]
  have h1 : slot a 65536 q = B^r * code (65536-r) v := by
    rw [slot_eq a (by decide) hq]
    change code 65536 u = _
    conv_lhs => rw [← Nat.add_sub_of_le hr,code_split,h0,zero_add]
    congr 1
    apply code_congr
    intro j _
    have e : q ∣ a+1+(r+j) ↔ q ∣ q+j := by
      rw [← add_assoc,Nat.dvd_add_right (offset_dvd a hq),Nat.dvd_add_right (dvd_refl _)]
    simp only [u,v,e]
  have ht : code 65536 v % B^(65536-r) = code (65536-r) v := by
    have h := code_split (65536-r) r v
    rw [Nat.sub_add_cancel hr] at h
    rw [h,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (code_lt (fun i _ ↦ by
      have hq' : q < B := hu.trans_lt (by decide)
      unfold v
      split <;> first | exact hq' | exact Bpos))
  rw [h1,hv,low,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,
      Nat.and_two_pow_sub_one_eq_mod,pow_mul,pow_mul,show (2:ℕ)^90=B by rfl]
  change code 65536 v * B^r % B^65536 = _
  have he : B^65536 = B^r * B^(65536-r) := by rw [←pow_add,Nat.add_sub_of_le hr]
  rw [he,mul_comm _ (B^r),Nat.mul_mod_mul_left,ht]

theorem lowMemo_ok (a : ℕ) : lowMemo a = colsum a 65536 64 := by
  have h (n : ℕ) (hn : n ≤ 64) : useMemo a (templates n) n = colsum a 65536 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hb : (n+1)^2 ≤ 65536 :=
        (Nat.pow_le_pow_left hn 2).trans (by decide)
      rw [templates,useMemo,show Nat.mul (n+1) (n+1) = (n+1)^2 by rw [Nat.mul_eq,pow_two]]
      change ((template ((n+1)^2) <<< (90*offset a ((n+1)^2))) &&& low (90*65536)) +
        useMemo a (templates n) n = _
      rw [template_eq _ _ (by positivity) hb, ih (by omega),colsum]
      split <;> simp_all only [zero_add,add_comm]
  rw [lowMemo,memo_ok,h _ le_rfl]

end A276517.Conv

namespace A276517.Conv
/- A hint encodes decreasing square roots d for the sparse contributions.
   The bound and ordering are checked. An invalid or incomplete list can
   only give a lower bound, and a separate total checks completeness. -/
def highPart (a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | t+1, hi, xs =>
    let d := Nat.land xs 8191
    match Nat.ble 65 d with
    | false => 0
    | true =>
      match Nat.ble d hi with
      | false => 0
      | true => Nat.add (hit a d)
          (highPart a t (Nat.sub d 1) (Nat.shiftRight xs 13))

def gather (a xs : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => gather a xs t +
      (highPart (a+4096*t) 256 6000 (xs >>> (3328*t) &&& low 3328) <<< (90*(4096*t)))

def window (a xs : ℕ) : ℕ :=
  if a=0 then sigmaWindow 0 else lowMemo (a-1) + gather (a-1) xs 16

def hint (j : ℕ) : ℕ := Id.run do
  let start := L*j
  let mut rows := Array.replicate 1024 (0:ℕ)
  for d in [65:6001] do
    let q := d*d
    for k in [max 1 ((start+q-1)/q):(start+L+q-1)/q] do
      let b := (k*q-start) >>> 12
      rows := rows.set! b ((rows[b]! <<< 13) + d)
  let mut acc := 0
  for i in [:1024] do
    acc := (acc <<< 3328) + rows[1023-i]!
  return acc
end A276517.Conv

namespace A276517.Conv

def Lower (n x : ℕ) (f : seq) : Prop :=
  ∃ v : seq, x = code n v ∧ ∀ i < n, v i ≤ f i

def above (k t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range t, if (j+65)^2 ∣ k then (j+65)^2 else 0

theorem lower_zero (n : ℕ) (f : seq) : Lower n 0 f :=
  ⟨fun _ ↦ 0,by simp [code],fun _ _ ↦ Nat.zero_le _⟩

theorem high_lower (a t hi xs : ℕ) :
    Lower 4096 (highPart a t hi xs) (fun i ↦ above (a+1+i) (hi-64)) := by
  induction t generalizing hi xs with
  | zero => exact lower_zero _ _
  | succ t ih =>
    let d := Nat.land xs 8191
    rw [highPart]
    cases he : Nat.ble 65 (Nat.land xs 8191) with
    | false => exact lower_zero _ _
    | true =>
      cases he' : Nat.ble (Nat.land xs 8191) hi with
      | false => exact lower_zero _ _
      | true =>
        have hd : 65 ≤ d := Nat.le_of_ble_eq_true he
        have hu : d ≤ hi := Nat.le_of_ble_eq_true he'
        obtain ⟨v,hv,hle⟩ := ih (d-1) (Nat.shiftRight xs 13)
        change Lower 4096 (Nat.add (hit a d)
          (highPart a t (Nat.sub d 1) (Nat.shiftRight xs 13))) _
        rw [hit_eq a d hd,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,← pow_two,hv,slot_eq a (by decide)
          (pow_pos (show 0 < d by omega) _),← code_add]
        refine ⟨_,rfl,fun i hi0 ↦ ?_⟩
        specialize hle i hi0
        dsimp only
        have hsub : above (a+1+i) (d-64) ≤ above (a+1+i) (hi-64) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        refine le_trans ?_ hsub
        rw [show d-64 = d-1-64+1 by omega,above,Finset.sum_range_succ,
          show d-1-64+65=d by omega,add_comm]
        exact Nat.add_le_add_right hle _

theorem lower_join {a b x y : ℕ} {f : seq} (hx : Lower a x f)
    (hy : Lower b y (fun i ↦ f (a+i))) :
    Lower (a+b) (x+(y <<< (90*a))) f := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  let z := fun i ↦ if i < a then u i else v (i-a)
  refine ⟨z,?_,?_⟩
  · rw [code_split,Nat.shiftLeft_eq,pow_mul,show (2:ℕ)^90 = B from rfl,mul_comm _ (B^a)]
    congr 1
    · exact code_congr fun i hi ↦ by simp [z,hi]
    · congr 1
      exact code_congr fun i _ ↦ by simp [z]
  · intro i hi
    unfold z
    split
    · exact hu i (by omega)
    · simpa [Nat.add_sub_of_le (show a ≤ i by omega)] using hv (i-a) (by omega)

theorem gather_lower (a xs t : ℕ) :
    Lower (4096*t) (gather a xs t) (fun i ↦ above (a+1+i) 5936) := by
  induction t with
  | zero => exact lower_zero _ _
  | succ t ih =>
    rw [gather,Nat.mul_succ]
    apply lower_join ih
    convert high_lower (a+4096*t) 256 6000 (xs >>> (3328*t) &&& low 3328) using 1
    funext i
    congr 1
    omega

theorem window_lower (a xs : ℕ) : Lower W (window a xs) (fun i ↦ squareSum (a+i)) := by
  rw [window]
  split
  · next h => subst a; exact ⟨_,sigmaWindow_eq 0,fun i _ ↦ le_rfl⟩
  · next h =>
    obtain ⟨v,hv,hle⟩ := gather_lower (a-1) xs 16
    change gather (a-1) xs 16 = code 65536 v at hv
    rw [hv,lowMemo_ok,colsum_formula _ (by decide),← code_add]
    refine ⟨_,rfl,fun i hi ↦ ?_⟩
    specialize hle i hi
    rw [Nat.sub_add_cancel (show 1 ≤ a by omega)] at hle
    dsimp only
    rw [Nat.sub_add_cancel (show 1 ≤ a by omega),squareSum,
      show 6000=64+5936 by decide,Finset.sum_range_add]
    simp only [show 0 < a+i by omega,true_and]
    apply Nat.add_le_add_left
    refine le_trans hle (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro j _
    rw [show 64+j+1=j+65 by omega]

theorem window_bound (a xs i : ℕ) (hi : i < W) :
    digit (window a xs) i ≤ squareSum (a+i) := by
  obtain ⟨v,hv,h⟩ := window_lower a xs
  rw [hv,code_digit (fun j hj ↦ (h j hj).trans_lt ((squareSum_le _).trans_lt (by decide))) _ hi]
  exact h i hi

end A276517.Conv

namespace A276517.Conv

/- Reducing a packed block modulo B-1 gives the sum of its digits modulo B-1.
   The residues alone already attain the upper bound obtained by counting
   positive multiples of every square. This forces every lower bound to be
   exact, even if the input hints are untrusted. -/
def weight : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let q := (i+1)^2
    weight i + 37748735 / q * q

def tally (s : seq) : ℕ → ℕ
  | 0 => 0
  | j+1 => tally s j + s j % (B-1)

theorem weight_upper : (∑ a ∈ Finset.range 37748736, squareSum a) ≤ weight 6000 := by
  have hw (n : ℕ) : weight n =
      ∑ i ∈ Finset.range n, 37748735/((i+1)^2)*((i+1)^2) := by
    induction n with
    | zero => simp [weight]
    | succ n ih => rw [weight,ih,Finset.sum_range_succ]
  rw [hw]
  unfold squareSum
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  let d := (j+1)^2
  have hd : 0 < d := by unfold d; positivity
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  let A := (Finset.range 37748736).filter fun i ↦ 0 < i ∧ d ∣ i
  have hA : A.card ≤ (Finset.Icc 1 (37748735/d)).card := by
    apply Finset.card_le_card_of_injOn (fun i ↦ i/d)
    · intro a ha
      obtain ⟨h,hp,hq⟩ := Finset.mem_filter.mp ha
      apply Finset.mem_Icc.mpr
      refine ⟨(Nat.le_div_iff_mul_le hd).mpr ?_,Nat.div_le_div_right
        (Nat.le_of_lt_succ (Finset.mem_range.mp h))⟩
      rw [one_mul]
      exact Nat.le_of_dvd hp hq
    · intro a ha b hb he
      exact (Nat.div_mul_cancel (Finset.mem_filter.mp ha).2.2).symm.trans
        ((congrArg (· * d) he).trans (Nat.div_mul_cancel (Finset.mem_filter.mp hb).2.2))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hA
  exact hA

theorem code_tally (u : seq) (n : ℕ) :
    code n u % (B-1) ≤ ∑ i ∈ Finset.range n, u i := by
  have he (v : seq) (m : ℕ) : code m v ≡ (∑ i ∈ Finset.range m, v i) [MOD B-1] := by
    induction m generalizing v with
    | zero => simp [code,Nat.ModEq]
    | succ m ih =>
      rw [code_step,Finset.sum_range_succ',add_comm _ (v 0)]
      have hb : B ≡ 1 [MOD B-1] := by decide
      exact Nat.ModEq.add_left _ (by simpa only [one_mul] using (hb.mul (ih (fun i ↦ v (i+1)))))
  have ht := he u n
  unfold Nat.ModEq at ht
  rw [ht]
  exact Nat.mod_le _ _

theorem tally_le (s : seq) (n : ℕ) (hs : ∀ j < n, s j < B^L) :
    tally s n ≤ ∑ k ∈ Finset.range (L*n), vals s k := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,Nat.mul_succ,Finset.sum_range_add]
    apply Nat.add_le_add (ih (fun j hj ↦ hs j (by omega)))
    have h := code_tally (digit (s n)) L
    rw [← rebuild (hs n (by omega))] at h
    exact h.trans (le_of_eq (Finset.sum_congr rfl (fun k hk ↦
      (val_at s _ _ (Finset.mem_range.mp hk)).symm)))

theorem full_weights (s : seq) (hs : ∀ j < 9, s j < B^L)
    (h : ∀ k < 37748736, vals s k ≤ squareSum k)
    (ht : tally s 9 = weight 6000) :
    ∀ k < 37748736, vals s k = squareSum k := by
  intro k hk
  by_contra hn
  have he : (∑ a ∈ Finset.range 37748736, vals s a) < ∑ a ∈ Finset.range 37748736, squareSum a :=
    Finset.sum_lt_sum (fun i hi ↦ h i (Finset.mem_range.mp hi))
      ⟨k,Finset.mem_range.mpr hk,lt_of_le_of_ne (h k hk) hn⟩
  have ht' := tally_le s 9 hs
  rw [ht] at ht'
  exact (not_lt_of_ge (weight_upper.trans ht')) he

end A276517.Conv

namespace A276517.Conv

def HH : seq := fetch (eval% (List.range 9).map hint)

def checkedFrame (x s d j b : ℕ) : Prop :=
  chunk s (b*W) W = window ((64*j+b)*W) (HH j >>> (b*53248)) ∧
  chunk d (b*W) W = derivative x j b

instance (x s d j b : ℕ) : Decidable (checkedFrame x s d j b) := by
  unfold checkedFrame
  infer_instance

structure Verified (x s d j t : ℕ) : Type where
  valid : ∀ b < t, checkedFrame x s d j b

def beginCheck (x s d j : ℕ) : Verified x s d j 0 := ⟨by intro b hb;omega⟩

def extendCheck {x s d j t : ℕ} (prev : Verified x s d j t)
    (check : checkedFrame x s d j t := by decide +kernel) : Verified x s d j (t+1) :=
  ⟨fun b hb ↦ (Nat.lt_succ_iff.mp hb).eq_or_lt.elim (fun e ↦ e.symm ▸ check) (prev.valid b)⟩

structure Checked (x s d c : seq) (j : ℕ) : Prop where
  frames : ∀ b < 64, checkedFrame (x j) (s j) (d j) j b
  norm : normal (x j) (s j) (d j) j
  carry : carryOK x s d c j

theorem certified {x s d c : seq} (h : ∀ j < 9, Checked x s d c j)
    (hw : tally s 9 = weight 6000) : ∀ j < 9, Certificate x s d c j := by
  have hlt (j) (hj : j < 9) : s j < B^L := small_of_shr (h j hj).norm.2.2.1
  have hd (j b t : ℕ) (hj : j < 9) (hb : b < 64) (ht : t < W) :
      digit (s j) (b*W+t) ≤ squareSum (L*j+(b*W+t)) := by
    rw [← chunk_digit (s j) _ ht,((h j hj).frames b hb).1,
        show L*j+(b*W+t) = (64*j+b)*W+t by unfold L W; ring]
    exact window_bound _ _ _ ht
  have hl (k) (hk : k < 37748736) : vals s k ≤ squareSum k := by
    let j := k/L
    let b := (k%L)/W
    let t := k%W
    have ht : t < W := Nat.mod_lt _ (by decide)
    have hb : b < 64 := by unfold b L W;omega
    have hj : j < 9 := by unfold j L;omega
    have he : k = L*j+(b*W+t) := by unfold t b j L W;omega
    conv_lhs => unfold vals
    have he' : k%L = b*W+t := by unfold t b W L;omega
    rw [he']
    exact (hd _ _ _ hj hb ht).trans_eq (congrArg squareSum he.symm)
  have hs := full_weights s hlt hl hw
  intro j hj
  refine ⟨fun b hb ↦ ⟨?_,((h j hj).frames b hb).2⟩,(h j hj).norm,(h j hj).carry⟩
  rw [sigmaWindow_eq,rebuild (chunk_lt _ _ _)]
  apply code_congr
  intro t ht
  change t < W at ht
  have hm : b*W+t < L := by unfold L W at *; omega
  have hm' : L*j+(b*W+t) < 37748736 := by unfold L W at *; omega
  have e := hs _ hm'
  rw [val_at s j _ hm] at e
  rw [chunk_digit _ _ ht]; change digit (s j) (b*W+t) = _; rw [e]
  congr 1
  unfold W L
  ring

end A276517.Conv

namespace A276517.Fast
def chunks (d e n : ℕ) : List ℕ := Id.run do
  let a := parMake 10 d (n <<< e) 6000
  let m := 1 <<< (e-d)
  let mut ans := #[]
  for i in [:n] do
    ans := ans.push (combine (a.extract (i*m) ((i+1)*m)) d)
  return ans.toList
end A276517.Fast
namespace A276517.Conv
def XX : seq := fetch (eval% Fast.chunks 11 22 9)
end A276517.Conv

namespace A276517.Conv

/- These generators only propose data. The identities for all three vectors
   are checked independently in the kernel, including all nine carries. -/
def generateRows (f : ℕ → ℕ) : List ℕ := Id.run do
  let mut out := #[]
  for j in [:3] do
    let jobs := (List.range 3).map fun i ↦ Task.spawn fun _ ↦ f (3*j+i)
    for z in jobs do out := out.push z.get
  return out.toList

def SS : seq := fetch (eval% generateRows fastS)
def DD : seq := fetch (eval% generateRows (fun i ↦ fastD (XX i) i))

/- Pair rows of complementary lengths so that only two large products
   are in flight. The outgoing carry of the last block is never used as
   an input. Its defining expression already occurs in the final check. -/
def carryPair (x s : seq) (i : ℕ) : ℕ × ℕ :=
  (piece s x i (i+1) >>> (90*L),piece s x (7-i) (8-i) >>> (90*L))

def carryRows (x s : seq) : List ℕ := Id.run do
  let mut out := Array.replicate 9 0
  for i in [:2] do
    let j := 2*i
    let first := Task.spawn fun _ ↦ carryPair x s j
    let b := carryPair x s (j+1)
    let a := first.get
    out := (out.set! (j+1) a.1).set! (8-j) a.2
    out := (out.set! (j+2) b.1).set! (7-j) b.2
  return out.toList

def baseC : seq := fetch (eval% carryRows XX SS)

def CC (i : ℕ) : ℕ :=
  if i = 9 then term XX SS DD baseC 8 >>> (90*L) else baseC i

set_option maxRecDepth 50000 in
theorem mass_check : tally SS 9 = weight 6000 := by decide +kernel

def certify {i : ℕ} (f : Verified (XX i) (SS i) (DD i) i 64)
    (hn : normal (XX i) (SS i) (DD i) i := by decide +kernel)
    (hc : carryOK XX SS DD CC i := by decide +kernel) :
    PLift (Checked XX SS DD CC i) := ⟨f.valid,hn,hc⟩

def a0 := beginCheck (XX 0) (SS 0) (DD 0) 0
def a1 := extendCheck a0
def a2 := extendCheck a1
def a3 := extendCheck a2
def a4 := extendCheck a3
def a5 := extendCheck a4
def a6 := extendCheck a5
def a7 := extendCheck a6
def a8 := extendCheck a7
def a9 := extendCheck a8
def a10 := extendCheck a9
def a11 := extendCheck a10
def a12 := extendCheck a11
def a13 := extendCheck a12
def a14 := extendCheck a13
def a15 := extendCheck a14
def a16 := extendCheck a15
def a17 := extendCheck a16
def a18 := extendCheck a17
def a19 := extendCheck a18
def a20 := extendCheck a19
def a21 := extendCheck a20
def a22 := extendCheck a21
def a23 := extendCheck a22
def a24 := extendCheck a23
def a25 := extendCheck a24
def a26 := extendCheck a25
def a27 := extendCheck a26
def a28 := extendCheck a27
def a29 := extendCheck a28
def a30 := extendCheck a29
def a31 := extendCheck a30
def a32 := extendCheck a31
def a33 := extendCheck a32
def a34 := extendCheck a33
def a35 := extendCheck a34
def a36 := extendCheck a35
def a37 := extendCheck a36
def a38 := extendCheck a37
def a39 := extendCheck a38
def a40 := extendCheck a39
def a41 := extendCheck a40
def a42 := extendCheck a41
def a43 := extendCheck a42
def a44 := extendCheck a43
def a45 := extendCheck a44
def a46 := extendCheck a45
def a47 := extendCheck a46
def a48 := extendCheck a47
def a49 := extendCheck a48
def a50 := extendCheck a49
def a51 := extendCheck a50
def a52 := extendCheck a51
def a53 := extendCheck a52
def a54 := extendCheck a53
def a55 := extendCheck a54
def a56 := extendCheck a55
def a57 := extendCheck a56
def a58 := extendCheck a57
def a59 := extendCheck a58
def a60 := extendCheck a59
def a61 := extendCheck a60
def a62 := extendCheck a61
def a63 := extendCheck a62
def a64 := extendCheck a63
def cert0 := certify (i:=0) a64
def b0 := beginCheck (XX 1) (SS 1) (DD 1) 1
def b1 := extendCheck b0
def b2 := extendCheck b1
def b3 := extendCheck b2
def b4 := extendCheck b3
def b5 := extendCheck b4
def b6 := extendCheck b5
def b7 := extendCheck b6
def b8 := extendCheck b7
def b9 := extendCheck b8
def b10 := extendCheck b9
def b11 := extendCheck b10
def b12 := extendCheck b11
def b13 := extendCheck b12
def b14 := extendCheck b13
def b15 := extendCheck b14
def b16 := extendCheck b15
def b17 := extendCheck b16
def b18 := extendCheck b17
def b19 := extendCheck b18
def b20 := extendCheck b19
def b21 := extendCheck b20
def b22 := extendCheck b21
def b23 := extendCheck b22
def b24 := extendCheck b23
def b25 := extendCheck b24
def b26 := extendCheck b25
def b27 := extendCheck b26
def b28 := extendCheck b27
def b29 := extendCheck b28
def b30 := extendCheck b29
def b31 := extendCheck b30
def b32 := extendCheck b31
def b33 := extendCheck b32
def b34 := extendCheck b33
def b35 := extendCheck b34
def b36 := extendCheck b35
def b37 := extendCheck b36
def b38 := extendCheck b37
def b39 := extendCheck b38
def b40 := extendCheck b39
def b41 := extendCheck b40
def b42 := extendCheck b41
def b43 := extendCheck b42
def b44 := extendCheck b43
def b45 := extendCheck b44
def b46 := extendCheck b45
def b47 := extendCheck b46
def b48 := extendCheck b47
def b49 := extendCheck b48
def b50 := extendCheck b49
def b51 := extendCheck b50
def b52 := extendCheck b51
def b53 := extendCheck b52
def b54 := extendCheck b53
def b55 := extendCheck b54
def b56 := extendCheck b55
def b57 := extendCheck b56
def b58 := extendCheck b57
def b59 := extendCheck b58
def b60 := extendCheck b59
def b61 := extendCheck b60
def b62 := extendCheck b61
def b63 := extendCheck b62
def b64 := extendCheck b63
def cert1 := certify (i:=1) b64
def c0 := beginCheck (XX 2) (SS 2) (DD 2) 2
def c1 := extendCheck c0
def c2 := extendCheck c1
def c3 := extendCheck c2
def c4 := extendCheck c3
def c5 := extendCheck c4
def c6 := extendCheck c5
def c7 := extendCheck c6
def c8 := extendCheck c7
def c9 := extendCheck c8
def c10 := extendCheck c9
def c11 := extendCheck c10
def c12 := extendCheck c11
def c13 := extendCheck c12
def c14 := extendCheck c13
def c15 := extendCheck c14
def c16 := extendCheck c15
def c17 := extendCheck c16
def c18 := extendCheck c17
def c19 := extendCheck c18
def c20 := extendCheck c19
def c21 := extendCheck c20
def c22 := extendCheck c21
def c23 := extendCheck c22
def c24 := extendCheck c23
def c25 := extendCheck c24
def c26 := extendCheck c25
def c27 := extendCheck c26
def c28 := extendCheck c27
def c29 := extendCheck c28
def c30 := extendCheck c29
def c31 := extendCheck c30
def c32 := extendCheck c31
def c33 := extendCheck c32
def c34 := extendCheck c33
def c35 := extendCheck c34
def c36 := extendCheck c35
def c37 := extendCheck c36
def c38 := extendCheck c37
def c39 := extendCheck c38
def c40 := extendCheck c39
def c41 := extendCheck c40
def c42 := extendCheck c41
def c43 := extendCheck c42
def c44 := extendCheck c43
def c45 := extendCheck c44
def c46 := extendCheck c45
def c47 := extendCheck c46
def c48 := extendCheck c47
def c49 := extendCheck c48
def c50 := extendCheck c49
def c51 := extendCheck c50
def c52 := extendCheck c51
def c53 := extendCheck c52
def c54 := extendCheck c53
def c55 := extendCheck c54
def c56 := extendCheck c55
def c57 := extendCheck c56
def c58 := extendCheck c57
def c59 := extendCheck c58
def c60 := extendCheck c59
def c61 := extendCheck c60
def c62 := extendCheck c61
def c63 := extendCheck c62
def c64 := extendCheck c63
def cert2 := certify (i:=2) c64
def d0 := beginCheck (XX 3) (SS 3) (DD 3) 3
def d1 := extendCheck d0
def d2 := extendCheck d1
def d3 := extendCheck d2
def d4 := extendCheck d3
def d5 := extendCheck d4
def d6 := extendCheck d5
def d7 := extendCheck d6
def d8 := extendCheck d7
def d9 := extendCheck d8
def d10 := extendCheck d9
def d11 := extendCheck d10
def d12 := extendCheck d11
def d13 := extendCheck d12
def d14 := extendCheck d13
def d15 := extendCheck d14
def d16 := extendCheck d15
def d17 := extendCheck d16
def d18 := extendCheck d17
def d19 := extendCheck d18
def d20 := extendCheck d19
def d21 := extendCheck d20
def d22 := extendCheck d21
def d23 := extendCheck d22
def d24 := extendCheck d23
def d25 := extendCheck d24
def d26 := extendCheck d25
def d27 := extendCheck d26
def d28 := extendCheck d27
def d29 := extendCheck d28
def d30 := extendCheck d29
def d31 := extendCheck d30
def d32 := extendCheck d31
def d33 := extendCheck d32
def d34 := extendCheck d33
def d35 := extendCheck d34
def d36 := extendCheck d35
def d37 := extendCheck d36
def d38 := extendCheck d37
def d39 := extendCheck d38
def d40 := extendCheck d39
def d41 := extendCheck d40
def d42 := extendCheck d41
def d43 := extendCheck d42
def d44 := extendCheck d43
def d45 := extendCheck d44
def d46 := extendCheck d45
def d47 := extendCheck d46
def d48 := extendCheck d47
def d49 := extendCheck d48
def d50 := extendCheck d49
def d51 := extendCheck d50
def d52 := extendCheck d51
def d53 := extendCheck d52
def d54 := extendCheck d53
def d55 := extendCheck d54
def d56 := extendCheck d55
def d57 := extendCheck d56
def d58 := extendCheck d57
def d59 := extendCheck d58
def d60 := extendCheck d59
def d61 := extendCheck d60
def d62 := extendCheck d61
def d63 := extendCheck d62
def d64 := extendCheck d63
def cert3 := certify (i:=3) d64
def e0 := beginCheck (XX 4) (SS 4) (DD 4) 4
def e1 := extendCheck e0
def e2 := extendCheck e1
def e3 := extendCheck e2
def e4 := extendCheck e3
def e5 := extendCheck e4
def e6 := extendCheck e5
def e7 := extendCheck e6
def e8 := extendCheck e7
def e9 := extendCheck e8
def e10 := extendCheck e9
def e11 := extendCheck e10
def e12 := extendCheck e11
def e13 := extendCheck e12
def e14 := extendCheck e13
def e15 := extendCheck e14
def e16 := extendCheck e15
def e17 := extendCheck e16
def e18 := extendCheck e17
def e19 := extendCheck e18
def e20 := extendCheck e19
def e21 := extendCheck e20
def e22 := extendCheck e21
def e23 := extendCheck e22
def e24 := extendCheck e23
def e25 := extendCheck e24
def e26 := extendCheck e25
def e27 := extendCheck e26
def e28 := extendCheck e27
def e29 := extendCheck e28
def e30 := extendCheck e29
def e31 := extendCheck e30
def e32 := extendCheck e31
def e33 := extendCheck e32
def e34 := extendCheck e33
def e35 := extendCheck e34
def e36 := extendCheck e35
def e37 := extendCheck e36
def e38 := extendCheck e37
def e39 := extendCheck e38
def e40 := extendCheck e39
def e41 := extendCheck e40
def e42 := extendCheck e41
def e43 := extendCheck e42
def e44 := extendCheck e43
def e45 := extendCheck e44
def e46 := extendCheck e45
def e47 := extendCheck e46
def e48 := extendCheck e47
def e49 := extendCheck e48
def e50 := extendCheck e49
def e51 := extendCheck e50
def e52 := extendCheck e51
def e53 := extendCheck e52
def e54 := extendCheck e53
def e55 := extendCheck e54
def e56 := extendCheck e55
def e57 := extendCheck e56
def e58 := extendCheck e57
def e59 := extendCheck e58
def e60 := extendCheck e59
def e61 := extendCheck e60
def e62 := extendCheck e61
def e63 := extendCheck e62
def e64 := extendCheck e63
def cert4 := certify (i:=4) e64
def f0 := beginCheck (XX 5) (SS 5) (DD 5) 5
def f1 := extendCheck f0
def f2 := extendCheck f1
def f3 := extendCheck f2
def f4 := extendCheck f3
def f5 := extendCheck f4
def f6 := extendCheck f5
def f7 := extendCheck f6
def f8 := extendCheck f7
def f9 := extendCheck f8
def f10 := extendCheck f9
def f11 := extendCheck f10
def f12 := extendCheck f11
def f13 := extendCheck f12
def f14 := extendCheck f13
def f15 := extendCheck f14
def f16 := extendCheck f15
def f17 := extendCheck f16
def f18 := extendCheck f17
def f19 := extendCheck f18
def f20 := extendCheck f19
def f21 := extendCheck f20
def f22 := extendCheck f21
def f23 := extendCheck f22
def f24 := extendCheck f23
def f25 := extendCheck f24
def f26 := extendCheck f25
def f27 := extendCheck f26
def f28 := extendCheck f27
def f29 := extendCheck f28
def f30 := extendCheck f29
def f31 := extendCheck f30
def f32 := extendCheck f31
def f33 := extendCheck f32
def f34 := extendCheck f33
def f35 := extendCheck f34
def f36 := extendCheck f35
def f37 := extendCheck f36
def f38 := extendCheck f37
def f39 := extendCheck f38
def f40 := extendCheck f39
def f41 := extendCheck f40
def f42 := extendCheck f41
def f43 := extendCheck f42
def f44 := extendCheck f43
def f45 := extendCheck f44
def f46 := extendCheck f45
def f47 := extendCheck f46
def f48 := extendCheck f47
def f49 := extendCheck f48
def f50 := extendCheck f49
def f51 := extendCheck f50
def f52 := extendCheck f51
def f53 := extendCheck f52
def f54 := extendCheck f53
def f55 := extendCheck f54
def f56 := extendCheck f55
def f57 := extendCheck f56
def f58 := extendCheck f57
def f59 := extendCheck f58
def f60 := extendCheck f59
def f61 := extendCheck f60
def f62 := extendCheck f61
def f63 := extendCheck f62
def f64 := extendCheck f63
def cert5 := certify (i:=5) f64
def g0 := beginCheck (XX 6) (SS 6) (DD 6) 6
def g1 := extendCheck g0
def g2 := extendCheck g1
def g3 := extendCheck g2
def g4 := extendCheck g3
def g5 := extendCheck g4
def g6 := extendCheck g5
def g7 := extendCheck g6
def g8 := extendCheck g7
def g9 := extendCheck g8
def g10 := extendCheck g9
def g11 := extendCheck g10
def g12 := extendCheck g11
def g13 := extendCheck g12
def g14 := extendCheck g13
def g15 := extendCheck g14
def g16 := extendCheck g15
def g17 := extendCheck g16
def g18 := extendCheck g17
def g19 := extendCheck g18
def g20 := extendCheck g19
def g21 := extendCheck g20
def g22 := extendCheck g21
def g23 := extendCheck g22
def g24 := extendCheck g23
def g25 := extendCheck g24
def g26 := extendCheck g25
def g27 := extendCheck g26
def g28 := extendCheck g27
def g29 := extendCheck g28
def g30 := extendCheck g29
def g31 := extendCheck g30
def g32 := extendCheck g31
def g33 := extendCheck g32
def g34 := extendCheck g33
def g35 := extendCheck g34
def g36 := extendCheck g35
def g37 := extendCheck g36
def g38 := extendCheck g37
def g39 := extendCheck g38
def g40 := extendCheck g39
def g41 := extendCheck g40
def g42 := extendCheck g41
def g43 := extendCheck g42
def g44 := extendCheck g43
def g45 := extendCheck g44
def g46 := extendCheck g45
def g47 := extendCheck g46
def g48 := extendCheck g47
def g49 := extendCheck g48
def g50 := extendCheck g49
def g51 := extendCheck g50
def g52 := extendCheck g51
def g53 := extendCheck g52
def g54 := extendCheck g53
def g55 := extendCheck g54
def g56 := extendCheck g55
def g57 := extendCheck g56
def g58 := extendCheck g57
def g59 := extendCheck g58
def g60 := extendCheck g59
def g61 := extendCheck g60
def g62 := extendCheck g61
def g63 := extendCheck g62
def g64 := extendCheck g63
def cert6 := certify (i:=6) g64
def h0 := beginCheck (XX 7) (SS 7) (DD 7) 7
def h1 := extendCheck h0
def h2 := extendCheck h1
def h3 := extendCheck h2
def h4 := extendCheck h3
def h5 := extendCheck h4
def h6 := extendCheck h5
def h7 := extendCheck h6
def h8 := extendCheck h7
def h9 := extendCheck h8
def h10 := extendCheck h9
def h11 := extendCheck h10
def h12 := extendCheck h11
def h13 := extendCheck h12
def h14 := extendCheck h13
def h15 := extendCheck h14
def h16 := extendCheck h15
def h17 := extendCheck h16
def h18 := extendCheck h17
def h19 := extendCheck h18
def h20 := extendCheck h19
def h21 := extendCheck h20
def h22 := extendCheck h21
def h23 := extendCheck h22
def h24 := extendCheck h23
def h25 := extendCheck h24
def h26 := extendCheck h25
def h27 := extendCheck h26
def h28 := extendCheck h27
def h29 := extendCheck h28
def h30 := extendCheck h29
def h31 := extendCheck h30
def h32 := extendCheck h31
def h33 := extendCheck h32
def h34 := extendCheck h33
def h35 := extendCheck h34
def h36 := extendCheck h35
def h37 := extendCheck h36
def h38 := extendCheck h37
def h39 := extendCheck h38
def h40 := extendCheck h39
def h41 := extendCheck h40
def h42 := extendCheck h41
def h43 := extendCheck h42
def h44 := extendCheck h43
def h45 := extendCheck h44
def h46 := extendCheck h45
def h47 := extendCheck h46
def h48 := extendCheck h47
def h49 := extendCheck h48
def h50 := extendCheck h49
def h51 := extendCheck h50
def h52 := extendCheck h51
def h53 := extendCheck h52
def h54 := extendCheck h53
def h55 := extendCheck h54
def h56 := extendCheck h55
def h57 := extendCheck h56
def h58 := extendCheck h57
def h59 := extendCheck h58
def h60 := extendCheck h59
def h61 := extendCheck h60
def h62 := extendCheck h61
def h63 := extendCheck h62
def h64 := extendCheck h63
def cert7 := certify (i:=7) h64
def i0 := beginCheck (XX 8) (SS 8) (DD 8) 8
def i1 := extendCheck i0
def i2 := extendCheck i1
def i3 := extendCheck i2
def i4 := extendCheck i3
def i5 := extendCheck i4
def i6 := extendCheck i5
def i7 := extendCheck i6
def i8 := extendCheck i7
def i9 := extendCheck i8
def i10 := extendCheck i9
def i11 := extendCheck i10
def i12 := extendCheck i11
def i13 := extendCheck i12
def i14 := extendCheck i13
def i15 := extendCheck i14
def i16 := extendCheck i15
def i17 := extendCheck i16
def i18 := extendCheck i17
def i19 := extendCheck i18
def i20 := extendCheck i19
def i21 := extendCheck i20
def i22 := extendCheck i21
def i23 := extendCheck i22
def i24 := extendCheck i23
def i25 := extendCheck i24
def i26 := extendCheck i25
def i27 := extendCheck i26
def i28 := extendCheck i27
def i29 := extendCheck i28
def i30 := extendCheck i29
def i31 := extendCheck i30
def i32 := extendCheck i31
def i33 := extendCheck i32
def i34 := extendCheck i33
def i35 := extendCheck i34
def i36 := extendCheck i35
def i37 := extendCheck i36
def i38 := extendCheck i37
def i39 := extendCheck i38
def i40 := extendCheck i39
def i41 := extendCheck i40
def i42 := extendCheck i41
def i43 := extendCheck i42
def i44 := extendCheck i43
def i45 := extendCheck i44
def i46 := extendCheck i45
def i47 := extendCheck i46
def i48 := extendCheck i47
def i49 := extendCheck i48
def i50 := extendCheck i49
def i51 := extendCheck i50
def i52 := extendCheck i51
def i53 := extendCheck i52
def i54 := extendCheck i53
def i55 := extendCheck i54
def i56 := extendCheck i55
def i57 := extendCheck i56
def i58 := extendCheck i57
def i59 := extendCheck i58
def i60 := extendCheck i59
def i61 := extendCheck i60
def i62 := extendCheck i61
def i63 := extendCheck i62
def i64 := extendCheck i63
def cert8 := certify (i:=8) i64
theorem scanned {i : ℕ} (hi : 7169 < i) (he : i ≤ 36000000) :
    OMA.S_oeis_a276517.c i ≠ 0 := by
  apply completed (x:=XX) (s:=SS) (d:=DD) (c':=CC) (by decide +kernel) _ hi he
  refine certified ?_ mass_check
  intro j hj
  interval_cases j
  · exact cert0.down
  · exact cert1.down
  · exact cert2.down
  · exact cert3.down
  · exact cert4.down
  · exact cert5.down
  · exact cert6.down
  · exact cert7.down
  · exact cert8.down
end A276517.Conv

theorem OMA.solution : type_of% @OMA.S_oeis_a276517.main := by
  intro n hn
  by_cases hu : n ≤ 36000000
  · exact A276517.Conv.scanned hn hu
  · exact A276517.Arc.tail_verified (by omega)
