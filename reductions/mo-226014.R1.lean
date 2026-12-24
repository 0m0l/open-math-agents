import OMAStatements.S_mo_226014

namespace CoshSumDecomposition

open Complex OMA.S_mo_226014
open Filter
open scoped Topology

private theorem exp_log_ratio_cpow {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (p : ℂ) :
    Complex.exp ((Real.log ((n : ℝ) / j) : ℂ) * p) =
      (n : ℂ) ^ p / (j : ℂ) ^ p := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hjR : 0 < (j : ℝ) := by exact_mod_cast hj
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hjC : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  rw [Real.log_div hnR.ne' hjR.ne', Complex.ofReal_sub, sub_mul, Complex.exp_sub,
    cpow_def_of_ne_zero hnC, cpow_def_of_ne_zero hjC]
  simp only [Complex.ofReal_log hnR.le, Complex.ofReal_log hjR.le, Complex.ofReal_natCast]

private theorem split_summand (z : ℂ) {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    (Real.sqrt ((n : ℝ) / j) : ℂ) *
      Complex.cosh (z * (Real.log ((n : ℝ) / j) : ℂ) - arcCoth (2 * z)) =
      (Complex.exp (-arcCoth (2 * z)) / 2) * ((n : ℂ) ^ (1 / 2 + z) / (j : ℂ) ^ (1 / 2 + z)) +
      (Complex.exp (arcCoth (2 * z)) / 2) * ((n : ℂ) ^ (1 / 2 - z) / (j : ℂ) ^ (1 / 2 - z)) := by
  let r : ℝ := (n : ℝ) / j
  let u : ℂ := Real.log r
  let c : ℂ := arcCoth (2 * z)
  have hr : 0 < r := div_pos (by exact_mod_cast hn) (by exact_mod_cast hj)
  have squareRoot : (Real.sqrt r : ℂ) = Complex.exp (u / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, Complex.ofReal_exp]
    congr 1
    simp [u, Complex.ofReal_mul, div_eq_mul_inv]
  change (Real.sqrt r : ℂ) * Complex.cosh (z * u - c) =
    (Complex.exp (-c) / 2) * ((n : ℂ) ^ (1 / 2 + z) / (j : ℂ) ^ (1 / 2 + z)) +
    (Complex.exp c / 2) * ((n : ℂ) ^ (1 / 2 - z) / (j : ℂ) ^ (1 / 2 - z))
  rw [← exp_log_ratio_cpow hn hj, ← exp_log_ratio_cpow hn hj]
  change _ = (Complex.exp (-c) / 2) * Complex.exp (u * (1 / 2 + z)) +
    (Complex.exp c / 2) * Complex.exp (u * (1 / 2 - z))
  have positive : Complex.exp (u / 2) * Complex.exp (z * u - c) =
      Complex.exp (-c) * Complex.exp (u * (1 / 2 + z)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have negative : Complex.exp (u / 2) * Complex.exp (-(z * u - c)) =
      Complex.exp c * Complex.exp (u * (1 / 2 - z)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [squareRoot, Complex.cosh, ← mul_div_assoc, mul_add, positive, negative]
  ring

/-- The finite hyperbolic-cosine sum is the sum of two scaled Dirichlet sums. -/
theorem coshSum_eq_two_power_sums (z : ℂ) (n : ℕ) :
    let s : ℂ := 1 / 2 + z
    let t : ℂ := 1 / 2 - z
    coshSum z n =
      (Complex.exp (-arcCoth (2 * z)) / 2) * (n : ℂ) ^ s *
        (∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ s)⁻¹) +
      (Complex.exp (arcCoth (2 * z)) / 2) * (n : ℂ) ^ t *
        (∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ t)⁻¹) := by
  dsimp only [coshSum]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨pos, le⟩ := Finset.mem_Icc.mp hj
  simpa only [div_eq_mul_inv, mul_assoc] using split_summand z (pos.trans le) pos

/-- The terms of order n cancel between the two scaled Dirichlet sums. -/
theorem linear_coefficients_cancel (z : ℂ) (hp : 2 * z ≠ 1) (hm : 2 * z ≠ -1) :
    let s : ℂ := 1 / 2 + z
    let t : ℂ := 1 / 2 - z
    let a : ℂ := Complex.exp (-arcCoth (2 * z)) / 2
    let b : ℂ := Complex.exp (arcCoth (2 * z)) / 2
    a / (1 - s) + b / (1 - t) = 0 := by
  dsimp only
  let c : ℂ := arcCoth (2 * z)
  have pos : 2 * z - 1 ≠ 0 := sub_ne_zero.mpr hp
  have neg : 2 * z + 1 ≠ 0 := by
    intro eq
    apply hm
    linear_combination eq
  have ratio : Complex.exp (2 * c) = (2 * z + 1) / (2 * z - 1) := by
    have twoC : 2 * c = Complex.log ((2 * z + 1) / (2 * z - 1)) := by
      dsimp [c, arcCoth]
      ring
    rw [twoC, Complex.exp_log (div_ne_zero neg pos)]
  have scale : Complex.exp c / 2 = (Complex.exp (-c) / 2) * ((2 * z + 1) / (2 * z - 1)) := by
    rw [← ratio, div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2
    ring
  change Complex.exp (-c) / 2 / (1 - (1 / 2 + z)) +
    Complex.exp c / 2 / (1 - (1 / 2 - z)) = 0
  have denLeft : 1 - (1 / 2 + z) = -((2 * z - 1) / 2) := by ring
  have denRight : 1 - (1 / 2 - z) = (2 * z + 1) / 2 := by ring
  rw [scale, denLeft, denRight]
  field_simp [pos, neg]
  ring

/-- The two-term asymptotic for complex power sums implies the remainder
limit for the exact hyperbolic-cosine sum. -/
theorem cosh_asymptotic_of_power_asymptotic
    (power_asymptotic : ∀ w : ℂ, -1 < w.re → w ≠ 1 → Tendsto (fun n : ℕ =>
      (n : ℂ) ^ w * (∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ w)⁻¹) -
        riemannZeta w * (n : ℂ) ^ w - (n : ℂ) / (1 - w) - 1 / 2) atTop (𝓝 0))
    (z : ℂ) (near : -1 / 2 ≤ z.re ∧ z.re ≤ 1 / 2)
    (hp : 2 * z ≠ 1) (hm : 2 * z ≠ -1) :
    let s : ℂ := 1 / 2 + z
    let t : ℂ := 1 / 2 - z
    let a : ℂ := Complex.exp (-arcCoth (2 * z)) / 2
    let b : ℂ := Complex.exp (arcCoth (2 * z)) / 2
    Tendsto (fun n : ℕ => coshSum z n -
      (a * riemannZeta s * (n : ℂ) ^ s + b * riemannZeta t * (n : ℂ) ^ t))
      atTop (𝓝 ((a + b) / 2)) := by
  dsimp only
  let s : ℂ := 1 / 2 + z
  let t : ℂ := 1 / 2 - z
  let a : ℂ := Complex.exp (-arcCoth (2 * z)) / 2
  let b : ℂ := Complex.exp (arcCoth (2 * z)) / 2
  have sNe : s ≠ 1 := by
    intro eq
    apply hp
    dsimp [s] at eq
    linear_combination 2 * eq
  have tNe : t ≠ 1 := by
    intro eq
    apply hm
    dsimp [t] at eq
    linear_combination -2 * eq
  let R (w : ℂ) (n : ℕ) :=
    (n : ℂ) ^ w * (∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ w)⁻¹) -
      riemannZeta w * (n : ℂ) ^ w - (n : ℂ) / (1 - w) - 1 / 2
  have sRe : s.re = 1 / 2 + z.re := by norm_num [s, div_re]
  have tRe : t.re = 1 / 2 - z.re := by norm_num [t, div_re]
  have left : Tendsto (R s) atTop (𝓝 0) := power_asymptotic s (by linarith [near.1]) sNe
  have right : Tendsto (R t) atTop (𝓝 0) := power_asymptotic t (by linarith [near.2]) tNe
  have limit : Tendsto (fun n => a * R s n + b * R t n + (a + b) / 2)
      atTop (𝓝 ((a + b) / 2)) := by
    simpa only [mul_zero, add_zero, zero_add] using
      ((left.const_mul a).add (right.const_mul b)).add_const ((a + b) / 2)
  change Tendsto (fun n : ℕ => coshSum z n -
    (a * riemannZeta s * (n : ℂ) ^ s + b * riemannZeta t * (n : ℂ) ^ t)) atTop (𝓝 ((a + b) / 2))
  apply limit.congr
  intro n
  have cancellation : a / (1 - s) + b / (1 - t) = 0 := linear_coefficients_cancel z hp hm
  have decomposition : coshSum z n =
      a * (n : ℂ) ^ s * (∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ s)⁻¹) +
      b * (n : ℂ) ^ t * (∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ t)⁻¹) := coshSum_eq_two_power_sums z n
  rw [decomposition]
  dsimp only [R]
  linear_combination -(n : ℂ) * cancellation

end CoshSumDecomposition

namespace CoshSumOutsideStrip

open Complex Filter OMA.S_mo_226014
open scoped Topology

private theorem dirichlet_partials {s : ℂ} (right : 1 < s.re) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ s)⁻¹) atTop (𝓝 (riemannZeta s)) := by
  have summable : Summable (fun j : ℕ => (1 : ℂ) / (j + 1 : ℂ) ^ s) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun j : ℕ => (1 : ℂ) / (j : ℂ) ^ s) 1).2
        (Complex.summable_one_div_nat_cpow.mpr right)
  have limit := summable.hasSum.tendsto_sum_nat
  rw [← zeta_eq_tsum_one_div_nat_add_one_cpow right] at limit
  apply limit.congr
  intro n
  have interval : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext j
    simp
  rw [interval, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [one_div, Nat.cast_add, Nat.cast_one, add_comm]

/-- For a nonpositive real exponent parameter, each term of the scaled
Dirichlet sum has norm at most one. -/
private theorem scaled_norm_le {t : ℂ} (left : t.re ≤ 0) {n : ℕ} (hn : 0 < n) :
    ‖(n : ℂ) ^ t * (∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ t)⁻¹)‖ ≤ (n : ℝ) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have sumBound :
      ‖∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ t)⁻¹‖ ≤ (n : ℝ) * (n : ℝ) ^ (-t.re) := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc 1 n, ‖((j : ℂ) ^ t)⁻¹‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 n, (n : ℝ) ^ (-t.re) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hj, hjn⟩ := Finset.mem_Icc.mp hj
        have hjR : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
        rw [← Complex.cpow_neg, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hjR,
          Complex.neg_re]
        exact Real.rpow_le_rpow hjR.le (by exact_mod_cast hjn) (neg_nonneg.mpr left)
      _ = _ := by simp
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnR]
  calc
    _ ≤ (n : ℝ) ^ t.re * ((n : ℝ) * (n : ℝ) ^ (-t.re)) :=
      mul_le_mul_of_nonneg_left sumBound (Real.rpow_nonneg hnR.le _)
    _ = (n : ℝ) * ((n : ℝ) ^ t.re * (n : ℝ) ^ (-t.re)) := by ring
    _ = (n : ℝ) := by rw [← Real.rpow_add hnR, add_neg_cancel, Real.rpow_zero, mul_one]

private theorem normalized_smaller_term {s t : ℂ} (right : 1 < s.re) (left : t.re ≤ 0) :
    Tendsto (fun n : ℕ => (n : ℂ) ^ (-s) *
      ((n : ℂ) ^ t * (∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ t)⁻¹))) atTop (𝓝 0) := by
  have limit : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - s.re)) atTop (𝓝 0) := by
    rw [← neg_sub]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr right)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero_norm' ?_ limit
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [norm_mul]
  have inverseNorm : ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnR, Complex.neg_re]
  rw [inverseNorm]
  calc
    _ ≤ (n : ℝ) ^ (-s.re) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (scaled_norm_le left hn) (Real.rpow_nonneg hnR.le _)
    _ = (n : ℝ) ^ (1 - s.re) := by
      nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnR, sub_eq_add_neg, add_comm]

private theorem normalized_sum {F : ℕ → ℂ} {a b s t : ℂ} (right : 1 < s.re) (left : t.re ≤ 0)
    (formula : ∀ n : ℕ, F n =
      a * (n : ℂ) ^ s * (∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ s)⁻¹) +
      b * (n : ℂ) ^ t * (∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ t)⁻¹)) :
    Tendsto (fun n : ℕ => (n : ℂ) ^ (-s) * F n) atTop (𝓝 (a * riemannZeta s)) := by
  have limit := ((dirichlet_partials right).const_mul a).add
    ((normalized_smaller_term right left).const_mul b)
  simp only [mul_zero, add_zero] at limit
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have nonzero : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have cancels : (n : ℂ) ^ (-s) * (n : ℂ) ^ s = 1 := by
    rw [← cpow_add _ _ nonzero, neg_add_cancel, cpow_zero]
  let S := ∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ s)⁻¹
  let T := ∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ t)⁻¹
  change a * S + b * ((n : ℂ) ^ (-s) * ((n : ℂ) ^ t * T)) = (n : ℂ) ^ (-s) * F n
  rw [formula n]
  change _ = (n : ℂ) ^ (-s) * (a * (n : ℂ) ^ s * S + b * (n : ℂ) ^ t * T)
  calc
    _ = a * ((n : ℂ) ^ (-s) * (n : ℂ) ^ s) * S +
        b * ((n : ℂ) ^ (-s) * ((n : ℂ) ^ t * T)) := by rw [cancels, mul_one]
    _ = _ := by ring

private theorem no_limit_of_normalized {F : ℕ → ℂ} {a s : ℂ}
    (right : 1 < s.re) (nonzero : a ≠ 0)
    (limit : Tendsto (fun n : ℕ => (n : ℂ) ^ (-s) * F n) atTop (𝓝 (a * riemannZeta s))) :
    ¬ ∃ L : ℂ, Tendsto F atTop (𝓝 L) := by
  rintro ⟨L, convergent⟩
  have decay : Tendsto (fun n : ℕ => (n : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have bound := (tendsto_rpow_neg_atTop (show 0 < s.re by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply bound.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn),
      Complex.neg_re]
    rfl
  have vanishes : Tendsto (fun n : ℕ => (n : ℂ) ^ (-s) * F n) atTop (𝓝 0) := by
    simpa only [zero_mul] using decay.mul convergent
  exact (mul_ne_zero nonzero (riemannZeta_ne_zero_of_one_lt_re right))
    (tendsto_nhds_unique limit vanishes)

/-- When one exponent is right of the line Re(s) = 1, the convergent
Dirichlet series supplies a nonzero leading term without analytic continuation. -/
theorem cosh_no_limit_outside (z : ℂ) (outside : z.re < -1 / 2 ∨ 1 / 2 < z.re) :
    ¬ ∃ L : ℂ, Tendsto (coshSum z) atTop (𝓝 L) := by
  let s : ℂ := 1 / 2 + z
  let t : ℂ := 1 / 2 - z
  let a : ℂ := Complex.exp (-arcCoth (2 * z)) / 2
  let b : ℂ := Complex.exp (arcCoth (2 * z)) / 2
  have sRe : s.re = 1 / 2 + z.re := by norm_num [s, div_re]
  have tRe : t.re = 1 / 2 - z.re := by norm_num [t, div_re]
  have ha : a ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) (by norm_num)
  have hb : b ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) (by norm_num)
  have decomposition (n : ℕ) : coshSum z n =
      a * (n : ℂ) ^ s * (∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ s)⁻¹) +
      b * (n : ℂ) ^ t * (∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ t)⁻¹) :=
    CoshSumDecomposition.coshSum_eq_two_power_sums z n
  rcases outside with h | h
  · have right : 1 < t.re := by linarith
    have left : s.re ≤ 0 := by linarith
    exact no_limit_of_normalized right hb (normalized_sum right left (fun n => by
      rw [decomposition n, add_comm]))
  · have right : 1 < s.re := by linarith
    have left : t.re ≤ 0 := by linarith
    exact no_limit_of_normalized right ha (normalized_sum right left decomposition)

end CoshSumOutsideStrip



namespace OMA.R_mo_226014_R1

open Complex Filter OMA.S_mo_226014
open scoped Topology

/-- The two-term asymptotic for complex generalized harmonic sums on the
half-plane where the first trapezoidal remainder is summable. -/
def H1 : Prop :=
  ∀ w : ℂ, -1 < w.re → w ≠ 1 → Tendsto (fun n : ℕ =>
    (n : ℂ) ^ w * (∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ w)⁻¹) -
      riemannZeta w * (n : ℂ) ^ w - (n : ℂ) / (1 - w) - 1 / 2) atTop (𝓝 0)

/-- Zeta has no zero in the right half of the open critical strip. -/
def H2 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0

theorem strip_of_riemannHypothesis (h : RiemannHypothesis) : H2 := by
  intro s right upper zero
  have neOne : s ≠ 1 := by
    intro eq
    norm_num [eq] at upper
  have nontrivial : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have hRe := congrArg Complex.re hn
    simp at hRe
    linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith [h s zero nontrivial neOne]

private theorem nonzero_of_strip (h : H2) {s : ℂ} (right : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  rcases lt_or_ge s.re 1 with inside | outside
  · exact h s right inside
  · exact riemannZeta_ne_zero_of_one_le_re outside

private theorem tendsto_nat_cpow_zero {s : ℂ} (negative : s.re < 0) :
    Tendsto (fun n : ℕ => (n : ℂ) ^ s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have powers := (tendsto_rpow_neg_atTop (neg_pos.mpr negative)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [neg_neg] at powers
  apply powers.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
  rfl

/-- A convergent sum of two different powers with a positive dominant real
exponent must have zero dominant coefficient. -/
private theorem dominant_coefficient_eq_zero {A B s t L : ℂ}
    (positive : 0 < s.re) (smaller : t.re < s.re)
    (converges : Tendsto (fun n : ℕ => A * (n : ℂ) ^ s + B * (n : ℂ) ^ t) atTop (𝓝 L)) :
    A = 0 := by
  have negS : (-s).re < 0 := by simpa only [Complex.neg_re, neg_lt_zero] using positive
  have negDiff : (t - s).re < 0 := by simpa only [Complex.sub_re, sub_neg] using smaller
  have vanishes : Tendsto
      (fun n : ℕ => (n : ℂ) ^ (-s) * (A * (n : ℂ) ^ s + B * (n : ℂ) ^ t))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_nat_cpow_zero negS).mul converges
  have dominant : Tendsto
      (fun n : ℕ => (n : ℂ) ^ (-s) * (A * (n : ℂ) ^ s + B * (n : ℂ) ^ t))
      atTop (𝓝 A) := by
    have limit : Tendsto (fun n : ℕ => A + B * (n : ℂ) ^ (t - s)) atTop (𝓝 A) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := A)).add ((tendsto_nat_cpow_zero negDiff).const_mul B)
    apply limit.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have nonzero : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have cancels : (n : ℂ) ^ (-s) * (n : ℂ) ^ s = 1 := by
      rw [← cpow_add _ _ nonzero, neg_add_cancel, cpow_zero]
    have other : (n : ℂ) ^ (-s) * (n : ℂ) ^ t = (n : ℂ) ^ (t - s) := by
      rw [← cpow_add _ _ nonzero, sub_eq_add_neg, add_comm]
    calc
      A + B * (n : ℂ) ^ (t - s) =
          A * ((n : ℂ) ^ (-s) * (n : ℂ) ^ s) + B * ((n : ℂ) ^ (-s) * (n : ℂ) ^ t) := by
        rw [cancels, other, mul_one]
      _ = _ := by ring
  exact tendsto_nhds_unique dominant vanishes

theorem main : H1 → H2 → type_of% @OMA.S_mo_226014.main := by
  intro expansion nonvanishing z hnz hplus hminus
  by_cases outside : z.re < -1 / 2 ∨ 1 / 2 < z.re
  · exact CoshSumOutsideStrip.cosh_no_limit_outside z outside
  have near : -1 / 2 ≤ z.re ∧ z.re ≤ 1 / 2 := by simpa only [not_or, not_lt] using outside
  rintro ⟨L, converges⟩
  let s : ℂ := 1 / 2 + z
  let t : ℂ := 1 / 2 - z
  let a : ℂ := Complex.exp (-arcCoth (2 * z)) / 2
  let b : ℂ := Complex.exp (arcCoth (2 * z)) / 2
  let A : ℂ := a * riemannZeta s
  let B : ℂ := b * riemannZeta t
  let model (n : ℕ) := A * (n : ℂ) ^ s + B * (n : ℂ) ^ t
  have remaining : Tendsto (fun n => coshSum z n - model n) atTop
      (𝓝 ((a + b) / 2)) :=
    CoshSumDecomposition.cosh_asymptotic_of_power_asymptotic expansion z near hplus hminus
  have modelConverges : Tendsto model atTop (𝓝 (L - (a + b) / 2)) := by
    simpa only [sub_sub_cancel] using converges.sub remaining
  have sRe : s.re = 1 / 2 + z.re := by norm_num [s, div_re]
  have tRe : t.re = 1 / 2 - z.re := by norm_num [t, div_re]
  rcases lt_or_gt_of_ne hnz with negative | positive
  · have right : 1 / 2 < t.re := by linarith [tRe]
    have swapped : Tendsto (fun n : ℕ => B * (n : ℂ) ^ t + A * (n : ℂ) ^ s) atTop
        (𝓝 (L - (a + b) / 2)) := by
      simpa only [model, add_comm] using modelConverges
    have hz : B = 0 := dominant_coefficient_eq_zero (by linarith) (by linarith) swapped
    exact (mul_ne_zero (div_ne_zero (Complex.exp_ne_zero _) (by norm_num)) (nonzero_of_strip nonvanishing right)) hz
  · have right : 1 / 2 < s.re := by linarith [sRe]
    have hz : A = 0 := dominant_coefficient_eq_zero (by linarith) (by linarith) modelConverges
    exact (mul_ne_zero (div_ne_zero (Complex.exp_ne_zero _) (by norm_num)) (nonzero_of_strip nonvanishing right)) hz

/-- Under the asymptotic formula, a zero to the right of the critical line
gives an admissible parameter for which the finite sums converge. -/
theorem strip_of_nonconvergence (expansion : H1)
    (nonconverges : type_of% @OMA.S_mo_226014.main) : H2 := by
  intro s right upper zero
  have neOne : s ≠ 1 := by
    intro eq
    norm_num [eq] at upper
  let z : ℂ := s - 1 / 2
  have zRe : z.re = s.re - 1 / 2 := by norm_num [z, div_re]
  have nz : z.re ≠ 0 := by linarith
  have near : -1 / 2 ≤ z.re ∧ z.re ≤ 1 / 2 := by constructor <;> linarith
  have plus : 2 * z ≠ 1 := by
    intro eq
    apply neOne
    dsimp [z] at eq
    linear_combination eq / 2
  have minus : 2 * z ≠ -1 := by
    intro eq
    have atZero : s = 0 := by
      dsimp [z] at eq
      linear_combination eq / 2
    norm_num [atZero] at right
  have excludes (n : ℕ) : s ≠ -(n : ℂ) := by
    intro eq
    have eqRe := congrArg Complex.re eq
    simp at eqRe
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have reflected : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_one_sub excludes neOne, zero, mul_zero]
  have leftArg : 1 / 2 + z = s := by dsimp [z]; ring
  have rightArg : 1 / 2 - z = 1 - s := by dsimp [z]; ring
  apply nonconverges z nz plus minus
  let a : ℂ := Complex.exp (-arcCoth (2 * z)) / 2
  let b : ℂ := Complex.exp (arcCoth (2 * z)) / 2
  have limit : Tendsto (fun n : ℕ => coshSum z n -
      (a * riemannZeta (1 / 2 + z) * (n : ℂ) ^ (1 / 2 + z) +
        b * riemannZeta (1 / 2 - z) * (n : ℂ) ^ (1 / 2 - z)))
      atTop (𝓝 ((a + b) / 2)) :=
    CoshSumDecomposition.cosh_asymptotic_of_power_asymptotic expansion z near plus minus
  exact ⟨(a + b) / 2, by
    simpa only [leftArg, rightArg, zero, reflected, mul_zero, zero_mul, add_zero, sub_zero] using limit⟩

end OMA.R_mo_226014_R1
