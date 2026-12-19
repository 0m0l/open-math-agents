import OMAStatements.S_mo_242403
import Mathlib

open MeasureTheory Set Filter
open scoped BigOperators Topology Interval

namespace R242403

open OMA.S_mo_242403

/-! Generic certification of a series of integrals. -/

lemma cert (a b M q value : ℝ) (term : ℕ → ℝ) (F : ℝ → ℝ) (T : ℕ → ℝ → ℝ) (hab : a ≤ b)
    (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hval : value = ∫ x in a..b, F x)
    (hFi : IntervalIntegrable F volume a b)
    (hTi : ∀ n, IntervalIntegrable (T n) volume a b)
    (hterm : ∀ n, term n = ∫ x in a..b, T n x)
    (hTb : ∀ n, ∀ x ∈ Icc a b, |T n x| ≤ M * q ^ n)
    (hR : ∀ N : ℕ, ∀ x ∈ Icc a b, |F x - ∑ n ∈ Finset.range N, T n x| ≤ M * q ^ N / (1 - q)) :
    CertifiedSeries a b M q value term := by
  have hq' : 0 < 1 - q := by linarith
  have hpart : ∀ N : ℕ, value - ∑ n ∈ Finset.range N, term n =
      ∫ x in a..b, (F x - ∑ n ∈ Finset.range N, T n x) := by
    intro N
    have hsumi : IntervalIntegrable (fun x => ∑ n ∈ Finset.range N, T n x) volume a b := by
      have := IntervalIntegrable.sum (Finset.range N) (fun n _ => hTi n)
      rw [Finset.sum_fn] at this
      exact this
    rw [intervalIntegral.integral_sub hFi hsumi, intervalIntegral.integral_finset_sum
      (fun n _ => hTi n), hval]
    simp only [hterm]
  have hbound : ∀ N : ℕ, |value - ∑ n ∈ Finset.range N, term n| ≤ (b - a) * M * q ^ N / (1 - q) := by
    intro N
    rw [hpart N]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := M * q ^ N / (1 - q)) (f := fun x => F x - ∑ n ∈ Finset.range N, T n x)
      (fun x hx => by
        rw [Set.uIoc_of_le hab] at hx
        simpa [Real.norm_eq_abs] using hR N x ⟨hx.1.le, hx.2⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at this
    calc _ ≤ M * q ^ N / (1 - q) * (b - a) := this
      _ = _ := by ring
  have htb : ∀ n, |term n| ≤ (b - a) * M * q ^ n := by
    intro n
    rw [hterm n]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := M * q ^ n) (f := T n)
      (fun x hx => by
        rw [Set.uIoc_of_le hab] at hx
        simpa [Real.norm_eq_abs] using hTb n x ⟨hx.1.le, hx.2⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at this
    calc _ ≤ M * q ^ n * (b - a) := this
      _ = _ := by ring
  have hsum : Summable term := by
    refine Summable.of_norm_bounded (g := fun n => (b - a) * M * q ^ n) ?_ (fun n => by
      simpa [Real.norm_eq_abs] using htb n)
    exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  refine ⟨(hsum.hasSum_iff_tendsto_nat).2 ?_, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ => (b - a) * M * q ^ N / (1 - q)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul ((b - a) * M)
    simpa [mul_zero, zero_div] using this.div_const (1 - q)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hlim
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact hbound N

lemma geomRem (A ρ : ℝ) (N : ℕ) (hρ : ρ ≠ 1) :
    A / (1 - ρ) - ∑ n ∈ Finset.range N, A * ρ ^ n = A * ρ ^ N / (1 - ρ) := by
  rw [← Finset.mul_sum, geom_sum_eq hρ]
  have h1 : (1 - ρ) ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  have h2 : (ρ - 1) ≠ 0 := sub_ne_zero.2 hρ
  field_simp
  ring

lemma geomBound (A ρ M q : ℝ) (N : ℕ) (hA : |A| ≤ M) (hρ : |ρ| ≤ q) (hq : q < 1) :
    |A * ρ ^ N / (1 - ρ)| ≤ M * q ^ N / (1 - q) := by
  have h1 : 1 - q ≤ |1 - ρ| := by
    have := abs_sub_abs_le_abs_sub 1 ρ
    rw [abs_one] at this
    linarith
  have hq' : 0 < 1 - q := by linarith
  rw [abs_div, abs_mul, abs_pow]
  apply div_le_div₀ (mul_nonneg ((abs_nonneg A).trans hA) (pow_nonneg ((abs_nonneg ρ).trans hρ) N))
    (mul_le_mul hA (pow_le_pow_left₀ (abs_nonneg _) hρ N) (by positivity)
      ((abs_nonneg A).trans hA)) hq' h1

lemma rho_ne (ρ q : ℝ) (hρ : |ρ| ≤ q) (hq : q < 1) : ρ ≠ 1 := by
  intro h; rw [h, abs_one] at hρ; linarith

/-! Part 1. -/

lemma low_pt (c l β x : ℝ) (n : ℕ) :
    Real.exp (l * x) / 2 * ((1 + ratio c β x) / 2) ^ n =
      (∑ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) * c ^ j) *
        (x ^ j * Real.exp ((l + β * j) * x))) / 2 ^ (n + 1) := by
  rw [div_pow, add_comm 1 (ratio c β x), add_pow]
  simp only [one_pow, mul_one, ratio]
  rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
  have : Real.exp ((l + β * j) * x) = Real.exp (l * x) * Real.exp (j * (β * x)) := by
    rw [← Real.exp_add]; ring_nf
  rw [this, pow_succ]
  ring

lemma moment_nat (l : ℝ) (j : ℕ) (a b : ℝ) :
    moment l (j : ℤ) a b = ∫ x in a..b, x ^ j * Real.exp (l * x) := by
  simp [moment, zpow_natCast]

lemma part1 (a b : ℝ) (hab : a ≤ b) (c l β M q : ℝ) (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hMb : ∀ x ∈ Icc a b, |Real.exp (l * x) / 2| ≤ M)
    (hqb : ∀ x ∈ Icc a b, |(1 + ratio c β x) / 2| ≤ q) :
    CertifiedSeries a b M q (∫ x in a..b, quotient c l β x) (lowTerm c l β a b) := by
  have hden : ∀ x ∈ Icc a b, 1 - ratio c β x ≠ 0 := by
    intro x hx h
    have := hqb x hx
    rw [show (1 + ratio c β x) / 2 = 1 by linarith [sub_eq_zero.1 h], abs_one] at this
    linarith
  have hcont_r : Continuous (ratio c β) := by unfold ratio; fun_prop
  refine cert a b M q _ _ (quotient c l β)
    (fun n x => Real.exp (l * x) / 2 * ((1 + ratio c β x) / 2) ^ n) hab hM hq0 hq1 rfl ?_ ?_ ?_ ?_ ?_
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    unfold quotient
    exact ContinuousOn.div (by fun_prop) (by fun_prop) hden
  · intro n
    apply Continuous.intervalIntegrable
    fun_prop
  · intro n
    simp only [low_pt]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_finset_sum (fun j _ => by
      apply Continuous.intervalIntegrable; fun_prop)]
    simp only [intervalIntegral.integral_const_mul, lowTerm, moment_nat]
    all_goals push_cast
    all_goals rfl
  · intro n x hx
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hMb x hx) (pow_le_pow_left₀ (abs_nonneg _) (hqb x hx) n)
      (by positivity) hM
  · intro N x hx
    have hρ := rho_ne _ q (hqb x hx) hq1
    have e : quotient c l β x = Real.exp (l * x) / 2 / (1 - (1 + ratio c β x) / 2) := by
      unfold quotient
      rw [div_div]
      congr 1
      ring
    rw [e, geomRem _ _ N hρ]
    exact geomBound _ _ M q N (hMb x hx) (hqb x hx) hq1

end R242403

namespace R242403

open OMA.S_mo_242403

lemma high_pt (c l β x : ℝ) (n : ℕ) (hc : c ≠ 0) (hx : x ≠ 0) :
    -Real.exp (l * x) / ratio c β x * (ratio c β x)⁻¹ ^ n =
      -c⁻¹ ^ (n + 1) * (x ^ (-((n : ℤ) + 1)) * Real.exp ((l - β * (n + 1)) * x)) := by
  unfold ratio
  have he : Real.exp ((l - β * (n + 1)) * x) = Real.exp (l * x) * (Real.exp (β * x))⁻¹ ^ (n + 1) := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [he, zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hE : Real.exp (β * x) ≠ 0 := (Real.exp_pos _).ne'
  simp only [inv_pow, mul_pow]
  field_simp
  ring

lemma part2 (a b : ℝ) (hab : a ≤ b) (c l β M q : ℝ) (hc : c ≠ 0) (hx0 : ∀ x ∈ Icc a b, x ≠ 0)
    (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hMb : ∀ x ∈ Icc a b, |-Real.exp (l * x) / ratio c β x| ≤ M)
    (hqb : ∀ x ∈ Icc a b, |(ratio c β x)⁻¹| ≤ q) :
    CertifiedSeries a b M q (∫ x in a..b, quotient c l β x) (highTerm c l β a b) := by
  have hr0 : ∀ x ∈ Icc a b, ratio c β x ≠ 0 := by
    intro x hx
    unfold ratio
    exact mul_ne_zero (mul_ne_zero hc (hx0 x hx)) (Real.exp_pos _).ne'
  have hr1 : ∀ x ∈ Icc a b, 1 - ratio c β x ≠ 0 := by
    intro x hx h
    have := hqb x hx
    rw [← sub_eq_zero.1 h] at this
    simp at this
    linarith
  have hcont_r : Continuous (ratio c β) := by unfold ratio; fun_prop
  refine cert a b M q _ _ (quotient c l β)
    (fun n x => -Real.exp (l * x) / ratio c β x * (ratio c β x)⁻¹ ^ n) hab hM hq0 hq1 rfl ?_ ?_ ?_ ?_ ?_
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    unfold quotient
    exact ContinuousOn.div (by fun_prop) (by fun_prop) hr1
  · intro n
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact ((continuous_neg.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.div
      hcont_r.continuousOn hr0).mul ((hcont_r.continuousOn.inv₀ hr0).pow n)
  · intro n
    unfold highTerm moment
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    simp only
    rw [high_pt c l β x n hc (hx0 x hx)]
    all_goals push_cast
    all_goals ring_nf
  · intro n x hx
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hMb x hx) (pow_le_pow_left₀ (abs_nonneg _) (hqb x hx) n)
      (by positivity) hM
  · intro N x hx
    have hρ := rho_ne _ q (hqb x hx) hq1
    have e : quotient c l β x = -Real.exp (l * x) / ratio c β x / (1 - (ratio c β x)⁻¹) := by
      unfold quotient
      have h0 := hr0 x hx
      have h1 := hr1 x hx
      have h2 : ratio c β x - 1 ≠ 0 := by
        intro h; apply h1; linarith
      field_simp
      ring
    rw [e, geomRem _ _ N hρ]
    exact geomBound _ _ M q N (hMb x hx) (hqb x hx) hq1

lemma part3 (r : ℝ) (hr : r ≠ 1) : |(1 + r) / 2| < 1 ∨ (r ≠ 0 ∧ |r⁻¹| < 1) := by
  by_cases h : |r| ≤ 1
  · left
    rw [abs_le] at h
    have : r < 1 := lt_of_le_of_ne h.2 hr
    rw [abs_lt]; constructor <;> linarith
  · right
    push Not at h
    have h0 : r ≠ 0 := by intro h0; rw [h0, abs_zero] at h; linarith
    refine ⟨h0, ?_⟩
    rw [abs_inv]
    exact inv_lt_one_of_one_lt₀ h

lemma part6 (x : ℝ) (hx : 0 < x) : |(1 - 4 * x) / 2| < 1 ∨ |-1 / (4 * x)| < 1 := by
  by_cases h : x < 3 / 4
  · left; rw [abs_lt]; constructor <;> linarith
  · right
    push Not at h
    rw [neg_div, abs_neg, abs_of_pos (by positivity), div_lt_one (by positivity)]
    linarith

lemma part7 (x : ℝ) : 1 / (Real.exp x - x) = quotient 1 (-1) (-1) x ∧
    1 / (x * Real.exp x - 1) = -quotient 1 0 1 x := by
  constructor
  · unfold quotient ratio
    have hE : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have hx : Real.exp x - x ≠ 0 := by
      have := Real.add_one_le_exp x; intro h; linarith
    have he : Real.exp (-1 * x) = (Real.exp x)⁻¹ := by rw [neg_one_mul, Real.exp_neg]
    rw [he]
    have hd : 1 - 1 * x * (Real.exp x)⁻¹ ≠ 0 := by
      intro h; apply hx
      field_simp at h
      linarith
    field_simp
  · unfold quotient ratio
    simp only [zero_mul, Real.exp_zero, one_mul]
    rw [← neg_sub, div_neg, ← neg_div]
    all_goals ring_nf

lemma part11 (a b : ℝ) (k : ℕ) : moment 0 k a b = (b ^ (k + 1) - a ^ (k + 1)) / (k + 1) := by
  simp [moment, zpow_natCast, integral_pow]

lemma part12 (a b l : ℝ) (hl : l ≠ 0) :
    moment l 0 a b = (Real.exp (l * b) - Real.exp (l * a)) / l := by
  simp only [moment, zpow_zero, one_mul]
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hl, integral_exp, smul_eq_mul]
  field_simp

lemma part13 (a b : ℝ) (hab : a ≤ b) (h : ∀ x ∈ Icc a b, x ≠ 0) :
    moment 0 (-1) a b = Real.log (b / a) := by
  simp only [moment, zpow_neg_one, zero_mul, Real.exp_zero, mul_one]
  apply integral_inv
  rw [uIcc_of_le hab]
  exact fun h0 => h 0 h0 rfl

lemma part14 (a b l : ℝ) (hab : a ≤ b) (hl : l ≠ 0) (hx0 : ∀ x ∈ Icc a b, x ≠ 0) :
    moment l (-1) a b = eiDifference (l * a) (l * b) := by
  unfold eiDifference moment
  simp only [zpow_neg_one, one_mul]
  have hne : ∀ x ∈ (fun x => l * x) '' uIcc a b, x ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact mul_ne_zero hl (hx0 x (by rwa [uIcc_of_le hab] at hx))
  have h := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b) (f := fun x => l * x)
    (f' := fun _ => l) (g := fun u => u⁻¹ * Real.exp u)
    (fun x _ => by simpa using (hasDerivAt_id x).const_mul l)
    continuousOn_const
    ((continuousOn_inv₀.mono (fun y hy => hne y hy)).mul (by fun_prop))
  rw [show (∫ x in a..b, x⁻¹ * Real.exp (l * x)) =
      ∫ x in a..b, ((fun u => u⁻¹ * Real.exp u) ∘ fun x => l * x) x * l from ?_, h]
  apply intervalIntegral.integral_congr
  intro x hx
  simp only [Function.comp_apply, mul_inv]
  have hxne : x ≠ 0 := hx0 x (by rwa [uIcc_of_le hab] at hx)
  field_simp

lemma part10 (a b : ℝ) (hab : a ≤ b) (l : ℝ) (k : ℤ) (h : 1 ≤ k ∨ ∀ x ∈ Icc a b, x ≠ 0) :
    (k : ℝ) * moment l (k - 1) a b + l * moment l k a b =
      b ^ k * Real.exp (l * b) - a ^ k * Real.exp (l * a) := by
  have hc : ∀ x ∈ uIcc a b, x ≠ 0 ∨ 0 ≤ k := by
    intro x hx
    rcases h with h | h
    · right; omega
    · left; rw [uIcc_of_le hab] at hx; exact h x hx
  have hc1 : ∀ x ∈ uIcc a b, x ≠ 0 ∨ 0 ≤ k - 1 := by
    intro x hx
    rcases h with h | h
    · right; omega
    · left; rw [uIcc_of_le hab] at hx; exact h x hx
  have i1 : IntervalIntegrable (fun x => x ^ (k - 1) * Real.exp (l * x)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact ((continuousAt_zpow₀ x (k - 1) (hc1 x hx)).mul (by fun_prop)).continuousWithinAt
  have i2 : IntervalIntegrable (fun x => x ^ k * Real.exp (l * x)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact ((continuousAt_zpow₀ x k (hc x hx)).mul (by fun_prop)).continuousWithinAt
  unfold moment
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _)]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x ^ k * Real.exp (l * x))
  · intro x hx
    have h1 := hasDerivAt_zpow k x (hc x hx)
    have h2 : HasDerivAt (fun y => Real.exp (l * y)) (Real.exp (l * x) * l) x := by
      have := ((hasDerivAt_id x).const_mul l).exp
      simpa using this
    exact (h1.mul h2).congr_deriv (by ring)
  · exact (i1.const_mul _).add (i2.const_mul _)

end R242403

namespace R242403

open OMA.S_mo_242403

lemma part8 (a b : ℝ) (hab : a ≤ b) (h : ∀ t ∈ Icc a b, Real.exp t + t ≠ 0) :
    (∫ x in Real.exp a..Real.exp b, 1 / (x + Real.log x)) =
      ∫ t in a..b, quotient (-1) 0 (-1) t := by
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b) (f := Real.exp)
    (f' := Real.exp) (g := fun x => 1 / (x + Real.log x))
    (fun t _ => Real.hasDerivAt_exp t) Real.continuous_exp.continuousOn
    (by
      rintro _ ⟨t, ht, rfl⟩
      rw [uIcc_of_le hab] at ht
      have hpos : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      have hne : Real.exp t + Real.log (Real.exp t) ≠ 0 := by rw [Real.log_exp]; exact h t ht
      apply ContinuousAt.continuousWithinAt
      simp only [one_div]
      exact (continuousAt_id.add (Real.continuousAt_log hpos)).inv₀ hne)
  rw [← hsub]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  simp only [Function.comp_apply, Real.log_exp, quotient, ratio]
  have hE : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have h0 : Real.exp t + t ≠ 0 := h t ht
  have he : Real.exp (-1 * t) = (Real.exp t)⁻¹ := by rw [neg_one_mul, Real.exp_neg]
  rw [he, zero_mul, Real.exp_zero,
    show (1:ℝ) - -1 * t * (Real.exp t)⁻¹ = (Real.exp t + t) / Real.exp t from by
      field_simp; ring,
    one_div_div, one_div_mul_eq_div]

lemma part9 (a b : ℝ) (hab : a ≤ b) (ha : 0 < a)
    (h : ∀ t ∈ Icc (logChange a) (logChange b), t ≠ 1) :
    (∫ x in a..b, 1 / (Real.log x + Real.log (x + 1))) =
      ∫ t in logChange a..logChange b, logarithmKernel t := by
  have hmono : ∀ x ∈ uIcc a b, logChange x ∈ Icc (logChange a) (logChange b) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    unfold logChange
    constructor <;> nlinarith [hx.1, hx.2]
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b) (f := logChange)
    (f' := fun x => 2 * x + 1) (g := logarithmKernel)
    (fun x _ => by
      have := ((hasDerivAt_id x).mul ((hasDerivAt_id x).add_const (1:ℝ)))
      exact this.congr_deriv (by simp only [id]; ring))
    (by fun_prop)
    (by
      rintro _ ⟨x, hx, rfl⟩
      have hxpos : 0 < x := by rw [uIcc_of_le hab] at hx; linarith [hx.1]
      have hm := hmono x hx
      have h1 : logChange x ≠ 1 := h _ hm
      have hp : 0 < logChange x := by unfold logChange; positivity
      apply ContinuousAt.continuousWithinAt
      unfold logarithmKernel
      have hs : 0 < Real.sqrt (1 + 4 * logChange x) := Real.sqrt_pos.2 (by linarith)
      have hl : Real.log (logChange x) ≠ 0 := by
        intro hl
        rcases Real.log_eq_zero.1 hl with h' | h' | h'
        · linarith
        · exact h1 h'
        · linarith
      simp only [one_div]
      exact ((Real.continuous_sqrt.continuousAt.comp (by fun_prop)).mul
        (Real.continuousAt_log hp.ne')).inv₀ (mul_ne_zero hs.ne' hl))
  rw [← hsub]
  apply intervalIntegral.integral_congr
  intro x hx
  have hxpos : 0 < x := by rw [uIcc_of_le hab] at hx; linarith [hx.1]
  simp only [Function.comp_apply, logarithmKernel, logChange]
  have hsq : Real.sqrt (1 + 4 * (x * (x + 1))) = 2 * x + 1 := by
    rw [show 1 + 4 * (x * (x + 1)) = (2 * x + 1) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq, Real.log_mul hxpos.ne' (by linarith)]
  have h2 : 2 * x + 1 ≠ 0 := by linarith
  by_cases hL : Real.log x + Real.log (x + 1) = 0
  · rw [hL]; simp
  · field_simp

end R242403

namespace R242403

open OMA.S_mo_242403

lemma mc_rec (n : ℕ) : ((n:ℝ)+1) * Ring.multichoose (1/2:ℝ) (n+1) =
    (1/2 + n) * Ring.multichoose (1/2:ℝ) n := by
  have e1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1/2:ℝ) (n+1)
  have e2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1/2:ℝ) n
  rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
    Polynomial.smeval_X, pow_one, Polynomial.smeval_natCast, ← e2, Nat.factorial_succ] at e1
  push_cast [nsmul_eq_mul, pow_zero] at e1
  apply mul_left_cancel₀ (show (n.factorial:ℝ) ≠ 0 by positivity)
  linear_combination e1

lemma mc_bound (n : ℕ) : 0 ≤ Ring.multichoose (1/2:ℝ) n ∧ Ring.multichoose (1/2:ℝ) n ≤ 1 := by
  induction n with
  | zero => norm_num [Ring.multichoose_zero_right']
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    have hr := mc_rec k
    have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
    constructor
    · nlinarith [hr, h0]
    · nlinarith [hr, h0, h1]

lemma memb (y : ℝ) (hy : |y| < 1) : y ∈ EMetric.ball (0:ℝ) 1 := by
  have : edist y (0:ℝ) < 1 := by
    rw [edist_dist, Real.dist_eq, sub_zero,
      show (1:ENNReal) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm,
      ENNReal.ofReal_lt_ofReal_iff one_pos]
    exact hy
  exact this

lemma mc_hasSum (y : ℝ) (hy : |y| < 1) :
    HasSum (fun n => Ring.multichoose (1/2:ℝ) n * y ^ n) (1 / (1 - y) ^ (1/2:ℝ)) := by
  have h := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1/2:ℝ)
  have hmem : y ∈ EMetric.ball (0:ℝ) 1 := memb y hy
  have H := h.hasSum hmem
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, smul_eq_mul] at H
  have e : (fun n => Ring.multichoose (1/2:ℝ) n * y ^ n) =
      (fun n : ℕ => Ring.choose (1/2 + (n:ℝ) - 1) n * y ^ n) := by
    funext n; rw [Ring.multichoose_eq]
  rw [e]; exact H

lemma mc_tail (y q : ℝ) (hq : |y| ≤ q) (hq1 : q < 1) (N : ℕ) :
    |1 / (1 - y) ^ (1/2:ℝ) - ∑ n ∈ Finset.range N, Ring.multichoose (1/2:ℝ) n * y ^ n|
      ≤ q ^ N / (1 - q) := by
  have hya : |y| < 1 := lt_of_le_of_lt hq hq1
  have hq0 : 0 ≤ q := le_trans (abs_nonneg y) hq
  have hs := mc_hasSum y hya
  have hsum : Summable (fun n => Ring.multichoose (1/2:ℝ) n * y ^ n) := hs.summable
  have hsplit := hsum.sum_add_tsum_nat_add N
  rw [hs.tsum_eq] at hsplit
  have hdiff : 1 / (1 - y) ^ (1/2:ℝ) - ∑ n ∈ Finset.range N,
      Ring.multichoose (1/2:ℝ) n * y ^ n =
        ∑' k, Ring.multichoose (1/2:ℝ) (k+N) * y ^ (k+N) := by linarith [hsplit]
  rw [hdiff]
  have hsummable_tail : Summable (fun k => Ring.multichoose (1/2:ℝ) (k+N) * y ^ (k+N)) :=
    (summable_nat_add_iff N).2 hsum
  have hgsum : Summable (fun k : ℕ => q ^ N * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have htb : ∀ k, |Ring.multichoose (1/2:ℝ) (k+N) * y ^ (k+N)| ≤ q ^ N * q ^ k := by
    intro k
    rw [abs_mul, abs_pow, abs_of_nonneg (mc_bound (k+N)).1, pow_add]
    calc Ring.multichoose (1/2:ℝ) (k+N) * (|y| ^ k * |y| ^ N)
        ≤ 1 * (q ^ k * q ^ N) :=
          mul_le_mul (mc_bound (k+N)).2
            (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hq k)
              (pow_le_pow_left₀ (abs_nonneg _) hq N) (by positivity) (by positivity))
            (by positivity) (by norm_num)
      _ = q ^ N * q ^ k := by ring
  have hnorm : Summable (fun k => ‖Ring.multichoose (1/2:ℝ) (k+N) * y ^ (k+N)‖) := by
    simpa [Real.norm_eq_abs] using hsummable_tail.abs
  calc |∑' k, Ring.multichoose (1/2:ℝ) (k+N) * y ^ (k+N)|
      = ‖∑' k, Ring.multichoose (1/2:ℝ) (k+N) * y ^ (k+N)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖Ring.multichoose (1/2:ℝ) (k+N) * y ^ (k+N)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k, q ^ N * q ^ k := by
        refine hnorm.tsum_le_tsum (fun k => ?_) hgsum
        rw [Real.norm_eq_abs]; exact htb k
    _ = q ^ N / (1 - q) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

end R242403

namespace R242403

open OMA.S_mo_242403

lemma eid_eq (s a b : ℝ) (hab : a ≤ b) (ha : 0 < a) (hx1 : ∀ x ∈ Icc a b, x ≠ 1) :
    exponentialIntegralDifference s a b =
      ∫ x in a..b, (Real.log x)⁻¹ * Real.exp (s * Real.log x) * x⁻¹ := by
  unfold exponentialIntegralDifference moment
  simp only [zpow_neg_one]
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b) (f := Real.log)
    (f' := fun x => x⁻¹) (g := fun t => t⁻¹ * Real.exp (s * t))
    (fun x hx => by
      rw [uIcc_of_le hab] at hx
      exact Real.hasDerivAt_log (show (0:ℝ) < x by linarith [hx.1]).ne')
    (by
      apply ContinuousOn.inv₀ continuousOn_id
      intro x hx; rw [uIcc_of_le hab] at hx
      exact (show (0:ℝ) < x by linarith [hx.1]).ne')
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [uIcc_of_le hab] at hx
      have hx0 : (0:ℝ) < x := by linarith [hx.1]
      have hlne : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx0 (hx1 x hx)
      have hc : ContinuousAt (fun t : ℝ => t⁻¹ * Real.exp (s * t)) (Real.log x) := by
        fun_prop (disch := exact hlne)
      exact hc.continuousWithinAt)
  rw [← hsub]
  apply intervalIntegral.integral_congr
  intro x hx
  simp only [Function.comp_apply]

lemma eid_pow (j : ℕ) (a b : ℝ) (hab : a ≤ b) (ha : 0 < a) (hx1 : ∀ x ∈ Icc a b, x ≠ 1) :
    exponentialIntegralDifference ((j : ℝ) + 1) a b =
      ∫ x in a..b, (Real.log x)⁻¹ * x ^ j := by
  rw [eid_eq _ a b hab ha hx1]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  have hx0 : (0:ℝ) < x := by linarith [hx.1]
  have he : Real.exp (((j:ℝ)+1) * Real.log x) = x ^ (j+1) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hx0,
      show ((j:ℝ)+1) = ((j+1:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]
  simp only
  rw [he, pow_succ, mul_assoc, mul_inv_cancel_right₀ hx0.ne']

lemma cert2 (a b M q value : ℝ) (term : ℕ → ℝ) (F A y : ℝ → ℝ) (T : ℕ → ℝ → ℝ) (hab : a ≤ b)
    (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hval : value = ∫ x in a..b, F x)
    (hFi : IntervalIntegrable F volume a b)
    (hTi : ∀ n, IntervalIntegrable (T n) volume a b)
    (hterm : ∀ n, term n = ∫ x in a..b, T n x)
    (hA : ∀ x ∈ Icc a b, |A x| ≤ M) (hy : ∀ x ∈ Icc a b, |y x| ≤ q)
    (hF : ∀ x ∈ Icc a b, F x = A x * (1 / (1 - y x) ^ (1/2:ℝ)))
    (hT : ∀ n, ∀ x ∈ Icc a b, T n x = A x * (Ring.multichoose (1/2:ℝ) n * y x ^ n)) :
    CertifiedSeries a b M q value term := by
  refine cert a b M q value term F T hab hM hq0 hq1 hval hFi hTi hterm ?_ ?_
  · intro n x hx
    rw [hT n x hx, abs_mul, abs_mul, abs_pow, abs_of_nonneg (mc_bound n).1]
    have h1 : Ring.multichoose (1/2:ℝ) n * |y x| ^ n ≤ q ^ n := by
      calc Ring.multichoose (1/2:ℝ) n * |y x| ^ n ≤ 1 * q ^ n :=
            mul_le_mul (mc_bound n).2 (pow_le_pow_left₀ (abs_nonneg _) (hy x hx) n)
              (by positivity) (by norm_num)
        _ = q ^ n := one_mul _
    exact mul_le_mul (hA x hx) h1 (mul_nonneg (mc_bound n).1 (by positivity)) hM
  · intro N x hx
    rw [hF x hx, Finset.sum_congr rfl (fun n _ => hT n x hx), ← Finset.mul_sum, ← mul_sub,
      abs_mul]
    have := mc_tail (y x) q (hy x hx) hq1 N
    calc |A x| * |1 / (1 - y x) ^ (1/2:ℝ) - ∑ n ∈ Finset.range N,
          Ring.multichoose (1/2:ℝ) n * y x ^ n| ≤ M * (q ^ N / (1 - q)) :=
          mul_le_mul (hA x hx) this (abs_nonneg _) hM
      _ = M * q ^ N / (1 - q) := by ring

lemma logpos (a b : ℝ) (ha : 0 < a) : ∀ x ∈ Icc a b, 0 < x := fun x hx => by linarith [hx.1]

lemma lognz (a b : ℝ) (ha : 0 < a) (hx1 : ∀ x ∈ Icc a b, x ≠ 1) :
    ∀ x ∈ Icc a b, Real.log x ≠ 0 := fun x hx =>
  Real.log_ne_zero_of_pos_of_ne_one (logpos a b ha x hx) (hx1 x hx)

lemma logcont (a b : ℝ) (ha : 0 < a) : ContinuousOn Real.log (Icc a b) :=
  Real.continuousOn_log.mono (fun x hx => Set.mem_compl_singleton_iff.2 (logpos a b ha x hx).ne')

lemma kernel_int (a b : ℝ) (hab : a ≤ b) (ha : 0 < a) (hx1 : ∀ x ∈ Icc a b, x ≠ 1) :
    IntervalIntegrable logarithmKernel volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  unfold logarithmKernel
  apply ContinuousOn.div continuousOn_const
  · exact (by fun_prop : Continuous fun x : ℝ => Real.sqrt (1 + 4 * x)).continuousOn.mul
      (logcont a b ha)
  · intro x hx
    have hx0 := logpos a b ha x hx
    exact mul_ne_zero (Real.sqrt_pos.2 (by linarith)).ne' (lognz a b ha hx1 x hx)

lemma part4 (a b : ℝ) (hab : a ≤ b) (M q : ℝ) (ha : 0 < a) (hM : 0 ≤ M) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hx1 : ∀ x ∈ Icc a b, x ≠ 1)
    (hMb : ∀ x ∈ Icc a b, |1 / (Real.sqrt 2 * Real.log x)| ≤ M)
    (hqb : ∀ x ∈ Icc a b, |(1 - 4 * x) / 2| ≤ q) :
    CertifiedSeries a b M q (∫ x in a..b, logarithmKernel x) (logLowTerm a b) := by
  have hcl : ContinuousOn (fun x => (Real.log x)⁻¹) (Icc a b) :=
    (logcont a b ha).inv₀ (lognz a b ha hx1)
  have hint : ∀ j : ℕ, IntervalIntegrable (fun x => (Real.log x)⁻¹ * x ^ j) volume a b := by
    intro j
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hcl.mul (continuousOn_pow j)
  refine cert2 a b M q _ _ logarithmKernel (fun x => 1 / (Real.sqrt 2 * Real.log x))
    (fun x => (1 - 4 * x) / 2)
    (fun n x => (binomialHalf n / (Real.sqrt 2 * 2 ^ n)) *
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (-4:ℝ) ^ j * ((Real.log x)⁻¹ * x ^ j))
    hab hM hq0 hq1 rfl (kernel_int a b hab ha hx1) ?_ ?_ hMb hqb ?_ ?_
  · intro n
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    apply ContinuousOn.mul continuousOn_const
    apply continuousOn_finset_sum
    intro j _
    exact continuousOn_const.mul (hcl.mul (continuousOn_pow j))
  · intro n
    unfold logLowTerm
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum
      (fun j _ => (hint j).const_mul _)]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [intervalIntegral.integral_const_mul, eid_pow j a b hab ha hx1]
  · intro x hx
    have hx0 := logpos a b ha x hx
    have hl := lognz a b ha hx1 x hx
    unfold logarithmKernel
    rw [← Real.sqrt_eq_rpow, show 1 - (1 - 4 * x) / 2 = (1 + 4 * x) / 2 by ring,
      Real.sqrt_div (by linarith) 2]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have h3 : Real.sqrt (1 + 4 * x) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    field_simp
  · intro n x hx
    have hl := lognz a b ha hx1 x hx
    have hbin : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (-4:ℝ) ^ j *
        ((Real.log x)⁻¹ * x ^ j) = (Real.log x)⁻¹ * (1 - 4 * x) ^ n := by
      rw [show (1 - 4 * x) = (-4 * x) + 1 by ring, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [one_pow, mul_pow]
      ring
    rw [hbin, div_pow]
    unfold binomialHalf
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp

lemma part5 (a b : ℝ) (hab : a ≤ b) (M q : ℝ) (ha : 0 < a) (hM : 0 ≤ M) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hx1 : ∀ x ∈ Icc a b, x ≠ 1)
    (hMb : ∀ x ∈ Icc a b, |1 / (2 * Real.sqrt x * Real.log x)| ≤ M)
    (hqb : ∀ x ∈ Icc a b, |-1 / (4 * x)| ≤ q) :
    CertifiedSeries a b M q (∫ x in a..b, logarithmKernel x) (logHighTerm a b) := by
  have hcl : ContinuousOn (fun x => (Real.log x)⁻¹) (Icc a b) :=
    (logcont a b ha).inv₀ (lognz a b ha hx1)
  refine cert2 a b M q _ _ logarithmKernel (fun x => 1 / (2 * Real.sqrt x * Real.log x))
    (fun x => -1 / (4 * x))
    (fun n x => binomialHalf n * (-(1/4):ℝ) ^ n / 2 *
      ((Real.log x)⁻¹ * Real.exp ((1/2 - n) * Real.log x) * x⁻¹))
    hab hM hq0 hq1 rfl (kernel_int a b hab ha hx1) ?_ ?_ hMb hqb ?_ ?_
  · intro n
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    apply ContinuousOn.mul continuousOn_const
    refine (hcl.mul ?_).mul ?_
    · exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (logcont a b ha))
    · exact continuousOn_id.inv₀ (fun x hx => (logpos a b ha x hx).ne')
  · intro n
    unfold logHighTerm
    rw [intervalIntegral.integral_const_mul, eid_eq _ a b hab ha hx1]
  · intro x hx
    have hx0 := logpos a b ha x hx
    have hl := lognz a b ha hx1 x hx
    unfold logarithmKernel
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [← Real.sqrt_eq_rpow, show 1 - -1 / (4 * x) = (1 + 4 * x) / (4 * x) by field_simp; ring,
      Real.sqrt_div (by linarith) (4 * x), Real.sqrt_mul (by norm_num) x, h4]
    have h2 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx0).ne'
    have h3 : Real.sqrt (1 + 4 * x) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    field_simp
  · intro n x hx
    have hx0 := logpos a b ha x hx
    have hl := lognz a b ha hx1 x hx
    have he : Real.exp ((1/2 - n) * Real.log x) = Real.sqrt x / x ^ n := by
      rw [mul_comm, ← Real.rpow_def_of_pos hx0, Real.rpow_sub hx0, Real.rpow_natCast,
        ← Real.sqrt_eq_rpow]
    have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have h2 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx0).ne'
    rw [he, show -1 / (4 * x) = (-(1/4):ℝ) * x⁻¹ by field_simp, mul_pow, inv_pow]
    unfold binomialHalf
    field_simp
    have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    first
      | (simp only [hs2]; done)
      | (simp only [hs2]; ring1)
      | (linear_combination (Ring.multichoose (1/2:ℝ) n) * hs2)
      | (linear_combination (-(Ring.multichoose (1/2:ℝ) n)) * hs2)

end R242403

open MeasureTheory Set Filter in
theorem OMA.solution : type_of% @OMA.S_mo_242403.main := by
  intro a b hab
  refine ⟨fun c l β M q hM hq0 hq1 hMb hqb => R242403.part1 a b hab c l β M q hM hq0 hq1 hMb hqb,
    fun c l β M q hc hx0 hM hq0 hq1 hMb hqb =>
      R242403.part2 a b hab c l β M q hc hx0 hM hq0 hq1 hMb hqb,
    fun r hr => R242403.part3 r hr,
    fun M q ha hM hq0 hq1 hx1 hMb hqb => R242403.part4 a b hab M q ha hM hq0 hq1 hx1 hMb hqb,
    fun M q ha hM hq0 hq1 hx1 hMb hqb => R242403.part5 a b hab M q ha hM hq0 hq1 hx1 hMb hqb,
    fun x hx => R242403.part6 x hx,
    fun x => R242403.part7 x,
    fun h => R242403.part8 a b hab h,
    fun ha h => R242403.part9 a b hab ha h,
    fun l k h => R242403.part10 a b hab l k h,
    fun k => R242403.part11 a b k,
    fun l hl => R242403.part12 a b l hl,
    fun h => R242403.part13 a b hab h,
    fun l hl h => R242403.part14 a b l hab hl h⟩
