import OMAStatements.S_mse_3241568

namespace OMA.P_mse_3241568

open Filter BigOperators Topology
open OMA.S_mse_3241568

/-! Shortening by @bdharris26 of #289938, based on @Volkopat's proof in #48086.
Keep the polynomial identity and final rescaling. Use Taylor's theorem once,
then induct on partial products with a polynomial in place of the tail. -/

private noncomputable def sincPoly (t : ℝ) : ℝ :=
  1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040 + t ^ 8 / 362880

private noncomputable def approx (t : ℝ) : ℝ :=
  1 - 2 / 9 * t ^ 2 + 38 / 2025 * t ^ 4 - 2332 / 2679075 * t ^ 6 + 265618 / 10247461875 * t ^ 8

-- The degree-ten Taylor polynomial of sin is t times the degree-eight sinc polynomial.
private lemma sinc_error (t : ℝ) (ht : 0 < t) :
    |sinc t - sincPoly t| ≤ t ^ 10 / 39916800 := by
  have within (k : ℕ) : iteratedDerivWithin k Real.sin (Set.uIcc 0 t) 0 =
      iteratedDeriv k Real.sin 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht.ne)
      Real.contDiff_sin.contDiffAt Set.left_mem_uIcc
  have poly : taylorWithinEval Real.sin 10 (Set.uIcc 0 t) 0 t = t * sincPoly t := by
    rw [taylor_within_apply]
    simp_rw [within]
    norm_num [Finset.sum_range_succ, Nat.factorial, sincPoly, smul_eq_mul,
      iteratedDeriv_succ, Real.deriv_sin, Real.deriv_cos]
    ring
  obtain ⟨y, -, rem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 10) ht.ne Real.contDiff_sin.contDiffOn
  rw [poly, sub_zero] at rem
  have he : sinc t - sincPoly t = iteratedDeriv 11 Real.sin y * t ^ 10 / 39916800 := by
    rw [sinc, if_neg ht.ne', div_sub' ht.ne', rem]
    norm_num [Nat.factorial]
    field_simp
  rw [he, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 39916800),
    abs_of_pos (by positivity : 0 < t ^ 10)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity)
    (Real.abs_iteratedDeriv_sin_le_one _ _)) (by positivity)

private lemma polynomial_error (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |approx t - sincPoly t * approx (t / 2)| ≤ t ^ 10 := by
  have hid : approx t - sincPoly t * approx (t / 2) =
      t ^ 10 * (1015271 / 1967512680000 - 3732019 / 550903550400000 * t ^ 2 +
        47573 / 826355325600000 * t ^ 4 - 132809 / 475980667545600000 * t ^ 6) := by
    unfold approx sincPoly; ring
  rw [hid, abs_mul, abs_of_nonneg (pow_nonneg ht0 10)]
  have h2 : t ^ 2 ≤ 1 := by nlinarith
  have h4 : t ^ 4 ≤ 1 := by nlinarith
  have h6 : t ^ 6 ≤ 1 := by nlinarith
  have h20 : 0 ≤ t ^ 2 := by positivity
  have h40 : 0 ≤ t ^ 4 := by positivity
  have h60 : 0 ≤ t ^ 6 := by positivity
  have hcoef : |1015271 / 1967512680000 - 3732019 / 550903550400000 * t ^ 2 +
      47573 / 826355325600000 * t ^ 4 - 132809 / 475980667545600000 * t ^ 6| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  calc t ^ 10 * |1015271 / 1967512680000 - 3732019 / 550903550400000 * t ^ 2 +
        47573 / 826355325600000 * t ^ 4 - 132809 / 475980667545600000 * t ^ 6|
      ≤ t ^ 10 * 1 := mul_le_mul_of_nonneg_left hcoef (pow_nonneg ht0 10)
    _ = t ^ 10 := mul_one _

private lemma approx_bound (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |approx t| ≤ 2 := by
  unfold approx
  have h2 : t ^ 2 ≤ 1 := by nlinarith
  have h4 : t ^ 4 ≤ 1 := by nlinarith
  have h6 : t ^ 6 ≤ 1 := by nlinarith
  have h8 : t ^ 8 ≤ 1 := by nlinarith
  have h20 : 0 ≤ t ^ 2 := by positivity
  have h40 : 0 ≤ t ^ 4 := by positivity
  have h60 : 0 ≤ t ^ 6 := by positivity
  have h80 : 0 ≤ t ^ 8 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

private lemma one_step (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |approx t - sinc t * approx (t / 2)| ≤ 2 * t ^ 10 := by
  have hsplit : approx t - sinc t * approx (t / 2) =
      (approx t - sincPoly t * approx (t / 2)) - (sinc t - sincPoly t) * approx (t / 2) := by ring
  rw [hsplit]
  have h1 := polynomial_error t (le_of_lt ht0) ht1
  have h2 := sinc_error t ht0
  have h3 := approx_bound (t / 2) (by linarith) (by linarith)
  have htri : |(approx t - sincPoly t * approx (t / 2)) - (sinc t - sincPoly t) * approx (t / 2)| ≤
      |approx t - sincPoly t * approx (t / 2)| + |sinc t - sincPoly t| * |approx (t / 2)| := by
    calc |(approx t - sincPoly t * approx (t / 2)) - (sinc t - sincPoly t) * approx (t / 2)|
        ≤ |approx t - sincPoly t * approx (t / 2)| + |(sinc t - sincPoly t) * approx (t / 2)| := abs_sub _ _
      _ = |approx t - sincPoly t * approx (t / 2)| + |sinc t - sincPoly t| * |approx (t / 2)| := by rw [abs_mul]
  have hmul : |sinc t - sincPoly t| * |approx (t / 2)| ≤ (t ^ 10 / 39916800) * 2 :=
    mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
  have ht10 : 0 ≤ t ^ 10 := by positivity
  linarith

private noncomputable def dyadicProduct (t : ℝ) : ℝ :=
  ∏' k : ℕ, sinc (t / (2 : ℝ) ^ k)

-- Replace the tail after N factors by the proposed polynomial.
-- The previous error is evaluated at half the argument and contracts by 2^10.
private lemma finite_error (N : ℕ) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    |(∏ k ∈ Finset.range N, sinc (t / 2 ^ k)) * approx (t / 2 ^ N) - approx t| ≤
      4 * t ^ 10 := by
  induction N generalizing t with
  | zero => simp; positivity
  | succ N ih =>
    have hs : |sinc t| ≤ 1 := by
      rw [sinc, if_neg ht.ne', abs_div, div_le_one (abs_pos.mpr ht.ne')]
      exact Real.abs_sin_le_abs
    have step (k : ℕ) : t / 2 ^ (k+1) = t / 2 / 2 ^ k := by
      rw [pow_succ', div_div]
    rw [Finset.prod_range_succ']
    simp_rw [step, pow_zero, div_one]
    rw [mul_comm _ (sinc t), mul_assoc]
    refine (abs_sub_le _ (sinc t * approx (t/2)) _).trans ?_
    rw [← mul_sub, abs_mul, abs_sub_comm (sinc t * approx (t/2))]
    have hi := ih (t/2) (by positivity) (by linarith)
    exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hs).trans hi)
      (one_step t ht ht1)).trans (by linarith [show 0 ≤ t^10 by positivity])

private lemma product_error (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    |dyadicProduct t - approx t| ≤ 4 * t ^ 10 := by
  have small (x : ℝ) (hx : 0 < x) : |sinc x - 1| ≤ x ^ 2 / 6 := by
    rw [sinc, if_neg hx.ne', div_sub_one hx.ne', abs_div, abs_of_pos hx,
      abs_sub_comm, div_le_iff₀ hx]
    simpa [abs_of_pos hx, pow_succ, div_mul_eq_mul_div] using Real.abs_sub_sin_le x
  have hp : Multipliable (fun k : ℕ => sinc (t / 2 ^ k)) := by
    have h : Summable (fun k : ℕ => sinc (t / 2 ^ k) - 1) := by
      have hg : Summable (fun k : ℕ => (t / 2 ^ k) ^ 2 / 6) := by
        have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
          (by norm_num)).mul_left (t^2/6)
        refine hs.congr fun k => ?_
        rw [div_pow t, ← pow_mul, mul_comm k, pow_mul, one_div_pow]
        norm_num
        ring
      exact hg.of_norm_bounded fun k => by rw [Real.norm_eq_abs]; exact small _ (by positivity)
    simpa using Real.multipliable_one_add_of_summable h
  have ht_zero : Tendsto (fun N : ℕ => t / (2 : ℝ) ^ N) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv, one_div_pow] using h2.const_mul t
  have hlim : Tendsto (fun N : ℕ => approx (t / 2 ^ N)) atTop (𝓝 1) := by
    have hc : Continuous approx := by unfold approx; fun_prop
    simpa [Function.comp_def, show approx 0 = 1 by norm_num [approx]] using (hc.tendsto 0).comp ht_zero
  have limit := ((hp.hasProd.tendsto_prod_nat.mul hlim).sub_const (approx t)).abs
  rw [mul_one] at limit
  exact le_of_tendsto' limit fun N => finite_error N t ht ht1

end OMA.P_mse_3241568

theorem OMA.solution : type_of% @OMA.S_mse_3241568.main := by
  open Filter OMA.S_mse_3241568 OMA.P_mse_3241568 in
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * Real.pi ^ 10, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
  let t : ℝ := Real.pi / (2 : ℝ) ^ n
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      norm_num at this
      exact this
    rw [div_le_one (by positivity)]
    linarith
  have hprod : (∏' k : ℕ, OMA.S_mse_3241568.sinc ((2 : ℝ) ^ (-(n + k : ℤ)) * Real.pi)) =
      OMA.P_mse_3241568.dyadicProduct t := by
    unfold OMA.P_mse_3241568.dyadicProduct
    congr 1
    ext k
    congr 1
    have h1 : (2 : ℝ) ^ (-(n + k : ℤ)) = ((2 : ℝ) ^ (n + k))⁻¹ := by
      rw [zpow_neg, ← Nat.cast_add, zpow_natCast]
    rw [h1, pow_add]
    simp only [t]
    ring
  have hpow : ∀ m : ℕ, (4 : ℝ) ^ (-((m * n : ℕ) : ℤ)) = (1 / (2 : ℝ) ^ n) ^ (2 * m) := by
    intro m
    rw [zpow_neg, zpow_natCast, one_div_pow, one_div, ← pow_mul]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, ← pow_mul]
    congr 2
    ring
  have htpow : ∀ m : ℕ, t ^ (2 * m) = Real.pi ^ (2 * m) * (4 : ℝ) ^ (-((m * n : ℕ) : ℤ)) := by
    intro m
    rw [hpow m]
    simp only [t]
    rw [div_pow, one_div_pow, div_eq_mul_inv, one_div]
  have hP4 : OMA.P_mse_3241568.approx t =
      1 - (2 * Real.pi ^ 2 / 9) * (4 : ℝ) ^ (-(n : ℤ)) +
        (38 * Real.pi ^ 4 / 2025) * (4 : ℝ) ^ (-(2 * n : ℤ)) -
        (2332 * Real.pi ^ 6 / 2679075) * (4 : ℝ) ^ (-(3 * n : ℤ)) +
        (265618 * Real.pi ^ 8 / 10247461875) * (4 : ℝ) ^ (-(4 * n : ℤ)) := by
    unfold OMA.P_mse_3241568.approx
    have h2 := htpow 1
    have h4 := htpow 2
    have h6 := htpow 3
    have h8 := htpow 4
    simp only [one_mul, Nat.cast_mul, Nat.cast_ofNat] at h2 h4 h6 h8
    rw [h2, h4, h6, h8]
    ring
  rw [hprod, ← hP4, Real.norm_eq_abs, Real.norm_eq_abs]
  have h5 := htpow 5
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h5
  have h4pos : 0 < (4 : ℝ) ^ (-(5 * n : ℤ)) := zpow_pos (by norm_num) _
  rw [abs_of_pos h4pos]
  have hbound := OMA.P_mse_3241568.product_error t ht0 ht1
  have hrhs : 4 * t ^ 10 = 4 * Real.pi ^ 10 * (4 : ℝ) ^ (-(5 * n : ℤ)) := by
    rw [h5]; ring
  linarith
