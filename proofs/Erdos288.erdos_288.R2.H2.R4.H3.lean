import OMAReductions.R_Erdos288_erdos_288_R2_H2_R4
import Mathlib

/-!
# Proof of Erdos288.erdos_288.R2.H2.R4.H3

We establish the upper bound `b ≤ 10 ^ 12` for all solutions in residual `H3` of
`Erdos288.erdos_288.R2.H2.R4`.

1. Using the telescoping bound `1 / x < log x - log (x - 1)` on both harmonic blocks,
   `b < 2 * a` and `d < 2 * c` force `n = 1` and `exp 1 < (b / (a - 1)) * (d / (c - 1))`,
   which yields `4 * c ≤ 3 * d` for `b > 10 ^ 12`.
2. Using Chebyshev's elementary factorial identity on `T n = ∑_{m=1}^n log m` with multipliers
   `(1, 1/30; -1/2, -1/3, -1/5)`, we obtain `A * n - 8 * log (n + 1) ≤ ψ n` and
   `ψ n ≤ (6 / 5) * A * n + 16 * (log (n + 2)) ^ 2 + 900`, where
   `A = (1 / 2) * log 2 + (1 / 3) * log 3 + (1 / 5) * log 5 - (1 / 30) * log 30`.
3. Combining these with Mathlib's `Chebyshev.psi_sub_theta_le` yields `θ d - θ c > 0` for
   `c > 10 ^ 12` and `4 * c ≤ 3 * d`, producing a prime `p ∈ (c, d]`, which contradicts
   the upper-half prime-power exclusion hypothesis together with `d < 2 * c`.
-/

namespace OMA.Erdos288R4H3

open scoped ArithmeticFunction.vonMangoldt

private noncomputable def T (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, Real.log (m : ℝ)

private noncomputable def U (n : ℕ) : ℝ :=
  T n + T (n / 30) - T (n / 2) - T (n / 3) - T (n / 5)

private noncomputable def F (x : ℝ) : ℝ :=
  x * Real.log x - x

private noncomputable def chebA : ℝ :=
  (1 / 2 : ℝ) * Real.log 2 + (1 / 3 : ℝ) * Real.log 3 +
    (1 / 5 : ℝ) * Real.log 5 - (1 / 30 : ℝ) * Real.log 30

private lemma card_filter_dvd_Icc (n d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 n).filter (d ∣ ·)).card = n / d := by
  have hset : (Finset.Icc 1 n).filter (d ∣ ·) = (Finset.Icc 1 (n / d)).image (d * ·) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmn⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk
        push Not at hk
        have hk0 : k = 0 := by omega
        subst hk0
        omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hmn)
    · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨k, rfl⟩⟩
      · nlinarith
      · have := (Nat.le_div_iff_mul_le (by omega)).mp hkn
        linarith
  rw [hset, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0))]
  simp

private lemma T_eq_sum_div (n : ℕ) :
    T n = ∑ d ∈ Finset.Icc 1 n, ((n / d : ℕ) : ℝ) * Λ d := by
  unfold T
  have h1 : ∀ m ∈ Finset.Icc 1 n,
      Real.log (m : ℝ) = ∑ d ∈ Finset.Icc 1 n, if d ∣ m then Λ d else 0 := by
    intro m hm
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    constructor
    · rintro ⟨hdm, hm0⟩
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm (by omega)
      have hdle : d ≤ m := Nat.le_of_dvd (by omega) hdm
      exact ⟨⟨hdpos, le_trans hdle hmn⟩, hdm⟩
    · rintro ⟨_, hdm⟩
      exact ⟨hdm, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_filter_dvd_Icc n d (Finset.mem_Icc.mp hd).1]

private lemma T_eq_sum_div_of_le {m n : ℕ} (hmn : m ≤ n) :
    T m = ∑ d ∈ Finset.Icc 1 n, ((m / d : ℕ) : ℝ) * Λ d := by
  rw [T_eq_sum_div m]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hmn) ?_
  intro d hd hnot
  simp only [Finset.mem_Icc] at hd hnot
  have hlt : m < d := by omega
  simp [Nat.div_eq_of_lt hlt]

private lemma psi_nat_eq_sum_Icc (n : ℕ) :
    Chebyshev.psi (n : ℝ) = ∑ d ∈ Finset.Icc 1 n, Λ d := by
  simp [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc]

private lemma cheb_coeff_ge_zero (q : ℕ) :
    q / 2 + q / 3 + q / 5 ≤ q + q / 30 := by
  omega

private lemma cheb_coeff_le_one (q : ℕ) :
    q + q / 30 ≤ q / 2 + q / 3 + q / 5 + 1 := by
  omega

private lemma cheb_coeff_eq_one {q : ℕ} (h1 : 1 ≤ q) (h6 : q < 6) :
    q + q / 30 = q / 2 + q / 3 + q / 5 + 1 := by
  omega

private lemma U_eq_sum_coeff (n : ℕ) :
    U n = ∑ d ∈ Finset.Icc 1 n,
      (((n / d : ℕ) : ℝ) + (((n / d) / 30 : ℕ) : ℝ) - (((n / d) / 2 : ℕ) : ℝ) -
        (((n / d) / 3 : ℕ) : ℝ) - (((n / d) / 5 : ℕ) : ℝ)) * Λ d := by
  unfold U
  rw [T_eq_sum_div n,
    T_eq_sum_div_of_le (Nat.div_le_self n 30),
    T_eq_sum_div_of_le (Nat.div_le_self n 2),
    T_eq_sum_div_of_le (Nat.div_le_self n 3),
    T_eq_sum_div_of_le (Nat.div_le_self n 5)]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h30 : n / 30 / d = n / d / 30 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have h2 : n / 2 / d = n / d / 2 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have h3 : n / 3 / d = n / d / 3 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have h5 : n / 5 / d = n / d / 5 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [h30, h2, h3, h5]
  ring

private lemma U_le_psi (n : ℕ) : U n ≤ Chebyshev.psi (n : ℝ) := by
  rw [U_eq_sum_coeff, psi_nat_eq_sum_Icc]
  refine Finset.sum_le_sum fun d _ => ?_
  have hc : (((n / d : ℕ) : ℝ) + (((n / d) / 30 : ℕ) : ℝ) - (((n / d) / 2 : ℕ) : ℝ) -
      (((n / d) / 3 : ℕ) : ℝ) - (((n / d) / 5 : ℕ) : ℝ)) ≤ 1 := by
    have hnat : ((n / d : ℕ) : ℝ) + (((n / d) / 30 : ℕ) : ℝ) ≤
        (((n / d) / 2 : ℕ) : ℝ) + (((n / d) / 3 : ℕ) : ℝ) + (((n / d) / 5 : ℕ) : ℝ) + 1 := by
      exact_mod_cast cheb_coeff_le_one (n / d)
    linarith
  calc
    (((n / d : ℕ) : ℝ) + (((n / d) / 30 : ℕ) : ℝ) - (((n / d) / 2 : ℕ) : ℝ) -
        (((n / d) / 3 : ℕ) : ℝ) - (((n / d) / 5 : ℕ) : ℝ)) * Λ d
      ≤ 1 * Λ d := mul_le_mul_of_nonneg_right hc ArithmeticFunction.vonMangoldt_nonneg
    _ = Λ d := one_mul _

private lemma psi_sub_psi_div_six_le_U (n : ℕ) :
    Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / 6 : ℕ) : ℝ) ≤ U n := by
  rw [U_eq_sum_coeff, psi_nat_eq_sum_Icc, psi_nat_eq_sum_Icc]
  have hsub : Finset.Icc 1 (n / 6) ⊆ Finset.Icc 1 n :=
    Finset.Icc_subset_Icc_right (Nat.div_le_self n 6)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hnonneg : ∀ d ∈ Finset.Icc 1 n,
      0 ≤ (((n / d : ℕ) : ℝ) + (((n / d) / 30 : ℕ) : ℝ) - (((n / d) / 2 : ℕ) : ℝ) -
        (((n / d) / 3 : ℕ) : ℝ) - (((n / d) / 5 : ℕ) : ℝ)) * Λ d := by
    intro d _
    have hc : (0 : ℝ) ≤ (((n / d : ℕ) : ℝ) + (((n / d) / 30 : ℕ) : ℝ) -
        (((n / d) / 2 : ℕ) : ℝ) - (((n / d) / 3 : ℕ) : ℝ) - (((n / d) / 5 : ℕ) : ℝ)) := by
      have hnat : (((n / d) / 2 : ℕ) : ℝ) + (((n / d) / 3 : ℕ) : ℝ) + (((n / d) / 5 : ℕ) : ℝ) ≤
          ((n / d : ℕ) : ℝ) + (((n / d) / 30 : ℕ) : ℝ) := by
        exact_mod_cast cheb_coeff_ge_zero (n / d)
      linarith
    exact mul_nonneg hc ArithmeticFunction.vonMangoldt_nonneg
  calc
    ∑ d ∈ Finset.Icc 1 n \ Finset.Icc 1 (n / 6), Λ d
      = ∑ d ∈ Finset.Icc 1 n \ Finset.Icc 1 (n / 6),
          (((n / d : ℕ) : ℝ) + (((n / d) / 30 : ℕ) : ℝ) - (((n / d) / 2 : ℕ) : ℝ) -
            (((n / d) / 3 : ℕ) : ℝ) - (((n / d) / 5 : ℕ) : ℝ)) * Λ d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        simp only [Finset.mem_sdiff, Finset.mem_Icc] at hd
        have hd1 : 1 ≤ d := hd.1.1
        have hdn : d ≤ n := hd.1.2
        have hgt : n / 6 < d := by omega
        have hq1 : 1 ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hq6 : n / d < 6 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        have hc : (((n / d : ℕ) : ℝ) + (((n / d) / 30 : ℕ) : ℝ) - (((n / d) / 2 : ℕ) : ℝ) -
            (((n / d) / 3 : ℕ) : ℝ) - (((n / d) / 5 : ℕ) : ℝ)) = 1 := by
          have hnat : ((n / d : ℕ) : ℝ) + (((n / d) / 30 : ℕ) : ℝ) =
              (((n / d) / 2 : ℕ) : ℝ) + (((n / d) / 3 : ℕ) : ℝ) + (((n / d) / 5 : ℕ) : ℝ) + 1 := by
            exact_mod_cast cheb_coeff_eq_one hq1 hq6
          linarith
        rw [hc, one_mul]
    _ ≤ ∑ d ∈ Finset.Icc 1 n,
          (((n / d : ℕ) : ℝ) + (((n / d) / 30 : ℕ) : ℝ) - (((n / d) / 2 : ℕ) : ℝ) -
            (((n / d) / 3 : ℕ) : ℝ) - (((n / d) / 5 : ℕ) : ℝ)) * Λ d :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun d hd _ => hnonneg d hd

private lemma F_mono_lip {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    0 ≤ F v - F u ∧ F v - F u ≤ (v - u) * Real.log v := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hlog_u : 0 ≤ Real.log u := Real.log_nonneg hu
  constructor
  · have h1 : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
    rw [Real.log_div hu0.ne' hv0.ne'] at h1
    have h2 : v * (Real.log v - Real.log u) ≥ v - u := by
      have hmul := mul_le_mul_of_nonneg_left h1 hv0.le
      have hdiv : v * (u / v - 1) = u - v := by field_simp
      linarith
    have h3 : 0 ≤ (v - u) * Real.log u := mul_nonneg (by linarith) hlog_u
    unfold F
    linarith
  · have h1 : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
    rw [Real.log_div hv0.ne' hu0.ne'] at h1
    have h2 : u * (Real.log v - Real.log u) ≤ v - u := by
      have hmul := mul_le_mul_of_nonneg_left h1 hu0.le
      have hdiv : u * (v / u - 1) = v - u := by field_simp
      linarith
    unfold F
    linarith

private lemma F_step_bounds {k : ℕ} (hk : 1 ≤ k) :
    Real.log (k : ℝ) ≤ F ((k : ℝ) + 1) - F (k : ℝ) ∧
    F ((k : ℝ) + 1) - F (k : ℝ) ≤ Real.log ((k : ℝ) + 1) := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  constructor
  · have h1 : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hk0 hk1)
    rw [Real.log_div hk0.ne' hk1.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hk1.le
    have h3 : ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 1) - 1) = -1 := by field_simp; ring
    unfold F
    linarith
  · have h1 : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ ((k : ℝ) + 1) / (k : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hk1 hk0)
    rw [Real.log_div hk1.ne' hk0.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hk0.le
    have h3 : (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) = 1 := by field_simp; ring
    unfold F
    linarith

private lemma T_bounds (n : ℕ) : F (n : ℝ) ≤ T n ∧ T n ≤ F ((n : ℝ) + 1) + 1 := by
  induction n with
  | zero =>
    simp [T, F]
  | succ k ih =>
    have hstep : T (k + 1) = T k + Real.log ((k + 1 : ℕ) : ℝ) := by
      unfold T
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      ring
    rw [hstep]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [T, F, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty,
        Nat.cast_one, zero_add, Real.log_one, mul_zero]
      constructor
      · linarith
      · have h2 := Real.log_two_gt_d9
        rw [show (1 : ℝ) + 1 = 2 by norm_num]
        linarith
    · have hk1 : 1 ≤ k := by omega
      have hb1 := F_step_bounds hk1
      have hb2 := F_step_bounds (show 1 ≤ k + 1 by omega)
      push_cast at hb1 hb2 ⊢
      constructor
      · linarith [ih.1, hb1.2]
      · linarith [ih.2, hb2.1]

private lemma T_div_bounds {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    F ((n : ℝ) / k) - Real.log ((n : ℝ) + 1) ≤ T (n / k) ∧
    T (n / k) ≤ F ((n : ℝ) / k) + Real.log ((n : ℝ) + 1) + 1 := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hm1 : 1 ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hm_cast1 : (1 : ℝ) ≤ ((n / k : ℕ) : ℝ) := by exact_mod_cast hm1
  have hm_le : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := Nat.cast_div_le
  have hm_ge : (n : ℝ) / k - 1 ≤ ((n / k : ℕ) : ℝ) := by
    have hrem : n % k < k := Nat.mod_lt n (by omega)
    have hdiv : (n : ℝ) = k * ((n / k : ℕ) : ℝ) + (n % k : ℕ) := by
      exact_mod_cast (Nat.div_add_mod n k).symm
    have hremr : ((n % k : ℕ) : ℝ) < k := by exact_mod_cast hrem
    have hle : (n : ℝ) / k ≤ ((n / k : ℕ) : ℝ) + 1 :=
      (div_le_iff₀ hkpos).mpr (by nlinarith)
    linarith
  have hxk_le : (n : ℝ) / k ≤ (n : ℝ) + 1 := by
    have : (n : ℝ) / k ≤ n := div_le_self (by positivity) (by exact_mod_cast hk)
    linarith
  have hxk1_le : (n : ℝ) / k + 1 ≤ (n : ℝ) + 1 := by
    have : (n : ℝ) / k ≤ n := div_le_self (by positivity) (by exact_mod_cast hk)
    linarith
  have hxk_ge1 : 1 ≤ (n : ℝ) / k := le_trans hm_cast1 hm_le
  have hlog_mono1 : Real.log ((n : ℝ) / k) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by linarith) hxk_le
  have hlog_mono2 : Real.log ((n : ℝ) / k + 1) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by linarith) hxk1_le
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have htb := T_bounds (n / k)
  constructor
  · have hlip := (F_mono_lip hm_cast1 hm_le).2
    have hsub : (n : ℝ) / k - ((n / k : ℕ) : ℝ) ≤ 1 := by linarith
    have hlog_nn0 : 0 ≤ Real.log ((n : ℝ) / k) := Real.log_nonneg hxk_ge1
    have hmul : ((n : ℝ) / k - ((n / k : ℕ) : ℝ)) * Real.log ((n : ℝ) / k) ≤
        1 * Real.log ((n : ℝ) + 1) :=
      mul_le_mul hsub hlog_mono1 hlog_nn0 zero_le_one
    linarith [htb.1]
  · have hm1_le : ((n / k : ℕ) : ℝ) + 1 ≤ (n : ℝ) / k + 1 := by linarith
    have hmono := (F_mono_lip (by linarith) hm1_le).1
    have hlip := (F_mono_lip hxk_ge1 (by linarith : (n : ℝ) / k ≤ (n : ℝ) / k + 1)).2
    have hsub : (n : ℝ) / k + 1 - (n : ℝ) / k = 1 := by ring
    rw [hsub, one_mul] at hlip
    linarith [htb.2]

private lemma F_cheb_identity {x : ℝ} (hx : 0 < x) :
    F x + F (x / 30) - F (x / 2) - F (x / 3) - F (x / 5) = chebA * x := by
  unfold F chebA
  rw [Real.log_div hx.ne' (by norm_num : (30 : ℝ) ≠ 0),
    Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_div hx.ne' (by norm_num : (3 : ℝ) ≠ 0),
    Real.log_div hx.ne' (by norm_num : (5 : ℝ) ≠ 0)]
  ring

private lemma chebA_bounds : (6 / 10 : ℝ) < chebA ∧ chebA < 2 := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    have h1 : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hA : chebA = (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 +
      (1 / 6 : ℝ) * Real.log 5 := by
    unfold chebA; rw [h30]; ring
  rw [hA]
  have h2 := Real.log_two_gt_d9
  have h23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have h25 : Real.log 2 ≤ Real.log 5 := Real.log_le_log (by norm_num) (by norm_num)
  have hl2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hl3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hl5 : Real.log 5 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  constructor <;> linarith

private lemma U_bounds {n : ℕ} (hn : 30 ≤ n) :
    chebA * n - 8 * Real.log ((n : ℝ) + 1) ≤ U n ∧
    U n ≤ chebA * n + 8 * Real.log ((n : ℝ) + 1) := by
  have hx : (0 : ℝ) < n := by positivity
  have h1 := T_div_bounds (n := n) (k := 1) (by omega) (by omega)
  have h2 := T_div_bounds (n := n) (k := 2) (by omega) (by omega)
  have h3 := T_div_bounds (n := n) (k := 3) (by omega) (by omega)
  have h5 := T_div_bounds (n := n) (k := 5) (by omega) (by omega)
  have h30 := T_div_bounds (n := n) (k := 30) (by omega) (by omega)
  simp only [Nat.div_one, Nat.cast_one, div_one] at h1
  have hid := F_cheb_identity hx
  have hlog1 : 1 ≤ Real.log ((n : ℝ) + 1) := by
    have h8 : (8 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show 8 ≤ n + 1 by omega)
    have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      ring
    have hle := Real.log_le_log (by norm_num) h8
    linarith [Real.log_two_gt_d9]
  unfold U
  push_cast at h2 h3 h5 h30
  constructor <;> linarith

private lemma psi_upper_bound (n : ℕ) :
    Chebyshev.psi (n : ℝ) ≤ (6 / 5 : ℝ) * chebA * n + 16 * (Real.log ((n : ℝ) + 2)) ^ 2 + 900 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h30 : n < 30
    · rw [psi_nat_eq_sum_Icc]
      have hsum : ∑ d ∈ Finset.Icc 1 n, Λ d ≤ ∑ _d ∈ Finset.Icc 1 n, (30 : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hdn : d ≤ 30 := le_trans (Finset.mem_Icc.mp hd).2 (by omega)
        have h1 : Λ d ≤ Real.log (d : ℝ) := ArithmeticFunction.vonMangoldt_le_log
        have h2 : Real.log (d : ℝ) ≤ (d : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        have h3 : (d : ℝ) ≤ 30 := by exact_mod_cast hdn
        linarith
      have hcard : ∑ _d ∈ Finset.Icc 1 n, (30 : ℝ) ≤ 900 := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        have hn30 : (n : ℝ) ≤ 30 := by exact_mod_cast (by omega : n ≤ 30)
        simp only [Nat.add_sub_cancel]
        nlinarith
      have hA := chebA_bounds.1
      have hsq : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ 2 := sq_nonneg _
      have hn0 : (0 : ℝ) ≤ n := by positivity
      nlinarith
    · push Not at h30
      have hstep := psi_sub_psi_div_six_le_U n
      have hU := (U_bounds h30).2
      have hih := ih (n / 6) (Nat.div_lt_self (by omega) (by decide))
      have hdiv_le : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := Nat.cast_div_le
      have hA_pos : 0 < chebA := by linarith [chebA_bounds.1]
      have hlin : (6 / 5 : ℝ) * chebA * ((n / 6 : ℕ) : ℝ) + chebA * n ≤ (6 / 5 : ℝ) * chebA * n := by
        nlinarith
      have h2le : 2 * (((n / 6 : ℕ) : ℝ) + 2) ≤ (n : ℝ) + 2 := by
        exact_mod_cast (show 2 * (n / 6 + 2) ≤ n + 2 by omega)
      have hpos6 : (0 : ℝ) < ((n / 6 : ℕ) : ℝ) + 2 := by positivity
      have hlog_diff : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) + 2) - Real.log (((n / 6 : ℕ) : ℝ) + 2) := by
        have h1 : Real.log (2 * (((n / 6 : ℕ) : ℝ) + 2)) ≤ Real.log ((n : ℝ) + 2) :=
          Real.log_le_log (by positivity) h2le
        rw [Real.log_mul (by norm_num) hpos6.ne'] at h1
        linarith [Real.log_two_gt_d9]
      have hlog_n1 : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have hlog6_nn : 0 ≤ Real.log (((n / 6 : ℕ) : ℝ) + 2) :=
        Real.log_nonneg (by linarith)
      have hlog_n2_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_nonneg (by linarith)
      have hsq_diff : 8 * Real.log ((n : ℝ) + 1) ≤
          16 * (Real.log ((n : ℝ) + 2)) ^ 2 - 16 * (Real.log (((n / 6 : ℕ) : ℝ) + 2)) ^ 2 := by
        have hfac : (Real.log ((n : ℝ) + 2)) ^ 2 - (Real.log (((n / 6 : ℕ) : ℝ) + 2)) ^ 2 =
            (Real.log ((n : ℝ) + 2) - Real.log (((n / 6 : ℕ) : ℝ) + 2)) *
              (Real.log ((n : ℝ) + 2) + Real.log (((n / 6 : ℕ) : ℝ) + 2)) := by ring
        nlinarith
      linarith

private lemma exists_prime_in_interval {c d : ℕ} (hc : 10 ^ 12 ≤ c) (hcd : 4 * c ≤ 3 * d)
    (hd2 : d < 2 * c) : ∃ p : ℕ, p.Prime ∧ c < p ∧ p ≤ d := by
  have hd_ge : 4 * c / 3 ≤ d := (Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 3)).mpr (by omega)
  have h43_ge30 : 30 ≤ 4 * c / 3 := by omega
  have hpsi_d : Chebyshev.psi ((4 * c / 3 : ℕ) : ℝ) ≤ Chebyshev.psi (d : ℝ) :=
    Chebyshev.psi_mono (by exact_mod_cast hd_ge)
  have hU_le := U_le_psi (4 * c / 3)
  have hU_lo := (U_bounds h43_ge30).1
  have hpsi_sub := Chebyshev.psi_sub_theta_le (x := (d : ℝ)) (by exact_mod_cast (by omega : 1 ≤ d))
  have htheta_c := Chebyshev.theta_le_psi (c : ℝ)
  have hpsi_c := psi_upper_bound c
  have h43_cast : (4 : ℝ) / 3 * (c : ℝ) - 1 ≤ ((4 * c / 3 : ℕ) : ℝ) := by
    have hrem : (4 * c) % 3 < 3 := Nat.mod_lt (4 * c) (by decide)
    have hdiv : (4 * c : ℝ) = 3 * ((4 * c / 3 : ℕ) : ℝ) + ((4 * c) % 3 : ℕ) := by
      exact_mod_cast (Nat.div_add_mod (4 * c) 3).symm
    have hremr : (((4 * c) % 3 : ℕ) : ℝ) < 3 := by exact_mod_cast hrem
    linarith
  have hA_lo := chebA_bounds.1
  have hA_hi := chebA_bounds.2
  -- Introduce t = (2c)^(1/8) via nested square roots
  let s1 : ℝ := Real.sqrt (2 * (c : ℝ))
  let s2 : ℝ := Real.sqrt s1
  let t : ℝ := Real.sqrt s2
  have hc_pos : (0 : ℝ) < c := by positivity
  have hs1_sq : s1 ^ 2 = 2 * (c : ℝ) := Real.sq_sqrt (by positivity)
  have hs1_nn : 0 ≤ s1 := Real.sqrt_nonneg _
  have hs2_sq : s2 ^ 2 = s1 := Real.sq_sqrt hs1_nn
  have hs2_nn : 0 ≤ s2 := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = s2 := Real.sq_sqrt hs2_nn
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht4 : t ^ 4 = s1 := by
    calc
      t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = s2 ^ 2 := by rw [ht_sq]
      _ = s1 := hs2_sq
  have ht8 : t ^ 8 = 2 * (c : ℝ) := by
    calc
      t ^ 8 = (t ^ 4) ^ 2 := by ring
      _ = s1 ^ 2 := by rw [ht4]
      _ = 2 * (c : ℝ) := hs1_sq
  have ht30 : (30 : ℝ) ≤ t := by
    by_contra hlt
    push Not at hlt
    have hpow : t ^ 8 < (30 : ℝ) ^ 8 := pow_lt_pow_left₀ hlt ht_nn (by decide)
    have hc12 : (10 ^ 12 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith [show (30 : ℝ) ^ 8 < 2 * (10 ^ 12 : ℝ) by norm_num]
  have ht_pos : 0 < t := by linarith
  have hlog2c : Real.log (2 * (c : ℝ)) ≤ 8 * t := by
    rw [← ht8, Real.log_pow]
    have hlt := Real.log_le_sub_one_of_pos ht_pos
    push_cast
    linarith
  have hlog_43 : Real.log (((4 * c / 3 : ℕ) : ℝ) + 1) ≤ 8 * t := by
    have hle : ((4 * c / 3 : ℕ) : ℝ) + 1 ≤ 2 * (c : ℝ) := by
      exact_mod_cast (show 4 * c / 3 + 1 ≤ 2 * c by omega)
    exact (Real.log_le_log (by positivity) hle).trans hlog2c
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlog_d : Real.log (d : ℝ) ≤ 8 * t := by
    have hle : (d : ℝ) ≤ 2 * (c : ℝ) := by exact_mod_cast hd2.le
    exact (Real.log_le_log hd_pos hle).trans hlog2c
  have hlog_c2 : Real.log ((c : ℝ) + 2) ≤ 8 * t := by
    have hle : (c : ℝ) + 2 ≤ 2 * (c : ℝ) := by exact_mod_cast (show c + 2 ≤ 2 * c by omega)
    exact (Real.log_le_log (by positivity) hle).trans hlog2c
  have hlog_c2_nn : 0 ≤ Real.log ((c : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hlog_d_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hsq_c2 : (Real.log ((c : ℝ) + 2)) ^ 2 ≤ 64 * t ^ 2 := by
    nlinarith only [hlog_c2, hlog_c2_nn, ht_pos]
  have hsqrt_d : Real.sqrt (d : ℝ) ≤ t ^ 4 := by
    rw [ht4]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd2.le)
  have hsqrt_mul : 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) ≤ 16 * t ^ 5 := by
    have h1 : Real.sqrt (d : ℝ) * Real.log (d : ℝ) ≤ t ^ 4 * (8 * t) :=
      mul_le_mul hsqrt_d hlog_d hlog_d_nn (by positivity)
    linarith only [h1]
  have hmain_pos : 0 < (2 / 15 : ℝ) * chebA * (c : ℝ) - chebA - 8 * (8 * t) -
      16 * t ^ 5 - 16 * (64 * t ^ 2) - 900 := by
    have hlead : (1 / 25 : ℝ) * t ^ 8 ≤ (2 / 15 : ℝ) * chebA * (c : ℝ) := by
      have hc_eq : (c : ℝ) = t ^ 8 / 2 := by linarith only [ht8]
      rw [hc_eq]
      have ht8_nn : (0 : ℝ) ≤ t ^ 8 := by positivity
      nlinarith only [hA_lo, ht8_nn]
    have ht2 : (900 : ℝ) ≤ t ^ 2 := by nlinarith only [ht30]
    have ht3 : (27000 : ℝ) ≤ t ^ 3 := by nlinarith only [ht30, ht2]
    have ht4' : (810000 : ℝ) ≤ t ^ 4 := by nlinarith only [ht30, ht3]
    have ht5 : (24300000 : ℝ) ≤ t ^ 5 := by nlinarith only [ht30, ht4']
    have h85 : 1080 * t ^ 5 ≤ (1 / 25 : ℝ) * t ^ 8 := by
      have hfac : t ^ 8 = t ^ 3 * t ^ 5 := by ring
      rw [hfac]
      nlinarith only [ht3, ht5]
    have h25 : 1024 * t ^ 2 ≤ 2 * t ^ 5 := by
      have hfac : t ^ 5 = t ^ 3 * t ^ 2 := by ring
      rw [hfac]
      nlinarith only [ht3, ht2]
    have h15 : 64 * t ≤ t ^ 5 := by
      have hfac : t ^ 5 = t ^ 4 * t := by ring
      rw [hfac]
      nlinarith only [ht4', ht30]
    linarith only [hlead, h85, h25, h15, ht5, hA_hi]
  have htheta_diff : 0 < Chebyshev.theta (d : ℝ) - Chebyshev.theta (c : ℝ) := by
    have h43_mul : (4 / 3 : ℝ) * chebA * (c : ℝ) - chebA ≤ chebA * ((4 * c / 3 : ℕ) : ℝ) := by
      nlinarith only [h43_cast, hA_lo]
    linarith only [hpsi_d, hU_le, hU_lo, hpsi_sub, htheta_c, hpsi_c, h43_mul, hlog_43,
      hsq_c2, hsqrt_mul, hmain_pos]
  by_contra hno
  push Not at hno
  have hpeq : Nat.primesLE d = Nat.primesLE c := by
    ext p
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨hpd, hp⟩
      refine ⟨?_, hp⟩
      by_contra hgt
      push Not at hgt
      exact absurd hpd (not_le_of_gt (hno p hp hgt))
    · rintro ⟨hpc, hp⟩
      exact ⟨le_trans hpc (by omega), hp⟩
  have hteq : Chebyshev.theta (d : ℝ) = Chebyshev.theta (c : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log d, Chebyshev.theta_eq_sum_primesLE_log c, hpeq]
  linarith only [htheta_diff, hteq]

private lemma harmonic_Icc_lt_log {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℝ)⁻¹) < Real.log (b : ℝ) - Real.log ((a - 1 : ℕ) : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have ha0 : (0 : ℝ) < a := by positivity
    have ham1 : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
    have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    have hne : ((a - 1 : ℕ) : ℝ) / (a : ℝ) ≠ 1 := by
      rw [hcast]
      exact ne_of_lt ((div_lt_one ha0).mpr (by linarith))
    have hlt := Real.log_lt_sub_one_of_pos (div_pos ham1 ha0) hne
    rw [Real.log_div ham1.ne' ha0.ne', hcast] at hlt
    have hsimp : ((a : ℝ) - 1) / (a : ℝ) - 1 = -((a : ℝ)⁻¹) := by field_simp; ring
    rw [hcast]
    linarith
  | succ k hak ih =>
    rw [show Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hne : (k : ℝ) / ((k : ℝ) + 1) ≠ 1 :=
      ne_of_lt ((div_lt_one hk1).mpr (by linarith))
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hk0 hk1) hne
    rw [Real.log_div hk0.ne' hk1.ne'] at hlt
    have hsimp : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(((k : ℝ) + 1)⁻¹) := by field_simp; ring
    push_cast
    linarith

end OMA.Erdos288R4H3

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R2_H2_R4.H3 := by
  refine ⟨10 ^ 12, ?_⟩
  intro a b c d n ha hab hb2 hbc hcd hd2 hpp _ _ _ hsum
  by_contra hgt
  push Not at hgt
  have ha_big : 5 * 10 ^ 11 ≤ a := by omega
  have hc_big : 10 ^ 12 ≤ c := by omega
  have hsumR : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℝ)⁻¹) +
      (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℝ)⁻¹) = (n : ℝ) := by
    have := congrArg (Rat.cast : ℚ → ℝ) hsum
    push_cast at this
    exact this
  have hS1_pos : 0 < ∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℝ)⁻¹ :=
    Finset.sum_pos (fun x hx => by
      have : (0 : ℝ) < (x : ℕ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hx).1; omega)
      positivity) ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  have hS2_pos : 0 < ∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℝ)⁻¹ :=
    Finset.sum_pos (fun x hx => by
      have : (0 : ℝ) < (x : ℕ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hx).1; omega)
      positivity) ⟨c, Finset.mem_Icc.mpr ⟨le_rfl, hcd.le⟩⟩
  have hS1_lt := OMA.Erdos288R4H3.harmonic_Icc_lt_log (by omega : 2 ≤ a) hab
  have hS2_lt := OMA.Erdos288R4H3.harmonic_Icc_lt_log (by omega : 2 ≤ c) hcd.le
  have ham1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
  have hcm1_pos : (0 : ℝ) < ((c - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < c - 1)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hratio1 : (b : ℝ) / ((a - 1 : ℕ) : ℝ) ≤ (2001 / 1000 : ℝ) := by
    rw [div_le_iff₀ ham1_pos]
    have h1 : (1000 : ℝ) * (b : ℝ) ≤ (2001 : ℝ) * ((a - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1000 * b ≤ 2001 * (a - 1) by omega)
    linarith only [h1]
  have hratio2 : (d : ℝ) / ((c - 1 : ℕ) : ℝ) ≤ (2001 / 1000 : ℝ) := by
    rw [div_le_iff₀ hcm1_pos]
    have h1 : (1000 : ℝ) * (d : ℝ) ≤ (2001 : ℝ) * ((c - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1000 * d ≤ 2001 * (c - 1) by omega)
    linarith only [h1]
  have hlog_sum : (n : ℝ) < Real.log (((b : ℝ) / ((a - 1 : ℕ) : ℝ)) * ((d : ℝ) / ((c - 1 : ℕ) : ℝ))) := by
    rw [Real.log_mul (div_pos hb_pos ham1_pos).ne' (div_pos hd_pos hcm1_pos).ne',
      Real.log_div hb_pos.ne' ham1_pos.ne', Real.log_div hd_pos.ne' hcm1_pos.ne']
    linarith
  have hexp_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hn_pos : 1 ≤ n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast (show (0 : ℕ) < n by exact_mod_cast this)
  have hn_lt2 : n < 2 := by
    have hprod_lt : ((b : ℝ) / ((a - 1 : ℕ) : ℝ)) * ((d : ℝ) / ((c - 1 : ℕ) : ℝ)) < Real.exp 2 := by
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have h1 := mul_le_mul hratio1 hratio2 (div_nonneg hd_pos.le hcm1_pos.le) (by norm_num)
      nlinarith only [h1, hexp2, hexp_gt]
    have hlog2 : Real.log (((b : ℝ) / ((a - 1 : ℕ) : ℝ)) * ((d : ℝ) / ((c - 1 : ℕ) : ℝ))) < 2 := by
      calc
        Real.log (((b : ℝ) / ((a - 1 : ℕ) : ℝ)) * ((d : ℝ) / ((c - 1 : ℕ) : ℝ)))
          < Real.log (Real.exp 2) := Real.log_lt_log (mul_pos (div_pos hb_pos ham1_pos) (div_pos hd_pos hcm1_pos)) hprod_lt
        _ = 2 := Real.log_exp 2
    have hnR : (n : ℝ) < 2 := lt_trans hlog_sum hlog2
    exact_mod_cast hnR
  have hn1 : n = 1 := by omega
  subst hn1
  have hexp_lt : Real.exp 1 < ((b : ℝ) / ((a - 1 : ℕ) : ℝ)) * ((d : ℝ) / ((c - 1 : ℕ) : ℝ)) := by
    have h1 : (1 : ℝ) < Real.log (((b : ℝ) / ((a - 1 : ℕ) : ℝ)) * ((d : ℝ) / ((c - 1 : ℕ) : ℝ))) := by
      simpa using hlog_sum
    have := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_log (mul_pos (div_pos hb_pos ham1_pos) (div_pos hd_pos hcm1_pos))] at this
  have hratio2_gt : (135 / 100 : ℝ) < (d : ℝ) / ((c - 1 : ℕ) : ℝ) := by
    have hmul : ((b : ℝ) / ((a - 1 : ℕ) : ℝ)) * ((d : ℝ) / ((c - 1 : ℕ) : ℝ)) ≤
        (2001 / 1000 : ℝ) * ((d : ℝ) / ((c - 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hratio1 (div_nonneg hd_pos.le hcm1_pos.le)
    linarith
  have h4c3d : 4 * c ≤ 3 * d := by
    rw [lt_div_iff₀ hcm1_pos] at hratio2_gt
    have hcm1_cast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
    rw [hcm1_cast] at hratio2_gt
    have hR : (4 * c : ℝ) ≤ (3 * d : ℝ) := by
      have hc12 : (10 ^ 12 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_big
      linarith only [hratio2_gt, hc12]
    exact_mod_cast hR
  obtain ⟨p, hp, hcp, hpd⟩ := OMA.Erdos288R4H3.exists_prime_in_interval hc_big h4c3d hd2
  have h2p := hpp p 1 hp (by decide) (by simpa using hcp.le) (by simpa using hpd)
  simp only [pow_one] at h2p
  omega
