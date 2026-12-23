import OMAReductions.R_Erdos699_erdos_699_R2_H3_R2

open scoped BigOperators ArithmeticFunction.vonMangoldt Nat
open Real Finset

namespace H4Proof

lemma two_mul_tri (K : ℕ) : 2 * (K * (K + 1) / 2) = K * (K + 1) := by
  induction K with
  | zero => rfl
  | succ k ih =>
    rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) by ring]
    omega

lemma getLastD_cons_eq {α : Type*} (q a p : α) (qs : List α) :
    (q :: qs).getLastD a = (q :: qs).getLastD p := rfl

/- ### Section 1: Elementary rational log bounds, fixed-point logLo/logHi, and fast small primality -/

lemma log_one_add_div_sub_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3 + u ^ 5 / 5)
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    · intro u hu
      have hu1 : 0 < 1 + u := by linarith [hu.1]
      have hu2 : 0 < 1 - u := by linarith [hu.2]
      have hdiv : ContinuousAt (fun x : ℝ => (1 + x) / (1 - x)) u :=
        (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) hu2.ne'
      have hlog : ContinuousAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) u :=
        ContinuousAt.log hdiv (div_pos hu1 hu2).ne'
      exact (hlog.sub (by fun_prop)).continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu1 : 0 < 1 + u := by linarith [hu.1]
      have hu2 : 0 < 1 - u := by linarith [hu.2]
      have hdiv : DifferentiableAt ℝ (fun x : ℝ => (1 + x) / (1 - x)) u :=
        (differentiableAt_const 1 |>.add differentiableAt_id).div
          (differentiableAt_const 1 |>.sub differentiableAt_id) hu2.ne'
      have hlog : DifferentiableAt ℝ (fun x : ℝ => Real.log ((1 + x) / (1 - x))) u :=
        hdiv.log (div_pos hu1 hu2).ne'
      exact (hlog.sub (by fun_prop)).differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu1 : 0 < 1 + u := by linarith [hu.1]
      have hu2 : 0 < 1 - u := by linarith [hu.2]
      have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
        have h := (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)
        simpa using h.log hu1.ne'
      have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - u)) u := by
        have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
        simpa [neg_div] using h.log hu2.ne'
      have hdlog : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)))
          (1 / (1 + u) - -1 / (1 - u)) u := by
        have heq : (fun x : ℝ => Real.log ((1 + x) / (1 - x))) =ᶠ[nhds u]
            (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x)) := by
          have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds u := Ioo_mem_nhds (by linarith [hu.1]) (by linarith [hu.2])
          filter_upwards [hmem] with x hx
          exact Real.log_div (by linarith [hx.1]) (by linarith [hx.2])
        exact (hd1.sub hd2).congr_of_eventuallyEq heq
      have hdpoly : HasDerivAt (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5))
          (2 * (1 + u ^ 2 + u ^ 4)) u := by
        have h1 := hasDerivAt_id u
        have h3 := (hasDerivAt_pow 3 u).div_const 3
        have h5 := (hasDerivAt_pow 5 u).div_const 5
        have hraw := ((h1.add h3).add h5).const_mul 2
        have hdeq : 2 * (1 + ((3 : ℕ) : ℝ) * u ^ (3 - 1) / 3 + ((5 : ℕ) : ℝ) * u ^ (5 - 1) / 5) =
            2 * (1 + u ^ 2 + u ^ 4) := by norm_num
        rwa [hdeq] at hraw
      have hdg : HasDerivAt g ((1 / (1 + u) - -1 / (1 - u)) - 2 * (1 + u ^ 2 + u ^ 4)) u :=
        hdlog.sub hdpoly
      rw [hdg.deriv]
      have hden : 0 < (1 + u) * (1 - u) := mul_pos hu1 hu2
      have hval : (1 / (1 + u) - -1 / (1 - u)) - 2 * (1 + u ^ 2 + u ^ 4) =
          2 * u ^ 6 / ((1 + u) * (1 - u)) := by
        field_simp
        ring
      rw [hval]
      positivity
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

lemma log_one_add_div_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 3) := by
  let g : ℝ → ℝ := fun u => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 3) - Real.log ((1 + u) / (1 - u))
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    · intro u hu
      have hu1 : 0 < 1 + u := by linarith [hu.1]
      have hu2 : 0 < 1 - u := by linarith [hu.2]
      have hdiv : ContinuousAt (fun x : ℝ => (1 + x) / (1 - x)) u :=
        (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) hu2.ne'
      have hlog : ContinuousAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) u :=
        ContinuousAt.log hdiv (div_pos hu1 hu2).ne'
      exact ((by fun_prop : ContinuousAt (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 3)) u).sub hlog).continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu1 : 0 < 1 + u := by linarith [hu.1]
      have hu2 : 0 < 1 - u := by linarith [hu.2]
      have hdiv : DifferentiableAt ℝ (fun x : ℝ => (1 + x) / (1 - x)) u :=
        (differentiableAt_const 1 |>.add differentiableAt_id).div
          (differentiableAt_const 1 |>.sub differentiableAt_id) hu2.ne'
      have hlog : DifferentiableAt ℝ (fun x : ℝ => Real.log ((1 + x) / (1 - x))) u :=
        hdiv.log (div_pos hu1 hu2).ne'
      exact ((by fun_prop : DifferentiableAt ℝ (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 3)) u).sub hlog).differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu1 : 0 < 1 + u := by linarith [hu.1]
      have hu2 : 0 < 1 - u := by linarith [hu.2]
      have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
        have h := (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)
        simpa using h.log hu1.ne'
      have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - u)) u := by
        have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
        simpa [neg_div] using h.log hu2.ne'
      have hdlog : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)))
          (1 / (1 + u) - -1 / (1 - u)) u := by
        have heq : (fun x : ℝ => Real.log ((1 + x) / (1 - x))) =ᶠ[nhds u]
            (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x)) := by
          have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds u := Ioo_mem_nhds (by linarith [hu.1]) (by linarith [hu.2])
          filter_upwards [hmem] with x hx
          exact Real.log_div (by linarith [hx.1]) (by linarith [hx.2])
        exact (hd1.sub hd2).congr_of_eventuallyEq heq
      have hdpoly : HasDerivAt (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 3))
          (2 * (1 + u ^ 2 + u ^ 4 + 7 / 3 * u ^ 6)) u := by
        have h1 := hasDerivAt_id u
        have h3 := (hasDerivAt_pow 3 u).div_const 3
        have h5 := (hasDerivAt_pow 5 u).div_const 5
        have h7 := (hasDerivAt_pow 7 u).div_const 3
        have hraw := (((h1.add h3).add h5).add h7).const_mul 2
        have hdeq : 2 * (1 + ((3 : ℕ) : ℝ) * u ^ (3 - 1) / 3 + ((5 : ℕ) : ℝ) * u ^ (5 - 1) / 5 +
            ((7 : ℕ) : ℝ) * u ^ (7 - 1) / 3) =
            2 * (1 + u ^ 2 + u ^ 4 + 7 / 3 * u ^ 6) := by norm_num; ring
        rwa [hdeq] at hraw
      have hdg : HasDerivAt g (2 * (1 + u ^ 2 + u ^ 4 + 7 / 3 * u ^ 6) - (1 / (1 + u) - -1 / (1 - u))) u :=
        hdpoly.sub hdlog
      rw [hdg.deriv]
      have hden : 0 < (1 + u) * (1 - u) := mul_pos hu1 hu2
      have hval : 2 * (1 + u ^ 2 + u ^ 4 + 7 / 3 * u ^ 6) - (1 / (1 + u) - -1 / (1 - u)) =
          2 * u ^ 6 * (4 - 7 * u ^ 2) / (3 * ((1 + u) * (1 - u))) := by
        field_simp
        ring
      rw [hval]
      have hnum : 0 ≤ 4 - 7 * u ^ 2 := by nlinarith [hu.1, hu.2]
      positivity
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

lemma log_two_bounds : (693147 : ℝ) / 1000000 ≤ Real.log 2 ∧ Real.log 2 ≤ 693148 / 1000000 := by
  have h98_lo := log_one_add_div_sub_ge (t := 1 / 17) (by norm_num) (by norm_num)
  have h98_hi := log_one_add_div_sub_le (t := 1 / 17) (by norm_num) (by norm_num)
  have h109_lo := log_one_add_div_sub_ge (t := 1 / 19) (by norm_num) (by norm_num)
  have h109_hi := log_one_add_div_sub_le (t := 1 / 19) (by norm_num) (by norm_num)
  have h128_lo := log_one_add_div_sub_ge (t := 3 / 253) (by norm_num) (by norm_num)
  have h128_hi := log_one_add_div_sub_le (t := 3 / 253) (by norm_num) (by norm_num)
  have h98 : (1 + (1 / 17 : ℝ)) / (1 - 1 / 17) = 9 / 8 := by norm_num
  have h109 : (1 + (1 / 19 : ℝ)) / (1 - 1 / 19) = 10 / 9 := by norm_num
  have h128 : (1 + (3 / 253 : ℝ)) / (1 - 3 / 253) = 128 / 125 := by norm_num
  rw [h98] at h98_lo h98_hi
  rw [h109] at h109_lo h109_hi
  rw [h128] at h128_lo h128_hi
  have hlog2 : Real.log 2 = 3 * Real.log (9 / 8) + 3 * Real.log (10 / 9) + Real.log (128 / 125) := by
    have hmul : (2 : ℝ) = (9 / 8 : ℝ) ^ 3 * (10 / 9 : ℝ) ^ 3 * (128 / 125) := by norm_num
    conv_lhs => rw [hmul]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  constructor <;> linarith

lemma log_three_bounds : (1098612 : ℝ) / 1000000 ≤ Real.log 3 ∧ Real.log 3 ≤ 1098614 / 1000000 := by
  have h98_lo := log_one_add_div_sub_ge (t := 1 / 17) (by norm_num) (by norm_num)
  have h98_hi := log_one_add_div_sub_le (t := 1 / 17) (by norm_num) (by norm_num)
  have h109_lo := log_one_add_div_sub_ge (t := 1 / 19) (by norm_num) (by norm_num)
  have h109_hi := log_one_add_div_sub_le (t := 1 / 19) (by norm_num) (by norm_num)
  have h65_lo := log_one_add_div_sub_ge (t := 1 / 11) (by norm_num) (by norm_num)
  have h65_hi := log_one_add_div_sub_le (t := 1 / 11) (by norm_num) (by norm_num)
  have h98 : (1 + (1 / 17 : ℝ)) / (1 - 1 / 17) = 9 / 8 := by norm_num
  have h109 : (1 + (1 / 19 : ℝ)) / (1 - 1 / 19) = 10 / 9 := by norm_num
  have h65 : (1 + (1 / 11 : ℝ)) / (1 - 1 / 11) = 6 / 5 := by norm_num
  rw [h98] at h98_lo h98_hi
  rw [h109] at h109_lo h109_hi
  rw [h65] at h65_lo h65_hi
  have hlog3 : Real.log 3 = Real.log 2 + Real.log (9 / 8) + Real.log (10 / 9) + Real.log (6 / 5) := by
    have hmul : (3 : ℝ) = 2 * (9 / 8) * (10 / 9) * (6 / 5) := by norm_num
    conv_lhs => rw [hmul]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have h2 := log_two_bounds
  constructor <;> linarith

lemma log_five_bounds : (1609437 : ℝ) / 1000000 ≤ Real.log 5 ∧ Real.log 5 ≤ 1609440 / 1000000 := by
  have h54_lo := log_one_add_div_sub_ge (t := 1 / 9) (by norm_num) (by norm_num)
  have h54_hi := log_one_add_div_sub_le (t := 1 / 9) (by norm_num) (by norm_num)
  have h54 : (1 + (1 / 9 : ℝ)) / (1 - 1 / 9) = 5 / 4 := by norm_num
  rw [h54] at h54_lo h54_hi
  have hlog5 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    have hmul : (5 : ℝ) = (2 : ℝ) ^ 2 * (5 / 4) := by norm_num
    conv_lhs => rw [hmul]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h2 := log_two_bounds
  constructor <;> linarith

lemma log_seven_bounds : (1945909 : ℝ) / 1000000 ≤ Real.log 7 ∧ Real.log 7 ≤ 1945913 / 1000000 := by
  have h76_lo := log_one_add_div_sub_ge (t := 1 / 13) (by norm_num) (by norm_num)
  have h76_hi := log_one_add_div_sub_le (t := 1 / 13) (by norm_num) (by norm_num)
  have h76 : (1 + (1 / 13 : ℝ)) / (1 - 1 / 13) = 7 / 6 := by norm_num
  rw [h76] at h76_lo h76_hi
  have hlog7 : Real.log 7 = Real.log 2 + Real.log 3 + Real.log (7 / 6) := by
    have hmul : (7 : ℝ) = 2 * 3 * (7 / 6) := by norm_num
    conv_lhs => rw [hmul]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  constructor <;> linarith

lemma log_six_fifths_ge : (18232 : ℝ) / 100000 ≤ Real.log (6 / 5) := by
  have hlo := log_one_add_div_sub_ge (t := 1 / 11) (by norm_num) (by norm_num)
  have heq : (1 + (1 / 11 : ℝ)) / (1 - 1 / 11) = 6 / 5 := by norm_num
  rw [heq] at hlo
  linarith

lemma log_two_pi_div_two_ge : (9189 : ℝ) / 10000 ≤ Real.log (2 * Real.pi) / 2 := by
  have hpi : (6283 : ℝ) / 1000 ≤ 2 * Real.pi := by linarith [Real.pi_gt_d4]
  have hlog_ge : Real.log (6283 / 1000) ≤ Real.log (2 * Real.pi) :=
    Real.log_le_log (by norm_num) hpi
  have ht_lo := log_one_add_div_sub_ge (t := 2283 / 10283) (by norm_num) (by norm_num)
  have heq : (1 + (2283 / 10283 : ℝ)) / (1 - 2283 / 10283) = 6283 / 4000 := by norm_num
  rw [heq] at ht_lo
  have hmul : Real.log (6283 / 1000) = 2 * Real.log 2 + Real.log (6283 / 4000) := by
    have h : (6283 / 1000 : ℝ) = (2 : ℝ) ^ 2 * (6283 / 4000) := by norm_num
    conv_lhs => rw [h]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h2 := log_two_bounds.1
  linarith

def logLo (k : ℕ) : ℕ :=
  let e := Nat.log2 k
  let pw := 2 ^ e
  let p := k - pw
  let q := k + pw
  let t := (1000000 * p) / q
  let t2 := (t * t) / 1000000
  let t3 := (t2 * t) / 1000000
  let t5 := (t3 * t2) / 1000000
  e * 693147 + 2 * t + (2 * t3) / 3 + (2 * t5) / 5

def logHi (k : ℕ) : ℕ :=
  let e := Nat.log2 k
  let pw := 2 ^ e
  let p := k - pw
  let q := k + pw
  let t := (1000000 * p) / q + 1
  let t2 := (t * t) / 1000000 + 1
  let t3 := (t2 * t) / 1000000 + 1
  let t5 := (t3 * t2) / 1000000 + 1
  let t7 := (t5 * t2) / 1000000 + 1
  e * 693148 + 2 * t + (2 * t3) / 3 + 1 + (2 * t5) / 5 + 1 + (2 * t7) / 3 + 1

private lemma nat_div_le_real (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [le_div_iff₀ (by positivity : (0 : ℝ) < b)]
    exact_mod_cast Nat.div_mul_le_self a b

private lemma real_div_le_nat_div_add_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < b)]
  have h : a < (a / b + 1) * b := by
    have := Nat.div_add_mod a b
    have := Nat.mod_lt a hb
    nlinarith
  exact_mod_cast h.le

lemma logLo_le {k : ℕ} (hk : 1 ≤ k) : ((logLo k : ℕ) : ℝ) / 1000000 ≤ Real.log k := by
  have hk0 : k ≠ 0 := by omega
  set e := Nat.log2 k
  have hlo_pw : 2 ^ e ≤ k := Nat.log2_self_le hk0
  have hhi_pw : k < 2 ^ (e + 1) := Nat.lt_log2_self
  set pw := 2 ^ e
  have hpw_pos : 0 < pw := pow_pos (by decide) e
  set p := k - pw
  set q := k + pw
  have hq_pos : 0 < q := by omega
  have hp_le : 3 * p ≤ q := by
    have : 2 ^ (e + 1) = 2 * pw := by rw [pow_succ, mul_comm]
    omega
  set tr : ℝ := (p : ℝ) / (q : ℝ)
  have htr0 : 0 ≤ tr := by positivity
  have htr1 : tr ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by omega : p * 3 ≤ 1 * q)
  have hx_eq : (k : ℝ) / (pw : ℝ) = (1 + tr) / (1 - tr) := by
    have hqne : (q : ℝ) ≠ 0 := by positivity
    have hpwne : (pw : ℝ) ≠ 0 := by positivity
    have hp_cast : (p : ℝ) = (k : ℝ) - (pw : ℝ) := Nat.cast_sub hlo_pw
    have hq_cast : (q : ℝ) = (k : ℝ) + (pw : ℝ) := by exact_mod_cast rfl
    have h1sub : 1 - tr = 2 * (pw : ℝ) / (q : ℝ) := by
      dsimp only [tr]; field_simp; linarith
    have h1add : 1 + tr = 2 * (k : ℝ) / (q : ℝ) := by
      dsimp only [tr]; field_simp; linarith
    rw [h1add, h1sub]
    field_simp
  have hlogk : Real.log k = (e : ℝ) * Real.log 2 + Real.log ((1 + tr) / (1 - tr)) := by
    rw [← hx_eq, Real.log_div (by positivity) (by positivity)]
    have hlpw : Real.log (pw : ℝ) = (e : ℝ) * Real.log 2 := by
      dsimp only [pw]; push_cast; rw [Real.log_pow]
    linarith
  have hlog_ge := log_one_add_div_sub_ge htr0 htr1
  set t := (1000000 * p) / q
  set t2 := (t * t) / 1000000
  set t3 := (t2 * t) / 1000000
  set t5 := (t3 * t2) / 1000000
  have ht_le : (t : ℝ) / 1000000 ≤ tr := by
    have h1 := nat_div_le_real (1000000 * p) q
    push_cast at h1
    dsimp only [tr]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
    linarith [show (1000000 : ℝ) * ((p : ℝ) / (q : ℝ)) = 1000000 * p / q by ring]
  have ht2_le : (t2 : ℝ) / 1000000 ≤ tr ^ 2 := by
    have h1 := nat_div_le_real (t * t) 1000000
    push_cast at h1
    have hsq : ((t : ℝ) / 1000000) ^ 2 ≤ tr ^ 2 := pow_le_pow_left₀ (by positivity) ht_le 2
    nlinarith
  have ht3_le : (t3 : ℝ) / 1000000 ≤ tr ^ 3 := by
    have h1 := nat_div_le_real (t2 * t) 1000000
    push_cast at h1
    have hmul : ((t2 : ℝ) / 1000000) * ((t : ℝ) / 1000000) ≤ tr ^ 2 * tr :=
      mul_le_mul ht2_le ht_le (by positivity) (by positivity)
    nlinarith
  have ht5_le : (t5 : ℝ) / 1000000 ≤ tr ^ 5 := by
    have h1 := nat_div_le_real (t3 * t2) 1000000
    push_cast at h1
    have hmul : ((t3 : ℝ) / 1000000) * ((t2 : ℝ) / 1000000) ≤ tr ^ 3 * tr ^ 2 :=
      mul_le_mul ht3_le ht2_le (by positivity) (by positivity)
    nlinarith
  have hd3 : (((2 * t3) / 3 : ℕ) : ℝ) ≤ 2 * (t3 : ℝ) / 3 := by
    simpa using nat_div_le_real (2 * t3) 3
  have hd5 : (((2 * t5) / 5 : ℕ) : ℝ) ≤ 2 * (t5 : ℝ) / 5 := by
    simpa using nat_div_le_real (2 * t5) 5
  have hlog2 := log_two_bounds.1
  have he_mul : (e : ℝ) * (693147 / 1000000) ≤ (e : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg e)
  change ((e * 693147 + 2 * t + (2 * t3) / 3 + (2 * t5) / 5 : ℕ) : ℝ) / 1000000 ≤ Real.log k
  push_cast
  rw [hlogk]
  linarith

lemma le_logHi {k : ℕ} (hk : 1 ≤ k) : Real.log k ≤ ((logHi k : ℕ) : ℝ) / 1000000 := by
  have hk0 : k ≠ 0 := by omega
  set e := Nat.log2 k
  have hlo_pw : 2 ^ e ≤ k := Nat.log2_self_le hk0
  have hhi_pw : k < 2 ^ (e + 1) := Nat.lt_log2_self
  set pw := 2 ^ e
  have hpw_pos : 0 < pw := pow_pos (by decide) e
  set p := k - pw
  set q := k + pw
  have hq_pos : 0 < q := by omega
  have hp_le : 3 * p ≤ q := by
    have : 2 ^ (e + 1) = 2 * pw := by rw [pow_succ, mul_comm]
    omega
  set tr : ℝ := (p : ℝ) / (q : ℝ)
  have htr0 : 0 ≤ tr := by positivity
  have htr1 : tr ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by omega : p * 3 ≤ 1 * q)
  have hx_eq : (k : ℝ) / (pw : ℝ) = (1 + tr) / (1 - tr) := by
    have hqne : (q : ℝ) ≠ 0 := by positivity
    have hpwne : (pw : ℝ) ≠ 0 := by positivity
    have hp_cast : (p : ℝ) = (k : ℝ) - (pw : ℝ) := Nat.cast_sub hlo_pw
    have hq_cast : (q : ℝ) = (k : ℝ) + (pw : ℝ) := by exact_mod_cast rfl
    have h1sub : 1 - tr = 2 * (pw : ℝ) / (q : ℝ) := by
      dsimp only [tr]; field_simp; linarith
    have h1add : 1 + tr = 2 * (k : ℝ) / (q : ℝ) := by
      dsimp only [tr]; field_simp; linarith
    rw [h1add, h1sub]
    field_simp
  have hlogk : Real.log k = (e : ℝ) * Real.log 2 + Real.log ((1 + tr) / (1 - tr)) := by
    rw [← hx_eq, Real.log_div (by positivity) (by positivity)]
    have hlpw : Real.log (pw : ℝ) = (e : ℝ) * Real.log 2 := by
      dsimp only [pw]; push_cast; rw [Real.log_pow]
    linarith
  have hlog_le := log_one_add_div_sub_le htr0 htr1
  set t := (1000000 * p) / q + 1
  set t2 := (t * t) / 1000000 + 1
  set t3 := (t2 * t) / 1000000 + 1
  set t5 := (t3 * t2) / 1000000 + 1
  set t7 := (t5 * t2) / 1000000 + 1
  have ht_ge : tr ≤ (t : ℝ) / 1000000 := by
    have h1 := real_div_le_nat_div_add_one (1000000 * p) q hq_pos
    push_cast at h1
    dsimp only [tr, t]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
    push_cast
    linarith [show (p : ℝ) / (q : ℝ) * 1000000 = 1000000 * (p : ℝ) / (q : ℝ) by ring]
  have ht2_ge : tr ^ 2 ≤ (t2 : ℝ) / 1000000 := by
    have h1 := real_div_le_nat_div_add_one (t * t) 1000000 (by decide)
    push_cast at h1
    have hsq : tr ^ 2 ≤ ((t : ℝ) / 1000000) ^ 2 := pow_le_pow_left₀ htr0 ht_ge 2
    dsimp only [t2]; push_cast; nlinarith
  have ht3_ge : tr ^ 3 ≤ (t3 : ℝ) / 1000000 := by
    have h1 := real_div_le_nat_div_add_one (t2 * t) 1000000 (by decide)
    push_cast at h1
    have hmul : tr ^ 2 * tr ≤ ((t2 : ℝ) / 1000000) * ((t : ℝ) / 1000000) :=
      mul_le_mul ht2_ge ht_ge htr0 (by positivity)
    dsimp only [t3]; push_cast; nlinarith
  have ht5_ge : tr ^ 5 ≤ (t5 : ℝ) / 1000000 := by
    have h1 := real_div_le_nat_div_add_one (t3 * t2) 1000000 (by decide)
    push_cast at h1
    have hmul : tr ^ 3 * tr ^ 2 ≤ ((t3 : ℝ) / 1000000) * ((t2 : ℝ) / 1000000) :=
      mul_le_mul ht3_ge ht2_ge (by positivity) (by positivity)
    dsimp only [t5]; push_cast; nlinarith
  have ht7_ge : tr ^ 7 ≤ (t7 : ℝ) / 1000000 := by
    have h1 := real_div_le_nat_div_add_one (t5 * t2) 1000000 (by decide)
    push_cast at h1
    have hmul : tr ^ 5 * tr ^ 2 ≤ ((t5 : ℝ) / 1000000) * ((t2 : ℝ) / 1000000) :=
      mul_le_mul ht5_ge ht2_ge (by positivity) (by positivity)
    dsimp only [t7]; push_cast; nlinarith
  have hd3 : 2 * (t3 : ℝ) / 3 ≤ (((2 * t3) / 3 + 1 : ℕ) : ℝ) := by
    simpa using real_div_le_nat_div_add_one (2 * t3) 3 (by decide)
  have hd5 : 2 * (t5 : ℝ) / 5 ≤ (((2 * t5) / 5 + 1 : ℕ) : ℝ) := by
    simpa using real_div_le_nat_div_add_one (2 * t5) 5 (by decide)
  have hd7 : 2 * (t7 : ℝ) / 3 ≤ (((2 * t7) / 3 + 1 : ℕ) : ℝ) := by
    simpa using real_div_le_nat_div_add_one (2 * t7) 3 (by decide)
  have hlog2 := log_two_bounds.2
  have he_mul : (e : ℝ) * Real.log 2 ≤ (e : ℝ) * (693148 / 1000000) :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg e)
  change Real.log k ≤ ((e * 693148 + 2 * t + (2 * t3) / 3 + 1 + (2 * t5) / 5 + 1 + (2 * t7) / 3 + 1 : ℕ) : ℝ) / 1000000
  push_cast at hd3 hd5 hd7 ⊢
  rw [hlogk]
  linarith

def smallPrimes73 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

def smallPrimes179 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179]

def firstDiv (k : ℕ) : List ℕ → ℕ
  | [] => k
  | p :: ps => if k % p == 0 then p else firstDiv k ps

lemma firstDiv_dvd_or_eq (k : ℕ) (L : List ℕ) :
    firstDiv k L = k ∨ (firstDiv k L ∈ L ∧ firstDiv k L ∣ k) := by
  induction L with
  | nil => left; rfl
  | cons p ps ih =>
    simp only [firstDiv, beq_iff_eq]
    split_ifs with h
    · right; exact ⟨List.mem_cons_self, Nat.dvd_of_mod_eq_zero h⟩
    · rcases ih with h1 | ⟨hmem, hdvd⟩
      · left; exact h1
      · right; exact ⟨List.mem_cons_of_mem p hmem, hdvd⟩

lemma firstDiv_ne_self_of_dvd {k d : ℕ} {L : List ℕ} (hk : 0 < k) (hd : d ∈ L) (hdvd : d ∣ k)
    (hL : ∀ x ∈ L, x ≠ k) : firstDiv k L < k := by
  induction L with
  | nil => simp at hd
  | cons p ps ih =>
    simp only [firstDiv, beq_iff_eq]
    split_ifs with h
    · have hp_dvd : p ∣ k := Nat.dvd_of_mod_eq_zero h
      have hp_le : p ≤ k := Nat.le_of_dvd hk hp_dvd
      have hp_ne : p ≠ k := hL p List.mem_cons_self
      omega
    · rcases List.mem_cons.mp hd with rfl | hmem
      · exact False.elim (h (Nat.mod_eq_zero_of_dvd hdvd))
      · exact ih hmem (fun x hx => hL x (List.mem_cons_of_mem p hx))

lemma firstDiv_eq_self_of_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) {L : List ℕ}
    (hL : ∀ x ∈ L, x.Prime) (hmem : p ∈ L ∨ ∀ x ∈ L, x ≠ p) :
    firstDiv (p ^ e) L = p ∨ firstDiv (p ^ e) L = p ^ e := by
  rcases firstDiv_dvd_or_eq (p ^ e) L with h | ⟨hm, hdvd⟩
  · right; exact h
  · left
    have hpr : (firstDiv (p ^ e) L).Prime := hL _ hm
    have hdp : firstDiv (p ^ e) L ∣ p := hpr.dvd_of_dvd_pow hdvd
    exact ((hp.dvd_iff_eq hpr.ne_one).mp hdp).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma smallPrimes179_cov : ∀ m : Fin 180, m.val.Prime → m.val ∈ smallPrimes179 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma smallPrimes179_prime : ∀ x ∈ smallPrimes179, x.Prime := by decide

lemma prime_of_firstDiv_smallPrimes179 {k : ℕ} (hk2 : 2 ≤ k) (hkhi : k < 32400)
    (h : firstDiv k smallPrimes179 = k) : k.Prime := by
  by_contra hnp
  have hsq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt : k.minFac < 180 := by nlinarith
  have hmf_p : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hmem : k.minFac ∈ smallPrimes179 := smallPrimes179_cov ⟨k.minFac, hmf_lt⟩ hmf_p
  have hne : ∀ x ∈ smallPrimes179, x ≠ k := fun x hx heq => hnp (heq ▸ smallPrimes179_prime x hx)
  have hlt := firstDiv_ne_self_of_dvd (by omega) hmem (Nat.minFac_dvd k) hne
  omega

lemma firstDiv_smallPrimes73_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hle : p ^ e ≤ 5400) :
    firstDiv (p ^ e) smallPrimes73 = p := by
  have hprL : ∀ x ∈ smallPrimes73, x.Prime := by decide
  have hcov : ∀ m : Fin 74, m.val.Prime → m.val ∈ smallPrimes73 := by decide
  by_cases he1 : e = 1
  · subst he1
    rw [pow_one]
    rcases firstDiv_dvd_or_eq p smallPrimes73 with h | ⟨hm, hdvd⟩
    · exact h
    · exact ((hp.dvd_iff_eq (hprL _ hm).ne_one).mp hdvd).symm
  · have h2e : 2 ≤ e := by omega
    have hp2 : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos h2e
    have hp74 : p < 74 := by nlinarith
    have hmem : p ∈ smallPrimes73 := hcov ⟨p, hp74⟩ hp
    have hlt : p < p ^ e := lt_of_lt_of_le (by nlinarith [hp.two_le]) hp2
    have hne : ∀ x ∈ smallPrimes73, x ≠ p ^ e := by
      intro x hx heq
      have hxpr := hprL x hx
      have hdvd : p ∣ x := heq ▸ dvd_pow_self p (by omega)
      rcases hxpr.eq_one_or_self_of_dvd p hdvd with h1 | h2
      · exact hp.ne_one h1
      · omega
    have hlt_fd := firstDiv_ne_self_of_dvd (pow_pos hp.pos e) hmem (dvd_pow_self p (by omega)) hne
    rcases firstDiv_dvd_or_eq (p ^ e) smallPrimes73 with h | ⟨hm, hdvd⟩
    · omega
    · exact ((hp.dvd_iff_eq (hprL _ hm).ne_one).mp ((hprL _ hm).dvd_of_dvd_pow hdvd)).symm

lemma prime_iff_firstDiv_smallPrimes73 {k : ℕ} (hk2 : 2 ≤ k) (hkhi : k ≤ 5400) :
    k.Prime ↔ firstDiv k smallPrimes73 = k := by
  constructor
  · intro hp
    simpa [pow_one] using firstDiv_smallPrimes73_prime_pow hp le_rfl (by simpa using hkhi)
  · intro h
    by_contra hnp
    have hsq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt : k.minFac < 74 := by nlinarith
    have hmf_p : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hcov : ∀ m : Fin 74, m.val.Prime → m.val ∈ smallPrimes73 := by decide
    have hprL : ∀ x ∈ smallPrimes73, x.Prime := by decide
    have hmem : k.minFac ∈ smallPrimes73 := hcov ⟨k.minFac, hmf_lt⟩ hmf_p
    have hne : ∀ x ∈ smallPrimes73, x ≠ k := fun x hx heq => hnp (heq ▸ hprL x hx)
    have hlt := firstDiv_ne_self_of_dvd (by omega) hmem (Nat.minFac_dvd k) hne
    omega

/- ### Section 2: Stirling bounds, Chebyshev-30 identity, psi bounds, Nagura, and pi bounds -/

lemma log_factorial_le_stirling {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n ! : ℝ) ≤ (n : ℝ) * Real.log n - n + Real.log n / 2 + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hpos : 0 < Stirling.stirlingSeq (m + 1) := Stirling.stirlingSeq'_pos m
  have hanti : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  have hlog_le : Real.log (Stirling.stirlingSeq (m + 1)) ≤ Real.log (Stirling.stirlingSeq 1) :=
    Real.log_le_log hpos hanti
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one] at hlog_le
  have h1 : Real.log (Real.exp 1 / √2) = 1 - Real.log 2 / 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_sqrt (by norm_num)]
  have h2 : Real.log (2 * ((m + 1 : ℕ) : ℝ)) = Real.log 2 + Real.log (m + 1 : ℕ) :=
    Real.log_mul (by norm_num) (by positivity)
  have h3 : Real.log (((m + 1 : ℕ) : ℝ) / Real.exp 1) = Real.log (m + 1 : ℕ) - 1 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_exp]
  rw [h1, h2, h3] at hlog_le
  linarith

noncomputable def chebT (x : ℝ) : ℝ := Real.log ((⌊x⌋₊ ! : ℕ) : ℝ)

lemma chebT_le {x : ℝ} (hx : 1 ≤ x) :
    chebT x ≤ x * Real.log x - x + Real.log x / 2 + 1 := by
  have hn1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hle : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hst := log_factorial_le_stirling hn1
  have hmono : MonotoneOn (fun t : ℝ => t * Real.log t - t + Real.log t / 2) (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ici.mp ht]
      exact ((((continuousAt_id.mul (Real.continuousAt_log ht0.ne')).sub continuousAt_id).add
        ((Real.continuousAt_log ht0.ne').div_const 2))).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      exact ((((differentiableAt_id.mul (Real.differentiableAt_log ht0.ne')).sub differentiableAt_id).add
        ((Real.differentiableAt_log ht0.ne').div_const 2))).differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht1 : 1 < t := Set.mem_Ioi.mp ht
      have ht0 : 0 < t := by linarith
      have hd1 : HasDerivAt (fun u : ℝ => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')
      have hd2 : HasDerivAt (fun u : ℝ => u * Real.log u - u + Real.log u / 2)
          (1 * Real.log t + t * t⁻¹ - 1 + t⁻¹ / 2) t :=
        (hd1.sub (hasDerivAt_id t)).add ((Real.hasDerivAt_log ht0.ne').div_const 2)
      rw [hd2.deriv, mul_inv_cancel₀ ht0.ne']
      have hlt : 0 ≤ Real.log t := Real.log_nonneg ht1.le
      have hinv : 0 ≤ t⁻¹ / 2 := by positivity
      linarith
  have hstep := hmono (Set.mem_Ici.mpr (by exact_mod_cast hn1)) (Set.mem_Ici.mpr hx) hle
  unfold chebT
  linarith

lemma chebT_ge {x : ℝ} (hx : 2 ≤ x) :
    x * Real.log x - x - Real.log x / 2 + Real.log (2 * Real.pi) / 2 ≤ chebT x := by
  set n := ⌊x⌋₊
  have hn2 : 2 ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx)
  have hlt : x < (n + 1 : ℕ) := by push_cast; exact Nat.lt_floor_add_one x
  have hfac : Real.log (((n + 1) ! : ℕ) : ℝ) = Real.log ((n ! : ℕ) : ℝ) + Real.log ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring
  have hst := Stirling.le_log_factorial_stirling (n := n + 1) (by omega)
  have hmono : MonotoneOn (fun t : ℝ => t * Real.log t - t - Real.log t / 2) (Set.Ici 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 2)
    · intro t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ici.mp ht]
      exact ((((continuousAt_id.mul (Real.continuousAt_log ht0.ne')).sub continuousAt_id).sub
        ((Real.continuousAt_log ht0.ne').div_const 2))).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      exact ((((differentiableAt_id.mul (Real.differentiableAt_log ht0.ne')).sub differentiableAt_id).sub
        ((Real.differentiableAt_log ht0.ne').div_const 2))).differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht2 : 2 < t := Set.mem_Ioi.mp ht
      have ht0 : 0 < t := by linarith
      have hd1 : HasDerivAt (fun u : ℝ => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')
      have hd2 : HasDerivAt (fun u : ℝ => u * Real.log u - u - Real.log u / 2)
          (1 * Real.log t + t * t⁻¹ - 1 - t⁻¹ / 2) t :=
        (hd1.sub (hasDerivAt_id t)).sub ((Real.hasDerivAt_log ht0.ne').div_const 2)
      rw [hd2.deriv, mul_inv_cancel₀ ht0.ne']
      have hlog2 : (693147 : ℝ) / 1000000 ≤ Real.log t :=
        log_two_bounds.1.trans (Real.log_le_log (by norm_num) ht2.le)
      have hinv : t⁻¹ / 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (by norm_num), inv_le_iff_one_le_mul₀ ht0]
        linarith
      linarith
  have hstep := hmono (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (by linarith)) hlt.le
  unfold chebT
  dsimp only [n] at hfac hst hstep ⊢
  linarith

noncomputable def chebA : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

lemma chebA_eq : chebA = 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5 := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    have : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  unfold chebA
  rw [h30]
  ring

lemma chebA_bounds : (92129 : ℝ) / 100000 ≤ chebA ∧ chebA ≤ 92130 / 100000 := by
  rw [chebA_eq]
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  constructor <;> linarith

noncomputable def chebF (x : ℝ) : ℝ :=
  chebT x + chebT (x / 30) - chebT (x / 2) - chebT (x / 3) - chebT (x / 5)

lemma chebF_le {x : ℝ} (hx : 60 ≤ x) :
    chebF x ≤ chebA * x + 5 / 2 * Real.log x - 4 := by
  have hx0 : 0 < x := by linarith
  have h1 := chebT_le (x := x) (by linarith)
  have h30 := chebT_le (x := x / 30) (by linarith)
  have h2 := chebT_ge (x := x / 2) (by linarith)
  have h3 := chebT_ge (x := x / 3) (by linarith)
  have h5 := chebT_ge (x := x / 5) (by linarith)
  rw [Real.log_div hx0.ne' (by norm_num)] at h30 h2 h3 h5
  have hpi := log_two_pi_div_two_ge
  have hlog30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    have : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hl2 := log_two_bounds.1
  have hl3 := log_three_bounds.1
  have hl5 := log_five_bounds.1
  unfold chebF chebA
  linarith

lemma chebF_ge {x : ℝ} (hx : 60 ≤ x) :
    chebA * x - 5 / 2 * Real.log x + 2 ≤ chebF x := by
  have hx0 : 0 < x := by linarith
  have h1 := chebT_ge (x := x) (by linarith)
  have h30 := chebT_ge (x := x / 30) (by linarith)
  have h2 := chebT_le (x := x / 2) (by linarith)
  have h3 := chebT_le (x := x / 3) (by linarith)
  have h5 := chebT_le (x := x / 5) (by linarith)
  rw [Real.log_div hx0.ne' (by norm_num)] at h30 h2 h3 h5
  have hpi := log_two_pi_div_two_ge
  have hlog30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    have : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hl2 := log_two_bounds.1
  have hl3 := log_three_bounds.1
  have hl5 := log_five_bounds.1
  unfold chebF chebA
  linarith

lemma log_factorial_eq_sum_log (N : ℕ) :
    Real.log ((N ! : ℕ) : ℝ) = ∑ k ∈ Icc 1 N, Real.log k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih]
    rw [show Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) by
      ext k; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp)]

lemma chebT_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) {M : ℕ} (hM : ⌊x⌋₊ ≤ M) :
    chebT x = ∑ m ∈ Icc 1 M, Chebyshev.psi (x / m) := by
  set N := ⌊x⌋₊
  have hT : chebT x = ∑ k ∈ Icc 1 N, ∑ d ∈ k.divisors, Λ d := by
    unfold chebT
    rw [log_factorial_eq_sum_log]
    refine sum_congr rfl fun k _ => (ArithmeticFunction.vonMangoldt_sum).symm
  have hswap : ∑ k ∈ Icc 1 N, ∑ d ∈ k.divisors, Λ d =
      ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / m), Λ d := by
    rw [sum_sigma', sum_sigma']
    refine sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, d⟩ hp
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hk1, hkN⟩, ⟨hdk, hk0⟩⟩ := hp
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdk (by omega)
      have hm1 : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdk) (by omega)
      have hmN : k / d ≤ N := (Nat.div_le_self k d).trans hkN
      refine ⟨⟨hm1, hmN⟩, ⟨hd1, ?_⟩⟩
      rw [Nat.le_div_iff_mul_le (by omega)]
      have heq : d * (k / d) = k := Nat.mul_div_cancel' hdk
      omega
    · intro ⟨k1, d1⟩ hp1 ⟨k2, d2⟩ hp2 heq
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp1 hp2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hq, rfl⟩
      have h1 : d1 * (k1 / d1) = k1 := Nat.mul_div_cancel' hp1.2.1
      have h2 : d1 * (k2 / d1) = k2 := Nat.mul_div_cancel' hp2.2.1
      have hk : k1 = k2 := by rw [← h1, ← h2, hq]
      subst hk
      rfl
    · intro ⟨m, d⟩ hp
      simp only [mem_sigma, mem_Icc] at hp
      obtain ⟨⟨hm1, hmN⟩, ⟨hd1, hdm⟩⟩ := hp
      have hprod : d * m ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp hdm
      refine ⟨⟨d * m, d⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
        refine ⟨⟨by nlinarith, hprod⟩, ⟨⟨m, rfl⟩, by nlinarith⟩⟩
      · simp [Nat.mul_div_cancel_left m (by omega : 0 < d)]
    · intro _ _; rfl
  have hpsi : ∀ m ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / m), Λ d = Chebyshev.psi (x / m) := by
    intro m hm
    have hm0 : 0 < m := (mem_Icc.mp hm).1
    have hfl : ⌊x / m⌋₊ = N / m := Nat.floor_div_natCast x m
    rw [Chebyshev.psi_eq_sum_Icc, hfl]
    rw [show Icc 0 (N / m) = insert 0 (Icc 1 (N / m)) by
      ext k; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [hT, hswap]
  have h1 : ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / m), Λ d = ∑ m ∈ Icc 1 N, Chebyshev.psi (x / m) :=
    sum_congr rfl hpsi
  rw [h1]
  refine sum_subset (Icc_subset_Icc_right hM) ?_
  intro m hm hnot
  simp only [mem_Icc] at hm hnot
  have hgt : N < m := by omega
  have hxm : x / m < 1 := by
    rw [div_lt_one (by exact_mod_cast (by omega : 0 < m))]
    exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hgt)
  exact Chebyshev.psi_eq_zero_of_lt_two (by linarith)

lemma chebT_div_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) {a M : ℕ} (ha : 0 < a) (hM : ⌊x⌋₊ ≤ M) :
    chebT (x / a) = ∑ m ∈ Icc 1 M, if a ∣ m then Chebyshev.psi (x / m) else 0 := by
  have hfl : ⌊x / a⌋₊ ≤ M / a := by
    rw [Nat.floor_div_natCast]
    exact Nat.div_le_div_right hM
  rw [chebT_eq_sum_psi (by positivity) hfl]
  rw [← sum_filter]
  refine sum_bij (fun k _ => a * k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_Icc, mem_filter] at hk ⊢
    refine ⟨⟨by nlinarith [hk.1], ?_⟩, dvd_mul_right a k⟩
    have := Nat.mul_div_le M a
    nlinarith [hk.2]
  · intro k1 _ k2 _ heq
    exact Nat.eq_of_mul_eq_mul_left ha heq
  · intro m hm
    simp only [mem_filter, mem_Icc] at hm
    obtain ⟨⟨hm1, hmM⟩, ⟨k, rfl⟩⟩ := hm
    refine ⟨k, ?_, rfl⟩
    simp only [mem_Icc]
    refine ⟨by nlinarith, (Nat.le_div_iff_mul_le ha).mpr (by linarith)⟩
  · intro k _
    rw [div_div, Nat.cast_mul]

def cZ (m : ℕ) : ℤ :=
  1 + (if 30 ∣ m then 1 else 0) - (if 2 ∣ m then 1 else 0) -
    (if 3 ∣ m then 1 else 0) - (if 5 ∣ m then 1 else 0)

def SZ : ℕ → ℤ
  | 0 => 0
  | m + 1 => SZ m + cZ (m + 1)

lemma cZ_periodic (m : ℕ) : cZ (m + 30) = cZ m := by
  unfold cZ
  have h30 : (30 ∣ m + 30) ↔ (30 ∣ m) := Nat.dvd_add_self_right
  have h2 : (2 ∣ m + 30) ↔ (2 ∣ m) := by omega
  have h3 : (3 ∣ m + 30) ↔ (3 ∣ m) := by omega
  have h5 : (5 ∣ m + 30) ↔ (5 ∣ m) := by omega
  simp only [h30, h2, h3, h5]

lemma SZ_add_30 (m : ℕ) : SZ (m + 30) = SZ m := by
  have h30 : SZ 30 = 0 := by decide
  induction m with
  | zero => exact h30
  | succ m ih =>
    conv_lhs => rw [show m + 1 + 30 = (m + 30) + 1 by omega, SZ]
    conv_rhs => rw [SZ]
    rw [ih, show m + 30 + 1 = (m + 1) + 30 by omega, cZ_periodic]

lemma SZ_mod_30 (m : ℕ) : SZ m = SZ (m % 30) := by
  have h : ∀ q r, SZ (r + 30 * q) = SZ r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [show r + 30 * (q + 1) = (r + 30 * q) + 30 by omega, SZ_add_30, ih]
  conv_lhs => rw [← Nat.mod_add_div m 30]
  exact h (m / 30) (m % 30)

lemma SZ_bounds (m : ℕ) : 0 ≤ SZ m ∧ SZ m ≤ 1 := by
  rw [SZ_mod_30]
  have hfin : ∀ r : Fin 30, 0 ≤ SZ r.val ∧ SZ r.val ≤ 1 := by decide
  exact hfin ⟨m % 30, Nat.mod_lt m (by decide)⟩

lemma SZ_succ (m : ℕ) : SZ (m + 1) - SZ m = cZ (m + 1) := by
  simp [SZ]

lemma abel_sum_Icc (S a : ℕ → ℝ) (hS0 : S 0 = 0) (M : ℕ) :
    ∑ m ∈ Icc 1 M, (S m - S (m - 1)) * a m =
      (∑ m ∈ Icc 1 M, S m * (a m - a (m + 1))) + S M * a (M + 1) := by
  induction M with
  | zero => simp [hS0]
  | succ M ih =>
    rw [show Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) by
      ext j; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp), sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    ring

lemma chebF_eq_abel {x : ℝ} (hx : 0 ≤ x) {M : ℕ} (hM : ⌊x⌋₊ ≤ M) :
    chebF x = ∑ m ∈ Icc 1 M, (SZ m : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) := by
  have h1 := chebT_eq_sum_psi hx hM
  have h30 := chebT_div_eq_sum_psi hx (by decide : 0 < 30) hM
  have h2 := chebT_div_eq_sum_psi hx (by decide : 0 < 2) hM
  have h3 := chebT_div_eq_sum_psi hx (by decide : 0 < 3) hM
  have h5 := chebT_div_eq_sum_psi hx (by decide : 0 < 5) hM
  simp only [Nat.cast_ofNat] at h30 h2 h3 h5
  have hF : chebF x = ∑ m ∈ Icc 1 M, ((SZ m : ℝ) - (SZ (m - 1) : ℝ)) * Chebyshev.psi (x / m) := by
    unfold chebF
    rw [h1, h30, h2, h3, h5, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hdiff : (SZ (k + 1) : ℝ) - (SZ k : ℝ) = (cZ (k + 1) : ℝ) := by
      exact_mod_cast SZ_succ k
    rw [Nat.succ_sub_one, hdiff]
    unfold cZ
    push_cast
    split_ifs <;> ring
  rw [hF, abel_sum_Icc (fun m => (SZ m : ℝ)) (fun m => Chebyshev.psi (x / m)) (by simp [SZ])]
  have hzero : Chebyshev.psi (x / (M + 1 : ℕ)) = 0 := by
    apply Chebyshev.psi_eq_zero_of_lt_two
    have hlt : x / (M + 1 : ℕ) < 1 := by
      rw [div_lt_one (by positivity)]
      exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast Nat.succ_le_succ hM)
    linarith
  rw [hzero, mul_zero, add_zero]

lemma chebF_le_psi {x : ℝ} (hx : 0 ≤ x) : chebF x ≤ Chebyshev.psi x := by
  set M := max 1 ⌊x⌋₊
  have hM : ⌊x⌋₊ ≤ M := le_max_right _ _
  rw [chebF_eq_abel hx hM]
  have hle : ∑ m ∈ Icc 1 M, (SZ m : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) ≤
      ∑ m ∈ Icc 1 M, (1 : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) := by
    refine sum_le_sum fun m hm => ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hnonneg : 0 ≤ Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ)) := by
      have hdiv : x / ((m + 1 : ℕ) : ℝ) ≤ x / (m : ℝ) :=
        div_le_div_of_nonneg_left hx (by positivity) (by exact_mod_cast Nat.le_succ m)
      linarith [Chebyshev.psi_mono hdiv]
    have hS1 : (SZ m : ℝ) ≤ 1 := by exact_mod_cast (SZ_bounds m).2
    exact mul_le_mul_of_nonneg_right hS1 hnonneg
  have htele : ∀ K : ℕ, 1 ≤ K →
      ∑ m ∈ Icc 1 K, (1 : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) =
        Chebyshev.psi x - Chebyshev.psi (x / (K + 1 : ℕ)) := by
    intro K hK
    induction K with
    | zero => omega
    | succ K ih =>
      by_cases hK0 : K = 0
      · subst hK0; simp; norm_num
      · rw [show Icc 1 (K + 1) = insert (K + 1) (Icc 1 K) by
          ext j; simp only [mem_Icc, mem_insert]; omega]
        rw [sum_insert (by simp), ih (by omega)]
        ring
  have hzero : Chebyshev.psi (x / (M + 1 : ℕ)) = 0 := by
    apply Chebyshev.psi_eq_zero_of_lt_two
    have hlt : x / (M + 1 : ℕ) < 1 := by
      rw [div_lt_one (by positivity)]
      exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast Nat.succ_le_succ hM)
    linarith
  have hM1 : 1 ≤ M := le_max_left _ _
  linarith [hle, htele M hM1, hzero]

lemma psi_sub_le_chebF {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) + Chebyshev.psi (x / 7) - Chebyshev.psi (x / 10) ≤ chebF x := by
  set M := max 10 ⌊x⌋₊
  have hM : ⌊x⌋₊ ≤ M := le_max_right _ _
  have hM10 : 10 ≤ M := le_max_left _ _
  rw [chebF_eq_abel hx hM]
  have hsub : Icc 1 9 ⊆ Icc 1 M := Icc_subset_Icc_right (by omega)
  have hge : ∑ m ∈ Icc 1 9, (SZ m : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) ≤
      ∑ m ∈ Icc 1 M, (SZ m : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) := by
    refine sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hnonneg : 0 ≤ Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ)) := by
      have hdiv : x / ((m + 1 : ℕ) : ℝ) ≤ x / (m : ℝ) :=
        div_le_div_of_nonneg_left hx (by positivity) (by exact_mod_cast Nat.le_succ m)
      linarith [Chebyshev.psi_mono hdiv]
    have hS0 : (0 : ℝ) ≤ (SZ m : ℝ) := by exact_mod_cast (SZ_bounds m).1
    exact mul_nonneg hS0 hnonneg
  have h9 : ∑ m ∈ Icc 1 9, (SZ m : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) =
      Chebyshev.psi x - Chebyshev.psi (x / 6) + Chebyshev.psi (x / 7) - Chebyshev.psi (x / 10) := by
    have hsum9 : ∀ f : ℕ → ℝ, ∑ m ∈ Icc 1 9, f m =
        f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
      intro f
      have hstep : ∀ k, 1 ≤ k → ∑ m ∈ Icc 1 (k + 1), f m = (∑ m ∈ Icc 1 k, f m) + f (k + 1) := by
        intro k hk
        rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
          ext j; simp only [mem_Icc, mem_insert]; omega]
        rw [sum_insert (by simp), add_comm]
      rw [hstep 8 (by decide), hstep 7 (by decide), hstep 6 (by decide), hstep 5 (by decide),
        hstep 4 (by decide), hstep 3 (by decide), hstep 2 (by decide), hstep 1 (by decide)]
      simp
    rw [hsum9]
    have hS : SZ 1 = 1 ∧ SZ 2 = 1 ∧ SZ 3 = 1 ∧ SZ 4 = 1 ∧ SZ 5 = 1 ∧
        SZ 6 = 0 ∧ SZ 7 = 1 ∧ SZ 8 = 1 ∧ SZ 9 = 1 := by decide
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2]
    norm_num
    ring
  linarith

lemma psi_ge_cheb {x : ℝ} (hx : 60 ≤ x) :
    (92129 : ℝ) / 100000 * x - 5 / 2 * Real.log x + 2 ≤ Chebyshev.psi x := by
  have h1 := chebF_ge hx
  have h2 := chebF_le_psi (x := x) (by linarith)
  have hA := chebA_bounds.1
  nlinarith

def isPowAux (fuel p k : ℕ) : Bool :=
  match fuel with
  | 0 => k == 1
  | fuel + 1 => if k == 1 then true else if k % p == 0 then isPowAux fuel p (k / p) else false

lemma isPowAux_pow (fuel p e : ℕ) (hp : 2 ≤ p) (he : e ≤ fuel) :
    isPowAux fuel p (p ^ e) = true := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by omega
    subst this; rfl
  | succ fuel ih =>
    cases e with
    | zero => simp [isPowAux]
    | succ e =>
      have hne : p ^ (e + 1) ≠ 1 := by
        have : 2 ≤ p ^ (e + 1) := le_trans hp (Nat.le_self_pow (Nat.succ_ne_zero e) p)
        omega
      have hmod : p ^ (e + 1) % p = 0 := by
        rw [pow_succ]; exact Nat.mul_mod_left _ _
      have hdiv : p ^ (e + 1) / p = p ^ e := by
        rw [pow_succ]; exact Nat.mul_div_cancel _ (by omega)
      simp only [isPowAux, beq_iff_eq, hne, ↓reduceIte, hmod, hdiv]
      exact ih e (by omega)

def mangoldtHi (k : ℕ) : ℕ :=
  if k ≤ 1 then 0
  else
    let p := firstDiv k smallPrimes73
    if isPowAux 14 p k then logHi p else 0

lemma vonMangoldt_le_mangoldtHi {k : ℕ} (hk : k ≤ 5400) :
    Λ k ≤ ((mangoldtHi k : ℕ) : ℝ) / 1000000 := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  split_ifs with hpp
  · obtain ⟨p, e, hp, he, rfl⟩ := hpp
    have hpN : p.Prime := hp.nat_prime
    have h2p : 2 ≤ p := hpN.two_le
    have hk2 : ¬ (p ^ e ≤ 1) := by
      have : 2 ≤ p ^ e := le_trans h2p (Nat.le_self_pow (by omega) p)
      omega
    have hmf : (p ^ e).minFac = p := by
      have h2 := Nat.minFac_dvd (p ^ e)
      have h3 : (p ^ e).minFac.Prime := Nat.minFac_prime (by omega)
      exact (hpN.dvd_iff_eq h3.ne_one).mp (h3.dvd_of_dvd_pow h2) |>.symm
    have hfd : firstDiv (p ^ e) smallPrimes73 = p :=
      firstDiv_smallPrimes73_prime_pow hpN (by omega) hk
    have he14 : e ≤ 14 := by
      by_contra hgt
      have h15 : 15 ≤ e := by omega
      have : 2 ^ 15 ≤ p ^ e := le_trans (Nat.pow_le_pow_right (by decide) h15) (Nat.pow_le_pow_left h2p e)
      omega
    have hpow : isPowAux 14 p (p ^ e) = true := isPowAux_pow 14 p e h2p he14
    unfold mangoldtHi
    rw [if_neg hk2, hfd, if_pos hpow, hmf]
    exact le_logHi (by omega)
  · positivity

def checkPsiUp (steps k acc : ℕ) : Bool :=
  match steps with
  | 0 => true
  | steps + 1 =>
    let acc' := acc + mangoldtHi k
    decide (acc' ≤ 1085000 * k) && checkPsiUp steps (k + 1) acc'

lemma checkPsiUp_sound (steps k acc : ℕ)
    (hacc : acc = ∑ j ∈ Icc 1 (k - 1), mangoldtHi j) (hk : 1 ≤ k)
    (h : checkPsiUp steps k acc = true) :
    ∀ n, k ≤ n → n < k + steps → ∑ j ∈ Icc 1 n, mangoldtHi j ≤ 1085000 * n := by
  induction steps generalizing k acc with
  | zero => intro n h1 h2; omega
  | succ steps ih =>
    simp only [checkPsiUp, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hle, hrest⟩ := h
    have hsum_k : acc + mangoldtHi k = ∑ j ∈ Icc 1 k, mangoldtHi j := by
      rw [hacc, show Icc 1 k = insert k (Icc 1 (k - 1)) by
        ext j; simp only [mem_Icc, mem_insert]; omega]
      rw [sum_insert (by simp; omega), add_comm]
    intro n hn1 hn2
    by_cases hnk : n = k
    · subst hnk; linarith
    · exact ih (k + 1) (acc + mangoldtHi k) (by simpa using hsum_k) (by omega) hrest n (by omega) (by omega)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
lemma checkPsiUp_5400 : checkPsiUp 5400 1 0 = true := by decide

lemma psi_le_linear_base {n : ℕ} (hn : n ≤ 5400) :
    Chebyshev.psi n ≤ (1085 : ℝ) / 1000 * n := by
  by_cases hn0 : n = 0
  · subst hn0; simp [Chebyshev.psi_zero]
  have h1 : ∑ j ∈ Icc 1 n, mangoldtHi j ≤ 1085000 * n :=
    checkPsiUp_sound 5400 1 0 (by simp) le_rfl checkPsiUp_5400 n (by omega) (by omega)
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  rw [show Icc 0 n = insert 0 (Icc 1 n) by ext j; simp only [mem_Icc, mem_insert]; omega]
  rw [sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  calc
    ∑ j ∈ Icc 1 n, Λ j ≤ ∑ j ∈ Icc 1 n, ((mangoldtHi j : ℕ) : ℝ) / 1000000 :=
      sum_le_sum fun j hj => vonMangoldt_le_mangoldtHi (by have := (mem_Icc.mp hj).2; omega)
    _ = ((∑ j ∈ Icc 1 n, mangoldtHi j : ℕ) : ℝ) / 1000000 := by rw [← sum_div]; push_cast; rfl
    _ ≤ ((1085000 * n : ℕ) : ℝ) / 1000000 := by gcongr
    _ = 1085 / 1000 * n := by push_cast; ring

lemma psi_le_linear_nat : ∀ n : ℕ, Chebyshev.psi n ≤ (1085 : ℝ) / 1000 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 5400
    · exact psi_le_linear_base hsmall
    have hn : 5401 ≤ n := by omega
    have hnr : (5401 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsub := psi_sub_le_chebF (x := (n : ℝ)) (by positivity)
    have hF7_le : chebF ((n : ℝ) / 7) ≤ Chebyshev.psi ((n : ℝ) / 7) := chebF_le_psi (by positivity)
    have hFn := chebF_le (x := (n : ℝ)) (by linarith)
    have hF7 := chebF_ge (x := (n : ℝ) / 7) (by linarith)
    have h6 : Chebyshev.psi ((n : ℝ) / 6) ≤ (1085 : ℝ) / 1000 * ((n : ℝ) / 6) := by
      rw [Chebyshev.psi_eq_psi_coe_floor]
      have hlt : ⌊(n : ℝ) / 6⌋₊ < n := by
        rw [Nat.floor_div_ofNat, Nat.floor_natCast]; omega
      exact (ih _ hlt).trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
    have h10 : Chebyshev.psi ((n : ℝ) / 10) ≤ (1085 : ℝ) / 1000 * ((n : ℝ) / 10) := by
      rw [Chebyshev.psi_eq_psi_coe_floor]
      have hlt : ⌊(n : ℝ) / 10⌋₊ < n := by
        rw [Nat.floor_div_ofNat, Nat.floor_natCast]; omega
      exact (ih _ hlt).trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
    have hA_hi := chebA_bounds.2
    have hA_mul : chebA * (6 * (n : ℝ) / 7) ≤ (92130 : ℝ) / 100000 * (6 * (n : ℝ) / 7) :=
      mul_le_mul_of_nonneg_right hA_hi (by positivity)
    have hl7 := log_seven_bounds.1
    have hlog_div : Real.log ((n : ℝ) / 7) = Real.log n - Real.log 7 :=
      Real.log_div (by positivity) (by norm_num)
    rw [hlog_div] at hF7
    have hlogn : Real.log (n : ℝ) ≤ (7595 : ℝ) / 1000 + (n : ℝ) / 5401 := by
      have h5401 : Real.log (5401 : ℝ) ≤ 8595 / 1000 := by
        have h := le_logHi (k := 5401) (by decide)
        simp only [Nat.cast_ofNat] at h
        have hv : logHi 5401 ≤ 8595000 := by decide
        have hv' : ((logHi 5401 : ℕ) : ℝ) ≤ 8595000 := by exact_mod_cast hv
        linarith
      have hsub1 : Real.log ((n : ℝ) / 5401) ≤ (n : ℝ) / 5401 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hsplit : Real.log (n : ℝ) = Real.log 5401 + Real.log ((n : ℝ) / 5401) := by
        rw [Real.log_div (by positivity) (by norm_num)]; ring
      linarith
    have hA_split : chebA * (n : ℝ) - chebA * ((n : ℝ) / 7) = chebA * (6 * (n : ℝ) / 7) := by ring
    linarith

lemma psi_le_linear {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ (1085 : ℝ) / 1000 * x := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  exact (psi_le_linear_nat ⌊x⌋₊).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by norm_num))

lemma nagura_large {x : ℕ} (hx : 8600 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 5 * p ≤ 6 * x := by
  set y : ℝ := 6 * (x : ℝ) / 5
  have hxr : (8600 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hyr : (10320 : ℝ) ≤ y := by dsimp only [y]; linarith
  have hy0 : 0 < y := by linarith
  have hsq_ge : (101 : ℝ) ≤ √y := by
    rw [Real.le_sqrt (by norm_num) hy0.le]; norm_num; linarith
  have hsq_pos : 0 < √y := by linarith
  have hy_eq : √y * √y = y := Real.mul_self_sqrt hy0.le
  have h13 : y ^ (3 : ℝ)⁻¹ ≤ √y / 4 := by
    have hpow : (y ^ (3 : ℝ)⁻¹) ^ 3 ≤ (√y / 4) ^ 3 := by
      have hL : (y ^ (3 : ℝ)⁻¹) ^ 3 = y := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
      have hR : (√y / 4) ^ 3 = y * √y / 64 := by
        calc (√y / 4) ^ 3 = (√y * √y) * √y / 64 := by ring
        _ = y * √y / 64 := by rw [hy_eq]
      rw [hL, hR]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hpow
  have h15 : y ^ (5 : ℝ)⁻¹ ≤ √y / 10 := by
    have hpow : (y ^ (5 : ℝ)⁻¹) ^ 5 ≤ (√y / 10) ^ 5 := by
      have hL : (y ^ (5 : ℝ)⁻¹) ^ 5 = y := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
      have hR : (√y / 10) ^ 5 = y * y * √y / 100000 := by
        calc (√y / 10) ^ 5 = (√y * √y) * (√y * √y) * √y / 100000 := by ring
        _ = y * y * √y / 100000 := by rw [hy_eq]
      rw [hL, hR]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hpow
  have hlogy : Real.log y ≤ 73 / 10 + 2 * √y / 100 := by
    have h10000 : Real.log (10000 : ℝ) ≤ 93 / 10 := by
      have h := le_logHi (k := 10000) (by decide)
      simp only [Nat.cast_ofNat] at h
      have hv : logHi 10000 ≤ 9300000 := by decide
      have hv' : ((logHi 10000 : ℕ) : ℝ) ≤ 9300000 := by exact_mod_cast hv
      linarith
    have hsub : Real.log (√y / 100) ≤ √y / 100 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hsplit : Real.log y = Real.log 10000 + 2 * Real.log (√y / 100) := by
      have hmul : y = 10000 * (√y / 100) ^ 2 := by
        calc y = √y * √y := hy_eq.symm
        _ = 10000 * (√y / 100) ^ 2 := by ring
      conv_lhs => rw [hmul]
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    linarith
  have hpsi_y := psi_ge_cheb (x := y) (by linarith)
  have hdiff_y := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi y
  have hpsi_2 := psi_le_linear (x := y ^ (2 : ℝ)⁻¹) (by positivity)
  have hpsi_3 := psi_le_linear (x := y ^ (3 : ℝ)⁻¹) (by positivity)
  have hpsi_5 := psi_le_linear (x := y ^ (5 : ℝ)⁻¹) (by positivity)
  rw [← one_div, ← Real.sqrt_eq_rpow] at hpsi_2 hdiff_y
  have hth_x : Chebyshev.theta x ≤ (1085 : ℝ) / 1000 * x :=
    (Chebyshev.theta_le_psi x).trans (psi_le_linear (by positivity))
  have htheta_lt : Chebyshev.theta x < Chebyshev.theta y := by
    have hy_def : y = 6 * (x : ℝ) / 5 := rfl
    nlinarith [hy_def, hy_eq, hsq_ge, sq_nonneg (√y - 101), hpsi_y, hdiff_y, hpsi_2, hpsi_3, hpsi_5, h13, h15, hlogy, hth_x]
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast] at htheta_lt
  by_contra hno
  push_neg at hno
  have hsub : (Icc 0 ⌊y⌋₊).filter Nat.Prime ⊆ (Icc 0 x).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Icc] at hp ⊢
    refine ⟨⟨Nat.zero_le p, ?_⟩, hp.2⟩
    by_contra hgt
    have h5p : 5 * p ≤ 6 * x := by
      have hp_le : (p : ℝ) ≤ y := (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hy0.le)
      have : (5 * p : ℝ) ≤ 6 * (x : ℝ) := by dsimp only [y] at hp_le; linarith
      exact_mod_cast this
    exact (hno p hp.2 (by omega)).not_ge h5p
  have hle : ∑ p ∈ (Icc 0 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) ≤
      ∑ p ∈ (Icc 0 x).filter Nat.Prime, Real.log (p : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
  linarith

def naguraLadder : List ℕ :=
  [29, 31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251, 293,
   349, 409, 487, 577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903,
   3469, 4159, 4987, 5981, 7177, 8609]

def checkNaguraLadder (a : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => decide (2 ≤ p) && decide (p < 32400) && (firstDiv p smallPrimes179 == p) &&
      decide (a < p) && decide (5 * p ≤ 6 * a) && checkNaguraLadder p ps

lemma checkNaguraLadder_sound (a : ℕ) (L : List ℕ) (h : checkNaguraLadder a L = true) :
    ∀ x, a ≤ x → x < L.getLastD a → ∃ p : ℕ, p.Prime ∧ x < p ∧ 5 * p ≤ 6 * x := by
  induction L generalizing a with
  | nil => intro x h1 h2; simp at h2; omega
  | cons p ps ih =>
    simp only [checkNaguraLadder, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hp2, hphi⟩, hfd⟩, hap⟩, h5p⟩, hrest⟩ := h
    have hp : p.Prime := prime_of_firstDiv_smallPrimes179 hp2 hphi hfd
    intro x hax hxlast
    by_cases hxp : x < p
    · exact ⟨p, hp, hxp, by omega⟩
    · cases ps with
      | nil => simp at hxlast; omega
      | cons q qs =>
        have hlast : (p :: q :: qs).getLastD a = (q :: qs).getLastD p := by
          simp only [List.getLastD, List.getLast?_cons_cons]
          exact getLastD_cons_eq q a p qs
        rw [hlast] at hxlast
        exact ih p hrest x (by omega) hxlast

lemma checkNaguraLadder_ok : checkNaguraLadder 25 naguraLadder = true := by decide

lemma nagura_exists_prime {x : ℕ} (hx : 25 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 5 * p ≤ 6 * x := by
  by_cases hbig : 8600 ≤ x
  · exact nagura_large hbig
  · exact checkNaguraLadder_sound 25 naguraLadder checkNaguraLadder_ok x hx (by
      have : naguraLadder.getLastD 25 = 8609 := by decide
      omega)

lemma h4_first_of_le_six_mul {n i : ℕ} (hi : 35 ≤ i) (hn : 2 * i + 2 ≤ n) (hle : n ≤ 6 * i) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p + i := by
  obtain ⟨p, hp, hlt, h5p⟩ := nagura_exists_prime (x := n - i) (by omega)
  exact ⟨p, hp, by omega, by omega⟩

/- ### Prime counting upper bounds for i >= 500 -/

lemma primeCounting_le_self (n : ℕ) : Nat.primeCounting n ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hsub : Nat.primesLE n ⊆ Icc 1 n := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    exact mem_Icc.mpr ⟨hp.2.one_le, hp.1⟩
  calc
    #(Nat.primesLE n) ≤ #(Icc 1 n) := card_le_card hsub
    _ = n := by rw [Nat.card_Icc]; omega

lemma primeCounting_le_153 {i : ℕ} (hi : 2500 ≤ i) :
    ((Nat.primeCounting (i - 1) : ℕ) : ℝ) ≤ (153 : ℝ) / 100 * (i : ℝ) / Real.log i := by
  set x : ℝ := ((i - 1 : ℕ) : ℝ)
  have hx_ge : (2499 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast (by omega : 2499 ≤ i - 1)
  have hx0 : 0 < x := by linarith
  set a : ℝ := √x
  have ha_ge : (499 : ℝ) / 10 ≤ a := by
    dsimp only [a]; rw [Real.le_sqrt (by norm_num) hx0.le]; norm_num; linarith
  have ha_pos : 0 < a := by linarith
  have ha_le_x : a ≤ x := Real.sqrt_le_left hx0.le |>.mpr (by nlinarith)
  have hax_eq : a * a = x := Real.mul_self_sqrt hx0.le
  have hlog2499 : (782 : ℝ) / 100 ≤ Real.log x := by
    have h1 := logLo_le (k := 2499) (by decide)
    simp only [Nat.cast_ofNat] at h1
    have h2 : 7820000 ≤ logLo 2499 := by decide
    have h2' : (7820000 : ℝ) ≤ (logLo 2499 : ℝ) := by exact_mod_cast h2
    have h3 : Real.log 2499 ≤ Real.log x := Real.log_le_log (by norm_num) hx_ge
    linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hloga : Real.log a = Real.log x / 2 := Real.log_sqrt hx0.le
  have hloga_ge : (391 : ℝ) / 100 ≤ Real.log a := by linarith
  have habel_x := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := x) (by linarith)
  have habel_a := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := a) (by linarith)
  have hint_x : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
      MeasureTheory.volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq x)
  have hint_a : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
      MeasureTheory.volume 2 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq a)
  have hint_ax : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
      MeasureTheory.volume a x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha_le_x).mpr
      ((Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
        (Set.Icc_subset_Icc (by linarith) le_rfl))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_a hint_ax
  have hdiff_pi : ((Nat.primeCounting (i - 1) : ℕ) : ℝ) - ((Nat.primeCounting ⌊a⌋₊ : ℕ) : ℝ) =
      Chebyshev.theta x / Real.log x - Chebyshev.theta a / Real.log a +
        ∫ t in a..x, Chebyshev.theta t / (t * Real.log t ^ 2) := by
    have hflx : ⌊x⌋₊ = i - 1 := Nat.floor_natCast (i - 1)
    rw [← hflx, habel_x, habel_a, ← hsplit]
    ring
  have hpi_a : ((Nat.primeCounting ⌊a⌋₊ : ℕ) : ℝ) ≤ a :=
    (Nat.cast_le.mpr (primeCounting_le_self ⌊a⌋₊)).trans (Nat.floor_le ha_pos.le)
  have hth_a_nn : 0 ≤ Chebyshev.theta a / Real.log a :=
    div_nonneg (Chebyshev.theta_nonneg a) (by linarith)
  have hth_x : Chebyshev.theta x / Real.log x ≤ (1085 : ℝ) / 1000 * x / Real.log x := by
    have h1 := (Chebyshev.theta_le_psi x).trans (psi_le_linear hx0.le)
    exact div_le_div_of_nonneg_right h1 hlogx_pos.le
  -- Bound integral_a^x theta(t)/(t * log(t)^2) dt via FTC on G(t) = t / log(t)^2
  let G : ℝ → ℝ := fun t => t / Real.log t ^ 2
  let G' : ℝ → ℝ := fun t => (1 - 2 / Real.log t) / Real.log t ^ 2
  have hG_deriv : ∀ t ∈ Set.uIcc a x, HasDerivAt G (G' t) t := by
    intro t ht
    rw [Set.uIcc_of_le ha_le_x] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlogt_ge : (391 : ℝ) / 100 ≤ Real.log t :=
      hloga_ge.trans (Real.log_le_log ha_pos ht.1)
    have hlogt_ne : Real.log t ≠ 0 := by linarith
    have hd_log2 := (Real.hasDerivAt_log ht0.ne').pow 2
    have hd_div := (hasDerivAt_id t).div hd_log2 (pow_ne_zero 2 hlogt_ne)
    dsimp only [id_eq, Pi.pow_apply] at hd_div
    have hdeq : (1 * Real.log t ^ 2 - t * (((2 : ℕ) : ℝ) * Real.log t ^ (2 - 1) * t⁻¹)) / (Real.log t ^ 2) ^ 2 =
        G' t := by
      dsimp only [G']
      norm_num
      field_simp
    rwa [hdeq] at hd_div
  have hint_G' : IntervalIntegrable G' MeasureTheory.volume a x := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le ha_le_x] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlogt_ne : Real.log t ≠ 0 := by
      have := hloga_ge.trans (Real.log_le_log ha_pos ht.1); linarith
    exact (((continuousAt_const.sub (continuousAt_const.div (Real.continuousAt_log ht0.ne') hlogt_ne)).div
      ((Real.continuousAt_log ht0.ne').pow 2) (pow_ne_zero 2 hlogt_ne))).continuousWithinAt
  have hint_bound : ∫ t in a..x, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
      ((1085 : ℝ) / 1000 / (488 / 1000)) * (x / Real.log x ^ 2) := by
    have hmono_int : ∫ t in a..x, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
        ∫ t in a..x, ((1085 : ℝ) / 1000 / (488 / 1000)) * G' t := by
      refine intervalIntegral.integral_mono_on ha_le_x hint_ax (hint_G'.const_mul _) fun t ht => ?_
      have ht0 : 0 < t := by linarith [ht.1]
      have hlogt_ge : (391 : ℝ) / 100 ≤ Real.log t :=
        hloga_ge.trans (Real.log_le_log ha_pos ht.1)
      have hlogt_pos : 0 < Real.log t := by linarith
      have hth_t : Chebyshev.theta t ≤ (1085 : ℝ) / 1000 * t :=
        (Chebyshev.theta_le_psi t).trans (psi_le_linear ht0.le)
      have h1sub : (488 : ℝ) / 1000 ≤ 1 - 2 / Real.log t := by
        have : 2 / Real.log t ≤ 2 / (391 / 100) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogt_ge
        linarith
      have hstep1 : Chebyshev.theta t / (t * Real.log t ^ 2) ≤ (1085 : ℝ) / 1000 / Real.log t ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hlogt_pos]
      have hstep2 : (1085 : ℝ) / 1000 / Real.log t ^ 2 ≤
          ((1085 : ℝ) / 1000 / (488 / 1000)) * ((1 - 2 / Real.log t) / Real.log t ^ 2) := by
        have hpos_l2 : 0 < Real.log t ^ 2 := sq_pos_of_pos hlogt_pos
        rw [show ((1085 : ℝ) / 1000 / (488 / 1000)) * ((1 - 2 / Real.log t) / Real.log t ^ 2) =
            ((1085 : ℝ) / 1000 * ((1 - 2 / Real.log t) / (488 / 1000))) / Real.log t ^ 2 by ring]
        apply div_le_div_of_nonneg_right _ hpos_l2.le
        have hge1 : 1 ≤ (1 - 2 / Real.log t) / (488 / 1000) := (one_le_div (by norm_num)).mpr h1sub
        nlinarith
      exact hstep1.trans hstep2
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_G'] at hmono_int
    have hGa_nn : 0 ≤ G a := by dsimp only [G]; positivity
    dsimp only [G] at hmono_int hGa_nn
    nlinarith
  have hint_le : ∫ t in a..x, Chebyshev.theta t / (t * Real.log t ^ 2) ≤ (285 : ℝ) / 1000 * x / Real.log x := by
    have h1 : (x / Real.log x ^ 2) ≤ (x / Real.log x) / (782 / 100) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hlog2499 (by positivity : 0 ≤ x * Real.log x)
      nlinarith [hmul]
    have h2 : ((1085 : ℝ) / 1000 / (488 / 1000)) * (x / Real.log x ^ 2) ≤
        (285 : ℝ) / 1000 * x / Real.log x := by
      have hpx : 0 ≤ x / Real.log x := by positivity
      calc
        ((1085 : ℝ) / 1000 / (488 / 1000)) * (x / Real.log x ^ 2)
            ≤ ((1085 : ℝ) / 1000 / (488 / 1000)) * ((x / Real.log x) / (782 / 100)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ (285 : ℝ) / 1000 * (x / Real.log x) := by nlinarith
        _ = (285 : ℝ) / 1000 * x / Real.log x := by ring
    exact hint_bound.trans h2
  have ha_le_div : a ≤ (16 : ℝ) / 100 * x / Real.log x := by
    rw [le_div_iff₀ hlogx_pos]
    have hlog2499_hi : Real.log (2499 : ℝ) ≤ 783 / 100 := by
      have h := le_logHi (k := 2499) (by decide)
      simp only [Nat.cast_ofNat] at h
      have hv : logHi 2499 ≤ 7830000 := by decide
      have hv' : ((logHi 2499 : ℕ) : ℝ) ≤ 7830000 := by exact_mod_cast hv
      linarith
    have hsub : Real.log (a / (499 / 10)) ≤ a / (499 / 10) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlogx_ub : Real.log x ≤ 783 / 100 + 2 * (a / (499 / 10) - 1) := by
      have hle_mul : x ≤ 2499 * (a / (499 / 10)) ^ 2 := by
        have h1 : (499 / 10 : ℝ) ^ 2 ≤ 2499 := by norm_num
        calc x = a * a := hax_eq.symm
        _ = (499 / 10) ^ 2 * (a / (499 / 10)) ^ 2 := by ring
        _ ≤ 2499 * (a / (499 / 10)) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have hll := Real.log_le_log hx0 hle_mul
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hll
      push_cast at hll
      linarith
    have ha_log : Real.log x ≤ (16 : ℝ) / 100 * a := by linarith
    nlinarith [hax_eq, ha_pos]
  have hpi_x : ((Nat.primeCounting (i - 1) : ℕ) : ℝ) ≤ (153 : ℝ) / 100 * x / Real.log x := by
    have hsum_c : (1085 : ℝ) / 1000 * x / Real.log x + 285 / 1000 * x / Real.log x +
        16 / 100 * x / Real.log x = 153 / 100 * x / Real.log x := by ring
    linarith [hdiff_pi, hpi_a, hth_a_nn, hth_x, hint_le, ha_le_div, hsum_c]
  -- Finally show x / log x <= i / log i (since t / log t is increasing on [3, inf))
  have hmono_t : x / Real.log x ≤ (i : ℝ) / Real.log i := by
    have hxi : x ≤ (i : ℝ) := by dsimp only [x]; exact_mod_cast (by omega : i - 1 ≤ i)
    have hmon : MonotoneOn (fun t : ℝ => t / Real.log t) (Set.Ici 3) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 3)
      · intro t ht
        have ht0 : 0 < t := by linarith [Set.mem_Ici.mp ht]
        have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [Set.mem_Ici.mp ht])).ne'
        exact (continuousAt_id.div (Real.continuousAt_log ht0.ne') hlt).continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
        have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [Set.mem_Ioi.mp ht])).ne'
        exact (differentiableAt_id.div (Real.differentiableAt_log ht0.ne') hlt).differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht3 : 3 < t := Set.mem_Ioi.mp ht
        have ht0 : 0 < t := by linarith
        have hlt : 1 < Real.log t := by
          have h3 := log_three_bounds.1
          have := Real.log_le_log (by norm_num) ht3.le
          linarith
        have hd : HasDerivAt (fun u : ℝ => u / Real.log u) ((1 * Real.log t - t * t⁻¹) / Real.log t ^ 2) t :=
          (hasDerivAt_id t).div (Real.hasDerivAt_log ht0.ne') (by linarith)
        rw [hd.deriv, mul_inv_cancel₀ ht0.ne']
        have hnum : 0 ≤ 1 * Real.log t - 1 := by linarith
        positivity
    exact hmon (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hxi
  have hfinal : (153 : ℝ) / 100 * x / Real.log x ≤ (153 : ℝ) / 100 * (i : ℝ) / Real.log i := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hmono_t (by norm_num)
  exact hpi_x.trans hfinal

def checkPiUp (steps i cnt : ℕ) : Bool :=
  match steps with
  | 0 => true
  | steps + 1 =>
    let cnt' := cnt + (if decide (2 ≤ i - 1) && (firstDiv (i - 1) smallPrimes73 == i - 1) then 1 else 0)
    (decide (i < 500) || decide (cnt' * logHi i ≤ 1200000 * i)) && checkPiUp steps (i + 1) cnt'

lemma checkPiUp_sound (steps i cnt : ℕ) (hi1 : 1 ≤ i) (hlim : i + steps ≤ 2501)
    (hcnt : cnt = Nat.primeCounting (i - 2))
    (h : checkPiUp steps i cnt = true) :
    ∀ j, i ≤ j → j < i + steps → 500 ≤ j →
      Nat.primeCounting (j - 1) * logHi j ≤ 1200000 * j := by
  induction steps generalizing i cnt with
  | zero => intro j h1 h2; omega
  | succ steps ih =>
    dsimp only [checkPiUp] at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hok, hrest⟩ := h
    have hstep_cnt : cnt + (if decide (2 ≤ i - 1) && (firstDiv (i - 1) smallPrimes73 == i - 1) then 1 else 0) =
        Nat.primeCounting (i - 1) := by
      rw [hcnt]
      by_cases hi2 : i = 1
      · subst hi2; simp [Nat.primeCounting, Nat.primeCounting']
      · have hpi_eq : Nat.primeCounting (i - 1) = Nat.primeCounting (i - 2) + if (i - 1).Prime then 1 else 0 := by
          rw [show i - 1 = (i - 2) + 1 by omega]
          simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
        rw [hpi_eq]
        congr 1
        by_cases h2 : 2 ≤ i - 1
        · have hiff := prime_iff_firstDiv_smallPrimes73 h2 (by omega : i - 1 ≤ 5400)
          simp only [h2, decide_true, Bool.true_and, beq_iff_eq]
          by_cases hp : (i - 1).Prime
          · rw [if_pos (hiff.mp hp), if_pos hp]
          · rw [if_neg (fun hm => hp (hiff.mpr hm)), if_neg hp]
        · have hnp : ¬ (i - 1).Prime := by intro hp; have := hp.two_le; omega
          simp only [h2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnp]
    intro j hj1 hj2 hj500
    by_cases hji : j = i
    · subst hji
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
      rcases hok with hlt500 | hle
      · omega
      · rwa [hstep_cnt] at hle
    · exact ih (i + 1) _ (by omega) (by omega) (by simpa using hstep_cnt) hrest j (by omega) (by omega) hj500

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
lemma checkPiUp_2500 : checkPiUp 2499 2 0 = true := by decide

lemma primeCounting_le_120 {i : ℕ} (hi : 500 ≤ i) (hi2 : i < 2500) :
    ((Nat.primeCounting (i - 1) : ℕ) : ℝ) ≤ (120 : ℝ) / 100 * (i : ℝ) / Real.log i := by
  have h1 := checkPiUp_sound 2499 2 0 (by decide) (by decide) (by decide) checkPiUp_2500 i (by omega) (by omega) hi
  have h1r : ((Nat.primeCounting (i - 1) : ℕ) : ℝ) * ((logHi i : ℕ) : ℝ) ≤ 1200000 * (i : ℝ) := by
    exact_mod_cast h1
  have hlog_pos : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < i))
  have hhi := le_logHi (k := i) (by omega)
  have hpi_nn : (0 : ℝ) ≤ (Nat.primeCounting (i - 1) : ℝ) := Nat.cast_nonneg _
  rw [le_div_iff₀ hlog_pos]
  have hmul := mul_le_mul_of_nonneg_left hhi hpi_nn
  rw [← mul_div_assoc] at hmul
  linarith

/- ### Section 3: Analytic proof of H4 second disjunct for i >= 500 -/

lemma choose_log_ge {n i : ℕ} (hi : 1 ≤ i) (hn : 6 * i ≤ n) :
    (i : ℝ) * (Real.log ((n : ℝ) / i) + 9116 / 10000) - Real.log i / 2 - 11 / 10 ≤
      Real.log (n.choose i : ℝ) := by
  have hni : 1 ≤ n - i := by omega
  have hchoose_pos : 0 < n.choose i := Nat.choose_pos (by omega)
  have hfac_eq : (n.choose i : ℝ) * ((i ! : ℕ) : ℝ) * (((n - i) ! : ℕ) : ℝ) = ((n ! : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ n)
  have hlog_eq : Real.log (n.choose i : ℝ) =
      Real.log ((n ! : ℕ) : ℝ) - Real.log ((i ! : ℕ) : ℝ) - Real.log (((n - i) ! : ℕ) : ℝ) := by
    have h := congrArg Real.log hfac_eq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at h
    linarith
  have hst_n := Stirling.le_log_factorial_stirling (n := n) (by omega)
  have hst_i := log_factorial_le_stirling hi
  have hst_ni := log_factorial_le_stirling hni
  have hpi := log_two_pi_div_two_ge
  have hni_cast : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
  have hlog_ni_le : Real.log ((n - i : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.sub_le n i)
  have ht_ge : (6 : ℝ) ≤ (n : ℝ) / (i : ℝ) := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast hn
  -- Show 5 * log(6/5) <= (t - 1) * log(t / (t - 1)) for t >= 6
  have hent : 5 * Real.log (6 / 5) ≤ ((n : ℝ) / (i : ℝ) - 1) * Real.log (((n : ℝ) / (i : ℝ)) / ((n : ℝ) / (i : ℝ) - 1)) := by
    let h : ℝ → ℝ := fun t => (t - 1) * (Real.log t - Real.log (t - 1))
    have hmono : MonotoneOn h (Set.Ici 6) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 6)
      · intro t ht
        have ht6 : 6 ≤ t := Set.mem_Ici.mp ht
        exact ((continuousAt_id.sub continuousAt_const).mul
          ((Real.continuousAt_log (by linarith)).sub
            ((continuousAt_id.sub continuousAt_const).log (by dsimp; linarith)))).continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht6 : 6 < t := Set.mem_Ioi.mp ht
        exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
          ((Real.differentiableAt_log (by linarith)).sub
            ((differentiableAt_id.sub (differentiableAt_const 1)).log (by dsimp; linarith)))).differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht6 : 6 < t := Set.mem_Ioi.mp ht
        have hd1 : HasDerivAt (fun u : ℝ => u - 1) 1 t := by
          have hraw := (hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ))
          rwa [sub_zero] at hraw
        have hd2 : HasDerivAt (fun u : ℝ => Real.log u - Real.log (u - 1)) (t⁻¹ - (t - 1)⁻¹) t := by
          have hsub : HasDerivAt (fun u : ℝ => Real.log (u - 1)) (t - 1)⁻¹ t := by
            have hraw := hd1.log (by linarith)
            rwa [one_div] at hraw
          exact (Real.hasDerivAt_log (by linarith)).sub hsub
        have hdh : HasDerivAt h (1 * (Real.log t - Real.log (t - 1)) + (t - 1) * (t⁻¹ - (t - 1)⁻¹)) t :=
          hd1.mul hd2
        rw [hdh.deriv]
        have hsimpl : 1 * (Real.log t - Real.log (t - 1)) + (t - 1) * (t⁻¹ - (t - 1)⁻¹) =
            -Real.log (1 - t⁻¹) - t⁻¹ := by
          have hdiv : Real.log (1 - t⁻¹) = Real.log (t - 1) - Real.log t := by
            have heq : 1 - t⁻¹ = (t - 1) / t := by field_simp
            rw [heq, Real.log_div (by linarith) (by linarith)]
          rw [hdiv]
          have ht0_ne : t ≠ 0 := by linarith
          have ht1_ne : t - 1 ≠ 0 := by linarith
          field_simp
          ring
        rw [hsimpl]
        have hle := Real.log_le_sub_one_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (show (1 : ℝ) < t by linarith)))
        linarith
    have hstep := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht_ge) ht_ge
    dsimp only [h] at hstep
    have h6 : (6 - 1 : ℝ) * (Real.log 6 - Real.log (6 - 1)) = 5 * Real.log (6 / 5) := by
      rw [show (6 - 1 : ℝ) = 5 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    have hdiv_t : Real.log ((n : ℝ) / (i : ℝ)) - Real.log ((n : ℝ) / (i : ℝ) - 1) =
        Real.log (((n : ℝ) / (i : ℝ)) / ((n : ℝ) / (i : ℝ) - 1)) :=
      (Real.log_div (by positivity) (by linarith)).symm
    rw [h6, hdiv_t] at hstep
    exact hstep
  have hlog65 := log_six_fifths_ge
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hi0 : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hent_i : (9116 : ℝ) / 10000 * (i : ℝ) ≤
      ((n : ℝ) - (i : ℝ)) * (Real.log (n : ℝ) - Real.log ((n : ℝ) - (i : ℝ))) := by
    have h1 : (9116 : ℝ) / 10000 ≤ ((n : ℝ) / (i : ℝ) - 1) *
        Real.log (((n : ℝ) / (i : ℝ)) / ((n : ℝ) / (i : ℝ) - 1)) := by linarith
    have hmul := mul_le_mul_of_nonneg_right h1 hi0.le
    have hrat : ((n : ℝ) / (i : ℝ)) / ((n : ℝ) / (i : ℝ) - 1) = (n : ℝ) / ((n : ℝ) - (i : ℝ)) := by
      have hne : (n : ℝ) - (i : ℝ) ≠ 0 := by
        have : (i : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : i < n)
        linarith
      field_simp
    rw [hrat, Real.log_div hn0.ne' (by
      have : (i : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : i < n)
      linarith)] at hmul
    have hcoef : ((n : ℝ) / (i : ℝ) - 1) * (i : ℝ) = (n : ℝ) - (i : ℝ) := by field_simp
    rw [mul_right_comm, hcoef] at hmul
    exact hmul
  have hlog_div : Real.log ((n : ℝ) / (i : ℝ)) = Real.log (n : ℝ) - Real.log (i : ℝ) :=
    Real.log_div hn0.ne' hi0.ne'
  rw [hlog_eq, hlog_div]
  rw [hni_cast] at hst_ni hlog_ni_le
  linarith

lemma sum_k_log_k_sub_k_ge {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) ^ 2 / 2 * Real.log K - 3 / 4 * (K : ℝ) ^ 2 - 1 / 4 ≤
      ∑ k ∈ Icc 1 K, ((k : ℝ) * Real.log k - k) := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hK0 : K = 0
    · subst hK0; simp; norm_num
    · have hK1 : 1 ≤ K := by omega
      have hih := ih hK1
      rw [show Icc 1 (K + 1) = insert (K + 1) (Icc 1 K) by
        ext j; simp only [mem_Icc, mem_insert]; omega]
      rw [sum_insert (by simp)]
      let P : ℝ → ℝ := fun t => t ^ 2 / 2 * Real.log t - 3 / 4 * t ^ 2
      have hP_deriv : ∀ t ∈ Set.Icc (K : ℝ) ((K + 1 : ℕ) : ℝ),
          HasDerivAt P (t * Real.log t - t) t := by
        intro t ht
        have ht0 : 0 < t := by
          have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
          linarith [ht.1]
        have hd1 := ((hasDerivAt_pow 2 t).div_const 2).mul (Real.hasDerivAt_log ht0.ne')
        have hd2 := (hasDerivAt_pow 2 t).const_mul (3 / 4)
        have hraw := hd1.sub hd2
        have hdeq : (((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 * Real.log t + t ^ 2 / 2 * t⁻¹) -
            3 / 4 * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) = t * Real.log t - t := by
          have ht1 : t ^ 2 / 2 * t⁻¹ = t / 2 := by
            calc t ^ 2 / 2 * t⁻¹ = (t / 2) * (t * t⁻¹) := by ring
            _ = t / 2 := by rw [mul_inv_cancel₀ ht0.ne', mul_one]
          norm_num
          rw [ht1]
          ring
        rwa [hdeq] at hraw
      have hlt : (K : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self K
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope P (fun t => t * Real.log t - t) hlt
        (fun t ht => (hP_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hP_deriv t (Set.Ioo_subset_Icc_self ht))
      have hmono_P' : MonotoneOn (fun t : ℝ => t * Real.log t - t) (Set.Ici 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
        · intro t ht
          have ht0 : 0 < t := by linarith [Set.mem_Ici.mp ht]
          exact ((continuousAt_id.mul (Real.continuousAt_log ht0.ne')).sub continuousAt_id).continuousWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
          exact ((differentiableAt_id.mul (Real.differentiableAt_log ht0.ne')).sub differentiableAt_id).differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have ht1 : 1 < t := Set.mem_Ioi.mp ht
          have ht0 : 0 < t := by linarith
          have hd : HasDerivAt (fun u : ℝ => u * Real.log u - u) (1 * Real.log t + t * t⁻¹ - 1) t :=
            ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')).sub (hasDerivAt_id t)
          rw [hd.deriv, mul_inv_cancel₀ ht0.ne']
          have := Real.log_nonneg ht1.le
          linarith
      have hc1 : (1 : ℝ) ≤ c := by
        have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        linarith [hc.1]
      have hP'_le : c * Real.log c - c ≤ ((K + 1 : ℕ) : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) - ((K + 1 : ℕ) : ℝ) :=
        hmono_P' (Set.mem_Ici.mpr hc1) (Set.mem_Ici.mpr (by linarith [hc.2])) hc.2.le
      have hden : ((K + 1 : ℕ) : ℝ) - (K : ℝ) = 1 := by push_cast; ring
      rw [hden, div_one] at hslope
      dsimp only [P] at hslope
      linarith

lemma superFactorial_log_ge {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) ^ 2 / 2 * Real.log K - 3 / 4 * (K : ℝ) ^ 2 + (K : ℝ) / 2 * Real.log K ≤
      Real.log (K.superFactorial : ℝ) := by
  have hsf_eq : Real.log (K.superFactorial : ℝ) = ∑ k ∈ Icc 1 K, Real.log ((k ! : ℕ) : ℝ) := by
    rw [← Nat.prod_range_succ_factorial, Nat.cast_prod,
      Real.log_prod fun k _ => by positivity]
    rw [show range (K + 1) = insert 0 (Icc 1 K) by
      ext k; simp only [mem_range, mem_insert, mem_Icc]; omega]
    rw [sum_insert (by simp)]
    simp
  rw [hsf_eq]
  have h1 : ∑ k ∈ Icc 1 K, (((k : ℝ) * Real.log k - k) + Real.log k / 2 + 9189 / 10000) ≤
      ∑ k ∈ Icc 1 K, Real.log ((k ! : ℕ) : ℝ) := by
    refine sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hst := Stirling.le_log_factorial_stirling (n := k) (by omega)
    have hpi := log_two_pi_div_two_ge
    linarith
  rw [sum_add_distrib, sum_add_distrib] at h1
  have hpart1 := sum_k_log_k_sub_k_ge hK
  have hpart2 : (K : ℝ) / 2 * Real.log K - (K : ℝ) / 2 ≤ ∑ k ∈ Icc 1 K, Real.log (k : ℝ) / 2 := by
    rw [← sum_div, ← log_factorial_eq_sum_log]
    have hst := Stirling.le_log_factorial_stirling (n := K) (by omega)
    have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
    have hpi := log_two_pi_div_two_ge
    linarith
  have hpart3 : ∑ _k ∈ Icc 1 K, ((9189 : ℝ) / 10000) = (K : ℝ) * (9189 / 10000) := by
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel]
  have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  linarith

lemma g_sum_ge_vonMangoldt {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (f : ℕ → ℕ) :
    ∑ q ∈ Icc 1 (i - 1), (f q : ℝ) * Λ q ≤
      ∑ p ∈ (range i).filter Nat.Prime,
        ((∑ d ∈ Ico 1 (Nat.log p n + 1), f (p ^ d) : ℕ) : ℝ) * Real.log p := by
  have hS_eq : ∑ q ∈ Icc 1 (i - 1), (f q : ℝ) * Λ q =
      ∑ p ∈ (Icc 1 (i - 1)).filter Nat.Prime,
        ∑ d ∈ Icc 1 (Nat.log p (i - 1)), (f (p ^ d) : ℝ) * Real.log p := by
    have hsub : ∑ q ∈ Icc 1 (i - 1), (f q : ℝ) * Λ q =
        ∑ q ∈ ((Icc 1 (i - 1)).filter Nat.Prime).biUnion (fun p => (Icc 1 (Nat.log p (i - 1))).image (p ^ ·)),
          (f q : ℝ) * Λ q := by
      refine (sum_subset (fun q hq => ?_) fun x hx hnot => ?_).symm
      · simp only [mem_biUnion, mem_filter, mem_Icc, mem_image] at hq ⊢
        obtain ⟨p, ⟨⟨hp1, hpi⟩, hp⟩, d, ⟨hd1, hdl⟩, rfl⟩ := hq
        exact ⟨Nat.one_le_pow d p hp.pos, Nat.pow_le_of_le_log (by omega) hdl⟩
      · simp only [mem_biUnion, mem_filter, mem_Icc, mem_image, not_exists, not_and] at hnot
        by_cases hpp : IsPrimePow x
        · rw [isPrimePow_nat_iff] at hpp
          obtain ⟨p, d, hp, hd, rfl⟩ := hpp
          have hx1 := (mem_Icc.mp hx).1
          have hx2 := (mem_Icc.mp hx).2
          have hpi : p ≤ i - 1 := (Nat.le_of_dvd (by omega) (dvd_pow_self p (by omega))).trans hx2
          have hdl : d ≤ Nat.log p (i - 1) := Nat.le_log_of_pow_le hp.one_lt hx2
          exact False.elim (hnot p ⟨⟨hp.one_le, hpi⟩, hp⟩ d ⟨by omega, hdl⟩ rfl)
        · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, mul_zero]
    rw [hsub, sum_biUnion]
    · refine sum_congr rfl fun p hp => ?_
      have hpr : p.Prime := (mem_filter.mp hp).2
      rw [sum_image (fun a _ b _ hab => Nat.pow_right_injective hpr.two_le hab)]
      refine sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega), ArithmeticFunction.vonMangoldt_apply_prime hpr]
    · intro p1 hp1 p2 hp2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro q hq1 hq2
      simp only [mem_image, mem_Icc] at hq1 hq2
      obtain ⟨d1, ⟨hd1, _⟩, rfl⟩ := hq1
      obtain ⟨d2, ⟨hd2, _⟩, hpow⟩ := hq2
      have hpr1 : p1.Prime := (mem_filter.mp hp1).2
      have hpr2 : p2.Prime := (mem_filter.mp hp2).2
      have hdvd : p1 ∣ p2 ^ d2 := hpow ▸ dvd_pow_self p1 (by omega)
      exact hne ((hpr2.dvd_iff_eq hpr1.ne_one).mp (hpr1.dvd_of_dvd_pow hdvd)).symm
  rw [hS_eq]
  have hfilt : (Icc 1 (i - 1)).filter Nat.Prime = (range i).filter Nat.Prime := by
    ext p; simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨h1, hp⟩; exact ⟨⟨hp.one_le, by omega⟩, hp⟩
  rw [hfilt]
  refine sum_le_sum fun p hp => ?_
  rw [Nat.cast_sum, sum_mul]
  refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun d _ _ => ?_
  · simp only [mem_Icc, mem_Ico] at hd ⊢
    refine ⟨hd.1, Nat.lt_succ_of_le (hd.2.trans (Nat.log_mono_right (by omega)))⟩
  · have hpr : p.Prime := (mem_filter.mp hp).2
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))

lemma sum_vonMangoldt_Ioc {a b : ℕ} (hab : a ≤ b) :
    ∑ q ∈ Ioc a b, Λ q = Chebyshev.psi b - Chebyshev.psi a := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast]
  have hunion : Icc 0 a ∪ Ioc a b = Icc 0 b := by
    ext q; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 0 a) (Ioc a b) := by
    rw [disjoint_left]; intro q h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  rw [← hunion, sum_union hdisj]
  ring

lemma nat_div_eq_of_bounds {a q k : ℕ} (hq : 0 < q) (h1 : k * q ≤ a) (h2 : a < (k + 1) * q) :
    a / q = k := by
  apply Nat.le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr (by nlinarith))
  · exact (Nat.le_div_iff_mul_le hq).mpr h1

lemma nat_mod_eq_of_bounds {a q k : ℕ} (hq : 0 < q) (h1 : k * q ≤ a) (h2 : a < (k + 1) * q) :
    a % q = a - k * q := by
  have hd := nat_div_eq_of_bounds hq h1 h2
  have hdm := Nat.div_add_mod a q
  rw [hd, mul_comm q k] at hdm
  omega

lemma f_universal_three_mul {i K q : ℕ} (hq2 : 2 ≤ q) :
    let E := K / q * (3 * (q - 1) - (q - 1 + i % q)) + (3 * (K % q) - (q - 1 + i % q))
    3 * (K : ℝ) - 3 * (K / q : ℕ) - 2 * (q : ℝ) + 2 ≤ 3 * (E : ℝ) := by
  intro E
  have hr : i % q ≤ q - 1 := by have := Nat.mod_lt i (by omega : 0 < q); omega
  have h1 : (K / q) * (q - 1) ≤ E := by
    have ht1 : q - 1 ≤ 3 * (q - 1) - (q - 1 + i % q) := by omega
    calc (K / q) * (q - 1) ≤ (K / q) * (3 * (q - 1) - (q - 1 + i % q)) := Nat.mul_le_mul_left _ ht1
    _ ≤ E := Nat.le_add_right _ _
  have h2 : (K / q) * (q - 1) + 3 * (K % q) ≤ E + (2 * q - 2) := by
    have ht1 : q - 1 ≤ 3 * (q - 1) - (q - 1 + i % q) := by omega
    have hmul : (K / q) * (q - 1) ≤ (K / q) * (3 * (q - 1) - (q - 1 + i % q)) :=
      Nat.mul_le_mul_left _ ht1
    omega
  have hdiv : (K / q) * q + K % q = K := by
    rw [mul_comm]; exact Nat.div_add_mod K q
  have h1r : ((K / q : ℕ) : ℝ) * ((q : ℝ) - 1) ≤ (E : ℝ) := by
    have : (((K / q) * (q - 1) : ℕ) : ℝ) ≤ (E : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at this
    exact this
  have h2r : ((K / q : ℕ) : ℝ) * ((q : ℝ) - 1) + 3 * ((K % q : ℕ) : ℝ) ≤ (E : ℝ) + 2 * (q : ℝ) - 2 := by
    have : (((K / q) * (q - 1) + 3 * (K % q) : ℕ) : ℝ) ≤ ((E + (2 * q - 2) : ℕ) : ℝ) := by
      exact_mod_cast h2
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ 2 * q)] at this
    push_cast at this
    linarith
  have hdivr : ((K / q : ℕ) : ℝ) * (q : ℝ) + ((K % q : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast hdiv
  linarith

set_option maxHeartbeats 1200000 in
lemma g_sum_lower_bound {i : ℕ} (hi : 500 ≤ i) :
    let K := 7 * i / 10
    let m := 3 * K + 1 - i
    let f := fun q : ℕ => if i ≤ q then 0 else if i % q = 0 then m else
      min m (K / q * (3 * (q - 1) - (q - 1 + i % q)) + (3 * (K % q) - (q - 1 + i % q)))
    (645 : ℝ) / 1000 * (i : ℝ) ^ 2 - 37 / 10 * (i : ℝ) * Real.log i - 10 * (i : ℝ) ≤
      ∑ q ∈ Icc 1 (i - 1), (f q : ℝ) * Λ q := by
  intro K m f
  have hK_lo : 7 * i - 9 ≤ 10 * K := by dsimp only [K]; omega
  have hK_hi : 10 * K ≤ 7 * i := by dsimp only [K]; omega
  have hm_eq : m + i = 3 * K + 1 := by dsimp only [m, K]; omega
  have hm_lo : (11 * (i : ℝ) - 17) / 10 ≤ (m : ℝ) := by
    have hK_r : (7 * (i : ℝ) - 9) / 10 ≤ (K : ℝ) := by
      have : (7 * i - 9 : ℕ) ≤ 10 * K := hK_lo
      have hr : ((7 * i - 9 : ℕ) : ℝ) ≤ (10 * K : ℕ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega : 9 ≤ 7 * i)] at hr; push_cast at hr; linarith
    have hmr : (m : ℝ) + (i : ℝ) = 3 * (K : ℝ) + 1 := by exact_mod_cast hm_eq
    linarith
  have hK_r_lo : (7 * (i : ℝ) - 9) / 10 ≤ (K : ℝ) := by
    have hr : ((7 * i - 9 : ℕ) : ℝ) ≤ (10 * K : ℕ) := by exact_mod_cast hK_lo
    rw [Nat.cast_sub (by omega : 9 ≤ 7 * i)] at hr; push_cast at hr; linarith
  have hK_r_hi : (K : ℝ) ≤ 7 * (i : ℝ) / 10 := by
    have hr : (10 * K : ℕ) ≤ 7 * i := hK_hi
    have hr' : ((10 * K : ℕ) : ℝ) ≤ (7 * i : ℕ) := by exact_mod_cast hr
    push_cast at hr'; linarith
  have hir : (500 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  -- Define the 10 breakpoints x0 < x1 < ... < x9
  set x0 := 4
  set x1 := K / 3
  set x2 := i / 4
  set x3 := i / 3
  set x4 := K / 2
  set x5 := i / 2
  set x6 := 17 * i / 30
  set x7 := 19 * i / 30
  set x8 := K
  set x9 := i - 1
  have hord : x0 ≤ x1 ∧ x1 ≤ x2 ∧ x2 ≤ x3 ∧ x3 ≤ x4 ∧ x4 ≤ x5 ∧
      x5 ≤ x6 ∧ x6 ≤ x7 ∧ x7 ≤ x8 ∧ x8 ≤ x9 := by
    dsimp only [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, K]; omega
  -- Define the 9 linear real weights
  let w1 : ℝ := 49 / 90 * i - 4
  let w2 : ℝ := 7 / 15 * i - 2
  let w3 : ℝ := 3 / 5 * i - 6
  let w4 : ℝ := 2 / 3 * i - 4
  let w5 : ℝ := 4 / 5 * i - 5
  let w6 : ℝ := 1 / 2 * i - 2
  let w7 : ℝ := 7 / 10 * i - 2
  let w8 : ℝ := 9 / 10 * i - 2
  let w9 : ℝ := 11 / 10 * i - 2
  -- Helper: to prove w <= f q when w <= m, only need w <= E when i % q != 0
  have hf_of_E : ∀ {q : ℕ} {w : ℝ}, q < i → w ≤ (m : ℝ) →
      (i % q ≠ 0 → w ≤ ((K / q * (3 * (q - 1) - (q - 1 + i % q)) + (3 * (K % q) - (q - 1 + i % q)) : ℕ) : ℝ)) →
      w ≤ (f q : ℝ) := by
    intro q w hqi hwm hE
    dsimp only [f]
    rw [if_neg (by omega : ¬ i ≤ q)]
    split_ifs with hmod
    · exact hwm
    · rw [Nat.cast_min]; exact le_min hwm (hE hmod)
  -- Verify each of the 9 segment lower bounds on f q
  have hseg1 : ∀ q ∈ Ioc x0 x1, w1 ≤ (f q : ℝ) := by
    intro q hq
    simp only [mem_Ioc] at hq
    apply hf_of_E (by omega) (by dsimp only [w1]; linarith only [hm_lo, hir])
    intro hnd
    have h3E := f_universal_three_mul (i := i) (K := K) (q := q) (by omega)
    have haq : ((K / q : ℕ) : ℝ) * (q : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.div_mul_le_self K q
    have hqr5 : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 5 ≤ q)
    have hq3K : 3 * (q : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 3 * q ≤ K)
    have hquad : 0 ≤ (2 * (q : ℝ) - 9) * ((K : ℝ) - 3 * (q : ℝ)) :=
      mul_nonneg (by linarith only [hqr5]) (by linarith only [hq3K])
    have h3aq : 3 * ((K / q : ℕ) : ℝ) * (q : ℝ) + 2 * (q : ℝ) ^ 2 ≤ (q : ℝ) * (2 / 3 * (K : ℝ) + 9) := by
      nlinarith only [haq, hquad]
    have h3a2q : 3 * ((K / q : ℕ) : ℝ) + 2 * (q : ℝ) ≤ 2 / 3 * (K : ℝ) + 9 := by
      nlinarith only [h3aq, hqr5]
    dsimp only [w1]
    linarith only [h3E, h3a2q, hK_r_lo]
  have hseg2 : ∀ q ∈ Ioc x1 x2, w2 ≤ (f q : ℝ) := by
    intro q hq
    simp only [mem_Ioc] at hq
    apply hf_of_E (by omega) (by dsimp only [w2]; linarith only [hm_lo, hir])
    intro hnd
    have h3E := f_universal_three_mul (i := i) (K := K) (q := q) (by omega)
    have haq : ((K / q : ℕ) : ℝ) * (q : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.div_mul_le_self K q
    have hqr3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
    have hq2K : 2 * (q : ℝ) ≤ (K : ℝ) := by
      have : 2 * q ≤ K := by dsimp only [x2, K] at hq ⊢; omega
      exact_mod_cast this
    have hquad : 0 ≤ ((q : ℝ) - 3) * ((K : ℝ) - 2 * (q : ℝ)) :=
      mul_nonneg (by linarith only [hqr3]) (by linarith only [hq2K])
    have h3aq : 3 * ((K / q : ℕ) : ℝ) * (q : ℝ) + 2 * (q : ℝ) ^ 2 ≤ (q : ℝ) * ((K : ℝ) + 6) := by
      nlinarith only [haq, hquad]
    have h3a2q : 3 * ((K / q : ℕ) : ℝ) + 2 * (q : ℝ) ≤ (K : ℝ) + 6 := by nlinarith only [h3aq, hqr3]
    dsimp only [w2]
    linarith only [h3E, h3a2q, hK_r_lo]
  have hseg3 : ∀ q ∈ Ioc x2 x3, w3 ≤ (f q : ℝ) := by
    intro q hq
    simp only [mem_Ioc] at hq
    apply hf_of_E (by omega) (by dsimp only [w3]; linarith only [hm_lo, hir])
    intro hnd
    have hq_lo : i < 4 * q := by dsimp only [x2] at hq; omega
    have hq_hi : 3 * q ≤ i := by dsimp only [x3] at hq; omega
    have hK_lo2 : 2 * q ≤ K := by dsimp only [x3, K] at hq ⊢; omega
    have hK_hi3 : K < 3 * q := by dsimp only [x2, K] at hq ⊢; omega
    have hir_mod : i % q = i - 3 * q :=
      nat_mod_eq_of_bounds (k := 3) (by omega) hq_hi (by omega)
    have hKd : K / q = 2 :=
      nat_div_eq_of_bounds (k := 2) (by omega) hK_lo2 (by omega)
    have hKm : K % q = K - 2 * q :=
      nat_mod_eq_of_bounds (k := 2) (by omega) hK_lo2 (by omega)
    rw [hir_mod, hKd, hKm]
    have hqr : (i : ℝ) / 4 ≤ (q : ℝ) := by
      have : (i : ℝ) < 4 * (q : ℝ) := by exact_mod_cast hq_lo
      linarith only [this]
    by_cases ht2 : q - 1 + (i - 3 * q) ≤ 3 * (K - 2 * q)
    · have hE_nat : 3 * K + 6 * q - 3 * i - 3 ≤
          2 * (3 * (q - 1) - (q - 1 + (i - 3 * q))) + (3 * (K - 2 * q) - (q - 1 + (i - 3 * q))) := by omega
      have hE_r : (3 * (K : ℝ) + 6 * (q : ℝ) - 3 * (i : ℝ) - 3) ≤
          ((2 * (3 * (q - 1) - (q - 1 + (i - 3 * q))) + (3 * (K - 2 * q) - (q - 1 + (i - 3 * q))) : ℕ) : ℝ) := by
        have hpos : 3 * i + 3 ≤ 3 * K + 6 * q := by omega
        have hcast : ((3 * K + 6 * q - 3 * i - 3 : ℕ) : ℝ) = 3 * (K : ℝ) + 6 * (q : ℝ) - 3 * (i : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [← hcast]; exact_mod_cast hE_nat
      dsimp only [w3]; linarith only [hE_r, hK_r_lo, hqr]
    · have hE_nat : 10 * q - 2 * i - 4 ≤
          2 * (3 * (q - 1) - (q - 1 + (i - 3 * q))) + (3 * (K - 2 * q) - (q - 1 + (i - 3 * q))) := by omega
      have hq_big : 3 * K + 1 < 4 * q + i := by omega
      have hE_r : 10 * (q : ℝ) - 2 * (i : ℝ) - 4 ≤
          ((2 * (3 * (q - 1) - (q - 1 + (i - 3 * q))) + (3 * (K - 2 * q) - (q - 1 + (i - 3 * q))) : ℕ) : ℝ) := by
        have hcast : ((10 * q - 2 * i - 4 : ℕ) : ℝ) = 10 * (q : ℝ) - 2 * (i : ℝ) - 4 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [← hcast]; exact_mod_cast hE_nat
      have hqb : 3 * (K : ℝ) + 1 ≤ 4 * (q : ℝ) + (i : ℝ) := by exact_mod_cast hq_big.le
      dsimp only [w3]; linarith only [hE_r, hK_r_lo, hqb, hir]
  have hseg4 : ∀ q ∈ Ioc x3 x4, w4 ≤ (f q : ℝ) := by
    intro q hq
    simp only [mem_Ioc] at hq
    apply hf_of_E (by omega) (by dsimp only [w4]; linarith only [hm_lo, hir])
    intro hnd
    have hq_lo : i < 3 * q := by dsimp only [x3] at hq; omega
    have hq_hi : 2 * q ≤ K := by dsimp only [x4] at hq; omega
    have hK_hi : K < 3 * q := by dsimp only [K]; omega
    have hir_mod : i % q = i - 2 * q :=
      nat_mod_eq_of_bounds (k := 2) (by omega) (by omega) (by omega)
    have hKd : K / q = 2 :=
      nat_div_eq_of_bounds (k := 2) (by omega) hq_hi (by omega)
    rw [hir_mod, hKd]
    have hE_nat : 8 * q - 2 * i - 4 ≤
        2 * (3 * (q - 1) - (q - 1 + (i - 2 * q))) + (3 * (K % q) - (q - 1 + (i - 2 * q))) := by omega
    have hE_r : 8 * (q : ℝ) - 2 * (i : ℝ) - 4 ≤
        ((2 * (3 * (q - 1) - (q - 1 + (i - 2 * q))) + (3 * (K % q) - (q - 1 + (i - 2 * q))) : ℕ) : ℝ) := by
      have hcast : ((8 * q - 2 * i - 4 : ℕ) : ℝ) = 8 * (q : ℝ) - 2 * (i : ℝ) - 4 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [← hcast]; exact_mod_cast hE_nat
    have hqr : (i : ℝ) / 3 ≤ (q : ℝ) := by
      have : (i : ℝ) < 3 * (q : ℝ) := by exact_mod_cast hq_lo
      linarith only [this]
    dsimp only [w4]; linarith only [hE_r, hqr]
  have hseg5 : ∀ q ∈ Ioc x4 x5, w5 ≤ (f q : ℝ) := by
    intro q hq
    simp only [mem_Ioc] at hq
    apply hf_of_E (by omega) (by dsimp only [w5]; linarith only [hm_lo, hir])
    intro hnd
    have hq_lo : K < 2 * q := by dsimp only [x4] at hq; omega
    have hq_hi : 2 * q ≤ i := by dsimp only [x5] at hq; omega
    have hqK : q ≤ K := by dsimp only [x5, K] at hq ⊢; omega
    have hir_mod : i % q = i - 2 * q :=
      nat_mod_eq_of_bounds (k := 2) (by omega) hq_hi (by omega)
    have hKd : K / q = 1 :=
      nat_div_eq_of_bounds (k := 1) (by omega) (by omega) (by omega)
    have hKm : K % q = K - q := by
      have hm1 := nat_mod_eq_of_bounds (k := 1) (by omega) (by omega : 1 * q ≤ K) (by omega)
      rwa [one_mul] at hm1
    rw [hir_mod, hKd, hKm]
    have hE_nat : 3 * K + 2 * q - 2 * i - 1 ≤
        1 * (3 * (q - 1) - (q - 1 + (i - 2 * q))) + (3 * (K - q) - (q - 1 + (i - 2 * q))) := by omega
    have hE_r : 3 * (K : ℝ) + 2 * (q : ℝ) - 2 * (i : ℝ) - 1 ≤
        ((1 * (3 * (q - 1) - (q - 1 + (i - 2 * q))) + (3 * (K - q) - (q - 1 + (i - 2 * q))) : ℕ) : ℝ) := by
      have hcast : ((3 * K + 2 * q - 2 * i - 1 : ℕ) : ℝ) = 3 * (K : ℝ) + 2 * (q : ℝ) - 2 * (i : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [← hcast]; exact_mod_cast hE_nat
    have h2q : (K : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hq_lo.le
    dsimp only [w5]; linarith only [hE_r, hK_r_lo, h2q]
  have hseg678 : ∀ {q : ℕ}, x5 < q → q ≤ K → 3 * (q : ℝ) - (i : ℝ) - 2 ≤ (f q : ℝ) := by
    intro q hq_lo hq_hi
    have hqi : q < i := by dsimp only [K] at hq_hi; omega
    have h2qi : i < 2 * q := by dsimp only [x5] at hq_lo; omega
    have hwm : 3 * (q : ℝ) - (i : ℝ) - 2 ≤ (m : ℝ) := by
      have hqKr : (q : ℝ) ≤ (K : ℝ) := by exact_mod_cast hq_hi
      have hmr : (m : ℝ) + (i : ℝ) = 3 * (K : ℝ) + 1 := by exact_mod_cast hm_eq
      linarith only [hqKr, hmr]
    apply hf_of_E hqi hwm
    intro hnd
    have hir_mod : i % q = i - q := by
      have hm1 := nat_mod_eq_of_bounds (k := 1) (by omega) (by omega : 1 * q ≤ i) (by omega)
      rwa [one_mul] at hm1
    have hKd : K / q = 1 :=
      nat_div_eq_of_bounds (k := 1) (by omega) (by omega) (by omega)
    rw [hir_mod, hKd]
    have hE_nat : 3 * q - i - 2 ≤
        1 * (3 * (q - 1) - (q - 1 + (i - q))) + (3 * (K % q) - (q - 1 + (i - q))) := by omega
    have hcast : ((3 * q - i - 2 : ℕ) : ℝ) = 3 * (q : ℝ) - (i : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [← hcast]; exact_mod_cast hE_nat
  have hseg6 : ∀ q ∈ Ioc x5 x6, w6 ≤ (f q : ℝ) := by
    intro q hq
    simp only [mem_Ioc] at hq
    have h2q : i < 2 * q := by dsimp only [x5] at hq; omega
    have hqr : (i : ℝ) / 2 ≤ (q : ℝ) := by
      have : (i : ℝ) < 2 * (q : ℝ) := by exact_mod_cast h2q
      linarith only [this]
    have hstep : w6 ≤ 3 * (q : ℝ) - (i : ℝ) - 2 := by dsimp only [w6]; linarith only [hqr]
    exact hstep.trans (hseg678 hq.1 (hq.2.trans (by omega)))
  have hseg7 : ∀ q ∈ Ioc x6 x7, w7 ≤ (f q : ℝ) := by
    intro q hq
    simp only [mem_Ioc] at hq
    have h30q : 17 * i < 30 * q := by dsimp only [x6] at hq; omega
    have hqr : 17 / 30 * (i : ℝ) ≤ (q : ℝ) := by
      have : 17 * (i : ℝ) < 30 * (q : ℝ) := by exact_mod_cast h30q
      linarith only [this]
    have hstep : w7 ≤ 3 * (q : ℝ) - (i : ℝ) - 2 := by dsimp only [w7]; linarith only [hqr]
    exact hstep.trans (hseg678 (by omega) (hq.2.trans (by omega)))
  have hseg8 : ∀ q ∈ Ioc x7 x8, w8 ≤ (f q : ℝ) := by
    intro q hq
    simp only [mem_Ioc] at hq
    have h30q : 19 * i < 30 * q := by dsimp only [x7] at hq; omega
    have hqr : 19 / 30 * (i : ℝ) ≤ (q : ℝ) := by
      have : 19 * (i : ℝ) < 30 * (q : ℝ) := by exact_mod_cast h30q
      linarith only [this]
    have hstep : w8 ≤ 3 * (q : ℝ) - (i : ℝ) - 2 := by dsimp only [w8]; linarith only [hqr]
    exact hstep.trans (hseg678 (by omega) hq.2)
  have hseg9 : ∀ q ∈ Ioc x8 x9, w9 ≤ (f q : ℝ) := by
    intro q hq
    simp only [mem_Ioc] at hq
    apply hf_of_E (by omega) (by dsimp only [w9]; linarith only [hm_lo, hir])
    intro hnd
    have h2q : i < 2 * q := by dsimp only [x8, K] at hq; omega
    have hir_mod : i % q = i - q := by
      have hm1 := nat_mod_eq_of_bounds (k := 1) (by omega) (by omega : 1 * q ≤ i) (by omega)
      rwa [one_mul] at hm1
    have hKd : K / q = 0 := Nat.div_eq_of_lt hq.1
    have hKm : K % q = K := Nat.mod_eq_of_lt hq.1
    rw [hir_mod, hKd, hKm]
    have hE_eq : 0 * (3 * (q - 1) - (q - 1 + (i - q))) + (3 * K - (q - 1 + (i - q))) = m := by omega
    rw [hE_eq]
    dsimp only [w9]; linarith only [hm_lo, hir]
  -- Sum over the 9 disjoint intervals inside Icc 1 (i - 1)
  have hsum_step : ∀ {a b : ℕ} {w : ℝ}, a ≤ b → (∀ q ∈ Ioc a b, w ≤ (f q : ℝ)) →
      w * (Chebyshev.psi b - Chebyshev.psi a) ≤ ∑ q ∈ Ioc a b, (f q : ℝ) * Λ q := by
    intro a b w hab hw
    rw [← sum_vonMangoldt_Ioc hab, mul_sum]
    exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hw q hq) ArithmeticFunction.vonMangoldt_nonneg
  have hsplit : ∑ q ∈ Ioc x0 x9, (f q : ℝ) * Λ q =
      (∑ q ∈ Ioc x0 x1, (f q : ℝ) * Λ q) + (∑ q ∈ Ioc x1 x2, (f q : ℝ) * Λ q) +
      (∑ q ∈ Ioc x2 x3, (f q : ℝ) * Λ q) + (∑ q ∈ Ioc x3 x4, (f q : ℝ) * Λ q) +
      (∑ q ∈ Ioc x4 x5, (f q : ℝ) * Λ q) + (∑ q ∈ Ioc x5 x6, (f q : ℝ) * Λ q) +
      (∑ q ∈ Ioc x6 x7, (f q : ℝ) * Λ q) + (∑ q ∈ Ioc x7 x8, (f q : ℝ) * Λ q) +
      (∑ q ∈ Ioc x8 x9, (f q : ℝ) * Λ q) := by
    have hcat : ∀ {a b c : ℕ}, a ≤ b → b ≤ c →
        ∑ q ∈ Ioc a c, (f q : ℝ) * Λ q =
          (∑ q ∈ Ioc a b, (f q : ℝ) * Λ q) + ∑ q ∈ Ioc b c, (f q : ℝ) * Λ q := by
      intro a b c hab hbc
      have hu : Ioc a b ∪ Ioc b c = Ioc a c := by ext q; simp only [mem_union, mem_Ioc]; omega
      have hd : Disjoint (Ioc a b) (Ioc b c) := by
        rw [disjoint_left]; intro q h1 h2; simp only [mem_Ioc] at h1 h2; omega
      rw [← hu, sum_union hd]
    rw [hcat (by omega) hord.2.2.2.2.2.2.2.2,
      hcat (by omega) hord.2.2.2.2.2.2.2.1,
      hcat (by omega) hord.2.2.2.2.2.2.1,
      hcat (by omega) hord.2.2.2.2.2.1,
      hcat (by omega) hord.2.2.2.2.1,
      hcat (by omega) hord.2.2.2.1,
      hcat (by omega) hord.2.2.1,
      hcat hord.1 hord.2.1]
  have hsub_all : ∑ q ∈ Ioc x0 x9, (f q : ℝ) * Λ q ≤ ∑ q ∈ Icc 1 (i - 1), (f q : ℝ) * Λ q := by
    refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ =>
      mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
    simp only [mem_Ioc, mem_Icc] at hq ⊢
    omega
  have htot : w9 * Chebyshev.psi x9 - w1 * Chebyshev.psi x0 +
      (w1 - w2) * Chebyshev.psi x1 + (w2 - w3) * Chebyshev.psi x2 +
      (w3 - w4) * Chebyshev.psi x3 + (w4 - w5) * Chebyshev.psi x4 +
      (w5 - w6) * Chebyshev.psi x5 + (w6 - w7) * Chebyshev.psi x6 +
      (w7 - w8) * Chebyshev.psi x7 + (w8 - w9) * Chebyshev.psi x8 ≤
      ∑ q ∈ Icc 1 (i - 1), (f q : ℝ) * Λ q := by
    have s1 := hsum_step hord.1 hseg1
    have s2 := hsum_step hord.2.1 hseg2
    have s3 := hsum_step hord.2.2.1 hseg3
    have s4 := hsum_step hord.2.2.2.1 hseg4
    have s5 := hsum_step hord.2.2.2.2.1 hseg5
    have s6 := hsum_step hord.2.2.2.2.2.1 hseg6
    have s7 := hsum_step hord.2.2.2.2.2.2.1 hseg7
    have s8 := hsum_step hord.2.2.2.2.2.2.2.1 hseg8
    have s9 := hsum_step hord.2.2.2.2.2.2.2.2 hseg9
    linarith [hsub_all, hsplit]
  -- Now plug psi_ge_cheb into (+)-terms (x9, x1, x5) and psi_le_linear into (-)-terms (x0, x2, x3, x4, x6, x7, x8)!
  have hlog_le : ∀ {k : ℕ}, 60 ≤ k → k ≤ i → Real.log (k : ℝ) ≤ Real.log (i : ℝ) :=
    fun hk1 hk2 => Real.log_le_log (by positivity) (by exact_mod_cast hk2)
  have hpsi_x9 : (92129 : ℝ) / 100000 * ((i : ℝ) - 1) - 5 / 2 * Real.log i ≤ Chebyshev.psi x9 := by
    have h1 := psi_ge_cheb (x := (x9 : ℝ)) (by dsimp only [x9]; exact_mod_cast (by omega : 60 ≤ i - 1))
    have h2 := hlog_le (k := x9) (by dsimp only [x9]; omega) (by dsimp only [x9]; omega)
    have h3 : (x9 : ℝ) = (i : ℝ) - 1 := by dsimp only [x9]; rw [Nat.cast_sub (by omega : 1 ≤ i)]; simp
    linarith
  have hpsi_x1 : (92129 : ℝ) / 100000 * (7 / 30 * (i : ℝ) - 2) - 5 / 2 * Real.log i ≤ Chebyshev.psi x1 := by
    have h1 := psi_ge_cheb (x := (x1 : ℝ)) (by dsimp only [x1, K]; exact_mod_cast (by omega : 60 ≤ 7 * i / 10 / 3))
    have h2 := hlog_le (k := x1) (by dsimp only [x1, K]; omega) (by dsimp only [x1, K]; omega)
    have h3 : 7 / 30 * (i : ℝ) - 2 ≤ (x1 : ℝ) := by
      have : 7 * i - 60 ≤ 30 * x1 := by dsimp only [x1, K]; omega
      have hr : ((7 * i - 60 : ℕ) : ℝ) ≤ (30 * x1 : ℕ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at hr; push_cast at hr; linarith
    linarith
  have hpsi_x5 : (92129 : ℝ) / 100000 * (1 / 2 * (i : ℝ) - 1) - 5 / 2 * Real.log i ≤ Chebyshev.psi x5 := by
    have h1 := psi_ge_cheb (x := (x5 : ℝ)) (by dsimp only [x5]; exact_mod_cast (by omega : 60 ≤ i / 2))
    have h2 := hlog_le (k := x5) (by dsimp only [x5]; omega) (by dsimp only [x5]; omega)
    have h3 : 1 / 2 * (i : ℝ) - 1 ≤ (x5 : ℝ) := by
      have : i - 2 ≤ 2 * x5 := by dsimp only [x5]; omega
      have hr : ((i - 2 : ℕ) : ℝ) ≤ (2 * x5 : ℕ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at hr; push_cast at hr; linarith
    linarith
  have hpsi_x0 : Chebyshev.psi x0 ≤ (1085 : ℝ) / 1000 * 4 := by
    simpa [x0] using psi_le_linear (x := (4 : ℝ)) (by norm_num)
  have hpsi_x2 : Chebyshev.psi x2 ≤ (1085 : ℝ) / 1000 * (1 / 4 * (i : ℝ)) := by
    have h1 := psi_le_linear (x := (x2 : ℝ)) (by positivity)
    have h2 : (x2 : ℝ) ≤ 1 / 4 * (i : ℝ) := by
      have : 4 * x2 ≤ i := by dsimp only [x2]; omega
      have hr : ((4 * x2 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast this
      push_cast at hr; linarith
    linarith
  have hpsi_x3 : Chebyshev.psi x3 ≤ (1085 : ℝ) / 1000 * (1 / 3 * (i : ℝ)) := by
    have h1 := psi_le_linear (x := (x3 : ℝ)) (by positivity)
    have h2 : (x3 : ℝ) ≤ 1 / 3 * (i : ℝ) := by
      have : 3 * x3 ≤ i := by dsimp only [x3]; omega
      have hr : ((3 * x3 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast this
      push_cast at hr; linarith
    linarith
  have hpsi_x4 : Chebyshev.psi x4 ≤ (1085 : ℝ) / 1000 * (7 / 20 * (i : ℝ)) := by
    have h1 := psi_le_linear (x := (x4 : ℝ)) (by positivity)
    have h2 : (x4 : ℝ) ≤ 7 / 20 * (i : ℝ) := by
      have : 20 * x4 ≤ 7 * i := by dsimp only [x4, K]; omega
      have hr : ((20 * x4 : ℕ) : ℝ) ≤ (7 * i : ℕ) := by exact_mod_cast this
      push_cast at hr; linarith
    linarith
  have hpsi_x6 : Chebyshev.psi x6 ≤ (1085 : ℝ) / 1000 * (17 / 30 * (i : ℝ)) := by
    have h1 := psi_le_linear (x := (x6 : ℝ)) (by positivity)
    have h2 : (x6 : ℝ) ≤ 17 / 30 * (i : ℝ) := by
      have : 30 * x6 ≤ 17 * i := by dsimp only [x6]; omega
      have hr : ((30 * x6 : ℕ) : ℝ) ≤ (17 * i : ℕ) := by exact_mod_cast this
      push_cast at hr; linarith
    linarith
  have hpsi_x7 : Chebyshev.psi x7 ≤ (1085 : ℝ) / 1000 * (19 / 30 * (i : ℝ)) := by
    have h1 := psi_le_linear (x := (x7 : ℝ)) (by positivity)
    have h2 : (x7 : ℝ) ≤ 19 / 30 * (i : ℝ) := by
      have : 30 * x7 ≤ 19 * i := by dsimp only [x7]; omega
      have hr : ((30 * x7 : ℕ) : ℝ) ≤ (19 * i : ℕ) := by exact_mod_cast this
      push_cast at hr; linarith
    linarith
  have hpsi_x8 : Chebyshev.psi x8 ≤ (1085 : ℝ) / 1000 * (7 / 10 * (i : ℝ)) := by
    have h1 := psi_le_linear (x := (x8 : ℝ)) (by positivity)
    linarith
  have hlogi_nn : 0 ≤ Real.log (i : ℝ) := Real.log_nonneg (by linarith)
  have ht9 : w9 * ((92129 : ℝ) / 100000 * ((i : ℝ) - 1) - 5 / 2 * Real.log i) ≤ w9 * Chebyshev.psi x9 :=
    mul_le_mul_of_nonneg_left hpsi_x9 (by dsimp only [w9]; linarith)
  have ht0 : w1 * Chebyshev.psi x0 ≤ w1 * ((1085 : ℝ) / 1000 * 4) :=
    mul_le_mul_of_nonneg_left hpsi_x0 (by dsimp only [w1]; linarith)
  have ht1 : (w1 - w2) * ((92129 : ℝ) / 100000 * (7 / 30 * (i : ℝ) - 2) - 5 / 2 * Real.log i) ≤ (w1 - w2) * Chebyshev.psi x1 :=
    mul_le_mul_of_nonneg_left hpsi_x1 (by dsimp only [w1, w2]; linarith)
  have ht2 : (w2 - w3) * ((1085 : ℝ) / 1000 * (1 / 4 * (i : ℝ))) ≤ (w2 - w3) * Chebyshev.psi x2 :=
    mul_le_mul_of_nonpos_left hpsi_x2 (by dsimp only [w2, w3]; linarith)
  have ht3 : (w3 - w4) * ((1085 : ℝ) / 1000 * (1 / 3 * (i : ℝ))) ≤ (w3 - w4) * Chebyshev.psi x3 :=
    mul_le_mul_of_nonpos_left hpsi_x3 (by dsimp only [w3, w4]; linarith)
  have ht4 : (w4 - w5) * ((1085 : ℝ) / 1000 * (7 / 20 * (i : ℝ))) ≤ (w4 - w5) * Chebyshev.psi x4 :=
    mul_le_mul_of_nonpos_left hpsi_x4 (by dsimp only [w4, w5]; linarith)
  have ht5 : (w5 - w6) * ((92129 : ℝ) / 100000 * (1 / 2 * (i : ℝ) - 1) - 5 / 2 * Real.log i) ≤ (w5 - w6) * Chebyshev.psi x5 :=
    mul_le_mul_of_nonneg_left hpsi_x5 (by dsimp only [w5, w6]; linarith)
  have ht6 : (w6 - w7) * ((1085 : ℝ) / 1000 * (17 / 30 * (i : ℝ))) ≤ (w6 - w7) * Chebyshev.psi x6 :=
    mul_le_mul_of_nonpos_left hpsi_x6 (by dsimp only [w6, w7]; linarith)
  have ht7 : (w7 - w8) * ((1085 : ℝ) / 1000 * (19 / 30 * (i : ℝ))) ≤ (w7 - w8) * Chebyshev.psi x7 :=
    mul_le_mul_of_nonpos_left hpsi_x7 (by dsimp only [w7, w8]; linarith)
  have ht8 : (w8 - w9) * ((1085 : ℝ) / 1000 * (7 / 10 * (i : ℝ))) ≤ (w8 - w9) * Chebyshev.psi x8 :=
    mul_le_mul_of_nonpos_left hpsi_x8 (by dsimp only [w8, w9]; linarith)
  have hcomb : w9 * ((92129 : ℝ) / 100000 * ((i : ℝ) - 1) - 5 / 2 * Real.log i) -
      w1 * ((1085 : ℝ) / 1000 * 4) +
      (w1 - w2) * ((92129 : ℝ) / 100000 * (7 / 30 * (i : ℝ) - 2) - 5 / 2 * Real.log i) +
      (w2 - w3) * ((1085 : ℝ) / 1000 * (1 / 4 * (i : ℝ))) +
      (w3 - w4) * ((1085 : ℝ) / 1000 * (1 / 3 * (i : ℝ))) +
      (w4 - w5) * ((1085 : ℝ) / 1000 * (7 / 20 * (i : ℝ))) +
      (w5 - w6) * ((92129 : ℝ) / 100000 * (1 / 2 * (i : ℝ) - 1) - 5 / 2 * Real.log i) +
      (w6 - w7) * ((1085 : ℝ) / 1000 * (17 / 30 * (i : ℝ))) +
      (w7 - w8) * ((1085 : ℝ) / 1000 * (19 / 30 * (i : ℝ))) +
      (w8 - w9) * ((1085 : ℝ) / 1000 * (7 / 10 * (i : ℝ))) ≤
      ∑ q ∈ Icc 1 (i - 1), (f q : ℝ) * Λ q :=
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add (add_le_add (sub_le_sub ht9 ht0) ht1) ht2) ht3) ht4) ht5) ht6) ht7) ht8).trans htot
  have hpoly : (645 : ℝ) / 1000 * (i : ℝ) ^ 2 - 37 / 10 * (i : ℝ) * Real.log i - 10 * (i : ℝ) ≤
      w9 * ((92129 : ℝ) / 100000 * ((i : ℝ) - 1) - 5 / 2 * Real.log i) -
      w1 * ((1085 : ℝ) / 1000 * 4) +
      (w1 - w2) * ((92129 : ℝ) / 100000 * (7 / 30 * (i : ℝ) - 2) - 5 / 2 * Real.log i) +
      (w2 - w3) * ((1085 : ℝ) / 1000 * (1 / 4 * (i : ℝ))) +
      (w3 - w4) * ((1085 : ℝ) / 1000 * (1 / 3 * (i : ℝ))) +
      (w4 - w5) * ((1085 : ℝ) / 1000 * (7 / 20 * (i : ℝ))) +
      (w5 - w6) * ((92129 : ℝ) / 100000 * (1 / 2 * (i : ℝ) - 1) - 5 / 2 * Real.log i) +
      (w6 - w7) * ((1085 : ℝ) / 1000 * (17 / 30 * (i : ℝ))) +
      (w7 - w8) * ((1085 : ℝ) / 1000 * (19 / 30 * (i : ℝ))) +
      (w8 - w9) * ((1085 : ℝ) / 1000 * (7 / 10 * (i : ℝ))) := by
    dsimp only [w1, w2, w3, w4, w5, w6, w7, w8, w9]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (i : ℝ) by linarith) hlogi_nn, sq_nonneg ((i : ℝ) - 500)]
  exact hpoly.trans hcomb

set_option maxHeartbeats 1200000 in
lemma rhs_core_lower {n i : ℕ} (hi : 500 ≤ i) (hn : 6 * i ≤ n) :
    let K := 7 * i / 10
    let m := 3 * K + 1 - i
    let A := K * (K + 1) / 2
    let f := fun q : ℕ => if i ≤ q then 0 else if i % q = 0 then m else
      min m (K / q * (3 * (q - 1) - (q - 1 + i % q)) + (3 * (K % q) - (q - 1 + i % q)))
    let g := fun p : ℕ => ∑ d ∈ Ico 1 (Nat.log p n + 1), f (p ^ d)
    ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ)) * Real.log ((n : ℝ) / (i : ℝ)) +
      6227 / 10000 * (i : ℝ) ^ 2 - 43 / 10 * (i : ℝ) * Real.log (i : ℝ) - 16 * (i : ℝ) ≤
      (m : ℝ) * Real.log (n.choose i : ℝ) +
      (∑ p ∈ (range i).filter Nat.Prime, (g p : ℝ) * Real.log p) +
      3 * Real.log (K.superFactorial : ℝ) + (A : ℝ) * Real.log 4 - 3 * (A : ℝ) * Real.log (n : ℝ) := by
  intro K m A f g
  have h2A : 2 * A = K * (K + 1) := two_mul_tri K
  have h2Ar : 2 * (A : ℝ) = (K : ℝ) * ((K : ℝ) + 1) := by exact_mod_cast h2A
  have hK_lo_n : 7 * i - 9 ≤ 10 * K := by dsimp only [K]; omega
  have hK_hi_n : 10 * K ≤ 7 * i := by dsimp only [K]; omega
  have hm_eq : m + i = 3 * K + 1 := by dsimp only [m, K]; omega
  have hKr_lo : (7 * (i : ℝ) - 9) / 10 ≤ (K : ℝ) := by
    have hr : ((7 * i - 9 : ℕ) : ℝ) ≤ (10 * K : ℕ) := by exact_mod_cast hK_lo_n
    rw [Nat.cast_sub (by omega)] at hr; push_cast at hr; linarith
  have hKr_hi : (K : ℝ) ≤ 7 * (i : ℝ) / 10 := by
    have hr : ((10 * K : ℕ) : ℝ) ≤ (7 * i : ℕ) := by exact_mod_cast hK_hi_n
    push_cast at hr; linarith
  have hmr_eq : (m : ℝ) + (i : ℝ) = 3 * (K : ℝ) + 1 := by exact_mod_cast hm_eq
  have hmr_lo : (11 * (i : ℝ) - 17) / 10 ≤ (m : ℝ) := by linarith
  have hmr_hi : (m : ℝ) ≤ (11 * (i : ℝ) + 10) / 10 := by linarith
  have hir : (500 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hA_lo : (49 * (i : ℝ) ^ 2 - 56 * (i : ℝ) - 9) / 200 ≤ (A : ℝ) := by nlinarith
  have hA_hi : (A : ℝ) ≤ (49 * (i : ℝ) ^ 2 + 70 * (i : ℝ)) / 200 := by nlinarith
  have hch := choose_log_ge (by omega : 1 ≤ i) hn
  have hsf := superFactorial_log_ge (K := K) (by dsimp only [K]; omega)
  have hg1 := g_sum_ge_vonMangoldt (n := n) (i := i) (by omega) (by omega) f
  have hg2 := g_sum_lower_bound hi
  have hlog4 : (138629 : ℝ) / 100000 ≤ Real.log 4 := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [log_two_bounds.1]
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith only [hKr_lo, hir]
  have hipos : (0 : ℝ) < (i : ℝ) := by linarith only [hir]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogKi : -(3567 : ℝ) / 10000 - 2 / (i : ℝ) ≤ Real.log ((K : ℝ) / (i : ℝ)) := by
    have h710 : -(3567 : ℝ) / 10000 ≤ Real.log (7 / 10) := by
      have hdiv : Real.log (7 / 10 : ℝ) = Real.log 7 - Real.log 2 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        ring
      linarith only [hdiv, log_seven_bounds.1, log_two_bounds.2, log_five_bounds.2]
    have hfac : (7 : ℝ) / 10 * (1 - 9 / (7 * (i : ℝ))) ≤ (K : ℝ) / (i : ℝ) := by
      rw [le_div_iff₀ hipos]
      have : (7 : ℝ) / 10 * (1 - 9 / (7 * (i : ℝ))) * (i : ℝ) = (7 * (i : ℝ) - 9) / 10 := by
        field_simp
      linarith only [this, hKr_lo]
    have h1u_pos : 0 < 1 - 9 / (7 * (i : ℝ)) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith only [hir]
    have hlog_1u : -(2 / (i : ℝ)) ≤ Real.log (1 - 9 / (7 * (i : ℝ))) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
      rw [Real.log_inv] at hinv
      have hle : (1 - 9 / (7 * (i : ℝ)))⁻¹ - 1 ≤ 2 / (i : ℝ) := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1u_pos]
        have : (1 - 9 / (7 * (i : ℝ))) * (2 / (i : ℝ) + 1) - 1 = (5 * (i : ℝ) - 18) / (7 * (i : ℝ) ^ 2) := by
          field_simp; ring
        have hnn : 0 ≤ (5 * (i : ℝ) - 18) / (7 * (i : ℝ) ^ 2) :=
          div_nonneg (by linarith only [hir]) (by positivity)
        linarith only [this, hnn]
      linarith only [hinv, hle]
    have hlog_mono := Real.log_le_log (by positivity) hfac
    rw [Real.log_mul (by norm_num) h1u_pos.ne'] at hlog_mono
    linarith only [h710, hlog_1u, hlog_mono]
  have hlogKi_neg : Real.log ((K : ℝ) / (i : ℝ)) ≤ 0 := by
    apply Real.log_nonpos (by positivity)
    rw [div_le_one hipos]
    linarith only [hKr_hi, hir]
  have hlog_nK : Real.log ((K : ℝ) / (i : ℝ)) - Real.log ((n : ℝ) / (i : ℝ)) =
      Real.log (K : ℝ) - Real.log (n : ℝ) := by
    rw [Real.log_div hKpos.ne' hipos.ne', Real.log_div hnpos.ne' hipos.ne']
    ring
  have hsf_comb : 3 * (A : ℝ) * (Real.log ((K : ℝ) / (i : ℝ)) - Real.log ((n : ℝ) / (i : ℝ))) -
      9 / 4 * (K : ℝ) ^ 2 ≤ 3 * Real.log (K.superFactorial : ℝ) - 3 * (A : ℝ) * Real.log (n : ℝ) := by
    have h3A_eq : 3 * (A : ℝ) = 3 / 2 * (K : ℝ) ^ 2 + 3 / 2 * (K : ℝ) := by linarith only [h2Ar, show (K : ℝ) * ((K : ℝ) + 1) = (K : ℝ) ^ 2 + (K : ℝ) by ring]
    rw [hlog_nK]
    have hmul : 3 * (A : ℝ) * (Real.log (K : ℝ) - Real.log (n : ℝ)) =
        3 * ((K : ℝ) ^ 2 / 2 * Real.log (K : ℝ) + (K : ℝ) / 2 * Real.log (K : ℝ)) - 3 * (A : ℝ) * Real.log (n : ℝ) := by
      have : 3 * (A : ℝ) * Real.log (K : ℝ) = 3 * ((K : ℝ) ^ 2 / 2 * Real.log (K : ℝ) + (K : ℝ) / 2 * Real.log (K : ℝ)) := by
        rw [h3A_eq]; ring
      linarith only [this, show 3 * (A : ℝ) * (Real.log (K : ℝ) - Real.log (n : ℝ)) = 3 * (A : ℝ) * Real.log (K : ℝ) - 3 * (A : ℝ) * Real.log (n : ℝ) by ring]
    linarith only [hsf, hmul]
  have hlog_ni_pos : 0 ≤ Real.log ((n : ℝ) / (i : ℝ)) := by
    apply Real.log_nonneg
    rw [one_le_div hipos]
    exact_mod_cast (by omega : i ≤ n)
  have hlogi_nn : 0 ≤ Real.log (i : ℝ) := Real.log_nonneg (by linarith only [hir])
  have hslope_le : (365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ) ≤ (m : ℝ) * (i : ℝ) - 3 * (A : ℝ) := by
    nlinarith only [hmr_lo, hA_hi, hir]
  have hterm_logni : ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ)) * Real.log ((n : ℝ) / (i : ℝ)) ≤
      ((m : ℝ) * (i : ℝ) - 3 * (A : ℝ)) * Real.log ((n : ℝ) / (i : ℝ)) :=
    mul_le_mul_of_nonneg_right hslope_le hlog_ni_pos
  have hterm_m_ch : (m : ℝ) * ((i : ℝ) * (Real.log ((n : ℝ) / (i : ℝ)) + 9116 / 10000) - Real.log (i : ℝ) / 2 - 11 / 10) ≤
      (m : ℝ) * Real.log (n.choose i : ℝ) :=
    mul_le_mul_of_nonneg_left hch (Nat.cast_nonneg m)
  have hterm_Ki : 3 * ((49 * (i : ℝ) ^ 2 + 70 * (i : ℝ)) / 200) * (-(3567 : ℝ) / 10000 - 2 / (i : ℝ)) ≤
      3 * (A : ℝ) * Real.log ((K : ℝ) / (i : ℝ)) := by
    have h1 : 3 * ((49 * (i : ℝ) ^ 2 + 70 * (i : ℝ)) / 200) * Real.log ((K : ℝ) / (i : ℝ)) ≤
        3 * (A : ℝ) * Real.log ((K : ℝ) / (i : ℝ)) :=
      mul_le_mul_of_nonpos_right (by linarith only [hA_hi]) hlogKi_neg
    have h2 : 3 * ((49 * (i : ℝ) ^ 2 + 70 * (i : ℝ)) / 200) * (-(3567 : ℝ) / 10000 - 2 / (i : ℝ)) ≤
        3 * ((49 * (i : ℝ) ^ 2 + 70 * (i : ℝ)) / 200) * Real.log ((K : ℝ) / (i : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogKi (by positivity)
    exact h2.trans h1
  have hKi_simp : 3 * ((49 * (i : ℝ) ^ 2 + 70 * (i : ℝ)) / 200) * (-(3567 : ℝ) / 10000 - 2 / (i : ℝ)) =
      -(524349 : ℝ) / 2000000 * (i : ℝ) ^ 2 - (368907 : ℝ) / 200000 * (i : ℝ) - 21 / 10 := by
    have hi_ne : (i : ℝ) ≠ 0 := hipos.ne'
    field_simp
    ring
  rw [hKi_simp] at hterm_Ki
  have hterm_4A : (A : ℝ) * (138629 / 100000) ≤ (A : ℝ) * Real.log 4 :=
    mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg A)
  have hterm_m_logi : -(11 * (i : ℝ) + 10) / 10 * (Real.log (i : ℝ) / 2 + 11 / 10) ≤
      -(m : ℝ) * (Real.log (i : ℝ) / 2 + 11 / 10) := by
    have : (m : ℝ) * (Real.log (i : ℝ) / 2 + 11 / 10) ≤ (11 * (i : ℝ) + 10) / 10 * (Real.log (i : ℝ) / 2 + 11 / 10) :=
      mul_le_mul_of_nonneg_right hmr_hi (by linarith only [hlogi_nn])
    linarith only [this]
  have hterm_K2 : -(9 : ℝ) / 4 * (49 / 100 * (i : ℝ) ^ 2) ≤ -(9 : ℝ) / 4 * (K : ℝ) ^ 2 := by
    have : (K : ℝ) ^ 2 ≤ (7 * (i : ℝ) / 10) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg K) hKr_hi 2
    nlinarith only [this]
  have hmi_c : (11 * (i : ℝ) - 17) / 10 * ((i : ℝ) * (9116 / 10000)) ≤ (m : ℝ) * ((i : ℝ) * (9116 / 10000)) :=
    mul_le_mul_of_nonneg_right hmr_lo (by positivity)
  have hA_c : (49 * (i : ℝ) ^ 2 - 56 * (i : ℝ) - 9) / 200 * (138629 / 100000) ≤ (A : ℝ) * (138629 / 100000) :=
    mul_le_mul_of_nonneg_right hA_lo (by norm_num)
  have hch_exp : (m : ℝ) * ((i : ℝ) * (Real.log ((n : ℝ) / (i : ℝ)) + 9116 / 10000) - Real.log (i : ℝ) / 2 - 11 / 10) =
      (m : ℝ) * (i : ℝ) * Real.log ((n : ℝ) / (i : ℝ)) + (m : ℝ) * ((i : ℝ) * (9116 / 10000)) -
        (m : ℝ) * (Real.log (i : ℝ) / 2 + 11 / 10) := by ring
  have hsf_exp : 3 * (A : ℝ) * (Real.log ((K : ℝ) / (i : ℝ)) - Real.log ((n : ℝ) / (i : ℝ))) =
      3 * (A : ℝ) * Real.log ((K : ℝ) / (i : ℝ)) - 3 * (A : ℝ) * Real.log ((n : ℝ) / (i : ℝ)) := by ring
  have hslope_exp : ((m : ℝ) * (i : ℝ) - 3 * (A : ℝ)) * Real.log ((n : ℝ) / (i : ℝ)) =
      (m : ℝ) * (i : ℝ) * Real.log ((n : ℝ) / (i : ℝ)) - 3 * (A : ℝ) * Real.log ((n : ℝ) / (i : ℝ)) := by ring
  rw [hch_exp] at hterm_m_ch
  rw [hsf_exp] at hsf_comb
  rw [hslope_exp] at hterm_logni
  have hpoly : (6227 : ℝ) / 10000 * (i : ℝ) ^ 2 - 43 / 10 * (i : ℝ) * Real.log (i : ℝ) - 16 * (i : ℝ) ≤
      (11 * (i : ℝ) - 17) / 10 * ((i : ℝ) * (9116 / 10000)) +
      ((645 : ℝ) / 1000 * (i : ℝ) ^ 2 - 37 / 10 * (i : ℝ) * Real.log (i : ℝ) - 10 * (i : ℝ)) +
      (-(524349 : ℝ) / 2000000 * (i : ℝ) ^ 2 - (368907 : ℝ) / 200000 * (i : ℝ) - 21 / 10) +
      (49 * (i : ℝ) ^ 2 - 56 * (i : ℝ) - 9) / 200 * (138629 / 100000) -
      (11 * (i : ℝ) + 10) / 10 * (Real.log (i : ℝ) / 2 + 11 / 10) -
      (9 : ℝ) / 4 * (49 / 100 * (i : ℝ) ^ 2) := by
    nlinarith only [hir, hlogi_nn, mul_nonneg (show (0 : ℝ) ≤ (i : ℝ) - 500 by linarith only [hir]) hlogi_nn, sq_nonneg ((i : ℝ) - 500)]
  have hg2' : (645 : ℝ) / 1000 * (i : ℝ) ^ 2 - 37 / 10 * (i : ℝ) * Real.log (i : ℝ) - 10 * (i : ℝ) ≤
      ∑ q ∈ Icc 1 (i - 1), (f q : ℝ) * Λ q := hg2
  linarith only [hterm_logni, hterm_m_ch, hsf_comb, hterm_Ki, hterm_4A, hterm_m_logi, hterm_K2,
    hg1, hg2', hmi_c, hA_c, hpoly]

lemma lhs_prime_le_theta_add {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ∑ p ∈ (range i).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p ≤
      Chebyshev.theta ((i - 1 : ℕ) : ℝ) + (Chebyshev.psi n - Chebyshev.theta n) := by
  have hfilt : (range i).filter Nat.Prime = Nat.primesLE (i - 1) := by
    rw [Nat.primesLE_eq_filter_range, Nat.sub_add_cancel hi]
  rw [hfilt, Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.psi_eq_sum_mul_log_prime,
    Chebyshev.theta_eq_sum_primesLE_log]
  rw [← sum_sub_distrib]
  have hsub : Nat.primesLE (i - 1) ⊆ Nat.primesLE n := by
    intro p hp; rw [Nat.mem_primesLE] at hp ⊢; exact ⟨by omega, hp.2⟩
  have hsplit : ∑ p ∈ Nat.primesLE (i - 1), ((Nat.log p n : ℝ) * Real.log p) =
      (∑ p ∈ Nat.primesLE (i - 1), Real.log p) +
        ∑ p ∈ Nat.primesLE (i - 1), ((Nat.log p n : ℝ) * Real.log p - Real.log p) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun p _ => by ring
  rw [hsplit]
  refine add_le_add le_rfl ?_
  refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
  have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
  have hpn : p ≤ n := Nat.le_of_mem_primesLE hp
  have hlog_ge1 : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hpr.one_lt (by simpa using hpn)
  have hlogr : (1 : ℝ) ≤ (Nat.log p n : ℝ) := by exact_mod_cast hlog_ge1
  have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
  nlinarith

lemma quasiconcave_pos {a b c u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (huv : u ≤ v)
    (h_u : 0 < a * Real.log u - b * (u ^ (2 : ℝ)⁻¹ + u ^ (3 : ℝ)⁻¹ + u ^ (5 : ℝ)⁻¹) - c)
    (h_v : 0 < a * Real.log v - b * (v ^ (2 : ℝ)⁻¹ + v ^ (3 : ℝ)⁻¹ + v ^ (5 : ℝ)⁻¹) - c) :
    ∀ t : ℝ, u ≤ t → t ≤ v →
      0 < a * Real.log t - b * (t ^ (2 : ℝ)⁻¹ + t ^ (3 : ℝ)⁻¹ + t ^ (5 : ℝ)⁻¹) - c := by
  let h : ℝ → ℝ := fun s => a * Real.log s - b * (s ^ (2 : ℝ)⁻¹ + s ^ (3 : ℝ)⁻¹ + s ^ (5 : ℝ)⁻¹) - c
  let g : ℝ → ℝ := fun s => a - b * ((2 : ℝ)⁻¹ * s ^ (2 : ℝ)⁻¹ + (3 : ℝ)⁻¹ * s ^ (3 : ℝ)⁻¹ + (5 : ℝ)⁻¹ * s ^ (5 : ℝ)⁻¹)
  have hderiv : ∀ s > 0, HasDerivAt h (g s / s) s := by
    intro s hs
    have hdlog : HasDerivAt (fun x => a * Real.log x) (a * s⁻¹) s :=
      (Real.hasDerivAt_log hs.ne').const_mul a
    have hd2 := Real.hasDerivAt_rpow_const (x := s) (p := (2 : ℝ)⁻¹) (Or.inl hs.ne')
    have hd3 := Real.hasDerivAt_rpow_const (x := s) (p := (3 : ℝ)⁻¹) (Or.inl hs.ne')
    have hd5 := Real.hasDerivAt_rpow_const (x := s) (p := (5 : ℝ)⁻¹) (Or.inl hs.ne')
    have hds := (hdlog.sub (((hd2.add hd3).add hd5).const_mul b)).sub (hasDerivAt_const s c)
    have hdeq : a * s⁻¹ - b * ((2 : ℝ)⁻¹ * s ^ ((2 : ℝ)⁻¹ - 1) + (3 : ℝ)⁻¹ * s ^ ((3 : ℝ)⁻¹ - 1) +
        (5 : ℝ)⁻¹ * s ^ ((5 : ℝ)⁻¹ - 1)) - 0 = g s / s := by
      have hr2 : s ^ ((2 : ℝ)⁻¹ - 1) = s ^ (2 : ℝ)⁻¹ / s := by
        rw [Real.rpow_sub hs, Real.rpow_one]
      have hr3 : s ^ ((3 : ℝ)⁻¹ - 1) = s ^ (3 : ℝ)⁻¹ / s := by
        rw [Real.rpow_sub hs, Real.rpow_one]
      have hr5 : s ^ ((5 : ℝ)⁻¹ - 1) = s ^ (5 : ℝ)⁻¹ / s := by
        rw [Real.rpow_sub hs, Real.rpow_one]
      dsimp only [g]
      rw [hr2, hr3, hr5]
      field_simp
      ring
    rwa [hdeq] at hds
  have hg_anti : ∀ s1 s2, 0 < s1 → s1 ≤ s2 → g s2 ≤ g s1 := by
    intro s1 s2 hs1 hle
    have h2 : s1 ^ (2 : ℝ)⁻¹ ≤ s2 ^ (2 : ℝ)⁻¹ := Real.rpow_le_rpow hs1.le hle (by norm_num)
    have h3 : s1 ^ (3 : ℝ)⁻¹ ≤ s2 ^ (3 : ℝ)⁻¹ := Real.rpow_le_rpow hs1.le hle (by norm_num)
    have h5 : s1 ^ (5 : ℝ)⁻¹ ≤ s2 ^ (5 : ℝ)⁻¹ := Real.rpow_le_rpow hs1.le hle (by norm_num)
    dsimp only [g]; nlinarith
  intro t hut htv
  by_cases hgt : 0 ≤ g t
  · have hmon : MonotoneOn h (Set.Icc u t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc u t)
      · intro s hs; exact (hderiv s (by linarith [hs.1])).continuousAt.continuousWithinAt
      · intro s hs; rw [interior_Icc] at hs; exact (hderiv s (by linarith [hs.1])).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs0 : 0 < s := by linarith [hs.1]
        rw [(hderiv s hs0).deriv]
        exact div_nonneg (hgt.trans (hg_anti s t hs0 hs.2.le)) hs0.le
    exact h_u.trans_le (hmon ⟨le_rfl, hut⟩ ⟨hut, le_rfl⟩ hut)
  · have hgt' : g t ≤ 0 := le_of_not_ge hgt
    have hanti : AntitoneOn h (Set.Icc t v) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t v)
      · intro s hs; exact (hderiv s (by linarith [hs.1])).continuousAt.continuousWithinAt
      · intro s hs; rw [interior_Icc] at hs; exact (hderiv s (by linarith [hs.1])).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs0 : 0 < s := by linarith [hs.1]
        rw [(hderiv s hs0).deriv]
        exact div_nonpos_of_nonpos_of_nonneg ((hg_anti t s (by linarith) hs.1.le).trans hgt') hs0.le
    exact h_v.trans_le (hanti ⟨le_rfl, htv⟩ ⟨htv, le_rfl⟩ htv)

lemma h4_from_log_lt {n i K m A : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hK : K < i)
    (hm : m + i ≤ 3 * K + 1) (hA : 2 * A = K * (K + 1))
    (hlog : 3 * (A : ℝ) * Real.log (n : ℝ) +
      (m : ℝ) * (∑ p ∈ (range i).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p) <
      (m : ℝ) * Real.log (n.choose i : ℝ) +
      (∑ p ∈ (range i).filter Nat.Prime,
        ((∑ d ∈ Ico 1 (Nat.log p n + 1),
          (if i ≤ p ^ d then 0 else if i % p ^ d = 0 then m else
            min m (K / p ^ d * (3 * (p ^ d - 1) - (p ^ d - 1 + i % p ^ d)) +
              (3 * (K % p ^ d) - (p ^ d - 1 + i % p ^ d)))) : ℕ) : ℝ) * Real.log p) +
      3 * Real.log (K.superFactorial : ℝ) + (A : ℝ) * Real.log 4) :
    ∃ K m A : ℕ, K < i ∧ m + i ≤ 3 * K + 1 ∧ 2 * A = K * (K + 1) ∧
      let f := fun q : ℕ => if i ≤ q then 0 else if i % q = 0 then m else
        min m (K / q * (3 * (q - 1) - (q - 1 + i % q)) + (3 * (K % q) - (q - 1 + i % q)))
      let g := fun p : ℕ => ∑ d ∈ Finset.Ico 1 (Nat.log p n + 1), f (p ^ d)
      (n ^ 3) ^ A * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ Nat.log p n) ^ m <
        (n.choose i ^ m * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ g p)) *
          (K.superFactorial ^ 3 * 4 ^ A) := by
  refine ⟨K, m, A, hK, hm, hA, ?_⟩
  dsimp only
  set f := fun q : ℕ => if i ≤ q then 0 else if i % q = 0 then m else
    min m (K / q * (3 * (q - 1) - (q - 1 + i % q)) + (3 * (K % q) - (q - 1 + i % q)))
  set g := fun p : ℕ => ∑ d ∈ Ico 1 (Nat.log p n + 1), f (p ^ d)
  have hP_pos : ∀ p ∈ (range i).filter Nat.Prime, 0 < p := fun p hp => (mem_filter.mp hp).2.pos
  have hsf_pos : 0 < K.superFactorial := by
    rw [← Nat.prod_range_succ_factorial]
    exact prod_pos fun k _ => Nat.factorial_pos k
  have hL_pos : (0 : ℝ) < (((n ^ 3) ^ A * (∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n) ^ m : ℕ) : ℝ) := by
    have : 0 < (n ^ 3) ^ A * (∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n) ^ m :=
      mul_pos (pow_pos (pow_pos (by omega) 3) A) (pow_pos (prod_pos fun p hp => pow_pos (hP_pos p hp) _) m)
    exact_mod_cast this
  have hR_pos : (0 : ℝ) < (((n.choose i ^ m * (∏ p ∈ (range i).filter Nat.Prime, p ^ g p)) *
      (K.superFactorial ^ 3 * 4 ^ A) : ℕ) : ℝ) := by
    have : 0 < (n.choose i ^ m * (∏ p ∈ (range i).filter Nat.Prime, p ^ g p)) *
        (K.superFactorial ^ 3 * 4 ^ A) :=
      mul_pos (mul_pos (pow_pos (Nat.choose_pos hin) m) (prod_pos fun p hp => pow_pos (hP_pos p hp) _))
        (mul_pos (pow_pos hsf_pos 3) (pow_pos (by decide) A))
    exact_mod_cast this
  suffices hreal : (((n ^ 3) ^ A * (∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n) ^ m : ℕ) : ℝ) <
      (((n.choose i ^ m * (∏ p ∈ (range i).filter Nat.Prime, p ^ g p)) *
        (K.superFactorial ^ 3 * 4 ^ A) : ℕ) : ℝ) by
    exact_mod_cast hreal
  rw [← Real.log_lt_log_iff hL_pos hR_pos]
  have hlogL : Real.log (((n ^ 3) ^ A * (∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n) ^ m : ℕ) : ℝ) =
      3 * (A : ℝ) * Real.log (n : ℝ) +
        (m : ℝ) * (∑ p ∈ (range i).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    push_cast
    rw [Real.log_mul (by positivity) (by
      exact (pow_pos (prod_pos fun p hp => pow_pos (by exact_mod_cast hP_pos p hp) _) m).ne'),
      Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_prod fun p hp => (pow_pos (by exact_mod_cast hP_pos p hp) _).ne']
    have hsum : ∑ p ∈ (range i).filter Nat.Prime, Real.log ((p : ℝ) ^ Nat.log p n) =
        ∑ p ∈ (range i).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p :=
      sum_congr rfl fun p _ => Real.log_pow _ _
    rw [hsum]; ring
  have hlogR : Real.log (((n.choose i ^ m * (∏ p ∈ (range i).filter Nat.Prime, p ^ g p)) *
      (K.superFactorial ^ 3 * 4 ^ A) : ℕ) : ℝ) =
      (m : ℝ) * Real.log (n.choose i : ℝ) +
        (∑ p ∈ (range i).filter Nat.Prime, (g p : ℝ) * Real.log p) +
        3 * Real.log (K.superFactorial : ℝ) + (A : ℝ) * Real.log 4 := by
    push_cast
    have hp1 : (0 : ℝ) < (n.choose i : ℝ) ^ m := pow_pos (by exact_mod_cast Nat.choose_pos hin) m
    have hp2 : (0 : ℝ) < ∏ p ∈ (range i).filter Nat.Prime, (p : ℝ) ^ g p :=
      prod_pos fun p hp => pow_pos (by exact_mod_cast hP_pos p hp) _
    have hp3 : (0 : ℝ) < (K.superFactorial : ℝ) ^ 3 := pow_pos (by exact_mod_cast hsf_pos) 3
    have hp4 : (0 : ℝ) < (4 : ℝ) ^ A := by positivity
    rw [Real.log_mul (mul_pos hp1 hp2).ne' (mul_pos hp3 hp4).ne',
      Real.log_mul hp1.ne' hp2.ne', Real.log_mul hp3.ne' hp4.ne',
      Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_prod fun p hp => (pow_pos (by exact_mod_cast hP_pos p hp) _).ne']
    have hsum : ∑ p ∈ (range i).filter Nat.Prime, Real.log ((p : ℝ) ^ g p) =
        ∑ p ∈ (range i).filter Nat.Prime, (g p : ℝ) * Real.log p :=
      sum_congr rfl fun p _ => Real.log_pow _ _
    rw [hsum]; ring
  rw [hlogL, hlogR]
  exact hlog

lemma h4_analytic_regimeA_core {n i u : ℕ} (hi : 500 ≤ i) (hu6 : 6 * i ≤ u) (hun : u ≤ n)
    (hni2 : n ≤ i ^ 2)
    (h_u : 0 < ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ)) * Real.log ((u : ℝ) / (i : ℝ)) -
      5708 / 10000 * (i : ℝ) ^ 2 - 43 / 10 * (i : ℝ) * Real.log (i : ℝ) - 171 / 10 * (i : ℝ) -
      (11 / 10 * (i : ℝ) + 1) * (1085 / 1000) * ((u : ℝ) ^ (2 : ℝ)⁻¹ + (u : ℝ) ^ (3 : ℝ)⁻¹ + (u : ℝ) ^ (5 : ℝ)⁻¹))
    (h_v : 0 < ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ)) * Real.log (((i ^ 2 : ℕ) : ℝ) / (i : ℝ)) -
      5708 / 10000 * (i : ℝ) ^ 2 - 43 / 10 * (i : ℝ) * Real.log (i : ℝ) - 171 / 10 * (i : ℝ) -
      (11 / 10 * (i : ℝ) + 1) * (1085 / 1000) * (((i ^ 2 : ℕ) : ℝ) ^ (2 : ℝ)⁻¹ + ((i ^ 2 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹ + ((i ^ 2 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹)) :
    ∃ K m A : ℕ, K < i ∧ m + i ≤ 3 * K + 1 ∧ 2 * A = K * (K + 1) ∧
      let f := fun q : ℕ => if i ≤ q then 0 else if i % q = 0 then m else
        min m (K / q * (3 * (q - 1) - (q - 1 + i % q)) + (3 * (K % q) - (q - 1 + i % q)))
      let g := fun p : ℕ => ∑ d ∈ Finset.Ico 1 (Nat.log p n + 1), f (p ^ d)
      (n ^ 3) ^ A * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ Nat.log p n) ^ m <
        (n.choose i ^ m * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ g p)) *
          (K.superFactorial ^ 3 * 4 ^ A) := by
  set K := 7 * i / 10
  set m := 3 * K + 1 - i
  set A := K * (K + 1) / 2
  have h2A : 2 * A = K * (K + 1) := two_mul_tri K
  apply h4_from_log_lt (K := K) (m := m) (A := A) (by omega) (by omega) (by dsimp only [K]; omega)
    (by dsimp only [m, K]; omega) h2A
  have hcore := rhs_core_lower hi (by omega : 6 * i ≤ n)
  dsimp only at hcore
  have hlhs := lhs_prime_le_theta_add (n := n) (i := i) (by omega) (by omega)
  have hth_i : Chebyshev.theta ((i - 1 : ℕ) : ℝ) ≤ (1085 : ℝ) / 1000 * (i : ℝ) := by
    have h1 := (Chebyshev.theta_le_psi (i - 1 : ℕ)).trans (psi_le_linear (by positivity))
    have h2 : ((i - 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.sub_le i 1
    linarith
  have hdiff_n := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (n : ℝ)
  have hp2 := psi_le_linear (x := (n : ℝ) ^ (2 : ℝ)⁻¹) (by positivity)
  have hp3 := psi_le_linear (x := (n : ℝ) ^ (3 : ℝ)⁻¹) (by positivity)
  have hp5 := psi_le_linear (x := (n : ℝ) ^ (5 : ℝ)⁻¹) (by positivity)
  have hmr_hi : (m : ℝ) ≤ 11 / 10 * (i : ℝ) + 1 := by
    have : 10 * m ≤ 11 * i + 10 := by dsimp only [m, K]; omega
    have hr : ((10 * m : ℕ) : ℝ) ≤ ((11 * i + 10 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hr; linarith
  have hir : (500 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hlhs_m : (m : ℝ) * (∑ p ∈ (range i).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p) ≤
      (11 / 10 * (i : ℝ) + 1) * (1085 / 1000 * (i : ℝ) +
        1085 / 1000 * ((n : ℝ) ^ (2 : ℝ)⁻¹ + (n : ℝ) ^ (3 : ℝ)⁻¹ + (n : ℝ) ^ (5 : ℝ)⁻¹)) := by
    have hsum_nn : 0 ≤ ∑ p ∈ (range i).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p :=
      sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le))
    have hbound : ∑ p ∈ (range i).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p ≤
        1085 / 1000 * (i : ℝ) + 1085 / 1000 * ((n : ℝ) ^ (2 : ℝ)⁻¹ + (n : ℝ) ^ (3 : ℝ)⁻¹ + (n : ℝ) ^ (5 : ℝ)⁻¹) := by
      linarith
    exact mul_le_mul hmr_hi hbound hsum_nn (by positivity)
  -- Apply quasiconcave_pos on [u, i^2]!
  set a : ℝ := 365 / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ)
  set b : ℝ := (11 / 10 * (i : ℝ) + 1) * (1085 / 1000)
  set c : ℝ := a * Real.log (i : ℝ) + 5708 / 10000 * (i : ℝ) ^ 2 + 43 / 10 * (i : ℝ) * Real.log (i : ℝ) + 171 / 10 * (i : ℝ)
  have ha_pos : 0 < a := by dsimp only [a]; nlinarith
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hipos : (0 : ℝ) < (i : ℝ) := by linarith only [hir]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have huv : (u : ℝ) ≤ ((i ^ 2 : ℕ) : ℝ) := by exact_mod_cast (hun.trans hni2)
  have hlog_div_u : Real.log ((u : ℝ) / (i : ℝ)) = Real.log (u : ℝ) - Real.log (i : ℝ) :=
    Real.log_div hu_pos.ne' hipos.ne'
  have hlog_div_v : Real.log (((i ^ 2 : ℕ) : ℝ) / (i : ℝ)) = Real.log ((i ^ 2 : ℕ) : ℝ) - Real.log (i : ℝ) :=
    Real.log_div (by positivity) hipos.ne'
  have hlog_div_n : Real.log ((n : ℝ) / (i : ℝ)) = Real.log (n : ℝ) - Real.log (i : ℝ) :=
    Real.log_div hnpos.ne' hipos.ne'
  have h_u' : 0 < a * Real.log (u : ℝ) - b * ((u : ℝ) ^ (2 : ℝ)⁻¹ + (u : ℝ) ^ (3 : ℝ)⁻¹ + (u : ℝ) ^ (5 : ℝ)⁻¹) - c := by
    rw [hlog_div_u] at h_u
    have heq : a * Real.log (u : ℝ) - b * ((u : ℝ) ^ (2 : ℝ)⁻¹ + (u : ℝ) ^ (3 : ℝ)⁻¹ + (u : ℝ) ^ (5 : ℝ)⁻¹) - c =
        a * (Real.log (u : ℝ) - Real.log (i : ℝ)) -
        5708 / 10000 * (i : ℝ) ^ 2 - 43 / 10 * (i : ℝ) * Real.log (i : ℝ) - 171 / 10 * (i : ℝ) -
        b * ((u : ℝ) ^ (2 : ℝ)⁻¹ + (u : ℝ) ^ (3 : ℝ)⁻¹ + (u : ℝ) ^ (5 : ℝ)⁻¹) := by
      dsimp only [c]; ring
    linarith only [h_u, heq]
  have h_v' : 0 < a * Real.log ((i ^ 2 : ℕ) : ℝ) - b * (((i ^ 2 : ℕ) : ℝ) ^ (2 : ℝ)⁻¹ + ((i ^ 2 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹ + ((i ^ 2 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹) - c := by
    rw [hlog_div_v] at h_v
    have heq : a * Real.log ((i ^ 2 : ℕ) : ℝ) - b * (((i ^ 2 : ℕ) : ℝ) ^ (2 : ℝ)⁻¹ + ((i ^ 2 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹ + ((i ^ 2 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹) - c =
        a * (Real.log ((i ^ 2 : ℕ) : ℝ) - Real.log (i : ℝ)) -
        5708 / 10000 * (i : ℝ) ^ 2 - 43 / 10 * (i : ℝ) * Real.log (i : ℝ) - 171 / 10 * (i : ℝ) -
        b * (((i ^ 2 : ℕ) : ℝ) ^ (2 : ℝ)⁻¹ + ((i ^ 2 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹ + ((i ^ 2 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹) := by
      dsimp only [c]; ring
    linarith only [h_v, heq]
  have h_n := quasiconcave_pos ha_pos hb_pos hu_pos huv h_u' h_v' (n : ℝ)
    (by exact_mod_cast hun) (by exact_mod_cast hni2)
  rw [hlog_div_n] at hcore
  have hexp : (a * (Real.log (n : ℝ) - Real.log (i : ℝ)) +
      6227 / 10000 * (i : ℝ) ^ 2 - 43 / 10 * (i : ℝ) * Real.log (i : ℝ) - 16 * (i : ℝ)) -
      (11 / 10 * (i : ℝ) + 1) * (1085 / 1000 * (i : ℝ) +
        1085 / 1000 * ((n : ℝ) ^ (2 : ℝ)⁻¹ + (n : ℝ) ^ (3 : ℝ)⁻¹ + (n : ℝ) ^ (5 : ℝ)⁻¹)) -
      (a * Real.log (n : ℝ) - b * ((n : ℝ) ^ (2 : ℝ)⁻¹ + (n : ℝ) ^ (3 : ℝ)⁻¹ + (n : ℝ) ^ (5 : ℝ)⁻¹) - c) =
      15 / 1000 * (i : ℝ) := by
    dsimp only [a, b, c]; ring
  have hcore' : a * (Real.log (n : ℝ) - Real.log (i : ℝ)) +
      6227 / 10000 * (i : ℝ) ^ 2 - 43 / 10 * (i : ℝ) * Real.log (i : ℝ) - 16 * (i : ℝ) ≤
      (m : ℝ) * Real.log (n.choose i : ℝ) +
      (∑ p ∈ (range i).filter Nat.Prime,
        ((∑ d ∈ Ico 1 (Nat.log p n + 1),
          (if i ≤ p ^ d then 0 else if i % p ^ d = 0 then m else
            min m (K / p ^ d * (3 * (p ^ d - 1) - (p ^ d - 1 + i % p ^ d)) +
              (3 * (K % p ^ d) - (p ^ d - 1 + i % p ^ d)))) : ℕ) : ℝ) * Real.log p) +
      3 * Real.log (K.superFactorial : ℝ) + (A : ℝ) * Real.log 4 - 3 * (A : ℝ) * Real.log (n : ℝ) := hcore
  linarith only [hcore', hlhs_m, h_n, hexp, hir]

lemma hA_endpoint_i2 {i : ℕ} (hi : 500 ≤ i) :
    0 < ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ)) * Real.log (((i ^ 2 : ℕ) : ℝ) / (i : ℝ)) -
      5708 / 10000 * (i : ℝ) ^ 2 - 43 / 10 * (i : ℝ) * Real.log (i : ℝ) - 171 / 10 * (i : ℝ) -
      (11 / 10 * (i : ℝ) + 1) * (1085 / 1000) *
        (((i ^ 2 : ℕ) : ℝ) ^ (2 : ℝ)⁻¹ + ((i ^ 2 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹ + ((i ^ 2 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹) := by
  have hir : (500 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hi0 : (0 : ℝ) < (i : ℝ) := by linarith
  have hdiv : ((i ^ 2 : ℕ) : ℝ) / (i : ℝ) = (i : ℝ) := by
    push_cast; field_simp
  rw [hdiv]
  have h2 : ((i ^ 2 : ℕ) : ℝ) ^ (2 : ℝ)⁻¹ = (i : ℝ) := by
    push_cast; rw [← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq hi0.le]
  have h3 : ((i ^ 2 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹ ≤ (i : ℝ) / 7 := by
    have hpow : (((i ^ 2 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹) ^ 3 ≤ ((i : ℝ) / 7) ^ 3 := by
      have hL : (((i ^ 2 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹) ^ 3 = (i : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [hL]; nlinarith
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hpow
  have h5 : ((i ^ 2 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹ ≤ (i : ℝ) / 20 := by
    have hpow : (((i ^ 2 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹) ^ 5 ≤ ((i : ℝ) / 20) ^ 5 := by
      have hL : (((i ^ 2 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹) ^ 5 = (i : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [hL]
      have h1 : (3200000 : ℝ) ≤ (i : ℝ) ^ 3 := by nlinarith
      have h2 : ((i : ℝ) / 20) ^ 5 = (i : ℝ) ^ 2 * (i : ℝ) ^ 3 / 3200000 := by ring
      rw [h2]
      nlinarith [sq_pos_of_pos hi0]
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hpow
  have hlog500 : (6214 : ℝ) / 1000 ≤ Real.log (i : ℝ) := by
    have h1 := logLo_le (k := 500) (by decide)
    simp only [Nat.cast_ofNat] at h1
    have h2 : 6214000 ≤ logLo 500 := by decide
    have h2' : (6214000 : ℝ) ≤ (logLo 500 : ℝ) := by exact_mod_cast h2
    have h3 : Real.log 500 ≤ Real.log (i : ℝ) := Real.log_le_log (by norm_num) hir
    linarith
  have hlog_mul : (365 / 1000 * (i : ℝ) ^ 2 - 705 / 100 * (i : ℝ)) * (6214 / 1000) ≤
      (365 / 1000 * (i : ℝ) ^ 2 - 705 / 100 * (i : ℝ)) * Real.log (i : ℝ) :=
    mul_le_mul_of_nonneg_left hlog500 (by nlinarith)
  have hcomb : (365 / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ)) * Real.log (i : ℝ) - 43 / 10 * (i : ℝ) * Real.log (i : ℝ) =
      (365 / 1000 * (i : ℝ) ^ 2 - 705 / 100 * (i : ℝ)) * Real.log (i : ℝ) := by ring
  have hsum_le : ((i ^ 2 : ℕ) : ℝ) ^ (2 : ℝ)⁻¹ + ((i ^ 2 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹ + ((i ^ 2 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹ ≤
      (1 + 1 / 7 + 1 / 20) * (i : ℝ) := by linarith [h2, h3, h5]
  have hmul_sum := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (11 / 10 * (i : ℝ) + 1) * (1085 / 1000))
  nlinarith [hlog_mul, hcomb, hmul_sum]

lemma hA_endpoint_6i {i : ℕ} (hi : 5000 ≤ i) :
    0 < ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ)) * Real.log (((6 * i : ℕ) : ℝ) / (i : ℝ)) -
      5708 / 10000 * (i : ℝ) ^ 2 - 43 / 10 * (i : ℝ) * Real.log (i : ℝ) - 171 / 10 * (i : ℝ) -
      (11 / 10 * (i : ℝ) + 1) * (1085 / 1000) *
        (((6 * i : ℕ) : ℝ) ^ (2 : ℝ)⁻¹ + ((6 * i : ℕ) : ℝ) ^ (3 : ℝ)⁻¹ + ((6 * i : ℕ) : ℝ) ^ (5 : ℝ)⁻¹) := by
  have hir : (5000 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hi0 : (0 : ℝ) < (i : ℝ) := by linarith
  have hdiv : ((6 * i : ℕ) : ℝ) / (i : ℝ) = 6 := by push_cast; field_simp
  rw [hdiv]
  have hlog6 : (179175 : ℝ) / 100000 ≤ Real.log 6 := by
    have : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_bounds.1, log_three_bounds.1]
  set s : ℝ := √(i : ℝ)
  have hs_ge : (707 : ℝ) / 10 ≤ s := by
    dsimp only [s]; rw [Real.le_sqrt (by norm_num) hi0.le]; norm_num; linarith
  have hs_sq : s * s = (i : ℝ) := Real.mul_self_sqrt hi0.le
  set y : ℝ := ((6 * i : ℕ) : ℝ)
  have hy_eq : y = 6 * (i : ℝ) := by dsimp only [y]; push_cast; ring
  have hy0 : 0 < y := by linarith
  have hsqy : √y ≤ 245 / 100 * s := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [hs_sq, hy_eq]
  have hy_sq : √y * √y = y := Real.mul_self_sqrt hy0.le
  have hsqy_ge : (173 : ℝ) ≤ √y := by
    rw [Real.le_sqrt (by norm_num) hy0.le]; norm_num; linarith
  have h2 : y ^ (2 : ℝ)⁻¹ = √y := by rw [← one_div, ← Real.sqrt_eq_rpow]
  have h3 : y ^ (3 : ℝ)⁻¹ ≤ √y / 5 := by
    have hpow : (y ^ (3 : ℝ)⁻¹) ^ 3 ≤ (√y / 5) ^ 3 := by
      have hL : (y ^ (3 : ℝ)⁻¹) ^ 3 = y := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
      have hR : (√y / 5) ^ 3 = y * √y / 125 := by
        calc (√y / 5) ^ 3 = (√y * √y) * √y / 125 := by ring
        _ = y * √y / 125 := by rw [hy_sq]
      rw [hL, hR]; nlinarith
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hpow
  have h5 : y ^ (5 : ℝ)⁻¹ ≤ √y / 10 := by
    have hpow : (y ^ (5 : ℝ)⁻¹) ^ 5 ≤ (√y / 10) ^ 5 := by
      have hL : (y ^ (5 : ℝ)⁻¹) ^ 5 = y := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
      have hR : (√y / 10) ^ 5 = y * y * √y / 100000 := by
        calc (√y / 10) ^ 5 = (√y * √y) * (√y * √y) * √y / 100000 := by ring
        _ = y * y * √y / 100000 := by rw [hy_sq]
      rw [hL, hR]; nlinarith
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hpow
  have hlogi_ub : Real.log (i : ℝ) ≤ 652 / 100 + s / 35 := by
    have h5000 : Real.log (5000 : ℝ) ≤ 852 / 100 := by
      have h := le_logHi (k := 5000) (by decide)
      simp only [Nat.cast_ofNat] at h
      have hv : logHi 5000 ≤ 8520000 := by decide
      have hv' : ((logHi 5000 : ℕ) : ℝ) ≤ 8520000 := by exact_mod_cast hv
      linarith
    have hsub : Real.log (s / 70) ≤ s / 70 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hle : (i : ℝ) ≤ 5000 * (s / 70) ^ 2 := by
      have : (5000 : ℝ) * (s / 70) ^ 2 = (5000 / 4900) * (s * s) := by ring
      rw [this, hs_sq]; linarith
    have hll := Real.log_le_log hi0 hle
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hll
    push_cast at hll
    linarith
  have hmul6 : ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ)) * (179175 / 100000) ≤
      ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ)) * Real.log 6 :=
    mul_le_mul_of_nonneg_left hlog6 (by nlinarith)
  have hsum_y : y ^ (2 : ℝ)⁻¹ + y ^ (3 : ℝ)⁻¹ + y ^ (5 : ℝ)⁻¹ ≤ 319 / 100 * s := by
    linarith [h2, h3, h5, hsqy]
  have hterm_y : (11 / 10 * (i : ℝ) + 1) * (1085 / 1000) * (y ^ (2 : ℝ)⁻¹ + y ^ (3 : ℝ)⁻¹ + y ^ (5 : ℝ)⁻¹) ≤
      381 / 100 * (i : ℝ) * s := by
    have h1 : (11 / 10 * (i : ℝ) + 1) * (1085 / 1000) ≤ 1194 / 1000 * (i : ℝ) := by linarith
    have h2' := mul_le_mul h1 hsum_y (by positivity) (by positivity)
    nlinarith
  have hterm_li : 43 / 10 * (i : ℝ) * Real.log (i : ℝ) ≤ 43 / 10 * (i : ℝ) * (652 / 100 + s / 35) :=
    mul_le_mul_of_nonneg_left hlogi_ub (by positivity)
  have hpos_is : 0 < (i : ℝ) * (8318 / 100000 * (s * s) - 394 / 100 * s - 52) :=
    mul_pos hi0 (by nlinarith [hs_ge])
  rw [hs_sq] at hpos_is
  have hpoly6 : (i : ℝ) * (8318 / 100000 * (i : ℝ) - 394 / 100 * s - 52) ≤
      ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ)) * (179175 / 100000) -
      5708 / 10000 * (i : ℝ) ^ 2 - 43 / 10 * (i : ℝ) * (652 / 100 + s / 35) - 171 / 10 * (i : ℝ) -
      381 / 100 * (i : ℝ) * s := by
    nlinarith [mul_nonneg hi0.le (show (0 : ℝ) ≤ s by linarith [hs_ge])]
  linarith [hmul6, hterm_y, hterm_li, hpos_is, hpoly6]

lemma hA_endpoint_31449 {i : ℕ} (hi : 500 ≤ i) (hi2 : i < 5000) :
    0 < ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ)) * Real.log (((31449 : ℕ) : ℝ) / (i : ℝ)) -
      5708 / 10000 * (i : ℝ) ^ 2 - 43 / 10 * (i : ℝ) * Real.log (i : ℝ) - 171 / 10 * (i : ℝ) -
      (11 / 10 * (i : ℝ) + 1) * (1085 / 1000) *
        (((31449 : ℕ) : ℝ) ^ (2 : ℝ)⁻¹ + ((31449 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹ + ((31449 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹) := by
  have hir : (500 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hlog31449 : (10356 : ℝ) / 1000 ≤ Real.log (31449 : ℝ) := by
    have h1 := logLo_le (k := 31449) (by decide)
    simp only [Nat.cast_ofNat] at h1
    have h2 : 10356000 ≤ logLo 31449 := by decide
    have h2' : (10356000 : ℝ) ≤ (logLo 31449 : ℝ) := by exact_mod_cast h2
    linarith
  have h2 : (31449 : ℝ) ^ (2 : ℝ)⁻¹ ≤ 178 := by
    rw [← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
  have h3 : (31449 : ℝ) ^ (3 : ℝ)⁻¹ ≤ 32 := by
    refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h5 : (31449 : ℝ) ^ (5 : ℝ)⁻¹ ≤ 8 := by
    refine le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hsum_c : ((31449 : ℕ) : ℝ) ^ (2 : ℝ)⁻¹ + ((31449 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹ + ((31449 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹ ≤ 218 := by
    push_cast; linarith
  have hdiv : Real.log (((31449 : ℕ) : ℝ) / (i : ℝ)) = Real.log (31449 : ℝ) - Real.log (i : ℝ) := by
    push_cast; exact Real.log_div (by norm_num) (by positivity)
  rw [hdiv]
  have hcoeff : (0 : ℝ) ≤ 365 / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ) := by nlinarith
  have hbucket : ∀ {a b : ℕ} {L : ℝ}, a ≤ i → i ≤ b → Real.log (b : ℝ) ≤ L →
      0 < (365 / 1000 * (10356 / 1000 - L) - 5708 / 10000) * (i : ℝ) ^ 2 -
          (275 / 100 * (10356 / 1000 - L) + 43 / 10 * L + 171 / 10 + 11 / 10 * (1085 / 1000) * 218) * (i : ℝ) -
          (1085 / 1000) * 218 →
      0 < ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ)) * (Real.log (31449 : ℝ) - Real.log (i : ℝ)) -
        5708 / 10000 * (i : ℝ) ^ 2 - 43 / 10 * (i : ℝ) * Real.log (i : ℝ) - 171 / 10 * (i : ℝ) -
        (11 / 10 * (i : ℝ) + 1) * (1085 / 1000) *
          (((31449 : ℕ) : ℝ) ^ (2 : ℝ)⁻¹ + ((31449 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹ + ((31449 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹) := by
    intro a b L hai hib hLb hpos
    have hlogi : Real.log (i : ℝ) ≤ L := (Real.log_le_log (by positivity) (by exact_mod_cast hib)).trans hLb
    have hm1 := mul_le_mul_of_nonneg_left (show 10356 / 1000 - L ≤ Real.log (31449 : ℝ) - Real.log (i : ℝ) by linarith) hcoeff
    have hm2 := mul_le_mul_of_nonneg_left hsum_c (show (0 : ℝ) ≤ (11 / 10 * (i : ℝ) + 1) * (1085 / 1000) by positivity)
    nlinarith
  by_cases h1 : i ≤ 900
  · apply hbucket hi h1 (L := 6803 / 1000)
    · have h := le_logHi (k := 900) (by decide)
      have hv : logHi 900 ≤ 6803000 := by decide
      have hv' : ((logHi 900 : ℕ) : ℝ) ≤ 6803000 := by exact_mod_cast hv
      linarith
    · nlinarith
  · by_cases h2' : i ≤ 2000
    · apply hbucket (by omega : 900 ≤ i) h2' (L := 7602 / 1000)
      · have h := le_logHi (k := 2000) (by decide)
        have hv : logHi 2000 ≤ 7602000 := by decide
        have hv' : ((logHi 2000 : ℕ) : ℝ) ≤ 7602000 := by exact_mod_cast hv
        linarith
      · have : (900 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 900 ≤ i)
        nlinarith
    · by_cases h3' : i ≤ 3300
      · apply hbucket (by omega : 2000 ≤ i) h3' (L := 8102 / 1000)
        · have h := le_logHi (k := 3300) (by decide)
          have hv : logHi 3300 ≤ 8102000 := by decide
          have hv' : ((logHi 3300 : ℕ) : ℝ) ≤ 8102000 := by exact_mod_cast hv
          linarith
        · have : (2000 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 2000 ≤ i)
          nlinarith
      · apply hbucket (by omega : 3300 ≤ i) (by omega : i ≤ 5000) (L := 8518 / 1000)
        · have h := le_logHi (k := 5000) (by decide)
          have hv : logHi 5000 ≤ 8518000 := by decide
          have hv' : ((logHi 5000 : ℕ) : ℝ) ≤ 8518000 := by exact_mod_cast hv
          linarith
        · have : (3300 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 3300 ≤ i)
          nlinarith

lemma h4_analytic_regimeB {n i : ℕ} (hi : 500 ≤ i) (hn : i ^ 2 ≤ n)
    {C : ℝ} (hC_pos : 0 < C)
    (hpi : ((Nat.primeCounting (i - 1) : ℕ) : ℝ) ≤ C * (i : ℝ) / Real.log (i : ℝ))
    (hslope : 0 ≤ (365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ) - (11 / 10 * (i : ℝ) + 1) * (C * (i : ℝ) / Real.log (i : ℝ)))
    (hval : 0 < ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 705 / 100 * (i : ℝ)) * Real.log (i : ℝ) +
      6227 / 10000 * (i : ℝ) ^ 2 - 16 * (i : ℝ) - (11 / 10 * (i : ℝ) + 1) * (2 * C * (i : ℝ))) :
    ∃ K m A : ℕ, K < i ∧ m + i ≤ 3 * K + 1 ∧ 2 * A = K * (K + 1) ∧
      let f := fun q : ℕ => if i ≤ q then 0 else if i % q = 0 then m else
        min m (K / q * (3 * (q - 1) - (q - 1 + i % q)) + (3 * (K % q) - (q - 1 + i % q)))
      let g := fun p : ℕ => ∑ d ∈ Finset.Ico 1 (Nat.log p n + 1), f (p ^ d)
      (n ^ 3) ^ A * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ Nat.log p n) ^ m <
        (n.choose i ^ m * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ g p)) *
          (K.superFactorial ^ 3 * 4 ^ A) := by
  set K := 7 * i / 10
  set m := 3 * K + 1 - i
  set A := K * (K + 1) / 2
  have h2A : 2 * A = K * (K + 1) := two_mul_tri K
  have h6in : 6 * i ≤ n := le_trans (by nlinarith) hn
  apply h4_from_log_lt (K := K) (m := m) (A := A) (by omega) (by omega) (by dsimp only [K]; omega)
    (by dsimp only [m, K]; omega) h2A
  have hcore := rhs_core_lower hi h6in
  dsimp only at hcore
  have hfilt : (range i).filter Nat.Prime = Nat.primesLE (i - 1) := by
    rw [Nat.primesLE_eq_filter_range, Nat.sub_add_cancel (by omega : 1 ≤ i)]
  have hsum_le : ∑ p ∈ (range i).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p ≤
      ((Nat.primeCounting (i - 1) : ℕ) : ℝ) * Real.log (n : ℝ) := by
    rw [hfilt, ← Nat.primesLE_card_eq_primeCounting, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
    have hle : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p (by omega)
    have hlog := Real.log_le_log (by exact_mod_cast pow_pos hpr.pos _ : (0 : ℝ) < ((p ^ Nat.log p n : ℕ) : ℝ))
      (by exact_mod_cast hle : ((p ^ Nat.log p n : ℕ) : ℝ) ≤ (n : ℝ))
    rw [Nat.cast_pow, Real.log_pow] at hlog
    exact hlog
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlogi_pos : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < i))
  have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmr_hi : (m : ℝ) ≤ 11 / 10 * (i : ℝ) + 1 := by
    have : 10 * m ≤ 11 * i + 10 := by dsimp only [m, K]; omega
    have hr : ((10 * m : ℕ) : ℝ) ≤ ((11 * i + 10 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hr; linarith
  have hlhs_m : (m : ℝ) * (∑ p ∈ (range i).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p) ≤
      (11 / 10 * (i : ℝ) + 1) * (C * (i : ℝ) / Real.log (i : ℝ)) * Real.log (n : ℝ) := by
    have hsum_nn : 0 ≤ ∑ p ∈ (range i).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p :=
      sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le))
    have h1 := hsum_le.trans (mul_le_mul_of_nonneg_right hpi hlogn_nn)
    have h2 := mul_le_mul hmr_hi h1 hsum_nn (by positivity)
    linarith only [h2]
  have hlog_ge : Real.log (i : ℝ) ≤ Real.log ((n : ℝ) / (i : ℝ)) := by
    apply Real.log_le_log hipos
    rw [le_div_iff₀ hipos, ← sq]
    exact_mod_cast hn
  have hlog_div : Real.log (n : ℝ) = Real.log ((n : ℝ) / (i : ℝ)) + Real.log (i : ℝ) := by
    rw [Real.log_div hnpos.ne' hipos.ne']; ring
  have hslope_mul := mul_le_mul_of_nonneg_left hlog_ge hslope
  have hcancel : (C * (i : ℝ) / Real.log (i : ℝ)) * Real.log (i : ℝ) = C * (i : ℝ) :=
    div_mul_cancel₀ _ hlogi_pos.ne'
  rw [hlog_div] at hlhs_m
  have hcomb : ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 705 / 100 * (i : ℝ)) * Real.log (i : ℝ) +
      6227 / 10000 * (i : ℝ) ^ 2 - 16 * (i : ℝ) - (11 / 10 * (i : ℝ) + 1) * (2 * C * (i : ℝ)) ≤
      ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ)) * Real.log ((n : ℝ) / (i : ℝ)) +
      6227 / 10000 * (i : ℝ) ^ 2 - 43 / 10 * (i : ℝ) * Real.log (i : ℝ) - 16 * (i : ℝ) -
      (11 / 10 * (i : ℝ) + 1) * (C * (i : ℝ) / Real.log (i : ℝ)) * (Real.log ((n : ℝ) / (i : ℝ)) + Real.log (i : ℝ)) := by
    have hsimp : (11 / 10 * (i : ℝ) + 1) * (C * (i : ℝ) / Real.log (i : ℝ)) * (Real.log (i : ℝ) + Real.log (i : ℝ)) =
        (11 / 10 * (i : ℝ) + 1) * (2 * C * (i : ℝ)) := by
      calc
        (11 / 10 * (i : ℝ) + 1) * (C * (i : ℝ) / Real.log (i : ℝ)) * (Real.log (i : ℝ) + Real.log (i : ℝ))
            = (11 / 10 * (i : ℝ) + 1) * (2 * ((C * (i : ℝ) / Real.log (i : ℝ)) * Real.log (i : ℝ))) := by ring
        _ = (11 / 10 * (i : ℝ) + 1) * (2 * C * (i : ℝ)) := by rw [hcancel]; ring
    have hdiff : ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ)) * Real.log ((n : ℝ) / (i : ℝ)) -
        43 / 10 * (i : ℝ) * Real.log (i : ℝ) -
        (11 / 10 * (i : ℝ) + 1) * (C * (i : ℝ) / Real.log (i : ℝ)) * (Real.log ((n : ℝ) / (i : ℝ)) + Real.log (i : ℝ)) -
        (((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 705 / 100 * (i : ℝ)) * Real.log (i : ℝ) -
        (11 / 10 * (i : ℝ) + 1) * (C * (i : ℝ) / Real.log (i : ℝ)) * (Real.log (i : ℝ) + Real.log (i : ℝ))) =
        ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ) -
          (11 / 10 * (i : ℝ) + 1) * (C * (i : ℝ) / Real.log (i : ℝ))) * Real.log ((n : ℝ) / (i : ℝ)) -
        ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ) -
          (11 / 10 * (i : ℝ) + 1) * (C * (i : ℝ) / Real.log (i : ℝ))) * Real.log (i : ℝ) := by ring
    linarith [hsimp, hdiff, hslope_mul]
  have hcore' : ((365 : ℝ) / 1000 * (i : ℝ) ^ 2 - 275 / 100 * (i : ℝ)) * Real.log ((n : ℝ) / (i : ℝ)) +
      6227 / 10000 * (i : ℝ) ^ 2 - 43 / 10 * (i : ℝ) * Real.log (i : ℝ) - 16 * (i : ℝ) ≤
      (m : ℝ) * Real.log (n.choose i : ℝ) +
      (∑ p ∈ (range i).filter Nat.Prime,
        ((∑ d ∈ Ico 1 (Nat.log p n + 1),
          (if i ≤ p ^ d then 0 else if i % p ^ d = 0 then m else
            min m (K / p ^ d * (3 * (p ^ d - 1) - (p ^ d - 1 + i % p ^ d)) +
              (3 * (K % p ^ d) - (p ^ d - 1 + i % p ^ d)))) : ℕ) : ℝ) * Real.log p) +
      3 * Real.log (K.superFactorial : ℝ) + (A : ℝ) * Real.log 4 - 3 * (A : ℝ) * Real.log (n : ℝ) := hcore
  linarith only [hcore', hlhs_m, hcomb, hval]

lemma h4_analytic_all_ge_500 {n i : ℕ} (hi : 500 ≤ i)
    (hstart : (5000 ≤ i ∧ 6 * i ≤ n) ∨ (i < 5000 ∧ 31449 ≤ n)) :
    ∃ K m A : ℕ, K < i ∧ m + i ≤ 3 * K + 1 ∧ 2 * A = K * (K + 1) ∧
      let f := fun q : ℕ => if i ≤ q then 0 else if i % q = 0 then m else
        min m (K / q * (3 * (q - 1) - (q - 1 + i % q)) + (3 * (K % q) - (q - 1 + i % q)))
      let g := fun p : ℕ => ∑ d ∈ Finset.Ico 1 (Nat.log p n + 1), f (p ^ d)
      (n ^ 3) ^ A * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ Nat.log p n) ^ m <
        (n.choose i ^ m * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ g p)) *
          (K.superFactorial ^ 3 * 4 ^ A) := by
  by_cases hni2 : n ≤ i ^ 2
  · rcases hstart with ⟨h5000, h6i⟩ | ⟨h5000, h31k⟩
    · exact h4_analytic_regimeA_core hi le_rfl h6i hni2 (hA_endpoint_6i h5000) (hA_endpoint_i2 hi)
    · exact h4_analytic_regimeA_core hi (by omega) h31k hni2 (hA_endpoint_31449 hi h5000) (hA_endpoint_i2 hi)
  · have hge_i2 : i ^ 2 ≤ n := by omega
    have hir : (500 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    by_cases h2500 : i < 2500
    · have hlog500 : (6214 : ℝ) / 1000 ≤ Real.log (i : ℝ) := by
        have h1 := logLo_le (k := 500) (by decide)
        simp only [Nat.cast_ofNat] at h1
        have h2 : 6214000 ≤ logLo 500 := by decide
        have h2' : (6214000 : ℝ) ≤ (logLo 500 : ℝ) := by exact_mod_cast h2
        have h3 : Real.log 500 ≤ Real.log (i : ℝ) := Real.log_le_log (by norm_num) hir
        linarith
      apply h4_analytic_regimeB hi hge_i2 (C := 120 / 100) (by norm_num) (primeCounting_le_120 hi h2500)
      · have hdiv : (120 : ℝ) / 100 * (i : ℝ) / Real.log (i : ℝ) ≤ (120 / 100) / (6214 / 1000) * (i : ℝ) := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 11 / 10 * (i : ℝ) + 1)
        nlinarith
      · have hlm := mul_le_mul_of_nonneg_left hlog500 (show (0 : ℝ) ≤ 365 / 1000 * (i : ℝ) ^ 2 - 705 / 100 * (i : ℝ) by nlinarith)
        nlinarith
    · have hi2500 : 2500 ≤ i := by omega
      have hir25 : (2500 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2500
      have hlog2500 : (7824 : ℝ) / 1000 ≤ Real.log (i : ℝ) := by
        have h1 := logLo_le (k := 2500) (by decide)
        simp only [Nat.cast_ofNat] at h1
        have h2 : 7824000 ≤ logLo 2500 := by decide
        have h2' : (7824000 : ℝ) ≤ (logLo 2500 : ℝ) := by exact_mod_cast h2
        have h3 : Real.log 2500 ≤ Real.log (i : ℝ) := Real.log_le_log (by norm_num) hir25
        linarith
      apply h4_analytic_regimeB hi hge_i2 (C := 153 / 100) (by norm_num) (primeCounting_le_153 hi2500)
      · have hdiv : (153 : ℝ) / 100 * (i : ℝ) / Real.log (i : ℝ) ≤ (153 / 100) / (7824 / 1000) * (i : ℝ) := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 11 / 10 * (i : ℝ) + 1)
        nlinarith
      · have hlm := mul_le_mul_of_nonneg_left hlog2500 (show (0 : ℝ) ≤ 365 / 1000 * (i : ℝ) ^ 2 - 705 / 100 * (i : ℝ) by nlinarith)
        nlinarith


/- ### Section 4: Prime ladders up to 31449 and finite verification for 35 <= i < 500 -/

def checkGapLadder (step prev : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    decide (2 ≤ p) && decide (p < 32400) && (firstDiv p smallPrimes179 == p) &&
      decide (prev < p) && decide (p ≤ prev + step) && checkGapLadder step p ps

lemma checkGapLadder_sound (step prev : ℕ) (hprev : prev.Prime) (L : List ℕ)
    (h : checkGapLadder step prev L = true) :
    ∀ n, prev ≤ n → n < L.getLastD prev + step →
      ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p + step := by
  induction L generalizing prev with
  | nil =>
    intro n h1 h2
    simp only [List.getLastD_nil] at h2
    exact ⟨prev, hprev, h1, h2⟩
  | cons p ps ih =>
    simp only [checkGapLadder, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hp2, hphi⟩, hfd⟩, hlt⟩, hgap⟩, hrest⟩ := h
    have hp : p.Prime := prime_of_firstDiv_smallPrimes179 hp2 hphi hfd
    intro n h1 h2
    by_cases hnp : n < p
    · exact ⟨prev, hprev, h1, by omega⟩
    · have hlast : (p :: ps).getLastD prev = ps.getLastD p := by
        cases ps with
        | nil => rfl
        | cons q qs =>
          simp only [List.getLastD, List.getLast?_cons_cons]
          exact getLastD_cons_eq q prev p qs
      rw [hlast] at h2
      exact ih p hp hrest n (by omega) h2

def ladder1Tail : List ℕ :=
[
  103, 137, 167, 199, 233, 263, 293, 317, 349, 383, 409, 443, 467, 499,
  523, 557, 587, 619, 653, 683, 709, 743, 773, 797, 829, 863, 887, 919,
  953, 983, 1013, 1039, 1069, 1103, 1129, 1163, 1193, 1223, 1249, 1283, 1307, 1327,
  1361, 1381, 1409, 1439, 1471, 1499, 1531, 1559, 1583, 1613, 1637, 1669, 1699, 1733,
  1759, 1789, 1823, 1847, 1879, 1913, 1933, 1951, 1979, 2011, 2039, 2069, 2099, 2131,
  2161, 2179, 2213, 2243, 2273, 2297, 2311, 2341, 2371, 2399, 2423, 2447, 2477, 2503,
  2531, 2557, 2591, 2621, 2647, 2677, 2711, 2741, 2767, 2801, 2833, 2861, 2887, 2917,
  2939, 2971, 3001, 3023, 3049, 3083, 3109, 3137, 3169, 3203, 3229, 3259, 3271, 3301,
  3331, 3361, 3391, 3413, 3433, 3467, 3499, 3533, 3559, 3593, 3623, 3643, 3677, 3709,
  3739, 3769, 3803, 3833, 3863, 3889, 3923, 3947, 3967, 4001, 4027, 4057, 4091, 4111,
  4139, 4159, 4177, 4211, 4243, 4273, 4297, 4327, 4357, 4391, 4423, 4457, 4483, 4517,
  4549, 4583, 4603, 4637, 4663, 4691, 4723, 4751, 4783, 4817, 4831, 4861, 4889, 4919,
  4951, 4973, 5003, 5023, 5051, 5081, 5113, 5147, 5179, 5209, 5237, 5261, 5281, 5309,
  5333, 5351, 5381, 5413, 5443, 5477, 5507, 5531, 5563, 5591, 5623, 5657, 5689, 5717,
  5749, 5783, 5813, 5843, 5869, 5903, 5927, 5953, 5987, 6011, 6043, 6073, 6101, 6133,
  6163, 6197, 6229, 6263, 6287, 6317, 6343, 6373, 6397, 6427, 6451, 6481, 6491, 6521,
  6553, 6581, 6607, 6637, 6661, 6691, 6719, 6737, 6763, 6793, 6827, 6857, 6883, 6917,
  6949, 6983, 7013, 7043, 7069, 7103, 7129, 7159, 7193, 7219, 7253, 7283, 7309, 7333,
  7351, 7369, 7393, 7417, 7451, 7481, 7507, 7541, 7573, 7607, 7639, 7673, 7703, 7727,
  7759, 7793, 7823, 7853, 7883, 7907, 7937, 7963, 7993, 8017, 8039, 8069, 8101, 8123,
  8147, 8179, 8209, 8243, 8273, 8297, 8329, 8363, 8389, 8423, 8447, 8467, 8501, 8527,
  8543, 8573, 8599, 8629, 8663, 8693, 8719, 8753, 8783, 8807, 8839, 8867, 8893, 8923,
  8951, 8971, 9001, 9029, 9059, 9091, 9109, 9137, 9161, 9187, 9221, 9241, 9257, 9283,
  9311, 9343, 9377, 9403, 9437, 9467, 9497, 9521, 9551
]

def ladder2Tail : List ℕ :=
[
  9587, 9623, 9649, 9679, 9697, 9733, 9769, 9803, 9839, 9871, 9907, 9941, 9973, 10009,
  10039, 10069, 10103, 10139, 10169, 10193, 10223, 10259, 10289, 10321, 10357, 10391, 10427, 10463,
  10499, 10531, 10567, 10601, 10631, 10667, 10691, 10723, 10753, 10789, 10799, 10831, 10867, 10903,
  10939, 10973, 11003, 11027, 11059, 11093, 11119, 11149, 11177, 11213, 11243, 11279, 11311, 11329,
  11353, 11383, 11411, 11447, 11483, 11519, 11551, 11587, 11621, 11657, 11689, 11719, 11743, 11779,
  11813, 11839, 11867, 11903, 11939, 11971, 12007, 12043, 12073, 12109, 12143, 12163, 12197, 12227,
  12263, 12289, 12323, 12347, 12379, 12413, 12437, 12473, 12503, 12539, 12569, 12601, 12637, 12671,
  12703, 12739, 12763, 12799, 12829, 12853, 12889, 12923, 12959, 12983, 13009, 13043, 13063, 13099,
  13127, 13163, 13187, 13219, 13249, 13267, 13297, 13331, 13367, 13399, 13421, 13457, 13487, 13523,
  13553, 13577, 13613, 13649, 13681, 13711, 13729, 13763, 13799, 13831, 13859, 13883, 13913, 13933,
  13967, 13999, 14033, 14057, 14087, 14107, 14143, 14177, 14207, 14243, 14251, 14281, 14303, 14327,
  14347, 14369, 14401, 14437, 14461, 14489, 14519, 14551, 14563, 14593, 14629, 14657, 14683, 14717,
  14753, 14783, 14813, 14843, 14879, 14897, 14929, 14957, 14983, 15017, 15053, 15083, 15107, 15139,
  15173, 15199, 15233, 15269, 15299, 15331, 15361, 15391, 15427, 15461, 15497, 15527, 15559, 15583,
  15619, 15649, 15683
]

def ladder3Tail : List ℕ :=
[
  15727, 15767, 15809, 15823, 15859, 15901, 15937, 15973, 16007, 16033, 16073, 16111, 16141, 16183,
  16223, 16267, 16301, 16339, 16381, 16421, 16453, 16493, 16529, 16573, 16607, 16651, 16693, 16729,
  16763, 16787, 16831, 16871, 16903, 16943, 16987, 17029, 17053, 17093, 17137, 17167, 17209, 17239,
  17257, 17299, 17341, 17383, 17419, 17449, 17491, 17519, 17551, 17581, 17623, 17659, 17683, 17713,
  17749, 17791, 17827, 17863, 17903, 17939, 17981, 18013, 18049, 18089, 18133, 18169, 18211, 18253,
  18289, 18329, 18371, 18413, 18457, 18493, 18523, 18553, 18593, 18637, 18679, 18719, 18757, 18797,
  18839, 18869, 18913, 18947, 18979, 19013, 19051, 19087, 19121, 19163, 19207, 19249, 19289, 19333,
  19373, 19417, 19457, 19501, 19543, 19583, 19609
]

def ladder4Tail : List ℕ :=
[
  19661, 19709, 19759, 19801, 19853, 19891, 19937, 19979, 20029, 20071, 20123, 20173, 20219, 20269,
  20297, 20347, 20399, 20443, 20483, 20533, 20563, 20611, 20663, 20707, 20759, 20809, 20857, 20903,
  20947, 20983, 21031, 21067, 21107, 21157, 21193, 21227, 21277, 21323, 21347, 21397, 21433, 21481,
  21529, 21577, 21617, 21661, 21713, 21757, 21803, 21851, 21893, 21943, 21991, 22039, 22091, 22133,
  22171, 22193, 22229, 22279, 22307, 22349, 22397, 22447, 22483, 22531, 22573, 22621, 22669, 22721,
  22769, 22817, 22861, 22907, 22943, 22993, 23041, 23087, 23131, 23173, 23209, 23251, 23297, 23339,
  23371, 23417, 23459, 23509, 23561, 23609, 23633, 23677, 23719, 23767, 23819, 23869, 23917, 23957,
  24007, 24049, 24097, 24137, 24181, 24229, 24281, 24329, 24379, 24421, 24473, 24517, 24551, 24593,
  24631, 24683, 24733, 24781, 24821, 24859, 24907, 24953, 24989, 25037, 25087, 25127, 25171, 25219,
  25261, 25309, 25357, 25409, 25457, 25471, 25523, 25561, 25609, 25657, 25703, 25747, 25799, 25849,
  25889, 25939, 25981, 26029, 26053, 26099, 26141, 26189, 26237, 26267, 26317, 26357, 26407, 26459,
  26501, 26539, 26591, 26641, 26693, 26737, 26783, 26833, 26881, 26927, 26959, 27011, 27061, 27109,
  27143, 27191, 27241, 27283, 27329, 27367, 27409, 27457, 27509, 27551, 27583, 27631, 27673, 27701,
  27751, 27803, 27851, 27901, 27953, 28001, 28051, 28099, 28151, 28201, 28229, 28279, 28319, 28351,
  28403, 28447, 28499, 28549, 28597, 28649, 28697, 28729, 28771, 28817, 28867, 28909, 28961, 29009,
  29059, 29101, 29153, 29201, 29251, 29303, 29347, 29399, 29443, 29483, 29531, 29581, 29633, 29683,
  29723, 29761, 29803, 29851, 29881, 29927, 29959, 30011, 30059, 30109, 30161, 30211, 30259, 30307,
  30347, 30391, 30431, 30469, 30517, 30559, 30593, 30643, 30689, 30727, 30773, 30817, 30869, 30911,
  30949, 30983, 31033, 31081, 31123, 31159, 31193, 31237, 31277, 31327, 31379, 31397
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ladder1_ok : checkGapLadder 35 71 ladder1Tail = true := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ladder2_ok : checkGapLadder 36 9551 ladder2Tail = true := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ladder3_ok : checkGapLadder 44 15683 ladder3Tail = true := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ladder4_ok : checkGapLadder 52 19609 ladder4Tail = true := by decide

lemma ladder1_last : ladder1Tail.getLastD 71 = 9551 := by decide
lemma ladder2_last : ladder2Tail.getLastD 9551 = 15683 := by decide
lemma ladder3_last : ladder3Tail.getLastD 15683 = 19609 := by decide
lemma ladder4_last : ladder4Tail.getLastD 19609 = 31397 := by decide

lemma prime_71 : Nat.Prime 71 := by decide
lemma prime_9551 : Nat.Prime 9551 :=
  prime_of_firstDiv_smallPrimes179 (by decide) (by decide) (by decide)
lemma prime_15683 : Nat.Prime 15683 :=
  prime_of_firstDiv_smallPrimes179 (by decide) (by decide) (by decide)
lemma prime_19609 : Nat.Prime 19609 :=
  prime_of_firstDiv_smallPrimes179 (by decide) (by decide) (by decide)

lemma h4_ladder_first_35 {n i : ℕ} (hi : 35 ≤ i) (hn1 : 71 ≤ n) (hn2 : n < 9586) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p + i := by
  obtain ⟨p, hp, h1, h2⟩ := checkGapLadder_sound 35 71 prime_71 ladder1Tail ladder1_ok n hn1
    (by rw [ladder1_last]; omega)
  exact ⟨p, hp, h1, by omega⟩

lemma h4_ladder_first_36 {n i : ℕ} (hi : 36 ≤ i) (hn1 : 71 ≤ n) (hn2 : n < 15719) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p + i := by
  by_cases h1 : n < 9586
  · exact h4_ladder_first_35 (by omega) hn1 h1
  · obtain ⟨p, hp, hp1, hp2⟩ := checkGapLadder_sound 36 9551 prime_9551 ladder2Tail ladder2_ok n
      (by omega) (by rw [ladder2_last]; omega)
    exact ⟨p, hp, hp1, by omega⟩

lemma h4_ladder_first_44 {n i : ℕ} (hi : 44 ≤ i) (hn1 : 71 ≤ n) (hn2 : n < 19653) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p + i := by
  by_cases h1 : n < 15719
  · exact h4_ladder_first_36 (by omega) hn1 h1
  · obtain ⟨p, hp, hp1, hp2⟩ := checkGapLadder_sound 44 15683 prime_15683 ladder3Tail ladder3_ok n
      (by omega) (by rw [ladder3_last]; omega)
    exact ⟨p, hp, hp1, by omega⟩

lemma h4_ladder_first_52 {n i : ℕ} (hi : 52 ≤ i) (hn1 : 71 ≤ n) (hn2 : n < 31449) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p + i := by
  by_cases h1 : n < 19653
  · exact h4_ladder_first_44 (by omega) hn1 h1
  · obtain ⟨p, hp, hp1, hp2⟩ := checkGapLadder_sound 52 19609 prime_19609 ladder4Tail ladder4_ok n
      (by omega) (by rw [ladder4_last]; omega)
    exact ⟨p, hp, hp1, by omega⟩

/- ### Monotonicity of choose(n, i)^m / n^E and integer certificate soundness -/

lemma descFactorial_ratio_step {i n : ℕ} (hi : i ≤ n) :
    n.descFactorial i * (n + 1) ^ i ≤ (n + 1).descFactorial i * n ^ i := by
  induction i with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ n := by omega
    have hih := ih hk
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have hstep : (n - k) * (n + 1) ≤ (n + 1 - k) * n := by
      have heq : n + 1 - k = (n - k) + 1 := by omega
      have hle : n - k ≤ n := Nat.sub_le n k
      rw [heq]; nlinarith
    calc
      (n - k) * n.descFactorial k * ((n + 1) ^ k * (n + 1))
          = ((n - k) * (n + 1)) * (n.descFactorial k * (n + 1) ^ k) := by ring
      _ ≤ ((n + 1 - k) * n) * ((n + 1).descFactorial k * n ^ k) :=
        Nat.mul_le_mul hstep hih
      _ = (n + 1 - k) * (n + 1).descFactorial k * (n ^ k * n) := by ring

lemma choose_ratio_step {i n : ℕ} (hi : i ≤ n) :
    n.choose i * (n + 1) ^ i ≤ (n + 1).choose i * n ^ i := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos i)
  calc
    i ! * (n.choose i * (n + 1) ^ i) = n.descFactorial i * (n + 1) ^ i := by
      rw [← mul_assoc, Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ (n + 1).descFactorial i * n ^ i := descFactorial_ratio_step hi
    _ = i ! * ((n + 1).choose i * n ^ i) := by
      rw [← mul_assoc, Nat.descFactorial_eq_factorial_mul_choose]

lemma choose_ratio_mono_step {i n m E : ℕ} (hi : i ≤ n) (hn : 1 ≤ n) (hE : E ≤ m * i) :
    n.choose i ^ m * (n + 1) ^ E ≤ (n + 1).choose i ^ m * n ^ E := by
  have hpow : n.choose i ^ m * (n + 1) ^ (m * i) ≤ (n + 1).choose i ^ m * n ^ (m * i) := by
    have h := Nat.pow_le_pow_left (choose_ratio_step hi) m
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm i m] at h
    exact h
  have hpos : 0 < n ^ (m * i - E) := pow_pos (by omega) _
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    n.choose i ^ m * (n + 1) ^ E * n ^ (m * i - E)
        ≤ n.choose i ^ m * (n + 1) ^ E * (n + 1) ^ (m * i - E) := by
      gcongr; omega
    _ = n.choose i ^ m * (n + 1) ^ (m * i) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hE]
    _ ≤ (n + 1).choose i ^ m * n ^ (m * i) := hpow
    _ = (n + 1).choose i ^ m * n ^ E * n ^ (m * i - E) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hE]

lemma choose_ratio_mono {i L n m E : ℕ} (hi : i ≤ L) (hL : 1 ≤ L) (hLn : L ≤ n) (hE : E ≤ m * i) :
    L.choose i ^ m * n ^ E ≤ n.choose i ^ m * L ^ E := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLn
  clear hLn
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := choose_ratio_mono_step (i := i) (n := L + d) (m := m) (E := E) (by omega) (by omega) hE
    have hpos : 0 < (L + d).choose i ^ m * (L + d) ^ E :=
      mul_pos (pow_pos (Nat.choose_pos (by omega)) m) (pow_pos (by omega) E)
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      L.choose i ^ m * (L + (d + 1)) ^ E * ((L + d).choose i ^ m * (L + d) ^ E)
          = (L.choose i ^ m * (L + d) ^ E) * ((L + d).choose i ^ m * (L + d + 1) ^ E) := by
        rw [show L + (d + 1) = L + d + 1 by omega]; ring
      _ ≤ ((L + d).choose i ^ m * L ^ E) * ((L + d + 1).choose i ^ m * (L + d) ^ E) :=
        Nat.mul_le_mul ih hstep
      _ = (L + (d + 1)).choose i ^ m * L ^ E * ((L + d).choose i ^ m * (L + d) ^ E) := by
        rw [show L + (d + 1) = L + d + 1 by omega]; ring

lemma choose_ratio_log_mono {i L n m E : ℕ} (hi : i ≤ L) (hL : 1 ≤ L) (hLn : L ≤ n) (hE : E ≤ m * i) :
    (E : ℝ) * Real.log (n : ℝ) - (m : ℝ) * Real.log (n.choose i : ℝ) ≤
      (E : ℝ) * Real.log (L : ℝ) - (m : ℝ) * Real.log (L.choose i : ℝ) := by
  have hnat := choose_ratio_mono hi hL hLn hE
  have hLpos : (0 : ℝ) < (L.choose i : ℝ) ^ m * (n : ℝ) ^ E :=
    mul_pos (pow_pos (by exact_mod_cast Nat.choose_pos hi) m) (pow_pos (by exact_mod_cast (by omega : 0 < n)) E)
  have hRpos : (0 : ℝ) < (n.choose i : ℝ) ^ m * (L : ℝ) ^ E :=
    mul_pos (pow_pos (by exact_mod_cast Nat.choose_pos (hi.trans hLn)) m) (pow_pos (by exact_mod_cast hL) E)
  have hle : (L.choose i : ℝ) ^ m * (n : ℝ) ^ E ≤ (n.choose i : ℝ) ^ m * (L : ℝ) ^ E := by exact_mod_cast hnat
  have hlog := Real.log_le_log hLpos hle
  rw [Real.log_mul (pow_pos (by exact_mod_cast Nat.choose_pos hi) m).ne' (pow_pos (by exact_mod_cast (by omega : 0 < n)) E).ne',
    Real.log_mul (pow_pos (by exact_mod_cast Nat.choose_pos (hi.trans hLn)) m).ne' (pow_pos (by exact_mod_cast hL) E).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  linarith

def fNat (i K m q : ℕ) : ℕ :=
  if i ≤ q then 0 else if i % q = 0 then m else
    min m (K / q * (3 * (q - 1) - (q - 1 + i % q)) + (3 * (K % q) - (q - 1 + i % q)))

def gNatAux (fuel i K m p pw acc : ℕ) : ℕ :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    if i ≤ pw then acc
    else gNatAux fuel i K m p (pw * p) (acc + fNat i K m pw)

def gNat (i K m p : ℕ) : ℕ := gNatAux 10 i K m p p 0

lemma gNatAux_le (fuel i K m p d0 acc n : ℕ) (hp : 2 ≤ p) (hin : i ≤ n) :
    gNatAux fuel i K m p (p ^ d0) acc ≤
      acc + ∑ d ∈ Ico d0 (Nat.log p n + 1), fNat i K m (p ^ d) := by
  induction fuel generalizing d0 acc with
  | zero => exact Nat.le_add_right _ _
  | succ fuel ih =>
    simp only [gNatAux]
    split_ifs with hle
    · exact Nat.le_add_right _ _
    · have hd0 : d0 ≤ Nat.log p n := Nat.le_log_of_pow_le (by omega) (by omega)
      have hico : Ico d0 (Nat.log p n + 1) = insert d0 (Ico (d0 + 1) (Nat.log p n + 1)) := by
        ext d; simp only [mem_Ico, mem_insert]; omega
      rw [hico, sum_insert (by simp), ← pow_succ]
      have hih := ih (d0 + 1) (acc + fNat i K m (p ^ d0))
      omega

lemma gNat_le (i K m p n : ℕ) (hp : 2 ≤ p) (hin : i ≤ n) :
    gNat i K m p ≤ ∑ d ∈ Ico 1 (Nat.log p n + 1), fNat i K m (p ^ d) := by
  have h := gNatAux_le 10 i K m p 1 0 n hp hin
  simpa [gNat] using h

def natLogAux (fuel p n acc : ℕ) : ℕ :=
  match fuel with
  | 0 => acc
  | fuel + 1 => if n < p then acc else natLogAux fuel p (n / p) (acc + 1)

def natLog64 (p n : ℕ) : ℕ := natLogAux 64 p n 0

lemma natLogAux_ge (fuel p n acc : ℕ) (hp : 2 ≤ p) (hn : n < 2 ^ fuel) :
    acc + Nat.log p n ≤ natLogAux fuel p n acc := by
  induction fuel generalizing n acc with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp [natLogAux]
  | succ fuel ih =>
    simp only [natLogAux]
    split_ifs with hlt
    · rw [Nat.log_eq_zero_iff.mpr (Or.inl hlt)]; omega
    · have hpn : p ≤ n := le_of_not_gt hlt
      have hdiv : n / p < 2 ^ fuel := by
        have h1 : n / p ≤ n / 2 := Nat.div_le_div_left hp (by decide)
        have h2 : n / 2 < 2 ^ fuel := by
          rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
          exact hn
        omega
      rw [Nat.log_of_one_lt_of_le (by omega) hpn]
      have hih := ih (n / p) (acc + 1) hdiv
      omega

lemma natLog64_ge {p n : ℕ} (hp : 2 ≤ p) (hn : n < 2 ^ 64) :
    Nat.log p n ≤ natLog64 p n := by
  simpa [natLog64] using natLogAux_ge 64 p n 0 hp hn

def factHiSum (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, logHi k
def sfLoSum (K : ℕ) : ℕ := ∑ k ∈ Icc 1 K, ∑ j ∈ Icc 1 k, logLo j

def factHiRec : ℕ → ℕ
  | 0 => 0
  | n + 1 => factHiRec n + logHi (n + 1)

def sfLoAux : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let tup := sfLoAux k
    let f' := tup.1 + logLo (k + 1)
    (f', tup.2 + f')

def sfLoFast (K : ℕ) : ℕ := (sfLoAux K).2

lemma factHiRec_eq (n : ℕ) : factHiRec n = factHiSum n := by
  induction n with
  | zero => simp [factHiRec, factHiSum]
  | succ n ih =>
    rw [factHiRec, ih]; unfold factHiSum
    rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by
      ext t; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp), add_comm]

lemma sfLoAux_eq (K : ℕ) :
    (sfLoAux K).1 = ∑ j ∈ Icc 1 K, logLo j ∧ (sfLoAux K).2 = sfLoSum K := by
  induction K with
  | zero => simp [sfLoAux, sfLoSum]
  | succ K ih =>
    simp only [sfLoAux]
    have h1 : (sfLoAux K).1 + logLo (K + 1) = ∑ j ∈ Icc 1 (K + 1), logLo j := by
      rw [ih.1, show Icc 1 (K + 1) = insert (K + 1) (Icc 1 K) by
        ext t; simp only [mem_Icc, mem_insert]; omega]
      rw [sum_insert (by simp), add_comm]
    refine ⟨h1, ?_⟩
    rw [ih.2]; unfold sfLoSum
    rw [show Icc 1 (K + 1) = insert (K + 1) (Icc 1 K) by
      ext t; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp), add_comm, h1]

lemma sfLoFast_eq (K : ℕ) : sfLoFast K = sfLoSum K := (sfLoAux_eq K).2

lemma log_factorial_le_factHiSum (n : ℕ) :
    Real.log ((n ! : ℕ) : ℝ) ≤ ((factHiSum n : ℕ) : ℝ) / 1000000 := by
  rw [log_factorial_eq_sum_log]
  unfold factHiSum
  push_cast
  rw [sum_div]
  exact sum_le_sum fun k hk => le_logHi (mem_Icc.mp hk).1

lemma sfLoSum_le_log_superFactorial (K : ℕ) :
    ((sfLoSum K : ℕ) : ℝ) / 1000000 ≤ Real.log (K.superFactorial : ℝ) := by
  rw [← Nat.prod_range_succ_factorial, Nat.cast_prod, Real.log_prod fun k _ => by positivity]
  rw [show range (K + 1) = insert 0 (Icc 1 K) by
    ext k; simp only [mem_range, mem_insert, mem_Icc]; omega]
  rw [sum_insert (by simp), Nat.factorial_zero, Nat.cast_one, Real.log_one, zero_add]
  unfold sfLoSum
  push_cast
  rw [sum_div]
  refine sum_le_sum fun k _ => ?_
  rw [log_factorial_eq_sum_log, sum_div]
  exact sum_le_sum fun j hj => logLo_le (mem_Icc.mp hj).1

lemma log_choose_ge_logLo_factHi {L i : ℕ} (hi : 1 ≤ i) (hLi : i ≤ L) :
    (i : ℝ) * ((logLo (L - i + 1) : ℕ) : ℝ) / 1000000 - ((factHiSum i : ℕ) : ℝ) / 1000000 ≤
      Real.log (L.choose i : ℝ) := by
  have h1 : (L + 1 - i) ^ i ≤ L.descFactorial i := Nat.pow_sub_le_descFactorial L i
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have heq : L + 1 - i = L - i + 1 := by omega
  rw [heq] at h1
  have hpos1 : (0 : ℝ) < ((L - i + 1 : ℕ) : ℝ) ^ i := by positivity
  have hpos2 : (0 : ℝ) < ((i ! : ℕ) : ℝ) * (L.choose i : ℝ) :=
    mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos hLi)
  have hle : ((L - i + 1 : ℕ) : ℝ) ^ i ≤ ((i ! : ℕ) : ℝ) * (L.choose i : ℝ) := by exact_mod_cast h1
  have hlog := Real.log_le_log hpos1 hle
  rw [Real.log_pow, Real.log_mul (by positivity) (by exact_mod_cast (Nat.choose_pos hLi).ne')] at hlog
  have hlo := logLo_le (k := L - i + 1) (by omega)
  have hhi := log_factorial_le_factHiSum i
  nlinarith [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg i)]

def primes500 : List ℕ :=
[
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
  109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
  269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
  439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499
]

def primes500Info : List (ℕ × ℕ × ℕ) :=
  primes500.map fun p => (p, logLo p, logHi p)

def primes75Info : List (ℕ × ℕ × ℕ) :=
  smallPrimes73.map fun p => (p, logLo p, logHi p)

def primes500InfoLit : List (ℕ × ℕ × ℕ) :=
[
  (2, 693147, 693153), (3, 1098608, 1098623), (5, 1609436, 1609443), (7, 1945874, 1945957),
  (11, 2397892, 2397902), (13, 2564935, 2564972), (17, 2833212, 2833221), (19, 2944436, 2944447),
  (23, 3135490, 3135504), (29, 3367240, 3367363), (31, 3433878, 3434114), (37, 3610914, 3610926),
  (41, 3713568, 3713579), (43, 3761195, 3761209), (47, 3850142, 3850159), (53, 3970271, 3970321),
  (59, 4077472, 4077620), (61, 4110781, 4110983), (67, 4204689, 4204701), (71, 4262676, 4262688),
  (73, 4290456, 4290468), (79, 4369445, 4369458), (83, 4418837, 4418849), (89, 4488632, 4488645),
  (97, 4574702, 4574724), (101, 4615108, 4615141), (103, 4634713, 4634751), (107, 4672806, 4672859),
  (109, 4691320, 4691386), (113, 4727348, 4727442), (127, 4844050, 4844346), (131, 4875195, 4875208),
  (137, 4919979, 4919991), (139, 4934471, 4934483), (149, 5003943, 5003956), (151, 5017277, 5017290),
  (157, 5056243, 5056255), (163, 5093746, 5093759), (167, 5117991, 5118003), (173, 5153287, 5153302),
  (179, 5187381, 5187395), (181, 5198493, 5198509), (191, 5252267, 5252289), (193, 5262683, 5262706),
  (197, 5283194, 5283220), (199, 5293294, 5293323), (211, 5351838, 5351887), (223, 5407136, 5407221),
  (227, 5424907, 5425008), (229, 5433675, 5433785), (233, 5450981, 5451111), (239, 5476389, 5476556),
  (241, 5484716, 5484898), (251, 5525332, 5525598), (257, 5549074, 5549087), (263, 5572151, 5572165),
  (269, 5594708, 5594721), (271, 5602115, 5602129), (277, 5624014, 5624028), (281, 5638350, 5638364),
  (283, 5645443, 5645457), (293, 5680170, 5680183), (307, 5726845, 5726859), (311, 5739789, 5739802),
  (313, 5746200, 5746213), (317, 5758899, 5758912), (331, 5802115, 5802129), (337, 5820078, 5820093),
  (347, 5849321, 5849337), (349, 5855069, 5855085), (353, 5866463, 5866480), (359, 5883317, 5883333),
  (367, 5905357, 5905376), (373, 5921572, 5921591), (379, 5937528, 5937550), (383, 5948029, 5948051),
  (389, 5963570, 5963595), (397, 5983926, 5983955), (401, 5993951, 5993982), (409, 6013701, 6013740),
  (419, 6037853, 6037899), (421, 6042614, 6042663), (431, 6066082, 6066143), (433, 6070713, 6070776),
  (439, 6084470, 6084542), (443, 6093538, 6093618), (449, 6106983, 6107075), (457, 6124637, 6124745),
  (461, 6133347, 6133465), (463, 6137672, 6137797), (467, 6146270, 6146405), (479, 6171624, 6171797),
  (487, 6188173, 6188375), (491, 6196346, 6196563), (499, 6212491, 6212744)
]

def primes75InfoLit : List (ℕ × ℕ × ℕ) :=
[
  (2, 693147, 693153), (3, 1098608, 1098623), (5, 1609436, 1609443), (7, 1945874, 1945957),
  (11, 2397892, 2397902), (13, 2564935, 2564972), (17, 2833212, 2833221), (19, 2944436, 2944447),
  (23, 3135490, 3135504), (29, 3367240, 3367363), (31, 3433878, 3434114), (37, 3610914, 3610926),
  (41, 3713568, 3713579), (43, 3761195, 3761209), (47, 3850142, 3850159), (53, 3970271, 3970321),
  (59, 4077472, 4077620), (61, 4110781, 4110983), (67, 4204689, 4204701), (71, 4262676, 4262688),
  (73, 4290456, 4290468)
]

set_option maxHeartbeats 8000000 in
lemma primes500InfoLit_eq : primes500InfoLit = primes500Info := by decide

set_option maxHeartbeats 4000000 in
lemma primes75InfoLit_eq : primes75InfoLit = primes75Info := by decide

lemma logHi_31449_eq : logHi 31449 = 10356248 := by decide
lemma logLo_4_eq : logLo 4 = 1386294 := by decide

def sumGLo (i K m : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (p, llo, _) :: rest => if p < i then gNat i K m p * llo + sumGLo i K m rest else sumGLo i K m rest

def sumLHi (i R1 : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (p, _, lhi) :: rest => if p < i then natLog64 p R1 * lhi + sumLHi i R1 rest else sumLHi i R1 rest

def countLt (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: rest => (if p < i then 1 else 0) + countLt i rest

lemma primes500_nodup : primes500.Nodup := by decide
lemma smallPrimes73_nodup : smallPrimes73.Nodup := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma primes500_mem_iff : ∀ m : Fin 500, (m.val ∈ primes500 ↔ m.val.Prime) := by
  have hdec : ∀ m : Fin 500, (m.val ∈ primes500 ↔ (2 ≤ m.val ∧ firstDiv m.val smallPrimes73 = m.val)) := by decide
  intro m
  rw [hdec m]
  constructor
  · rintro ⟨h2, hfd⟩
    exact (prime_iff_firstDiv_smallPrimes73 h2 (by omega)).mpr hfd
  · intro hp
    exact ⟨hp.two_le, (prime_iff_firstDiv_smallPrimes73 hp.two_le (by omega)).mp hp⟩

lemma smallPrimes73_mem_iff : ∀ m : Fin 75, (m.val ∈ smallPrimes73 ↔ m.val.Prime) := by
  have hdec : ∀ m : Fin 75, (m.val ∈ smallPrimes73 ↔ (2 ≤ m.val ∧ firstDiv m.val smallPrimes73 = m.val)) := by decide
  intro m
  rw [hdec m]
  constructor
  · rintro ⟨h2, hfd⟩
    exact (prime_iff_firstDiv_smallPrimes73 h2 (by omega)).mpr hfd
  · intro hp
    exact ⟨hp.two_le, (prime_iff_firstDiv_smallPrimes73 hp.two_le (by omega)).mp hp⟩

lemma filter_toFinset_eq_primes {P : List ℕ} {B i : ℕ} (hi : i ≤ B)
    (hmem : ∀ m : Fin B, m.val ∈ P ↔ m.val.Prime) :
    (P.filter (· < i)).toFinset = (range i).filter Nat.Prime := by
  ext p
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_filter, mem_range]
  constructor
  · rintro ⟨hpP, hpi⟩
    exact ⟨hpi, (hmem ⟨p, by omega⟩).mp hpP⟩
  · rintro ⟨hpi, hpr⟩
    exact ⟨(hmem ⟨p, by omega⟩).mpr hpr, hpi⟩

lemma countLt_eq_card {P : List ℕ} (hnodup : P.Nodup) (i : ℕ) :
    countLt i P = #(P.filter (· < i)).toFinset := by
  induction P with
  | nil => simp [countLt]
  | cons p ps ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [countLt, List.filter_cons, ih hnd]
    by_cases hpi : p < i
    · have hnm : p ∉ (ps.filter (· < i)).toFinset := by
        simp [List.mem_toFinset, List.mem_filter, hnot]
      simp only [hpi, ↓reduceIte, decide_true, List.toFinset_cons, card_insert_of_notMem hnm]
      omega
    · simp only [hpi, ↓reduceIte, decide_false, Bool.false_eq_true, zero_add]

lemma sumGLo_le_real {P : List ℕ} (hnodup : P.Nodup) {B n i K m : ℕ} (hi : i ≤ B) (hin : i ≤ n)
    (hmem : ∀ m : Fin B, m.val ∈ P ↔ m.val.Prime) :
    ((sumGLo i K m (P.map fun p => (p, logLo p, logHi p)) : ℕ) : ℝ) / 1000000 ≤
      ∑ p ∈ (range i).filter Nat.Prime,
        ((∑ d ∈ Ico 1 (Nat.log p n + 1), fNat i K m (p ^ d) : ℕ) : ℝ) * Real.log p := by
  have hfilt := filter_toFinset_eq_primes hi hmem
  rw [← hfilt]
  suffices h : ∀ Q : List ℕ, Q.Nodup → (∀ p ∈ Q, p < i → p.Prime) →
      ((sumGLo i K m (Q.map fun p => (p, logLo p, logHi p)) : ℕ) : ℝ) / 1000000 ≤
        ∑ p ∈ (Q.filter (· < i)).toFinset,
          ((∑ d ∈ Ico 1 (Nat.log p n + 1), fNat i K m (p ^ d) : ℕ) : ℝ) * Real.log p by
    exact h P hnodup fun p hp hpi => (hmem ⟨p, by omega⟩).mp hp
  intro Q hnd hQ
  induction Q with
  | nil => simp [sumGLo]
  | cons p ps ih =>
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hih := ih hnd' fun q hq => hQ q (List.mem_cons_of_mem p hq)
    simp only [List.map_cons, sumGLo, List.filter_cons]
    by_cases hpi : p < i
    · have hp : p.Prime := hQ p List.mem_cons_self hpi
      have hgl : gNat i K m p ≤ ∑ d ∈ Ico 1 (Nat.log p n + 1), fNat i K m (p ^ d) :=
        gNat_le i K m p n hp.two_le hin
      have hll : ((logLo p : ℕ) : ℝ) / 1000000 ≤ Real.log (p : ℝ) := logLo_le hp.one_le
      have hterm : ((gNat i K m p * logLo p : ℕ) : ℝ) / 1000000 ≤
          ((∑ d ∈ Ico 1 (Nat.log p n + 1), fNat i K m (p ^ d) : ℕ) : ℝ) * Real.log (p : ℝ) := by
        push_cast
        rw [mul_div_assoc]
        exact mul_le_mul (by exact_mod_cast hgl) hll (by positivity) (by positivity)
      have hnm : p ∉ (ps.filter (· < i)).toFinset := by
        simp [List.mem_toFinset, List.mem_filter, hnot]
      simp only [hpi, ↓reduceIte, decide_true, List.toFinset_cons, sum_insert hnm]
      rw [Nat.cast_add, add_div]
      exact add_le_add hterm hih
    · simp only [hpi, ↓reduceIte, decide_false, Bool.false_eq_true]
      exact hih

lemma sumLHi_ge_real {P : List ℕ} (hnodup : P.Nodup) {B n i R1 : ℕ} (hi : i ≤ B)
    (hnR : n ≤ R1) (hR64 : R1 < 2 ^ 64)
    (hmem : ∀ m : Fin B, m.val ∈ P ↔ m.val.Prime) :
    ∑ p ∈ (range i).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p ≤
      ((sumLHi i R1 (P.map fun p => (p, logLo p, logHi p)) : ℕ) : ℝ) / 1000000 := by
  have hfilt := filter_toFinset_eq_primes hi hmem
  rw [← hfilt]
  suffices h : ∀ Q : List ℕ, Q.Nodup → (∀ p ∈ Q, p < i → p.Prime) →
      ∑ p ∈ (Q.filter (· < i)).toFinset, (Nat.log p n : ℝ) * Real.log p ≤
        ((sumLHi i R1 (Q.map fun p => (p, logLo p, logHi p)) : ℕ) : ℝ) / 1000000 by
    exact h P hnodup fun p hp hpi => (hmem ⟨p, by omega⟩).mp hp
  intro Q hnd hQ
  induction Q with
  | nil => simp [sumLHi]
  | cons p ps ih =>
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hih := ih hnd' fun q hq => hQ q (List.mem_cons_of_mem p hq)
    simp only [List.map_cons, sumLHi, List.filter_cons]
    by_cases hpi : p < i
    · have hp : p.Prime := hQ p List.mem_cons_self hpi
      have hnl : Nat.log p n ≤ natLog64 p R1 :=
        (Nat.log_mono_right hnR).trans (natLog64_ge hp.two_le hR64)
      have hlh : Real.log (p : ℝ) ≤ ((logHi p : ℕ) : ℝ) / 1000000 := le_logHi hp.one_le
      have hterm : (Nat.log p n : ℝ) * Real.log (p : ℝ) ≤
          ((natLog64 p R1 * logHi p : ℕ) : ℝ) / 1000000 := by
        push_cast
        rw [mul_div_assoc]
        exact mul_le_mul (by exact_mod_cast hnl) hlh (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) (by positivity)
      have hnm : p ∉ (ps.filter (· < i)).toFinset := by
        simp [List.mem_toFinset, List.mem_filter, hnot]
      simp only [hpi, ↓reduceIte, decide_true, List.toFinset_cons, sum_insert hnm]
      rw [Nat.cast_add, add_div]
      exact add_le_add hterm hih
    · simp only [hpi, ↓reduceIte, decide_false, Bool.false_eq_true]
      exact hih

lemma h4_of_interval_cert {P : List ℕ} (hnodup : P.Nodup) {B n i L R K : ℕ}
    (hi : 1 ≤ i) (hiB : i ≤ B) (hLi : i ≤ L) (hLn : L ≤ n) (hnR : n < R) (hR64 : R - 1 < 2 ^ 64)
    (hK : K < i) (h3A : 3 * (K * (K + 1) / 2) ≤ (3 * K + 1 - i) * i) (hm_le : i ≤ 3 * K + 1)
    (hmem : ∀ m : Fin B, m.val ∈ P ↔ m.val.Prime)
    (hcert : 3 * (K * (K + 1) / 2) * logHi L +
      (3 * K + 1 - i) * sumLHi i (R - 1) (P.map fun p => (p, logLo p, logHi p)) +
      (3 * K + 1 - i) * factHiSum i <
      (3 * K + 1 - i) * i * logLo (L - i + 1) +
      sumGLo i K (3 * K + 1 - i) (P.map fun p => (p, logLo p, logHi p)) +
      3 * sfLoSum K + (K * (K + 1) / 2) * logLo 4) :
    ∃ K m A : ℕ, K < i ∧ m + i ≤ 3 * K + 1 ∧ 2 * A = K * (K + 1) ∧
      let f := fun q : ℕ => if i ≤ q then 0 else if i % q = 0 then m else
        min m (K / q * (3 * (q - 1) - (q - 1 + i % q)) + (3 * (K % q) - (q - 1 + i % q)))
      let g := fun p : ℕ => ∑ d ∈ Finset.Ico 1 (Nat.log p n + 1), f (p ^ d)
      (n ^ 3) ^ A * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ Nat.log p n) ^ m <
        (n.choose i ^ m * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ g p)) *
          (K.superFactorial ^ 3 * 4 ^ A) := by
  set m := 3 * K + 1 - i
  set A := K * (K + 1) / 2
  have h2A : 2 * A = K * (K + 1) := two_mul_tri K
  apply h4_from_log_lt (K := K) (m := m) (A := A) hi (hLi.trans hLn) hK (by dsimp only [m]; omega) h2A
  have hmono := choose_ratio_log_mono hLi (by omega) hLn h3A
  have hchL := log_choose_ge_logLo_factHi hi hLi
  have hLhi := le_logHi (k := L) (by omega)
  have hLsum := sumLHi_ge_real hnodup hiB (by omega : n ≤ R - 1) hR64 hmem
  have hGsum := sumGLo_le_real hnodup hiB (hLi.trans hLn) hmem (K := K) (m := m)
  have hsf := sfLoSum_le_log_superFactorial K
  have h4lo : ((logLo 4 : ℕ) : ℝ) / 1000000 ≤ Real.log 4 := by
    have h := logLo_le (k := 4) (by decide)
    simpa using h
  have hcertr : ((3 * A * logHi L + m * sumLHi i (R - 1) (P.map fun p => (p, logLo p, logHi p)) +
      m * factHiSum i : ℕ) : ℝ) / 1000000 <
      ((m * i * logLo (L - i + 1) + sumGLo i K m (P.map fun p => (p, logLo p, logHi p)) +
      3 * sfLoSum K + A * logLo 4 : ℕ) : ℝ) / 1000000 := by
    apply div_lt_div_of_pos_right _ (by norm_num)
    exact_mod_cast hcert
  push_cast at hcertr
  have h1 : 3 * (A : ℝ) * Real.log (L : ℝ) ≤ 3 * (A : ℝ) * ((logHi L : ℕ) : ℝ) / 1000000 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hLhi (by positivity)
  have h2 : (m : ℝ) * (∑ p ∈ (range i).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p) ≤
      (m : ℝ) * ((sumLHi i (R - 1) (P.map fun p => (p, logLo p, logHi p)) : ℕ) : ℝ) / 1000000 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hLsum (Nat.cast_nonneg m)
  have h3 : (m : ℝ) * (i : ℝ) * ((logLo (L - i + 1) : ℕ) : ℝ) / 1000000 -
      (m : ℝ) * ((factHiSum i : ℕ) : ℝ) / 1000000 ≤ (m : ℝ) * Real.log (L.choose i : ℝ) := by
    have h3a := mul_le_mul_of_nonneg_left hchL (Nat.cast_nonneg m)
    have h3eq : (m : ℝ) * ((i : ℝ) * ((logLo (L - i + 1) : ℕ) : ℝ) / 1000000 - ((factHiSum i : ℕ) : ℝ) / 1000000) =
        (m : ℝ) * (i : ℝ) * ((logLo (L - i + 1) : ℕ) : ℝ) / 1000000 -
        (m : ℝ) * ((factHiSum i : ℕ) : ℝ) / 1000000 := by ring
    linarith only [h3a, h3eq]
  have h4 : (A : ℝ) * ((logLo 4 : ℕ) : ℝ) / 1000000 ≤ (A : ℝ) * Real.log 4 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h4lo (Nat.cast_nonneg A)
  have hmono' : (3 * (A : ℝ)) * Real.log (n : ℝ) - (m : ℝ) * Real.log (n.choose i : ℝ) ≤
      (3 * (A : ℝ)) * Real.log (L : ℝ) - (m : ℝ) * Real.log (L.choose i : ℝ) := by
    simpa [Nat.cast_mul] using hmono
  have hcertr' : 3 * (A : ℝ) * ((logHi L : ℕ) : ℝ) / 1000000 +
      (m : ℝ) * ((sumLHi i (R - 1) (P.map fun p => (p, logLo p, logHi p)) : ℕ) : ℝ) / 1000000 +
      (m : ℝ) * ((factHiSum i : ℕ) : ℝ) / 1000000 <
      (m : ℝ) * (i : ℝ) * ((logLo (L - i + 1) : ℕ) : ℝ) / 1000000 +
      ((sumGLo i K m (P.map fun p => (p, logLo p, logHi p)) : ℕ) : ℝ) / 1000000 +
      3 * (((sfLoSum K : ℕ) : ℝ) / 1000000) +
      (A : ℝ) * ((logLo 4 : ℕ) : ℝ) / 1000000 := by
    have hL : (3 * (A : ℝ) * ((logHi L : ℕ) : ℝ) +
        (m : ℝ) * ((sumLHi i (R - 1) (P.map fun p => (p, logLo p, logHi p)) : ℕ) : ℝ) +
        (m : ℝ) * ((factHiSum i : ℕ) : ℝ)) / 1000000 =
        3 * (A : ℝ) * ((logHi L : ℕ) : ℝ) / 1000000 +
        (m : ℝ) * ((sumLHi i (R - 1) (P.map fun p => (p, logLo p, logHi p)) : ℕ) : ℝ) / 1000000 +
        (m : ℝ) * ((factHiSum i : ℕ) : ℝ) / 1000000 := by ring
    have hR : ((m : ℝ) * (i : ℝ) * ((logLo (L - i + 1) : ℕ) : ℝ) +
        ((sumGLo i K m (P.map fun p => (p, logLo p, logHi p)) : ℕ) : ℝ) +
        3 * ((sfLoSum K : ℕ) : ℝ) + (A : ℝ) * ((logLo 4 : ℕ) : ℝ)) / 1000000 =
        (m : ℝ) * (i : ℝ) * ((logLo (L - i + 1) : ℕ) : ℝ) / 1000000 +
        ((sumGLo i K m (P.map fun p => (p, logLo p, logHi p)) : ℕ) : ℝ) / 1000000 +
        3 * (((sfLoSum K : ℕ) : ℝ) / 1000000) +
        (A : ℝ) * ((logLo 4 : ℕ) : ℝ) / 1000000 := by ring
    linarith only [hcertr, hL, hR]
  unfold fNat at hGsum
  linarith only [hcertr', h1, h2, h3, h4, hGsum, hsf, hmono']

lemma h4_of_tail_cert {P : List ℕ} (hnodup : P.Nodup) {B n i N0 K : ℕ}
    (hi : 1 ≤ i) (hiB : i ≤ B) (hNi : i ≤ N0) (hNn : N0 ≤ n)
    (hK : K < i) (hm_le : i ≤ 3 * K + 1)
    (hE : 3 * (K * (K + 1) / 2) + (3 * K + 1 - i) * countLt i P ≤ (3 * K + 1 - i) * i)
    (hmem : ∀ m : Fin B, m.val ∈ P ↔ m.val.Prime)
    (hcert : (3 * (K * (K + 1) / 2) + (3 * K + 1 - i) * countLt i P) * logHi N0 +
      (3 * K + 1 - i) * factHiSum i <
      (3 * K + 1 - i) * i * logLo (N0 - i + 1) +
      sumGLo i K (3 * K + 1 - i) (P.map fun p => (p, logLo p, logHi p)) +
      3 * sfLoSum K + (K * (K + 1) / 2) * logLo 4) :
    ∃ K m A : ℕ, K < i ∧ m + i ≤ 3 * K + 1 ∧ 2 * A = K * (K + 1) ∧
      let f := fun q : ℕ => if i ≤ q then 0 else if i % q = 0 then m else
        min m (K / q * (3 * (q - 1) - (q - 1 + i % q)) + (3 * (K % q) - (q - 1 + i % q)))
      let g := fun p : ℕ => ∑ d ∈ Finset.Ico 1 (Nat.log p n + 1), f (p ^ d)
      (n ^ 3) ^ A * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ Nat.log p n) ^ m <
        (n.choose i ^ m * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ g p)) *
          (K.superFactorial ^ 3 * 4 ^ A) := by
  set m := 3 * K + 1 - i
  set A := K * (K + 1) / 2
  set pi := countLt i P
  have h2A : 2 * A = K * (K + 1) := two_mul_tri K
  apply h4_from_log_lt (K := K) (m := m) (A := A) hi (hNi.trans hNn) hK (by dsimp only [m]; omega) h2A
  have hpi_eq : pi = #((range i).filter Nat.Prime) := by
    dsimp only [pi]
    rw [countLt_eq_card hnodup i, filter_toFinset_eq_primes hiB hmem]
  have hsum_le : ∑ p ∈ (range i).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p ≤
      (pi : ℝ) * Real.log (n : ℝ) := by
    rw [hpi_eq, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hpr : p.Prime := (mem_filter.mp hp).2
    have hle : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p (by omega)
    have hlog := Real.log_le_log (by exact_mod_cast pow_pos hpr.pos _ : (0 : ℝ) < ((p ^ Nat.log p n : ℕ) : ℝ))
      (by exact_mod_cast hle : ((p ^ Nat.log p n : ℕ) : ℝ) ≤ (n : ℝ))
    rw [Nat.cast_pow, Real.log_pow] at hlog
    exact hlog
  have hmono := choose_ratio_log_mono (E := 3 * A + m * pi) hNi (by omega) hNn hE
  have hchN := log_choose_ge_logLo_factHi hi hNi
  have hNhi := le_logHi (k := N0) (by omega)
  have hGsum := sumGLo_le_real hnodup hiB (hNi.trans hNn) hmem (K := K) (m := m)
  have hsf := sfLoSum_le_log_superFactorial K
  have h4lo : ((logLo 4 : ℕ) : ℝ) / 1000000 ≤ Real.log 4 := by
    have h := logLo_le (k := 4) (by decide)
    simpa using h
  have hcertr : (((3 * A + m * pi) * logHi N0 + m * factHiSum i : ℕ) : ℝ) / 1000000 <
      ((m * i * logLo (N0 - i + 1) + sumGLo i K m (P.map fun p => (p, logLo p, logHi p)) +
      3 * sfLoSum K + A * logLo 4 : ℕ) : ℝ) / 1000000 := by
    apply div_lt_div_of_pos_right _ (by norm_num)
    exact_mod_cast hcert
  push_cast at hcertr
  have h1 : (3 * (A : ℝ) + (m : ℝ) * (pi : ℝ)) * Real.log (N0 : ℝ) ≤
      (3 * (A : ℝ) + (m : ℝ) * (pi : ℝ)) * ((logHi N0 : ℕ) : ℝ) / 1000000 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hNhi (by positivity)
  have h2 : (m : ℝ) * (∑ p ∈ (range i).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p) ≤
      (m : ℝ) * ((pi : ℝ) * Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg m)
  have h3 : (m : ℝ) * (i : ℝ) * ((logLo (N0 - i + 1) : ℕ) : ℝ) / 1000000 -
      (m : ℝ) * ((factHiSum i : ℕ) : ℝ) / 1000000 ≤ (m : ℝ) * Real.log (N0.choose i : ℝ) := by
    have h3a := mul_le_mul_of_nonneg_left hchN (Nat.cast_nonneg m)
    have h3eq : (m : ℝ) * ((i : ℝ) * ((logLo (N0 - i + 1) : ℕ) : ℝ) / 1000000 - ((factHiSum i : ℕ) : ℝ) / 1000000) =
        (m : ℝ) * (i : ℝ) * ((logLo (N0 - i + 1) : ℕ) : ℝ) / 1000000 -
        (m : ℝ) * ((factHiSum i : ℕ) : ℝ) / 1000000 := by ring
    linarith only [h3a, h3eq]
  have h4 : (A : ℝ) * ((logLo 4 : ℕ) : ℝ) / 1000000 ≤ (A : ℝ) * Real.log 4 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h4lo (Nat.cast_nonneg A)
  have hmono' : 3 * (A : ℝ) * Real.log (n : ℝ) + (m : ℝ) * ((pi : ℝ) * Real.log (n : ℝ)) -
      (m : ℝ) * Real.log (n.choose i : ℝ) ≤
      (3 * (A : ℝ) + (m : ℝ) * (pi : ℝ)) * Real.log (N0 : ℝ) - (m : ℝ) * Real.log (N0.choose i : ℝ) := by
    have hm1 : (3 * (A : ℝ) + (m : ℝ) * (pi : ℝ)) * Real.log (n : ℝ) - (m : ℝ) * Real.log (n.choose i : ℝ) ≤
        (3 * (A : ℝ) + (m : ℝ) * (pi : ℝ)) * Real.log (N0 : ℝ) - (m : ℝ) * Real.log (N0.choose i : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_mul] using hmono
    have heq : (3 * (A : ℝ) + (m : ℝ) * (pi : ℝ)) * Real.log (n : ℝ) =
        3 * (A : ℝ) * Real.log (n : ℝ) + (m : ℝ) * ((pi : ℝ) * Real.log (n : ℝ)) := by ring
    linarith only [hm1, heq]
  have hcertr' : (3 * (A : ℝ) + (m : ℝ) * (pi : ℝ)) * ((logHi N0 : ℕ) : ℝ) / 1000000 +
      (m : ℝ) * ((factHiSum i : ℕ) : ℝ) / 1000000 <
      (m : ℝ) * (i : ℝ) * ((logLo (N0 - i + 1) : ℕ) : ℝ) / 1000000 +
      ((sumGLo i K m (P.map fun p => (p, logLo p, logHi p)) : ℕ) : ℝ) / 1000000 +
      3 * (((sfLoSum K : ℕ) : ℝ) / 1000000) +
      (A : ℝ) * ((logLo 4 : ℕ) : ℝ) / 1000000 := by
    have hL : ((3 * (A : ℝ) + (m : ℝ) * (pi : ℝ)) * ((logHi N0 : ℕ) : ℝ) +
        (m : ℝ) * ((factHiSum i : ℕ) : ℝ)) / 1000000 =
        (3 * (A : ℝ) + (m : ℝ) * (pi : ℝ)) * ((logHi N0 : ℕ) : ℝ) / 1000000 +
        (m : ℝ) * ((factHiSum i : ℕ) : ℝ) / 1000000 := by ring
    have hR : ((m : ℝ) * (i : ℝ) * ((logLo (N0 - i + 1) : ℕ) : ℝ) +
        ((sumGLo i K m (P.map fun p => (p, logLo p, logHi p)) : ℕ) : ℝ) +
        3 * ((sfLoSum K : ℕ) : ℝ) + (A : ℝ) * ((logLo 4 : ℕ) : ℝ)) / 1000000 =
        (m : ℝ) * (i : ℝ) * ((logLo (N0 - i + 1) : ℕ) : ℝ) / 1000000 +
        ((sumGLo i K m (P.map fun p => (p, logLo p, logHi p)) : ℕ) : ℝ) / 1000000 +
        3 * (((sfLoSum K : ℕ) : ℝ) / 1000000) +
        (A : ℝ) * ((logLo 4 : ℕ) : ℝ) / 1000000 := by ring
    linarith only [hcertr, hL, hR]
  unfold fNat at hGsum
  linarith only [hcertr', h1, h2, h3, h4, hGsum, hsf, hmono']

/- ### Fast O(1)-accumulator check for mid range 56 <= i < 500 excluding 62, 63, 74 -/

def checkMidUp (pInfo : List (ℕ × ℕ × ℕ)) (lHi31449 lLo4 : ℕ)
    (steps i fHi kCur fLoK sfLoK : ℕ) : Bool :=
  match steps with
  | 0 => true
  | steps + 1 =>
    let fHi' := fHi + logHi i
    let K := 7 * i / 10
    let tup :=
      if kCur < K then
        (kCur + 1, fLoK + logLo (kCur + 1), sfLoK + (fLoK + logLo (kCur + 1)))
      else (kCur, fLoK, sfLoK)
    let m := 3 * K + 1 - i
    let A := K * (K + 1) / 2
    let pi := countLt i primes500
    let sumG := sumGLo i K m pInfo
    ((decide (i < 56) || (i == 62) || (i == 63) || (i == 74)) ||
      (decide (tup.1 = K) && decide (3 * A + m * pi ≤ m * i) &&
        decide ((3 * A + m * pi) * lHi31449 + m * fHi' <
          m * i * logLo (31449 - i + 1) + sumG + 3 * tup.2.2 + A * lLo4))) &&
      checkMidUp pInfo lHi31449 lLo4 steps (i + 1) fHi' tup.1 tup.2.1 tup.2.2

lemma checkMidUp_sound (steps i fHi kCur fLoK sfLoK : ℕ) (hi1 : 1 ≤ i) (hlim : i + steps ≤ 500)
    (hfHi : fHi = factHiSum (i - 1))
    (hkCur : kCur = 7 * (i - 1) / 10)
    (hfLoK : fLoK = ∑ j ∈ Icc 1 kCur, logLo j)
    (hsfLoK : sfLoK = sfLoSum kCur)
    (h : checkMidUp primes500Info (logHi 31449) (logLo 4) steps i fHi kCur fLoK sfLoK = true) :
    ∀ j, i ≤ j → j < i + steps → 56 ≤ j → j ≠ 62 → j ≠ 63 → j ≠ 74 →
      let K := 7 * j / 10
      let m := 3 * K + 1 - j
      let A := K * (K + 1) / 2
      let pi := countLt j primes500
      3 * A + m * pi ≤ m * j ∧
        (3 * A + m * pi) * logHi 31449 + m * factHiSum j <
          m * j * logLo (31449 - j + 1) + sumGLo j K m primes500Info + 3 * sfLoSum K + A * logLo 4 := by
  induction steps generalizing i fHi kCur fLoK sfLoK with
  | zero => intro j h1 h2; omega
  | succ steps ih =>
    dsimp only [checkMidUp] at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hok, hrest⟩ := h
    have hfHi' : fHi + logHi i = factHiSum i := by
      rw [hfHi]; unfold factHiSum
      rw [show Icc 1 i = insert i (Icc 1 (i - 1)) by
        ext t; simp only [mem_Icc, mem_insert]; omega]
      rw [sum_insert (by simp; omega), add_comm]
    set K := 7 * i / 10
    have hKstep : kCur = K ∨ kCur + 1 = K := by dsimp only [K]; omega
    have hadv :
        let p := if kCur < K then (kCur + 1, fLoK + logLo (kCur + 1), sfLoK + (fLoK + logLo (kCur + 1)))
                 else (kCur, fLoK, sfLoK)
        p.1 = K ∧ p.2.1 = ∑ t ∈ Icc 1 K, logLo t ∧ p.2.2 = sfLoSum K := by
      split_ifs with hlt
      · have hkeq : kCur + 1 = K := by omega
        refine ⟨hkeq, ?_, ?_⟩
        · dsimp only
          rw [← hkeq, hfLoK, show Icc 1 (kCur + 1) = insert (kCur + 1) (Icc 1 kCur) by
            ext t; simp only [mem_Icc, mem_insert]; omega]
          rw [sum_insert (by simp)]
          omega
        · dsimp only
          rw [← hkeq, hsfLoK]; unfold sfLoSum
          rw [show Icc 1 (kCur + 1) = insert (kCur + 1) (Icc 1 kCur) by
            ext t; simp only [mem_Icc, mem_insert]; omega]
          rw [sum_insert (by simp)]
          have hinner : fLoK + logLo (kCur + 1) = ∑ j ∈ Icc 1 (kCur + 1), logLo j := by
            rw [hfLoK, show Icc 1 (kCur + 1) = insert (kCur + 1) (Icc 1 kCur) by
              ext t; simp only [mem_Icc, mem_insert]; omega]
            rw [sum_insert (by simp)]
            omega
          rw [hinner]
          omega
      · have hkeq : kCur = K := by omega
        exact ⟨hkeq, hkeq ▸ hfLoK, hkeq ▸ hsfLoK⟩
    set tup := if kCur < K then (kCur + 1, fLoK + logLo (kCur + 1), sfLoK + (fLoK + logLo (kCur + 1)))
               else (kCur, fLoK, sfLoK)
    dsimp only at hadv
    have ht1 : tup.1 = K := hadv.1
    have ht2 : tup.2.1 = ∑ t ∈ Icc 1 K, logLo t := hadv.2.1
    have ht3 : tup.2.2 = sfLoSum K := hadv.2.2
    intro j hj1 hj2 hj56 h62 h63 h74
    by_cases hji : j = i
    · subst hji
      simp only [show ¬ (j < 56) by omega, decide_false,
        beq_eq_false_iff_ne.mpr h62, beq_eq_false_iff_ne.mpr h63, beq_eq_false_iff_ne.mpr h74,
        Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨_, hE⟩, hlt⟩
      rw [hfHi', ht3] at hlt
      exact ⟨hE, hlt⟩
    · exact ih (i + 1) (fHi + logHi i) tup.1 tup.2.1 tup.2.2 (by omega) (by omega)
        (by simpa using hfHi') (by simpa [K] using ht1) (by rw [ht1]; exact ht2) (by rw [ht1]; exact ht3) hrest
        j (by omega) (by omega) hj56 h62 h63 h74

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
lemma checkMidUp_ok_lit : checkMidUp primes500InfoLit 10356248 1386294 499 1 0 0 0 0 = true := by decide

lemma checkMidUp_ok : checkMidUp primes500Info (logHi 31449) (logLo 4) 499 1 0 0 0 0 = true := by
  rw [← primes500InfoLit_eq, logHi_31449_eq, logLo_4_eq]
  exact checkMidUp_ok_lit

lemma h4_mid_range {n i : ℕ} (hi56 : 56 ≤ i) (hi500 : i < 500)
    (h62 : i ≠ 62) (h63 : i ≠ 63) (h74 : i ≠ 74) (hn : 31449 ≤ n) :
    ∃ K m A : ℕ, K < i ∧ m + i ≤ 3 * K + 1 ∧ 2 * A = K * (K + 1) ∧
      let f := fun q : ℕ => if i ≤ q then 0 else if i % q = 0 then m else
        min m (K / q * (3 * (q - 1) - (q - 1 + i % q)) + (3 * (K % q) - (q - 1 + i % q)))
      let g := fun p : ℕ => ∑ d ∈ Finset.Ico 1 (Nat.log p n + 1), f (p ^ d)
      (n ^ 3) ^ A * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ Nat.log p n) ^ m <
        (n.choose i ^ m * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ g p)) *
          (K.superFactorial ^ 3 * 4 ^ A) := by
  obtain ⟨hE, hlt⟩ := checkMidUp_sound 499 1 0 0 0 0 (by decide) (by decide)
    (by simp [factHiSum]) (by decide) (by simp) (by simp [sfLoSum])
    checkMidUp_ok i (by omega) (by omega) hi56 h62 h63 h74
  exact h4_of_tail_cert primes500_nodup (by omega) (by omega : i ≤ 500) (by omega) hn
    (by omega) (by omega) hE primes500_mem_iff hlt

/- ### Special 24 values i in {35..55, 62, 63, 74}: 209 intervals + 24 tails -/

def specialSpecs : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
[
  (35, 9586, 5057830316803, 23, [
      (9586, 16807, 23), (16807, 28561, 23), (28561, 32768, 23), (32768, 65536, 23),
      (65536, 130321, 23), (130321, 279841, 23), (279841, 707281, 23), (707281, 1419857, 22),
      (1419857, 2476099, 23), (2476099, 4826809, 22), (4826809, 14348907, 23), (14348907, 28629151, 22),
      (28629151, 47045881, 22), (47045881, 129140163, 23), (129140163, 387420489, 23), (387420489, 887503681, 22),
      (887503681, 1977326743, 22), (1977326743, 6103515625, 23), (6103515625, 17179869184, 23), (17179869184, 31381059609, 23),
      (31381059609, 96889010407, 23), (96889010407, 285311670611, 23), (285311670611, 847288609443, 23), (847288609443, 2015993900449, 22),
      (2015993900449, 5057830316803, 23)
    ]),
  (36, 15719, 3652239, 24, [
      (15719, 28561, 22), (28561, 78125, 23), (78125, 177147, 24), (177147, 531441, 24),
      (531441, 1419857, 22), (1419857, 3652239, 23)
    ]),
  (37, 15719, 938020, 25, [
      (15719, 28561, 23), (28561, 78125, 24), (78125, 177147, 24), (177147, 531441, 24),
      (531441, 938020, 22)
    ]),
  (38, 15719, 144905012441998, 25, [
      (15719, 28561, 24), (28561, 50653, 24), (50653, 83521, 24), (83521, 131072, 25),
      (131072, 279841, 25), (279841, 707281, 24), (707281, 1594323, 25), (1594323, 2476099, 25),
      (2476099, 4826809, 24), (4826809, 9765625, 24), (9765625, 24137569, 25), (24137569, 47045881, 24),
      (47045881, 69343957, 24), (69343957, 148035889, 24), (148035889, 410338673, 25), (410338673, 893871739, 25),
      (893871739, 2357947691, 25), (2357947691, 6975757441, 25), (6975757441, 17249876309, 25), (17249876309, 34359738368, 25),
      (34359738368, 94931877133, 24), (94931877133, 285311670611, 25), (285311670611, 847288609443, 25), (847288609443, 2541865828329, 25),
      (2541865828329, 6131066257801, 24), (6131066257801, 23298085122481, 25), (23298085122481, 68630377364883, 25), (68630377364883, 144905012441998, 24)
    ]),
  (39, 15719, 138370373, 26, [
      (15719, 29791, 27), (29791, 59049, 26), (59049, 130321, 25), (130321, 279841, 24),
      (279841, 823543, 26), (823543, 1874161, 25), (1874161, 4826809, 25), (4826809, 19487171, 25),
      (19487171, 48828125, 26), (48828125, 138370373, 25)
    ]),
  (40, 15719, 524327, 27, [
      (15719, 29791, 25), (29791, 78125, 26), (78125, 262144, 26), (262144, 524327, 23)
    ]),
  (41, 15719, 251601, 28, [
      (15719, 29791, 25), (29791, 78125, 26), (78125, 251601, 27)
    ]),
  (42, 15719, 547198886, 28, [
      (15719, 29791, 27), (29791, 68921, 28), (68921, 130321, 27), (130321, 279841, 26),
      (279841, 823543, 27), (823543, 1874161, 26), (1874161, 4826809, 28), (4826809, 19487171, 27),
      (19487171, 62748517, 28), (62748517, 214358881, 28), (214358881, 547198886, 26)
    ]),
  (43, 15719, 25314820, 29, [
      (15719, 29791, 28), (29791, 68921, 28), (68921, 130321, 27), (130321, 371293, 29),
      (371293, 923521, 27), (923521, 2097152, 28), (2097152, 5764801, 28), (5764801, 20511149, 27),
      (20511149, 25314820, 25)
    ]),
  (44, 19653, 1592345396380247234, 29, [
      (19653, 29791, 27), (29791, 59049, 28), (59049, 79507, 27), (79507, 117649, 28),
      (117649, 161051, 28), (161051, 279841, 28), (279841, 707281, 29), (707281, 1771561, 29),
      (1771561, 2825761, 28), (2825761, 4782969, 28), (4782969, 6436343, 28), (6436343, 16777216, 29),
      (16777216, 40353607, 29), (40353607, 69343957, 28), (69343957, 147008443, 28), (147008443, 282475249, 29),
      (282475249, 594823321, 28), (594823321, 1162261467, 29), (1162261467, 2565726409, 28), (2565726409, 6321363049, 29),
      (6321363049, 16983563041, 29), (16983563041, 31381059609, 29), (31381059609, 94931877133, 28), (94931877133, 271818611107, 29),
      (271818611107, 678223072849, 29), (678223072849, 1801152661463, 28), (1801152661463, 4747561509943, 29), (4747561509943, 14507145975869, 29),
      (14507145975869, 34271896307633, 28), (34271896307633, 116490258898219, 28), (116490258898219, 379749833583241, 28), (379749833583241, 819628286980801, 28),
      (819628286980801, 2384185791015625, 29), (2384185791015625, 11398895185373143, 29), (11398895185373143, 25408476896404831, 28), (25408476896404831, 59604644775390625, 29),
      (59604644775390625, 298023223876953125, 29), (298023223876953125, 787662783788549761, 28), (787662783788549761, 1592345396380247234, 28)
    ]),
  (45, 19653, 8048417983, 30, [
      (19653, 50653, 29), (50653, 83521, 30), (83521, 130321, 28), (130321, 279841, 29),
      (279841, 823543, 30), (823543, 1953125, 30), (1953125, 4194304, 30), (4194304, 9765625, 29),
      (9765625, 28629151, 29), (28629151, 69343957, 29), (69343957, 148035889, 29), (148035889, 410338673, 28),
      (410338673, 1220703125, 30), (1220703125, 4750104241, 29), (4750104241, 8048417983, 27)
    ]),
  (46, 19653, 11575663, 31, [
      (19653, 50653, 28), (50653, 117649, 31), (117649, 279841, 29), (279841, 923521, 29),
      (923521, 2825761, 31), (2825761, 6436343, 29), (6436343, 11575663, 27)
    ]),
  (47, 19653, 3341327, 31, [
      (19653, 50653, 29), (50653, 83521, 29), (83521, 161051, 29), (161051, 524288, 30),
      (524288, 1874161, 30), (1874161, 3341327, 28)
    ]),
  (48, 19653, 90507452924, 32, [
      (19653, 50653, 30), (50653, 83521, 30), (83521, 130321, 31), (130321, 279841, 32),
      (279841, 707281, 30), (707281, 1874161, 30), (1874161, 4782969, 32), (4782969, 9765625, 31),
      (9765625, 28629151, 31), (28629151, 69343957, 30), (69343957, 214358881, 32), (214358881, 594823321, 30),
      (594823321, 2357947691, 32), (2357947691, 6975757441, 31), (6975757441, 17249876309, 31), (17249876309, 90507452924, 32)
    ]),
  (49, 19653, 297323732, 33, [
      (19653, 50653, 31), (50653, 83521, 30), (83521, 130321, 31), (130321, 279841, 31),
      (279841, 823543, 32), (823543, 2476099, 33), (2476099, 4879681, 31), (4879681, 19487171, 32),
      (19487171, 67108864, 33), (67108864, 229345007, 32), (229345007, 297323732, 29)
    ]),
  (50, 19653, 930662, 34, [
      (19653, 68921, 32), (68921, 161051, 33), (161051, 707281, 32), (707281, 930662, 28)
    ]),
  (51, 19653, 147143, 35, [
      (19653, 68921, 32), (68921, 147143, 32)
    ]),
  (52, 31449, 32996, 35, [
      (31449, 32996, 28)
    ]),
  (53, 31449, 34736, 36, [
      (31449, 34736, 29)
    ]),
  (54, 31449, 308702, 36, [
      (31449, 103823, 37), (103823, 308702, 36)
    ]),
  (55, 31449, 79288, 37, [
      (31449, 79288, 32)
    ]),
  (62, 31449, 113873, 42, [
      (31449, 113873, 40)
    ]),
  (63, 31449, 48308, 43, [
      (31449, 48308, 34)
    ]),
  (74, 31449, 48096, 51, [
      (31449, 48096, 40)
    ])
]

def checkIntervals (p75Info : List (ℕ × ℕ × ℕ)) (i fHi_i lLo4 : ℕ) (cur : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (L, R, K) :: rest =>
    let m := 3 * K + 1 - i
    let A := K * (K + 1) / 2
    decide (L = cur) && decide (L < R) && decide (R - 1 < 2 ^ 64) &&
      decide (K < i) && decide (i ≤ 3 * K + 1) && decide (3 * A ≤ m * i) &&
      decide (3 * A * logHi L + m * sumLHi i (R - 1) p75Info + m * fHi_i <
        m * i * logLo (L - i + 1) + sumGLo i K m p75Info + 3 * sfLoFast K + A * lLo4) &&
      checkIntervals p75Info i fHi_i lLo4 R rest

def intervalsEnd (cur : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => cur
  | (_, R, _) :: rest => intervalsEnd R rest

lemma checkIntervals_sound (i n cur : ℕ) (hi1 : 1 ≤ i) (hi75 : i ≤ 75) (hicur : i ≤ cur)
    (ivs : List (ℕ × ℕ × ℕ))
    (h : checkIntervals primes75Info i (factHiRec i) (logLo 4) cur ivs = true)
    (hlo : cur ≤ n) (hhi : n < intervalsEnd cur ivs) :
    ∃ K m A : ℕ, K < i ∧ m + i ≤ 3 * K + 1 ∧ 2 * A = K * (K + 1) ∧
      let f := fun q : ℕ => if i ≤ q then 0 else if i % q = 0 then m else
        min m (K / q * (3 * (q - 1) - (q - 1 + i % q)) + (3 * (K % q) - (q - 1 + i % q)))
      let g := fun p : ℕ => ∑ d ∈ Finset.Ico 1 (Nat.log p n + 1), f (p ^ d)
      (n ^ 3) ^ A * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ Nat.log p n) ^ m <
        (n.choose i ^ m * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ g p)) *
          (K.superFactorial ^ 3 * 4 ^ A) := by
  induction ivs generalizing cur with
  | nil => simp [intervalsEnd] at hhi; omega
  | cons hd rest ih =>
    rcases hd with ⟨L, R, K⟩
    simp only [checkIntervals, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hLcur, hLR⟩, hR64⟩, hKi⟩, h3K⟩, h3A⟩, hcert⟩, hrest⟩ := h
    subst hLcur
    by_cases hnR : n < R
    · rw [factHiRec_eq, sfLoFast_eq] at hcert
      exact h4_of_interval_cert smallPrimes73_nodup hi1 hi75 hicur hlo hnR hR64 hKi h3A h3K
        smallPrimes73_mem_iff hcert
    · exact ih R (by omega) hrest (by omega) hhi

def checkOneSpec (p75Info : List (ℕ × ℕ × ℕ)) (lLo4 : ℕ) (s : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
  let (i, start, nt, kInf, ivs) := s
  let fHi_i := factHiRec i
  let m := 3 * kInf + 1 - i
  let A := kInf * (kInf + 1) / 2
  let pi := countLt i smallPrimes73
  decide (1 ≤ i) && decide (i ≤ 75) && decide (i ≤ start) &&
    decide (intervalsEnd start ivs = nt) &&
    checkIntervals p75Info i fHi_i lLo4 start ivs &&
    decide (i ≤ nt) && decide (kInf < i) && decide (i ≤ 3 * kInf + 1) &&
    decide (3 * A + m * pi ≤ m * i) &&
    decide ((3 * A + m * pi) * logHi nt + m * fHi_i <
      m * i * logLo (nt - i + 1) + sumGLo i kInf m p75Info + 3 * sfLoFast kInf + A * lLo4)

def checkAllSpecs (p75Info : List (ℕ × ℕ × ℕ)) (lLo4 : ℕ) : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) → Bool
  | [] => true
  | s :: rest => checkOneSpec p75Info lLo4 s && checkAllSpecs p75Info lLo4 rest

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
lemma checkAllSpecs_ok_lit : checkAllSpecs primes75InfoLit 1386294 specialSpecs = true := by decide

lemma checkAllSpecs_ok : checkAllSpecs primes75Info (logLo 4) specialSpecs = true := by
  rw [← primes75InfoLit_eq, logLo_4_eq]
  exact checkAllSpecs_ok_lit

lemma checkAllSpecs_mem {s : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)} (hs : s ∈ specialSpecs) :
    checkOneSpec primes75Info (logLo 4) s = true := by
  have h : ∀ L, checkAllSpecs primes75Info (logLo 4) L = true → ∀ x ∈ L, checkOneSpec primes75Info (logLo 4) x = true := by
    intro L hL
    induction L with
    | nil => intro x hx; simp at hx
    | cons a as ih =>
      simp only [checkAllSpecs, Bool.and_eq_true] at hL
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hL.1
      · exact ih hL.2 x hmem
  exact h specialSpecs checkAllSpecs_ok s hs

lemma h4_of_spec {n i start nt kInf : ℕ} {ivs : List (ℕ × ℕ × ℕ)}
    (hmem : (i, start, nt, kInf, ivs) ∈ specialSpecs) (hstart : start ≤ n) :
    ∃ K m A : ℕ, K < i ∧ m + i ≤ 3 * K + 1 ∧ 2 * A = K * (K + 1) ∧
      let f := fun q : ℕ => if i ≤ q then 0 else if i % q = 0 then m else
        min m (K / q * (3 * (q - 1) - (q - 1 + i % q)) + (3 * (K % q) - (q - 1 + i % q)))
      let g := fun p : ℕ => ∑ d ∈ Finset.Ico 1 (Nat.log p n + 1), f (p ^ d)
      (n ^ 3) ^ A * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ Nat.log p n) ^ m <
        (n.choose i ^ m * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ g p)) *
          (K.superFactorial ^ 3 * 4 ^ A) := by
  have hok := checkAllSpecs_mem hmem
  simp only [checkOneSpec, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hi1, hi75⟩, histart⟩, hend⟩, hivs⟩, hint⟩, hkInf⟩, h3k⟩, hE⟩, htail⟩ := hok
  by_cases hnt : n < nt
  · exact checkIntervals_sound i n start hi1 hi75 histart ivs hivs hstart (hend.symm ▸ hnt)
  · rw [factHiRec_eq, sfLoFast_eq] at htail
    exact h4_of_tail_cert smallPrimes73_nodup hi1 hi75 hint (by omega) hkInf h3k hE
      smallPrimes73_mem_iff htail

def specStart (i : ℕ) : ℕ :=
  if i ≥ 52 then 31449 else if i ≥ 44 then 19653 else if i ≥ 36 then 15719 else 9586

set_option maxHeartbeats 4000000 in
lemma special_has_spec (i : ℕ)
    (h : (35 ≤ i ∧ i ≤ 55) ∨ i = 62 ∨ i = 63 ∨ i = 74) :
    ∃ nt kInf ivs, (i, specStart i, nt, kInf, ivs) ∈ specialSpecs := by
  have hfin : ∀ t : Fin 75, ((35 ≤ t.val ∧ t.val ≤ 55) ∨ t.val = 62 ∨ t.val = 63 ∨ t.val = 74) →
      specialSpecs.any (fun s => s.1 == t.val && s.2.1 == specStart t.val) = true := by decide
  have hi75 : i < 75 := by omega
  have hany := hfin ⟨i, hi75⟩ h
  rw [List.any_eq_true] at hany
  obtain ⟨⟨i', st', nt, kInf, ivs⟩, hmem, heq⟩ := hany
  simp only [Bool.and_eq_true, beq_iff_eq] at heq
  rcases heq with ⟨rfl, rfl⟩
  exact ⟨nt, kInf, ivs, hmem⟩

lemma h4_ladder_by_specStart {n i : ℕ} (hi : 35 ≤ i) (hn1 : 71 ≤ n) (hn2 : n < specStart i) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p + i := by
  unfold specStart at hn2
  split_ifs at hn2 with h52 h44 h36
  · exact h4_ladder_first_52 h52 hn1 hn2
  · exact h4_ladder_first_44 h44 hn1 hn2
  · exact h4_ladder_first_36 h36 hn1 hn2
  · exact h4_ladder_first_35 hi hn1 hn2

end H4Proof

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R2_H3_R2.H4 := by
  intro n i hi hn
  by_cases h6 : n ≤ 6 * i
  · exact Or.inl (H4Proof.h4_first_of_le_six_mul hi hn h6)
  by_cases h5000 : 5000 ≤ i
  · exact Or.inr (H4Proof.h4_analytic_all_ge_500 (by omega) (Or.inl ⟨h5000, by omega⟩))
  by_cases h500 : 500 ≤ i
  · by_cases h31k : n < 31449
    · exact Or.inl (H4Proof.h4_ladder_first_52 (by omega) (by omega) h31k)
    · exact Or.inr (H4Proof.h4_analytic_all_ge_500 h500 (Or.inr ⟨by omega, by omega⟩))
  by_cases hsp : (35 ≤ i ∧ i ≤ 55) ∨ i = 62 ∨ i = 63 ∨ i = 74
  · by_cases hst : n < H4Proof.specStart i
    · exact Or.inl (H4Proof.h4_ladder_by_specStart hi (by omega) hst)
    · obtain ⟨nt, kInf, ivs, hmem⟩ := H4Proof.special_has_spec i hsp
      exact Or.inr (H4Proof.h4_of_spec hmem (by omega))
  · by_cases h31k : n < 31449
    · exact Or.inl (H4Proof.h4_ladder_first_52 (by omega) (by omega) h31k)
    · exact Or.inr (H4Proof.h4_mid_range (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
