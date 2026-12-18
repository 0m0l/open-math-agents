import OMAStatements.S_mo_354503
import Mathlib

namespace E14

lemma chord {a y : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 + ((2:ℝ) ^ a - 1) * y ≤ (1 + y) ^ a := by
  have hc := (Real.strictConcaveOn_rpow ha0 ha1).concaveOn
  have h := hc.2 (show (1:ℝ) ∈ Set.Ici (0:ℝ) by simp) (show (2:ℝ) ∈ Set.Ici (0:ℝ) by norm_num)
    (show 0 ≤ 1 - y by linarith) hy0 (show 1 - y + y = 1 by ring)
  simp only [smul_eq_mul, Real.one_rpow] at h
  have e : (1 - y) * 1 + y * 2 = 1 + y := by ring
  rw [e] at h
  linarith

lemma chord_strict {a y : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    1 + ((2:ℝ) ^ a - 1) * y < (1 + y) ^ a := by
  have hc := (Real.strictConcaveOn_rpow ha0 ha1)
  have h := hc.2 (show (1:ℝ) ∈ Set.Ici (0:ℝ) by simp) (show (2:ℝ) ∈ Set.Ici (0:ℝ) by norm_num)
    (show (1:ℝ) ≠ 2 by norm_num) (show 0 < 1 - y by linarith) hy0 (show 1 - y + y = 1 by ring)
  simp only [smul_eq_mul, Real.one_rpow] at h
  have e : (1 - y) * 1 + y * 2 = 1 + y := by ring
  rw [e] at h
  linarith

lemma choose_eq (s : ℝ) (n : ℕ) :
    Ring.choose (s + n - 1) n = (ascPochhammer ℝ n).eval s / (n.factorial : ℝ) := by
  rw [← Ring.multichoose_eq, ← Polynomial.ascPochhammer_smeval_eq_eval,
    ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, nsmul_eq_mul]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma choose_succ (s : ℝ) (n : ℕ) :
    Ring.choose (s + ((n + 1 : ℕ) : ℝ) - 1) (n + 1) =
      Ring.choose (s + n - 1) n * ((s + n) / (n + 1)) := by
  rw [choose_eq, choose_eq, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

lemma choose_pos (s : ℝ) (hs : 0 < s) (n : ℕ) : 0 < Ring.choose (s + n - 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [choose_succ]
    have : 0 < (s + n) / (n + 1) := by positivity
    positivity

lemma choose_le (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    Ring.choose ((2:ℝ) ^ a + n - 1) n ≤ ((n : ℝ) + 1) ^ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [choose_succ]
    have hn : (0:ℝ) < n + 1 := by positivity
    have hy0 : 0 ≤ 1 / ((n:ℝ) + 1) := by positivity
    have hy1 : 1 / ((n:ℝ) + 1) ≤ 1 := by
      rw [div_le_one hn]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hc := chord ha0 ha1 hy0 hy1
    have e1 : ((2:ℝ) ^ a + n) / (n + 1) = 1 + ((2:ℝ) ^ a - 1) * (1 / ((n:ℝ) + 1)) := by
      field_simp; ring
    have e2 : (((n + 1 : ℕ) : ℝ) + 1) ^ a = ((n:ℝ) + 1) ^ a * (1 + 1 / ((n:ℝ) + 1)) ^ a := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
    rw [e2, e1]
    have hq : 0 ≤ 1 + ((2:ℝ) ^ a - 1) * (1 / ((n:ℝ) + 1)) := by
      have : (1:ℝ) ≤ 2 ^ a := Real.one_le_rpow (by norm_num) ha0.le
      have : 0 ≤ ((2:ℝ) ^ a - 1) * (1 / ((n:ℝ) + 1)) := mul_nonneg (by linarith) hy0
      linarith
    exact mul_le_mul ih hc hq (by positivity)

lemma choose_two_lt (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    Ring.choose ((2:ℝ) ^ a + ((2 : ℕ) : ℝ) - 1) 2 < (((2 : ℕ) : ℝ) + 1) ^ a := by
  rw [choose_succ]
  have h1 := choose_le a ha0 ha1 1
  have hc := chord_strict ha0 ha1 (y := 1 / 2) (by norm_num) (by norm_num)
  have hpos := choose_pos ((2:ℝ) ^ a) (by positivity) 1
  have e1 : ((2:ℝ) ^ a + ((1 : ℕ) : ℝ)) / (((1 : ℕ) : ℝ) + 1) = 1 + ((2:ℝ) ^ a - 1) * (1 / 2) := by
    push_cast; ring
  have e2 : (((2 : ℕ) : ℝ) + 1) ^ a = (((1 : ℕ) : ℝ) + 1) ^ a * (1 + 1 / 2) ^ a := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    norm_num
  rw [e1, e2]
  have hq : 0 < 1 + ((2:ℝ) ^ a - 1) * (1 / 2) := by
    have : (1:ℝ) ≤ 2 ^ a := Real.one_le_rpow (by norm_num) ha0.le
    nlinarith
  calc Ring.choose ((2:ℝ) ^ a + ((1 : ℕ) : ℝ) - 1) 1 * (1 + ((2:ℝ) ^ a - 1) * (1 / 2))
      ≤ (((1 : ℕ) : ℝ) + 1) ^ a * (1 + ((2:ℝ) ^ a - 1) * (1 / 2)) :=
        mul_le_mul_of_nonneg_right h1 hq.le
    _ < (((1 : ℕ) : ℝ) + 1) ^ a * (1 + 1 / 2) ^ a :=
        mul_lt_mul_of_pos_left hc (by positivity)

lemma binom_hasSum (s x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => Ring.choose (s + n - 1) n * x ^ n) (1 / (1 - x) ^ s) := by
  have hb : x ∈ Metric.eball (0:ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hx0]
    exact (ENNReal.ofReal_lt_one).2 hx1
  have h1 := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero s).hasSum hb
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at h1
  exact h1


lemma lowerE (a x : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hx0 : 0 < x) (hx1 : x ≤ 1/2) :
    1 < (1 - x) ^ ((2:ℝ) ^ a) * ∑' k : ℕ, ((k:ℝ) + 1) ^ a * x ^ k ∧
    (1 - x) ^ ((2:ℝ) ^ a) * ∑' k : ℕ, ((k:ℝ) + 1) ^ a * x ^ k ≤ 1 + 8 * x ^ 2 := by
  set s : ℝ := (2:ℝ) ^ a with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow (by norm_num) ha0.le
  have hs2 : s ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) ha1.le
    simpa [hs] using this
  have hA : HasSum (fun n : ℕ => (n:ℝ) * x ^ n) (x / (1 - x) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_pos hx0]; linarith)
  have hB : HasSum (fun n : ℕ => x ^ n) (1 - x)⁻¹ := hasSum_geometric_of_lt_one hx0.le (by linarith)
  have hC : HasSum (fun n : ℕ => ((n:ℝ) + 1) * x ^ n) (x / (1 - x) ^ 2 + (1 - x)⁻¹) := by
    convert hA.add hB using 1
    funext n; ring
  have g_le : ∀ n : ℕ, ((n:ℝ) + 1) ^ a * x ^ n ≤ ((n:ℝ) + 1) * x ^ n := by
    intro n
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ (n:ℝ) + 1 by
      linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) ha1.le
    simpa using this
  have hg : Summable (fun n : ℕ => ((n:ℝ) + 1) ^ a * x ^ n) :=
    Summable.of_nonneg_of_le (fun n => by positivity) g_le hC.summable
  have hpos : 0 < (1 - x) ^ s := Real.rpow_pos_of_pos (by linarith) _
  set T := ∑' k : ℕ, ((k:ℝ) + 1) ^ a * x ^ k with hT
  have hT0 : 0 ≤ T := tsum_nonneg (fun n => by positivity)
  constructor
  · have hlt : 1 / (1 - x) ^ s < T := by
      refine hasSum_lt (f := fun n : ℕ => Ring.choose (s + n - 1) n * x ^ n) (i := 2) ?_ ?_
        (binom_hasSum s x hx0.le (by linarith)) hg.hasSum
      · intro n
        exact mul_le_mul_of_nonneg_right (choose_le a ha0 ha1 n) (by positivity)
      · exact mul_lt_mul_of_pos_right (choose_two_lt a ha0 ha1) (by positivity)
    rw [div_lt_iff₀ hpos] at hlt
    linarith
  · have hH : HasSum (fun n : ℕ => ((n:ℝ) + 1) * x ^ n + (if n = 1 then (s - 2) * x else 0))
        (x / (1 - x) ^ 2 + (1 - x)⁻¹ + (s - 2) * x) := hC.add (hasSum_ite_eq 1 _)
    have hTle : T ≤ x / (1 - x) ^ 2 + (1 - x)⁻¹ + (s - 2) * x := by
      refine hasSum_le (fun n => ?_) hg.hasSum hH
      by_cases h1 : n = 1
      · subst h1; simp [hs]; norm_num; linarith
      · simp only [h1, if_false, add_zero]; exact g_le n
    have hpow : (1 - x) ^ s ≤ (1 - x) * (1 - (s - 1) * x) := by
      have e : (1 - x) ^ s = (1 - x) ^ (1:ℝ) * (1 - x) ^ (s - 1) := by
        rw [← Real.rpow_add (by linarith)]; ring_nf
      rw [e, Real.rpow_one]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have := rpow_one_add_le_one_add_mul_self (s := -x) (by linarith) (p := s - 1)
        (by linarith) (by linarith)
      have e2 : (1:ℝ) + -x = 1 - x := by ring
      rw [e2] at this
      linarith
    have hq : 0 ≤ (1 - x) * (1 - (s - 1) * x) := by
      apply mul_nonneg (by linarith); nlinarith
    calc (1 - x) ^ s * T ≤ (1 - x) * (1 - (s - 1) * x) * (x / (1 - x) ^ 2 + (1 - x)⁻¹ + (s - 2) * x) :=
          mul_le_mul hpow hTle hT0 hq
      _ = (1 - (s - 1) * x) / (1 - x) + (1 - x) * (1 - (s - 1) * x) * (s - 2) * x := by
          have : (1 - x) ≠ 0 := by intro h; linarith
          field_simp; ring
      _ ≤ 1 + 8 * x ^ 2 := by
          have hw : 0 < 1 - x := by linarith
          rw [div_add' _ _ _ hw.ne', div_le_iff₀ hw]
          have hu0 : 0 ≤ 2 - s := by linarith
          have hu1 : 2 - s ≤ 1 := by linarith
          nlinarith [mul_nonneg hx0.le hu0, mul_nonneg (mul_nonneg hx0.le hx0.le) hu0,
            mul_nonneg (mul_nonneg (mul_nonneg hx0.le hx0.le) hx0.le) hu0,
            mul_nonneg (mul_nonneg hx0.le hx0.le) (sub_nonneg.2 hu1),
            mul_nonneg (mul_nonneg (mul_nonneg hx0.le hx0.le) hx0.le) (sub_nonneg.2 hu1),
            mul_nonneg (mul_nonneg (mul_nonneg hx0.le hx0.le) hx0.le) (mul_nonneg hu0 (sub_nonneg.2 hu1)),
            mul_nonneg (mul_nonneg hx0.le hx0.le) (mul_nonneg hu0 (sub_nonneg.2 hu1)),
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx0.le hx0.le) hx0.le) hx0.le) hu0]

end E14

open OMA.S_mo_354503 in
theorem OMA.solution : type_of% @OMA.S_mo_354503.main := by
  intro a ha0 ha1
  have key : ∀ p : Nat.Primes, 1 < eulerFactor a p ∧
      eulerFactor a p ≤ 1 + 8 * (((p : ℕ) : ℝ)⁻¹) ^ 2 := by
    intro p
    have hp2 : (2:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hx0 : 0 < (((p : ℕ) : ℝ))⁻¹ := by positivity
    have hx1 : (((p : ℕ) : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
    have hE : eulerFactor a p = (1 - (((p : ℕ) : ℝ))⁻¹) ^ ((2:ℝ) ^ a) *
        ∑' k : ℕ, ((k:ℝ) + 1) ^ a * ((((p : ℕ) : ℝ))⁻¹) ^ k := by
      unfold eulerFactor
      congr 1
      exact tsum_congr (fun k => by rw [div_eq_mul_inv, inv_pow])
    rw [hE]
    exact E14.lowerE a _ ha0 ha1 hx0 hx1
  have hsq : Summable (fun p : Nat.Primes => (((p : ℕ) : ℝ)⁻¹) ^ 2) := by
    have h := (Nat.Primes.summable_rpow (r := -2)).2 (by norm_num)
    refine h.congr (fun p => ?_)
    have : (0:ℝ) ≤ ((p : ℕ) : ℝ) := by positivity
    rw [Real.rpow_neg this, inv_pow]
    norm_cast
  have hsum : Summable (fun p : Nat.Primes => eulerFactor a p - 1) :=
    Summable.of_nonneg_of_le (fun p => by linarith [(key p).1]) (fun p => by linarith [(key p).2])
      (hsq.mul_left 8)
  have hmult : Multipliable (eulerFactor a) := by
    have := Real.multipliable_one_add_of_summable hsum
    simpa using this
  refine ⟨hmult, ?_⟩
  have hlog : Summable (fun p : Nat.Primes => Real.log (eulerFactor a p)) := by
    refine Summable.of_nonneg_of_le (fun p => Real.log_nonneg (key p).1.le) (fun p => ?_) hsum
    have := Real.log_le_sub_one_of_pos (show 0 < eulerFactor a p by linarith [(key p).1])
    linarith
  have hP : 1 < ∏' p : Nat.Primes, eulerFactor a p := by
    rw [← Real.rexp_tsum_eq_tprod (fun p => by linarith [(key p).1]) hlog]
    rw [Real.one_lt_exp_iff]
    exact hlog.tsum_pos (fun p => Real.log_nonneg (key p).1.le) ⟨2, Nat.prime_two⟩
      (Real.log_pos (key _).1)
  unfold divisorMomentConstant
  have hG : 0 < Real.Gamma ((2:ℝ) ^ a) := Real.Gamma_pos_of_pos (by positivity)
  have hGi : 0 < (Real.Gamma ((2:ℝ) ^ a))⁻¹ := inv_pos.2 hG
  nlinarith
