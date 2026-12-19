import OMAStatements.S_mo_455929
import Mathlib

/-!
Take b y = 2 sqrt |y| and, with c = 1/(n+1), bN n y = 2 sqrt (|y| + c^2) minus 2c for
even n (and minus 0 for odd n). Each bN n is Lipschitz with constant n+1, and
|bN n y - b y| is at most 2c uniformly. For even n the solution is Y = 0, for odd n it is
Y t = t^2 + 2ct. So Y n 1 is 0 along the even indices and at least 1 along the odd ones,
and has no limit.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_455929.main := by
  have lip : ∀ c : ℝ, 0 < c → ∀ a b : ℝ, c ^ 2 ≤ a → c ^ 2 ≤ b →
      2 * |Real.sqrt a - Real.sqrt b| * c ≤ |a - b| := by
    intro c hc a b ha hb
    have hsa : c ≤ Real.sqrt a := (Real.le_sqrt' hc).2 ha
    have hsb : c ≤ Real.sqrt b := (Real.le_sqrt' hc).2 hb
    have hA : Real.sqrt a ^ 2 = a := Real.sq_sqrt (by nlinarith)
    have hB : Real.sqrt b ^ 2 = b := Real.sq_sqrt (by nlinarith)
    have h2 := mul_le_mul_of_nonneg_left (by linarith : 2 * c ≤ Real.sqrt a + Real.sqrt b)
      (abs_nonneg (Real.sqrt a - Real.sqrt b))
    calc 2 * |Real.sqrt a - Real.sqrt b| * c
        ≤ |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) := by linarith
      _ = |Real.sqrt a ^ 2 - Real.sqrt b ^ 2| := by
        rw [show Real.sqrt a ^ 2 - Real.sqrt b ^ 2
            = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) by ring, abs_mul,
          abs_of_pos (by linarith : 0 < Real.sqrt a + Real.sqrt b)]
      _ = |a - b| := by rw [hA, hB]
  refine ⟨fun y => 2 * Real.sqrt |y|,
    fun n y => 2 * Real.sqrt (|y| + (1 / ((n : ℝ) + 1)) ^ 2) -
      (if n % 2 = 0 then 2 * (1 / ((n : ℝ) + 1)) else 0),
    fun n t => if n % 2 = 0 then 0 else t ^ 2 + 2 * (1 / ((n : ℝ) + 1)) * t, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨(n : NNReal) + 1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [Real.dist_eq, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    set c := 1 / ((n : ℝ) + 1) with hc_def
    have hc : 0 < c := by rw [hc_def]; positivity
    have hcn : c * ((n : ℝ) + 1) = 1 := by rw [hc_def]; exact one_div_mul_cancel (by positivity)
    generalize (if n % 2 = 0 then 2 * c else 0) = δ
    rw [show 2 * Real.sqrt (|x| + c ^ 2) - δ - (2 * Real.sqrt (|y| + c ^ 2) - δ)
        = 2 * (Real.sqrt (|x| + c ^ 2) - Real.sqrt (|y| + c ^ 2)) by ring, abs_mul, abs_two]
    have hL := lip c hc (|x| + c ^ 2) (|y| + c ^ 2) (by linarith [abs_nonneg x])
      (by linarith [abs_nonneg y])
    have hxy : |(|x| + c ^ 2) - (|y| + c ^ 2)| ≤ |x - y| := by
      rw [show (|x| + c ^ 2) - (|y| + c ^ 2) = |x| - |y| by ring]
      exact abs_abs_sub_abs_le_abs_sub x y
    have hm := mul_le_mul_of_nonneg_right (hL.trans hxy) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    calc 2 * |Real.sqrt (|x| + c ^ 2) - Real.sqrt (|y| + c ^ 2)|
        = 2 * |Real.sqrt (|x| + c ^ 2) - Real.sqrt (|y| + c ^ 2)| * (c * ((n : ℝ) + 1)) := by
          rw [hcn, mul_one]
      _ = 2 * |Real.sqrt (|x| + c ^ 2) - Real.sqrt (|y| + c ^ 2)| * c * ((n : ℝ) + 1) := by ring
      _ ≤ |x - y| * ((n : ℝ) + 1) := hm
      _ = ((n : ℝ) + 1) * |x - y| := by ring
  · intro K _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
    filter_upwards [eventually_ge_atTop N] with n hn x _
    simp only [Real.dist_eq]
    set c := 1 / ((n : ℝ) + 1) with hc_def
    have hc : 0 < c := by rw [hc_def]; positivity
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h4 : 4 < N * ε := (div_lt_iff₀ hε).1 hN
    have hc4 : 4 * c < ε := by
      rw [hc_def, mul_one_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have hs0 := Real.sqrt_nonneg |x|
    have hs1 : Real.sqrt |x| ≤ Real.sqrt (|x| + c ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hs2 : Real.sqrt (|x| + c ^ 2) ≤ Real.sqrt |x| + c := by
      rw [Real.sqrt_le_left (by linarith)]
      have := Real.sq_sqrt (abs_nonneg x)
      nlinarith
    rw [abs_lt]
    split_ifs <;> constructor <;> linarith
  · intro n
    refine ⟨by simp, fun t ht => ?_⟩
    set c := 1 / ((n : ℝ) + 1) with hc_def
    have hc : 0 < c := by rw [hc_def]; positivity
    by_cases hn : n % 2 = 0
    · simp only [hn, ↓reduceIte, abs_zero, zero_add]
      rw [← hc_def, Real.sqrt_sq hc.le, sub_self]
      exact hasDerivWithinAt_const t _ (0 : ℝ)
    · simp only [hn, ↓reduceIte, sub_zero]
      rw [← hc_def]
      have e : 2 * Real.sqrt (|t ^ 2 + 2 * c * t| + c ^ 2) = 2 * t + 2 * c := by
        rw [abs_of_nonneg (add_nonneg (sq_nonneg t) (mul_nonneg (by positivity) ht.1)),
          show t ^ 2 + 2 * c * t + c ^ 2 = (t + c) ^ 2 by ring,
          Real.sqrt_sq (by linarith [ht.1])]
        ring
      rw [e]
      have h1 := hasDerivAt_pow 2 t
      norm_num at h1
      have h := h1.add ((hasDerivAt_id' t).const_mul (2 * c))
      rw [mul_one] at h
      exact h.hasDerivWithinAt
  · rintro ⟨y, hy⟩
    have hev : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
    have hod : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
    have h0 := hy.comp hev
    have h1 := hy.comp hod
    have e0 : ((fun n : ℕ => if n % 2 = 0 then (0 : ℝ) else (1 : ℝ) ^ 2
        + 2 * (1 / ((n : ℝ) + 1)) * 1) ∘ fun k : ℕ => 2 * k) = fun _ => 0 := by
      funext k
      simp
    rw [e0] at h0
    have hy0 : y = 0 := tendsto_nhds_unique h0 tendsto_const_nhds
    have hge : 1 ≤ y := by
      refine ge_of_tendsto' h1 fun k => ?_
      simp only [Function.comp_apply]
      rw [if_neg (by omega)]
      have : (0 : ℝ) ≤ 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) := by positivity
      nlinarith
    linarith
