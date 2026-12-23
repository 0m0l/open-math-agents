import OMAStatements.S_mo_14898
import Mathlib
-- Shorter proof of mo-14898. Credit: @AssamTx
open OMA.S_mo_14898
private theorem bounds (n : ℝ) (m : ℝ := 60229799/3672000000) (hn : 0≤n := by norm_num) (hN : n≤1/50 := by norm_num) (hm : 0 ≤ m := by norm_num) (hM : m≤1/50 := by norm_num) : Real.pi/2 ≤ P n m ∧ P n m ≤ 11/10*(Real.pi/2) := by
  let d := fun x : ℝ => (1-n*Real.sin x^2)*Real.sqrt (1-m*Real.sin x^2)
  have den (x : ℝ) : (49/50:ℝ)^2 ≤ d x ∧ d x ≤ 1 := by
    have := Real.sin_sq_le_one x
    have := sq_nonneg (Real.sin x)
    have := Real.sq_sqrt (show 0 ≤ 1-m*Real.sin x^2 by nlinarith)
    have := Real.sqrt_nonneg (1-m*Real.sin x^2)
    have u : 49/50 ≤ Real.sqrt (1-m*Real.sin x^2) := by nlinarith
    have v : Real.sqrt (1-m*Real.sin x^2) ≤ 1 := by nlinarith
    have w : 49/50 ≤ 1-n*Real.sin x^2 ∧ 1-n*Real.sin x^2 ≤ 1 := by constructor <;> nlinarith
    simp only [d]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ 1-n*Real.sin x^2), mul_le_mul_of_nonneg_left v (by linarith : 0 ≤ 1-n*Real.sin x^2)]
  have dp (x : ℝ) : 0 < d x := lt_of_lt_of_le (by norm_num) (den x).1
  have cf : Continuous fun x => 1 / d x := continuous_const.div (by simp only [d]; fun_prop) fun x => (dp x).ne'
  constructor
  · have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by positivity) (continuous_const.intervalIntegrable ..) (cf.intervalIntegrable ..) (fun x _ => (le_div_iff₀ (dp x)).2 (by simpa using (den x).2) : ∀ x ∈ Set.Icc 0 (Real.pi/2), (1:ℝ) ≤ 1 / d x)
    simpa [P,d] using h
  · have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by positivity) (cf.intervalIntegrable ..) (continuous_const.intervalIntegrable ..) (fun x _ => (div_le_iff₀ (dp x)).2 (by linarith [(den x).1]) : ∀ x ∈ Set.Icc 0 (Real.pi/2), 1 / d x ≤ 11/10)
    simp [P,d,mul_comm] at h ⊢
    linarith only [h] 
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_14898.main) := by
  intro h
  specialize h (1/2) (1/3) (17/100)
  norm_num [M,N,R] at h
  linarith [(bounds 0).1, (bounds (401/30600)).1, (bounds (436689/136000000)).1, (bounds (301/30600)).1, (bounds (722701/688500000)).2, Real.pi_pos]
