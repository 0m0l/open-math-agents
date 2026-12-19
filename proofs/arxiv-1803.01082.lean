import OMAStatements.S_arxiv_1803_01082
import Mathlib
-- Credit: @AbelCz
open MeasureTheory Set in
theorem exp_moment_int (r : ℝ) (hr : 0 < r) (k : ℕ) :
    IntegrableOn (fun x : ℝ => r * (x ^ k * Real.exp (-(r * x)))) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), r * (x ^ k * Real.exp (-(r * x))) = (k.factorial : ℝ) / r ^ k := by
  have hint : IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-(r * x))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := r)
      (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) one_pos hr
    refine this.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp [Real.rpow_natCast]
  refine ⟨hint.const_mul r, ?_⟩
  rw [integral_const_mul]
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := r)
    (by positivity) hr
  have e : ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-(r * x)) =
      ∫ x in Ioi (0 : ℝ), x ^ ((k : ℝ) + 1 - 1) * Real.exp (-(r * x)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    simp [Real.rpow_natCast]
  rw [e, this, Real.Gamma_nat_eq_factorial]
  have e2 : (1 / r) ^ ((k : ℝ) + 1) = (1 / r) ^ (k + 1) := by
    exact_mod_cast Real.rpow_natCast (1 / r) (k + 1)
  rw [e2, one_div, inv_pow, pow_succ]
  field_simp

open OMA.S_arxiv_1803_01082 in
open MeasureTheory Set in
theorem moment_eq (p r s : ℝ) (hr : 0 < r) (hs : 0 < s) (k : ℕ) :
    moment p r s k = p * ((k.factorial : ℝ) / r ^ k) + (1 - p) * ((k.factorial : ℝ) / s ^ k) := by
  unfold moment momentDensity
  obtain ⟨h1, h2⟩ := exp_moment_int r hr k
  obtain ⟨h3, h4⟩ := exp_moment_int s hs k
  rw [integral_add (h1.const_mul p) (h3.const_mul (1 - p)), integral_const_mul p _, integral_const_mul (1 - p) _,
    h2, h4]

open OMA.S_arxiv_1803_01082 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01082.main := by
  intro a b p c d q θ
  obtain ⟨s, hsd⟩ : ∃ s, s = Real.sqrt 2 := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 2 := by rw [hsd]; exact Real.sq_sqrt (by norm_num)
  have hs0 : 0 < s := by rw [hsd]; positivity
  have hs1 : 1.41 < s := by nlinarith
  have hs3 : s < 1.42 := by nlinarith
  have h3 : s ^ 3 = 2 * s := by nlinarith
  have h4 : s ^ 4 = 4 := by nlinarith
  have h5 : s ^ 5 = 4 * s := by nlinarith
  have h6 : s ^ 6 = 8 := by nlinarith
  have ha : a = (15 - 2 * s) / 31 := by simp only [a, hsd]
  have hb : b = 2 * s := by simp only [b, hsd]
  have hp : p = (121 - 32 * s) / 257 := by simp only [p, hsd]
  have hc : c = (3 - s) / 7 := by simp only [c, hsd]
  have hd : d = s := by simp only [d, hsd]
  have hq : q = (7 - 4 * s) / 17 := by simp only [q, hsd]
  have hθ : θ = 1 / 5 := rfl
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  have hc0 : 0 < c := by rw [hc]; linarith
  have hd0 : 0 < d := by rw [hd]; linarith
  have hp0 : 0 < p := by rw [hp]; linarith
  have hp1 : p < 1 := by rw [hp]; linarith
  have hq0 : 0 < q := by rw [hq]; linarith
  have hq1 : q < 1 := by rw [hq]; linarith
  have hn1 : (15 - 2 * s) ≠ 0 := (by linarith : (0 : ℝ) < 15 - 2 * s).ne'
  have hn2 : (3 - s) ≠ 0 := (by linarith : (0 : ℝ) < 3 - s).ne'
  have hn3 : s ≠ 0 := hs0.ne'
  have hn1' : (15 - s * 2) ≠ 0 := (by linarith : (0 : ℝ) < 15 - s * 2).ne'
  refine ⟨by rw [hθ]; norm_num, ?_, ?_, ?_, ?_, hp0, hp1, hq0, hq1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hθ, ha]; linarith
  · rw [hθ, hb]; linarith
  · rw [hθ, hc]; linarith
  · rw [hθ, hd]; linarith
  · rw [moment_eq _ _ _ ha0 hb0]
    simp only [Nat.factorial, pow_one]
    rw [ha, hb, hp]
    field_simp
    ring_nf
    nlinarith
  · rw [moment_eq _ _ _ hc0 hd0]
    simp only [Nat.factorial, pow_one]
    rw [hc, hd, hq]
    field_simp
    ring_nf
    nlinarith
  · rw [moment_eq _ _ _ ha0 hb0]
    simp only [Nat.factorial]
    rw [ha, hb, hp]
    field_simp
    ring_nf
    nlinarith
  · rw [moment_eq _ _ _ hc0 hd0]
    simp only [Nat.factorial]
    rw [hc, hd, hq]
    field_simp
    ring_nf
    nlinarith
  · unfold rateFormula
    rw [hθ, ha, hb, hc, hd]
    intro h
    have hden1 : 0 < 1 / 5 + (15 - 2 * s) / 31 + 2 * s - 1 := by linarith
    have hden2 : 0 < 1 / 5 + (3 - s) / 7 + s - 1 := by linarith
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    ring_nf at h
    nlinarith
