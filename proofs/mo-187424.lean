import OMAStatements.S_mo_187424

open scoped BigOperators Matrix
open Matrix OMA.S_mo_187424

namespace OMA.MO187424

noncomputable def diagLoop (m : ℤ) (a b : ℂ) : Loop :=
  diagonal ![Finsupp.single m a, Finsupp.single 0 b]

lemma value_diag (m : ℤ) (a b z : ℂ) :
    value (diagLoop m a b) z = diagonal ![a * z ^ m, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [value, diagLoop, Finsupp.sum_single_index]

lemma hnorm_diag (s : ℝ) (m : ℤ) (a b : ℂ) :
    hnorm s (diagLoop m a b) =
      Real.sqrt ((1 + (m : ℝ)^2)^s * ‖a‖^2 + ‖b‖^2) := by
  simp [hnorm, diagLoop, Fin.sum_univ_two, Matrix.diagonal_apply, Finsupp.sum_single_index]

lemma weight_ge (s : ℝ) (hs : 1 / 2 < s) (m : ℕ) :
    (m : ℝ) ≤ (1 + (m : ℝ)^2)^s := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  calc
    (m : ℝ) = Real.sqrt ((m : ℝ)^2) := (Real.sqrt_sq hm).symm
    _ ≤ Real.sqrt (1 + (m : ℝ)^2) := Real.sqrt_le_sqrt (by linarith)
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith only [sq_nonneg (m : ℝ)]) hs.le

lemma norm_separation (s C : ℝ) (hs : 1 / 2 < s) (hC : 0 < C) :
    ∃ (m : ℕ) (a : ℝ), 0 < a ∧
      C * hnorm s (diagLoop m ((a⁻¹ : ℝ) : ℂ) (a : ℂ)) <
        hnorm s (diagLoop m 1 1) := by
  let a := 2*C+1
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (2*(C*a)^2+1)
  refine ⟨m, a, ha, ?_⟩
  rw [hnorm_diag, hnorm_diag]
  simp only [Int.cast_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
    abs_of_pos (inv_pos.mpr ha), norm_one, one_pow, mul_one]
  let W := (1 + (m : ℝ)^2)^s
  have hW : 2*(C*a)^2+1 < W := hm.trans_le (weight_ge s hs m)
  have hW0 : 0 ≤ W := by positivity
  have hratio : 0 ≤ C*a⁻¹ ∧ C*a⁻¹ ≤ 1/2 := by
    refine ⟨by positivity, ?_⟩
    rw [mul_inv_le_iff₀ ha]
    dsimp [a]
    linarith
  have hsquare : C^2 * a⁻¹^2 ≤ 1/4 := by
    have hh : (C*a⁻¹)^2 ≤ (1/2 : ℝ)^2 := by nlinarith [hratio.1, hratio.2]
    nlinarith only [hh, show (C*a⁻¹)^2 = C^2*a⁻¹^2 by ring]
  have hwprod := mul_le_mul_of_nonneg_right hsquare hW0
  have hsq : C^2*(W*a⁻¹^2+a^2) < W+1 := by
    nlinarith only [hwprod, hW, hW0, show (C*a)^2 = C^2*a^2 by ring]
  change C * Real.sqrt (W*a⁻¹^2+a^2) < Real.sqrt (W+1)
  apply (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rwa [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ W*a⁻¹^2+a^2),
    Real.sq_sqrt (by positivity : 0 ≤ W+1)]

lemma positive_const_diag (a b : ℂ) : PositiveLoop (diagLoop 0 a b) := by
  intro i j m hm
  have hne : m ≠ 0 := ne_of_lt hm
  fin_cases i <;> fin_cases j <;> simp [diagLoop, hne]

end OMA.MO187424

open OMA.MO187424

theorem OMA.solution : type_of% @OMA.S_mo_187424.main := by
  intro s hs C hC
  obtain ⟨m, a, ha, hnorm⟩ := norm_separation s C hs hC
  let aC : ℂ := (a : ℂ)
  have haC : aC ≠ 0 := by simpa [aC] using ha.ne'
  refine ⟨diagLoop m ((a⁻¹ : ℝ) : ℂ) (a : ℂ), diagLoop m 1 1,
    diagLoop 0 aC⁻¹ aC, ?_, ?_, hnorm⟩
  · refine ⟨diagLoop 0 aC aC⁻¹, positive_const_diag _ _, positive_const_diag _ _, ?_⟩
    intro z hz
    have hzpow : ‖z^m‖ = 1 := by simp [hz]
    have hunit : star (z^m) * z^m = 1 := by
      change (starRingEnd ℂ) (z^m) * z^m = 1
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hzpow]
      norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [value_diag, zpow_zero, mul_one, one_mul, Matrix.diagonal_mul_diagonal]
      congr 1
      ext j
      fin_cases j <;> simp [aC, mul_comm]
    · simp only [value_diag, one_mul, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1
      ext j
      fin_cases j <;> simp
      simpa using hunit
    · simp only [value_diag, zpow_zero, mul_one, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1
      ext j
      fin_cases j <;> simp [haC]
    · simp only [value_diag, zpow_zero, mul_one, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1
      ext j
      fin_cases j <;> simp [haC]
  · intro z hz
    rw [value_diag, Matrix.det_diagonal, Fin.prod_univ_two]
    simp [hz, ha.ne']
