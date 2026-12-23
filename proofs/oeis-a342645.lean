import OMAStatements.S_oeis_a342645
import Mathlib

namespace A342645Aux

open Polynomial

/-- Lemma 1(a): the coefficient of `X^m` in `A * (X*B)^j` vanishes for `j > m`. -/
theorem coeff_mul_X_mul_pow_eq_zero (A B : ℚ[X]) {m j : ℕ} (h : m < j) :
    (A * (X * B) ^ j).coeff m = 0 := by
  have e : A * (X * B) ^ j = X ^ j * (A * B ^ j) := by rw [mul_pow]; ring
  rw [e, coeff_X_pow_mul', if_neg (by omega)]

/-- Lemma 1(b): finite binomial expansion of the coefficient of `X^m`. -/
theorem coeff_binomial (A B : ℚ[X]) (m N : ℕ) :
    (A * (1 + X * B) ^ N).coeff m =
      ∑ j ∈ Finset.range (m + 1), (N.choose j : ℚ) * (A * (X * B) ^ j).coeff m := by
  have e : A * (1 + X * B) ^ N =
      ∑ j ∈ Finset.range (N + 1), A * (X * B) ^ j * (N.choose j : ℚ[X]) := by
    rw [add_comm, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, mul_assoc]
  have step : ∀ j : ℕ, (A * (X * B) ^ j * (N.choose j : ℚ[X])).coeff m =
      (N.choose j : ℚ) * (A * (X * B) ^ j).coeff m := by
    intro j
    rw [coeff_mul_natCast, mul_comm]
  have h1 : ∑ j ∈ Finset.range (N + 1), (N.choose j : ℚ) * (A * (X * B) ^ j).coeff m =
      ∑ j ∈ Finset.range (N + m + 1), (N.choose j : ℚ) * (A * (X * B) ^ j).coeff m := by
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_
    intro j _ hj
    have hlt : N < j := by
      rw [Finset.mem_range] at hj
      omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  have h2 : ∑ j ∈ Finset.range (m + 1), (N.choose j : ℚ) * (A * (X * B) ^ j).coeff m =
      ∑ j ∈ Finset.range (N + m + 1), (N.choose j : ℚ) * (A * (X * B) ^ j).coeff m := by
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_
    intro j _ hj
    have hlt : m < j := by
      rw [Finset.mem_range] at hj
      omega
    rw [coeff_mul_X_mul_pow_eq_zero A B hlt, mul_zero]
  rw [e, finsetSum_coeff]
  simp only [step]
  rw [h1, h2]

theorem euler_eval_zero (m : ℕ) : (OMA.S_oeis_a342645.euler m).eval 0 = 1 := by
  unfold OMA.S_oeis_a342645.euler
  rw [eval_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  simp

theorem logTail_eval_zero (m : ℕ) : (OMA.S_oeis_a342645.logTail m).eval 0 = 2⁻¹ := by
  unfold OMA.S_oeis_a342645.logTail
  rw [eval_finsetSum, Finset.sum_range_succ']
  simp

/-- Lemma 2: the top coefficient `c_m` equals `(1/2)^m`. -/
theorem top_coeff (m : ℕ) :
    (OMA.S_oeis_a342645.euler m * (X * OMA.S_oeis_a342645.logTail m) ^ m).coeff m =
      (2 : ℚ)⁻¹ ^ m := by
  have e : OMA.S_oeis_a342645.euler m * (X * OMA.S_oeis_a342645.logTail m) ^ m =
      X ^ m * (OMA.S_oeis_a342645.euler m * OMA.S_oeis_a342645.logTail m ^ m) := by
    rw [mul_pow]; ring
  rw [e, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_mul,
    eval_pow, euler_eval_zero, logTail_eval_zero, one_mul]

/-- The coefficients `c_j = [X^m] (euler m * (X * logTail m)^j)`. -/
noncomputable def cc (m j : ℕ) : ℚ :=
  (OMA.S_oeis_a342645.euler m * (X * OMA.S_oeis_a342645.logTail m) ^ j).coeff m

/-- The diagonal polynomial `P_m = ∑_{j ≤ m} (c_j / j!) * descPochhammer_{m+j}`. -/
noncomputable def PP (m : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (m + 1), C (cc m j / (j.factorial : ℚ)) * descPochhammer ℚ (m + j)

theorem PP_natDegree_le (m : ℕ) : (PP m).natDegree ≤ 2 * m := by
  unfold PP
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hj' : j < m + 1 := Finset.mem_range.1 hj
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]
  omega

theorem PP_coeff_top (m : ℕ) :
    (PP m).coeff (2 * m) = ((2 : ℚ) ^ m * (m.factorial : ℚ))⁻¹ := by
  have h1 : (descPochhammer ℚ (m + m)).coeff (2 * m) = 1 := by
    have h := (monic_descPochhammer ℚ (m + m)).coeff_natDegree
    rw [descPochhammer_natDegree] at h
    rw [two_mul]
    exact h
  have hz : ∑ j ∈ Finset.range m,
      (C (cc m j / (j.factorial : ℚ)) * descPochhammer ℚ (m + j)).coeff (2 * m) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j < m := Finset.mem_range.1 hj
    have hd : (descPochhammer ℚ (m + j)).natDegree < 2 * m := by
      rw [descPochhammer_natDegree]
      omega
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt hd, mul_zero]
  unfold PP
  rw [finsetSum_coeff, Finset.sum_range_succ, hz, zero_add, coeff_C_mul, h1, mul_one]
  unfold cc
  rw [top_coeff, inv_pow, div_eq_mul_inv, mul_inv]

theorem PP_natDegree (m : ℕ) : (PP m).natDegree = 2 * m := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (PP_natDegree_le m) ?_
  rw [PP_coeff_top]
  exact inv_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)))

theorem PP_leadingCoeff (m : ℕ) :
    (PP m).leadingCoeff = ((2 : ℚ) ^ m * (m.factorial : ℚ))⁻¹ := by
  rw [leadingCoeff, PP_natDegree, PP_coeff_top]

theorem PP_eval (m n : ℕ) (h : m ≤ n) :
    (PP m).eval (n : ℚ) = OMA.S_oeis_a342645.triangle n (n - m) := by
  unfold OMA.S_oeis_a342645.triangle
  rw [if_pos (Nat.sub_le n m), Nat.sub_sub_self h, coeff_binomial, Finset.mul_sum]
  unfold PP
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  unfold cc
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    ← Nat.descFactorial_mul_descFactorial (Nat.le_add_right m j), Nat.add_sub_cancel_left,
    Nat.descFactorial_eq_factorial_mul_choose (n - m) j]
  push_cast
  rw [div_mul_eq_mul_div, div_eq_iff hf]
  ring

end A342645Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a342645.main := by
  intro m
  exact ⟨A342645Aux.PP m, A342645Aux.PP_natDegree m, A342645Aux.PP_leadingCoeff m,
    fun n h => A342645Aux.PP_eval m n h⟩
