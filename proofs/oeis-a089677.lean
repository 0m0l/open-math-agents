import OMAStatements.S_oeis_a089677
import Mathlib

namespace P089677
open Polynomial OMA.S_oeis_a089677

theorem fub_mul : fubiniSeries * (2 - PowerSeries.exp ℚ) = 1 := by
  unfold fubiniSeries
  apply PowerSeries.inv_mul_cancel
  rw [map_sub, PowerSeries.constantCoeff_exp, map_ofNat]
  norm_num

theorem fub_rec (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * fubini k
      = 2 * fubini n - if n = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff (R := ℚ) n) fub_mul
  rw [mul_sub, map_sub, mul_two, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_one] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply] at h
  have h3 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * fubini k
      = (n.factorial : ℚ) * ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k fubiniSeries * (1 / ((n - k).factorial : ℚ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.cast_choose ℚ hk']
    unfold fubini
    have : (k.factorial : ℚ) ≠ 0 := by positivity
    have : ((n - k).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  rw [h3]
  have hs : ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k fubiniSeries * (1 / ((n - k).factorial : ℚ))
        = 2 * PowerSeries.coeff n fubiniSeries - if n = 0 then 1 else 0 := by
    linarith
  rw [hs]
  unfold fubini
  split_ifs with hn
  · subst hn; simp
  · ring

/-- the sequence values -/
noncomputable def u (n : ℕ) : ℚ := OMA.S_oeis_a089677.sequence n

theorem alt_sum (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (-1) ^ k = if n = 0 then 1 else 0 := by
  have := add_pow (-1 : ℚ) 1 n
  simp only [one_pow, mul_one] at this
  rw [neg_add_cancel] at this
  rw [Finset.sum_congr rfl (fun k _ => mul_comm _ _), ← this]
  split_ifs with hn
  · subst hn; simp
  · exact zero_pow hn

theorem u_rec (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * u k
      = 2 * u n - (if n = 0 then 1 else 0) + (-1) ^ n := by
  have h1 := fub_rec n
  have h2 := alt_sum n
  have : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * u k
      = (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * fubini k
        - ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (-1) ^ k) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    unfold u OMA.S_oeis_a089677.sequence
    ring
  rw [this, h1, h2]
  unfold u OMA.S_oeis_a089677.sequence
  split_ifs <;> ring

noncomputable def L : ℚ[X] →ₗ[ℚ] ℚ := Polynomial.lsum (fun n => u n • LinearMap.id)

theorem L_apply (p : ℚ[X]) : L p = p.sum (fun n a => u n * a) := by
  simp [L, Polynomial.lsum_apply]

theorem L_monomial (n : ℕ) (c : ℚ) : L (monomial n c) = c * u n := by
  rw [L_apply, Polynomial.sum_monomial_index]
  · ring
  · simp

theorem L_X_pow (n : ℕ) : L (X ^ n) = u n := by
  rw [← monomial_one_right_eq_X_pow, L_monomial, one_mul]

theorem L_C (c : ℚ) : L (C c) = c * u 0 := by
  rw [← monomial_zero_left, L_monomial]

theorem L_one_add_X_pow (n : ℕ) : L ((1 + X) ^ n) = 2 * u n - (if n = 0 then 1 else 0) + (-1) ^ n := by
  rw [L_apply, Polynomial.sum_over_range' _ (fun _ => by simp) (n + 1)]
  · rw [← u_rec]
    apply Finset.sum_congr rfl
    intro k _
    rw [coeff_one_add_X_pow, mul_comm]
  · have : ((1 + X : ℚ[X]) ^ n).natDegree ≤ n := by
      calc ((1 + X : ℚ[X]) ^ n).natDegree ≤ n * (1 + X : ℚ[X]).natDegree := natDegree_pow_le
        _ ≤ n * 1 := by
          gcongr
          rw [add_comm]
          exact (natDegree_X_add_C (1 : ℚ)).le
        _ = n := mul_one n
    omega

theorem L_shift (p : ℚ[X]) :
    L (p.comp (1 + X)) = 2 * L p - p.eval 0 + p.eval (-1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, map_add, map_add, hp, hq, eval_add, eval_add]
    ring
  | monomial n c =>
    rw [monomial_comp, ← smul_eq_C_mul, map_smul, L_one_add_X_pow, L_monomial,
      eval_monomial, eval_monomial, smul_eq_mul]
    split_ifs with hn
    · subst hn; simp; ring
    · rw [zero_pow hn]; ring

theorem u_zero : u 0 = 0 := by
  have h := fub_rec 0
  simp at h
  unfold u OMA.S_oeis_a089677.sequence
  have : fubini 0 = 1 := by linarith
  rw [this]; norm_num

theorem L_difference (m : ℕ) : L (difference m) = if m = 0 then 1 else 0 := by
  have hcomp : (Polynomial.bernoulli (m + 1)).comp (1 + X)
      = Polynomial.bernoulli (m + 1) + (m + 1 : ℕ) • X ^ m := by
    rw [bernoulli_comp_one_add_X]; simp
  have hLc : L ((Polynomial.bernoulli (m + 1)).comp (1 + X))
      = L (Polynomial.bernoulli (m + 1)) + (m + 1) * u m := by
    rw [hcomp, map_add, map_nsmul, L_X_pow, nsmul_eq_mul]; push_cast; ring
  have hS := L_shift (Polynomial.bernoulli (m + 1))
  have hev : (Polynomial.bernoulli (m + 1)).eval 0
      = (Polynomial.bernoulli (m + 1)).eval (-1) + (m + 1) * (-1) ^ m := by
    have := bernoulli_eval_one_add (m + 1) (-1)
    rw [show (1 : ℚ) + -1 = 0 by norm_num] at this
    rw [this]; push_cast; simp
  have hX := L_one_add_X_pow m
  unfold difference
  rw [map_sub, ← smul_eq_C_mul, map_smul, map_sub, L_C, u_zero, smul_eq_mul, hX]
  have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
  have key : L ((Polynomial.bernoulli (m + 1)).comp (1 + X)) = (m + 1) * (2 * u m + (-1) ^ m) := by
    rw [hS] at hLc
    linarith
  rw [key]
  field_simp
  split_ifs <;> ring

theorem coeff_row_lt (i j : ℕ) (h : i < j) : (row i).coeff j = 0 := by
  cases i with
  | zero => simp [row, coeff_one]; omega
  | succ m =>
    simp only [row, difference]
    rw [bernoulli_comp_one_add_X]
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_smul, coeff_X_pow, coeff_C,
      coeff_one_add_X_pow, coeff_bernoulli]
    have h1 : ¬ j ≤ m + 1 := by omega
    have h2 : j ≠ m := by omega
    have h3 : j ≠ 0 := by omega
    have h4 : m.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2, h3, h4]

theorem coeff_row_self (i : ℕ) : (row i).coeff i ≠ 0 := by
  cases i with
  | zero => simp [row]
  | succ m =>
    simp only [row, difference]
    rw [bernoulli_comp_one_add_X]
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_smul, coeff_X_pow, coeff_C,
      coeff_one_add_X_pow, coeff_bernoulli]
    have h4 : m.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp
    positivity

theorem L_row (i : ℕ) : L (row i) = if i = 1 then 1 else 0 := by
  cases i with
  | zero =>
    simp only [row]
    rw [← C_1, L_C, u_zero, mul_zero]
    simp
  | succ m => rw [row, L_difference]; simp

theorem fub_ge (n : ℕ) : 1 ≤ fubini n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := fub_rec n
    rw [Finset.sum_range_succ] at h
    simp only [Nat.choose_self, Nat.cast_one, one_mul] at h
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp at h; linarith
    · have hpos : ∀ k ∈ Finset.range n, 0 ≤ (n.choose k : ℚ) * fubini k := by
        intro k hk
        have := ih k (Finset.mem_range.mp hk)
        positivity
      have h0 : (n.choose 0 : ℚ) * fubini 0 ≤ ∑ k ∈ Finset.range n, (n.choose k : ℚ) * fubini k :=
        Finset.single_le_sum hpos (Finset.mem_range.mpr hn)
      have hf0 : 1 ≤ fubini 0 := by
        have := fub_rec 0; simp at this; linarith
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at h0
      rw [if_neg (by omega)] at h
      linarith

theorem seq_nonneg (n : ℕ) : 0 ≤ OMA.S_oeis_a089677.sequence n := by
  unfold OMA.S_oeis_a089677.sequence
  have := fub_ge n
  rcases neg_one_pow_eq_or ℚ n with h | h <;> rw [h] <;> linarith

open scoped Matrix in
theorem final (N : ℕ) (i : Fin (N + 2)) :
    |((coefficientMatrix N)⁻¹) i 1| = OMA.S_oeis_a089677.sequence i.val := by
  set M := coefficientMatrix N with hM
  have hlow : M.IsLowerTriangular := by
    intro a b hab
    simp only [hM, coefficientMatrix]
    exact coeff_row_lt _ _ (by simpa using hab)
  have hdet : IsUnit M.det := by
    rw [Matrix.det_of_isLowerTriangular M hlow, isUnit_iff_ne_zero]
    rw [Finset.prod_ne_zero_iff]
    intro a _
    simp only [hM, coefficientMatrix]
    exact coeff_row_self _
  let v : Fin (N + 2) → ℚ := fun j => u j.val
  have hMv : M *ᵥ v = Pi.single 1 1 := by
    funext a
    simp only [Matrix.mulVec, dotProduct, hM, coefficientMatrix, v]
    have hdeg : (row a.val).natDegree < N + 2 := by
      have : (row a.val).natDegree ≤ a.val := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro j hj
        exact coeff_row_lt _ _ (by exact_mod_cast hj)
      omega
    have := L_apply (row a.val)
    rw [Polynomial.sum_over_range' _ (fun _ => by simp) (N + 2) hdeg, L_row] at this
    rw [Fin.sum_univ_eq_sum_range (fun j => (row a.val).coeff j * u j), Pi.single_apply]
    rw [Finset.sum_congr rfl (fun j _ => mul_comm ((row a.val).coeff j) (u j)), ← this]
    by_cases ha : a = 1
    · subst ha; simp
    · rw [if_neg ha, if_neg]
      intro h1
      apply ha
      ext
      simp [h1]
  have hinv : M⁻¹ *ᵥ (Pi.single 1 1) = v := by
    rw [← hMv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  have : M⁻¹ i 1 = v i := by
    rw [← hinv, Matrix.mulVec_single_one]
    rfl
  rw [this]
  exact abs_of_nonneg (seq_nonneg _)

end P089677

theorem OMA.solution : type_of% @OMA.S_oeis_a089677.main := P089677.final
