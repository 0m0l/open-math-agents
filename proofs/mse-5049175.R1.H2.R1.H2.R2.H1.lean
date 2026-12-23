import OMAReductions.R_mse_5049175_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_5049175_R1_H2_R1_H2_R2_H1

open Polynomial OMA.S_mse_5049175

theorem nonzero {n : ℕ} (h : Even n) (hn : 0 < n) : _root_.bernoulli n ≠ 0 := by
  obtain ⟨k, hk⟩ := h
  have he : n = 2 * k := by omega
  rw [he]
  intro hb
  have hs := hasSum_zeta_nat (k := k) (by omega)
  have hp := hs.summable.tsum_pos (fun i => by positivity) 1 (by norm_num)
  rw [hs.tsum_eq, hb] at hp
  norm_num at hp

theorem noHalf {n : ℕ} (h : Odd n) (hn : 1 < n) : (f n).eval (-1/2) ≠ 0 := by
  have hb := nonzero (n := n + 1) (by obtain ⟨k, hk⟩ := h; exact ⟨k + 1, by omega⟩) (by omega)
  intro hz
  have hh : (Polynomial.bernoulli (n + 1)).eval (2 : ℚ)⁻¹ = _root_.bernoulli (n + 1) := by
    simpa [f, eval_comp, show (-1/2 : ℚ) + 1 = 2⁻¹ by norm_num, sub_eq_zero, Nat.cast_add_one,
      show (n : ℚ) + 1 ≠ 0 by positivity] using hz
  have hr := bernoulliFun_eval_half (n + 1)
  rw [bernoulliFun, show (2 : ℝ)⁻¹ = (algebraMap ℚ ℝ) (2 : ℚ)⁻¹ by norm_num, eval_map_apply, hh] at hr
  change (_root_.bernoulli (n + 1) : ℝ) = _ at hr
  have hb' : (_root_.bernoulli (n + 1) : ℝ) ≠ 0 := by exact_mod_cast hb
  have hp : (1 : ℝ) < 2 ^ (n + 1) := one_lt_pow₀ (by norm_num) (by omega)
  have hfactor : 2 / (2 : ℝ) ^ (n + 1) - 1 = 1 := (mul_right_cancel₀ hb'
    (by linarith [hr] : (2 / (2 : ℝ) ^ (n + 1) - 1) * (_root_.bernoulli (n + 1) : ℝ) =
      1 * (_root_.bernoulli (n + 1) : ℝ)))
  field_simp at hfactor
  linarith

theorem half_ne {n : ℕ} (he : Even n) (hn : 2 ≤ n) : (Polynomial.bernoulli n).eval (2 : ℚ)⁻¹ ≠ 0 := by
  intro hz
  have hr := bernoulliFun_eval_half n
  rw [bernoulliFun, show (2 : ℝ)⁻¹ = (algebraMap ℚ ℝ) (2 : ℚ)⁻¹ by norm_num, eval_map_apply, hz,
    map_zero] at hr
  have hb' : (_root_.bernoulli n : ℝ) ≠ 0 := by exact_mod_cast nonzero he (by omega)
  have h4 : (2 : ℝ) ^ 2 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  rcases mul_eq_zero.mp hr.symm with h | h
  · have hpos : (0 : ℝ) < 2 ^ n := by positivity
    field_simp at h
    nlinarith
  · exact hb' h

theorem eval_zero_f {n : ℕ} (hn : 1 ≤ n) : (f n).eval 0 = 0 := by
  unfold f
  rw [eval_smul, eval_sub, eval_comp, eval_add, eval_X, eval_one, zero_add, eval_C,
    Polynomial.bernoulli_eval_one, Polynomial.bernoulli_eval_zero,
    bernoulli_eq_bernoulli'_of_ne_one (by omega), sub_self, smul_zero]

theorem eval_neg_one_f (n : ℕ) : (f n).eval (-1) = 0 := by
  unfold f
  rw [eval_smul, eval_sub, eval_comp, eval_add, eval_X, eval_one, neg_add_cancel, eval_C,
    sub_self, smul_zero]

theorem eval_neg_half_f {n : ℕ} (hn : 2 ≤ n) (heven : Even n) : (f n).eval (-1 / 2) = 0 := by
  unfold f
  rw [eval_smul, eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_C]
  have hhalf : (-1 / 2 : ℚ) + 1 = 1 / 2 := by norm_num
  rw [hhalf]
  have hodd : Odd (n + 1) := heven.add_one
  have hsym := Polynomial.bernoulli_eval_one_sub (n + 1) (1 / 2 : ℚ)
  rw [show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num, hodd.neg_one_pow] at hsym
  have hval_half : (Polynomial.bernoulli (n + 1)).eval (1 / 2 : ℚ) = 0 := by linarith
  have hval_zero : (Polynomial.bernoulli (n + 1)).eval 0 = 0 := by
    rw [Polynomial.bernoulli_eval_zero]
    exact bernoulli_eq_zero_of_odd hodd (by omega)
  rw [hval_half, hval_zero, sub_self, smul_zero]

theorem derivative_f (n : ℕ) :
    Polynomial.derivative (f n) = (Polynomial.bernoulli n).comp (X + 1) := by
  unfold f
  rw [derivative_smul, derivative_sub, derivative_C, sub_zero, derivative_comp,
    Polynomial.derivative_bernoulli_add_one, derivative_add, derivative_X, derivative_one,
    add_zero, one_mul, mul_comp]
  have hC : ((n : ℚ[X]) + 1).comp (X + 1) = C ((n : ℚ) + 1) := by
    rw [show (n : ℚ[X]) + 1 = C ((n : ℚ) + 1) by simp, C_comp]
  rw [hC, smul_eq_C_mul, ← mul_assoc, ← C_mul]
  have hne : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [one_div_mul_cancel hne, map_one, one_mul]

theorem d1 (n : ℕ) (z : ℚ) :
    (derivative (f n)).eval z = (Polynomial.bernoulli n).eval (z + 1) := by
  rw [derivative_f, eval_comp, eval_add, eval_X, eval_one]

theorem d2 (n : ℕ) (z : ℚ) :
    (derivative (derivative (f n))).eval z = (n : ℚ) * (Polynomial.bernoulli (n - 1)).eval (z + 1) := by
  rw [derivative_f, derivative_comp, Polynomial.derivative_bernoulli]
  simp [eval_comp, mul_comp]

theorem mult1 {p : ℚ[X]} {a : ℚ} (h0 : p.eval a = 0) (h1 : (derivative p).eval a ≠ 0) :
    rootMultiplicity a p = 1 := by
  have hp : p ≠ 0 := by
    intro h
    rw [h] at h1
    simp at h1
  have lo : 0 < rootMultiplicity a p := (rootMultiplicity_pos hp).2 h0
  have hi : ¬ 1 < rootMultiplicity a p := by
    rw [one_lt_rootMultiplicity_iff_isRoot hp]
    exact fun h => h1 h.2
  omega

theorem mult2 {p : ℚ[X]} {a : ℚ} (h0 : p.eval a = 0) (h1 : (derivative p).eval a = 0)
    (h2 : (derivative (derivative p)).eval a ≠ 0) : rootMultiplicity a p = 2 := by
  have hp : p ≠ 0 := by
    intro h
    rw [h] at h2
    simp at h2
  have lo : 1 < rootMultiplicity a p := (one_lt_rootMultiplicity_iff_isRoot hp).2 ⟨h0, h1⟩
  have hi : ¬ 2 < rootMultiplicity a p := by
    rw [lt_rootMultiplicity_iff_isRoot_iterate_derivative hp]
    intro h
    exact h2 (h 2 le_rfl)
  omega

theorem f1_half : (f 1).eval (-1/2) ≠ 0 := by
  norm_num [f, Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_comp, Nat.choose]

end OMA.P_mse_5049175_R1_H2_R1_H2_R2_H1

open OMA.P_mse_5049175_R1_H2_R1_H2_R2_H1 in
theorem OMA.solution : OMA.R_mse_5049175_R1_H2_R1_H2_R2.H1 := by
  intro n hn
  rcases Nat.even_or_odd n with he | ho
  · have hn2 : 2 ≤ n := by
      obtain ⟨k, hk⟩ := he
      omega
    have c1 : ¬ (n % 2 = 1 ∧ 3 ≤ n) := by
      rw [Nat.even_iff] at he
      omega
    have c2 : n % 2 = 0 := Nat.even_iff.mp he
    rw [if_neg c1, if_pos c2]
    refine ⟨mult1 (eval_zero_f hn) ?_, mult1 (eval_neg_one_f n) ?_,
      mult1 (eval_neg_half_f hn2 he) ?_⟩
    · rw [d1, zero_add, Polynomial.bernoulli_eval_one, ← bernoulli_eq_bernoulli'_of_ne_one (by omega)]
      exact nonzero he (by omega)
    · rw [d1, neg_add_cancel, Polynomial.bernoulli_eval_zero]
      exact nonzero he (by omega)
    · rw [d1, show (-1/2 : ℚ) + 1 = 2⁻¹ by norm_num]
      exact half_ne he hn2
  · have c2 : ¬ n % 2 = 0 := by
      rw [Nat.odd_iff] at ho
      omega
    rw [if_neg c2]
    by_cases h1 : n = 1
    · subst h1
      have c1 : ¬ (1 % 2 = 1 ∧ 3 ≤ 1) := by omega
      rw [if_neg c1]
      refine ⟨mult1 (eval_zero_f le_rfl) ?_, mult1 (eval_neg_one_f 1) ?_,
        Polynomial.rootMultiplicity_eq_zero f1_half⟩
      · rw [d1, zero_add, Polynomial.bernoulli_eval_one, bernoulli'_one]
        norm_num
      · rw [d1, neg_add_cancel, Polynomial.bernoulli_eval_zero, bernoulli_one]
        norm_num
    · have hn3 : 3 ≤ n := by
        obtain ⟨k, hk⟩ := ho
        omega
      have c1 : n % 2 = 1 ∧ 3 ≤ n := ⟨Nat.odd_iff.mp ho, hn3⟩
      rw [if_pos c1]
      have hev : Even (n - 1) := by
        obtain ⟨k, hk⟩ := ho
        exact ⟨k, by omega⟩
      have hb : _root_.bernoulli (n - 1) ≠ 0 := nonzero hev (by omega)
      have hncast : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      refine ⟨mult2 (eval_zero_f hn) ?_ ?_, mult2 (eval_neg_one_f n) ?_ ?_,
        Polynomial.rootMultiplicity_eq_zero (noHalf ho (by omega))⟩
      · rw [d1, zero_add, Polynomial.bernoulli_eval_one]
        exact bernoulli'_eq_zero_of_odd ho (by omega)
      · rw [d2, zero_add, Polynomial.bernoulli_eval_one,
          ← bernoulli_eq_bernoulli'_of_ne_one (by omega)]
        exact mul_ne_zero hncast hb
      · rw [d1, neg_add_cancel, Polynomial.bernoulli_eval_zero]
        exact bernoulli_eq_zero_of_odd ho (by omega)
      · rw [d2, neg_add_cancel, Polynomial.bernoulli_eval_zero]
        exact mul_ne_zero hncast hb
