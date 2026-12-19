import OMAStatements.S_arxiv_1911_03942
import Mathlib

open Polynomial MeasureTheory in
theorem w297_moment (d : ℕ) :
    Real.sqrt (2 / Real.pi) * (∫ x : ℝ, x ^ d * Real.exp (-2 * x ^ 2)) =
      OMA.S_arxiv_1911_03942.gaussianMoment d := by
  unfold OMA.S_arxiv_1911_03942.gaussianMoment
  split_ifs with hd
  · obtain ⟨j, rfl⟩ := hd
    have h1 : (∫ x : ℝ, x ^ (j + j) * Real.exp (-2 * x ^ 2)) =
        ∫ x : ℝ, (fun y : ℝ => y ^ ((2 * j : ℕ) : ℝ) * Real.exp (-2 * y ^ (2:ℝ))) |x| := by
      congr 1; ext x
      simp only
      rw [Real.rpow_natCast, Real.rpow_two, sq_abs, pow_abs, ← two_mul,
        abs_of_nonneg (Even.pow_nonneg ⟨j, by ring⟩ x)]
    rw [h1, integral_comp_abs (f := fun y : ℝ => y ^ ((2 * j : ℕ) : ℝ) * Real.exp (-2 * y ^ (2:ℝ))),
      integral_rpow_mul_exp_neg_mul_rpow two_pos (by have := (Nat.cast_nonneg (2*j) : (0:ℝ) ≤ _); linarith) two_pos]
    have h2 : (((2 * j : ℕ) : ℝ) + 1) / 2 = (j : ℝ) + 1 / 2 := by push_cast; ring
    rw [h2, Real.Gamma_nat_add_half, show j + j - 1 = 2 * j - 1 by ring_nf,
      show (j + j) / 2 = j by omega]
    have h3 : (2:ℝ) ^ (-((j:ℝ) + 1 / 2)) = 1 / (2 ^ j * Real.sqrt 2) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast,
        ← Real.sqrt_eq_rpow, one_div]
    rw [show -(((2 * j : ℕ) : ℝ) + 1) / 2 = -((j:ℝ) + 1 / 2) by push_cast; ring, h3]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
    rw [Real.sqrt_div (by norm_num)]
    have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
    have : 0 < Real.sqrt 2 := by positivity
    field_simp
    rw [show (4:ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
    ring_nf
  · have hodd : ∀ x : ℝ, (-x) ^ d * Real.exp (-2 * (-x) ^ 2) = -(x ^ d * Real.exp (-2 * x ^ 2)) := by
      intro x
      rw [Odd.neg_pow (Nat.not_even_iff_odd.mp hd), neg_sq, neg_mul]
    have h0 : (∫ x : ℝ, x ^ d * Real.exp (-2 * x ^ 2)) = 0 := by
      have := integral_neg_eq_self (fun x : ℝ => x ^ d * Real.exp (-2 * x ^ 2)) volume
      simp only [hodd, integral_neg] at this
      linarith
    rw [h0, mul_zero]

open Polynomial MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03942.main := by
  intro n m l k p
  have hint : ∀ d : ℕ, Integrable (fun x : ℝ => x ^ d * Real.exp (-2 * x ^ 2)) := by
    intro d
    have := integrable_rpow_mul_exp_neg_mul_sq (b := 2) two_pos
      (s := (d : ℝ)) (by have := (Nat.cast_nonneg d : (0:ℝ) ≤ _); linarith)
    simpa only [Real.rpow_natCast, neg_mul] using this
  have hev : ∀ x : ℝ, p.eval x * Real.exp (-2 * x ^ 2) =
      ∑ d ∈ p.support, p.coeff d * (x ^ d * Real.exp (-2 * x ^ 2)) := by
    intro x
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hev]
  rw [integral_finsetSum _ (fun d _ => (hint d).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_const_mul, ← w297_moment d]
  ring
