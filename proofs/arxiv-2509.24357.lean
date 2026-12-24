import OMAStatements.S_arxiv_2509_24357
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2509_24357 Polynomial

lemma cc_zero (N : ℕ) (k : ℤ) : chernCoeff N k 0 = 1 := by
  simp [chernCoeff]

lemma cc_succ (N : ℕ) (k : ℤ) (m : ℕ) :
    chernCoeff N k (m + 1) = (Nat.choose N (m + 1) : ℤ) - k * chernCoeff N k m := by
  unfold chernCoeff
  rw [Finset.sum_range_succ', Finset.mul_sum]
  have h : ∀ i ∈ Finset.range (m + 1),
      (-k) ^ (i + 1) * (Nat.choose N (m + 1 - (i + 1)) : ℤ)
        = -(k * ((-k) ^ i * (Nat.choose N (m - i) : ℤ))) := by
    intro i _
    rw [Nat.add_sub_add_right]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib]
  simp
  ring

lemma cp_coeff (N : ℕ) (k : ℤ) (d m : ℕ) :
    (chernPoly N k d).coeff m = if m < d + 1 then chernCoeff N k m else 0 := by
  unfold chernPoly
  simp [Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]

lemma co_zero (N : ℕ) (k : ℤ) (P : ℤ[X]) :
    ((1 + C k * X) * P - (1 + X) ^ N).coeff 0 = P.coeff 0 - 1 := by
  simp [Polynomial.mul_coeff_zero, Polynomial.coeff_one_add_X_pow]

lemma co_succ (N : ℕ) (k : ℤ) (P : ℤ[X]) (m : ℕ) :
    ((1 + C k * X) * P - (1 + X) ^ N).coeff (m + 1)
      = P.coeff (m + 1) + k * P.coeff m - (Nat.choose N (m + 1) : ℤ) := by
  rw [show (1 + C k * X) * P = P + C k * (X * P) by ring]
  rw [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, coeff_one_add_X_pow]

end OMA_Helpers

open OMA.S_arxiv_2509_24357 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_24357.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N k d
    rw [Polynomial.X_pow_dvd_iff]
    intro m hm
    cases m with
    | zero => rw [co_zero, cp_coeff, if_pos hm, cc_zero]; ring
    | succ m =>
      rw [co_succ, cp_coeff, cp_coeff, if_pos hm, if_pos (by omega), cc_succ]; ring
  · intro N k d P hP h
    rw [Polynomial.X_pow_dvd_iff] at h
    ext m
    rw [cp_coeff]
    split_ifs with hm
    · induction m with
      | zero => have := h 0 hm; rw [co_zero] at this; rw [cc_zero]; linarith
      | succ m ih =>
        have h1 := h (m + 1) hm
        rw [co_succ, ih (by omega)] at h1
        rw [cc_succ]; linarith
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro k
    have c1 : chernCoeff 6 k 1 = 6 - k := by
      rw [cc_succ, cc_zero]; norm_num
    have c2 : chernCoeff 6 k 2 = k ^ 2 - 6 * k + 15 := by
      rw [cc_succ, c1, show Nat.choose 6 (1 + 1) = 15 by decide]; push_cast; ring
    have c3 : chernCoeff 6 k 3 = -k ^ 3 + 6 * k ^ 2 - 15 * k + 20 := by
      rw [cc_succ, c2, show Nat.choose 6 (2 + 1) = 20 by decide]; push_cast; ring
    have c4 : chernCoeff 6 k 4 = k ^ 4 - 6 * k ^ 3 + 15 * k ^ 2 - 20 * k + 15 := by
      rw [cc_succ, c3, show Nat.choose 6 (3 + 1) = 15 by decide]; push_cast; ring
    refine ⟨cc_zero 6 k, c1, c2, c3, c4, ?_⟩
    rw [c3]; push_cast; ring
  · intro k d a b c hd
    refine ⟨?_, ?_, ?_⟩
    · intro hk h
      have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
      have : (d : ℤ) * (6 - k) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      omega
    · rintro rfl
      norm_num
      omega
    · rintro rfl
      norm_num
      omega
  · intro k
    have e : deg1Coeff k 1 = -(k ^ 2 - 5 * k + 9) / 24 := by
      unfold deg1Coeff; ring
    refine ⟨e, ?_⟩
    rw [e]
    nlinarith [sq_nonneg (2 * k - 5)]
  · unfold deg1Coeff
    norm_num
