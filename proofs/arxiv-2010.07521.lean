import OMAStatements.S_arxiv_2010_07521
import Mathlib
open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_07521.main := by
  intro n k hk
  have h1 : ∀ p, ((X + C (-1 : ℤ)) ^ n).coeff p = (-1) ^ (n - p) * (n.choose p : ℤ) := fun p => by
    rw [coeff_X_add_C_pow]
  have h2 : ∀ q, ((X + C (1 : ℤ)) ^ n).coeff q = (n.choose q : ℤ) := fun q => by
    rw [coeff_X_add_C_pow]; simp
  have e : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * (n - k)),
      (-1 : ℤ) ^ (n - p.1) * (n.choose p.1 : ℤ) * (n.choose p.2 : ℤ) =
      ((X + C (-1 : ℤ)) ^ n * (X + C (1 : ℤ)) ^ n).coeff (2 * (n - k)) := by
    rw [coeff_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [h1, h2]
  have e2 : (X + C (-1 : ℤ)) ^ n * (X + C (1 : ℤ)) ^ n = expand ℤ 2 ((X + C (-1 : ℤ)) ^ n) := by
    rw [← mul_pow, map_pow]
    congr 1
    simp only [map_add, expand_X, expand_C, map_neg, map_one]
    ring
  rw [e, e2, coeff_expand (by norm_num), if_pos (dvd_mul_right 2 _),
    Nat.mul_div_cancel_left _ (by norm_num), h1, Nat.sub_sub_self hk, Nat.choose_symm hk]
