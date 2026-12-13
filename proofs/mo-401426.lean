import OMAStatements.S_mo_401426
import Mathlib

open Polynomial OMA.S_mo_401426 in
theorem mg401_coeff {n : ℕ} (x : Fin n → ℝ) (i : ℕ) (hi : i < n) :
    (deletedProductSum x).coeff i =
      (i + 1 : ℝ) * (-1) ^ (n - (i + 1)) * elementarySum x (n - (i + 1)) := by
  classical
  have hd : deletedProductSum x = derivative (∏ j : Fin n, (X - C (x j))) := by
    rw [derivative_prod_finset]; unfold deletedProductSum; simp
  have hp : (∏ j : Fin n, (X - C (x j))) =
      ((Finset.univ.val.map x).map fun t => X - C t).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hd, coeff_derivative, hp, Multiset.prod_X_sub_C_coeff _ (by simp; omega)]
  unfold elementarySum
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  push_cast; ring

open Polynomial OMA.S_mo_401426 in
theorem OMA.solution : type_of% @OMA.S_mo_401426.main := by
  intro n x hn
  refine ⟨fun i hi => mg401_coeff x i hi, ?_, ?_⟩
  · intro k hk
    have h := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)
    simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast] at h
    unfold elementarySum powerSum
    rw [h]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    simp [MvPolynomial.psum]
  · intro i hi c e k
    simp only [c, e, k]
    rw [mg401_coeff x i (by omega), mg401_coeff x (i + 1) (by omega),
      mg401_coeff x (i + 2) (by omega)]
    have e1 : n - (i + 1) = (n - (i + 3)) + 2 := by omega
    have e2 : n - (i + 1 + 1) = (n - (i + 3)) + 1 := by omega
    have e3 : n - (i + 2 + 1) = n - (i + 3) := by omega
    rw [e1, e2, e3]
    have hs : ((-1 : ℝ) ^ (n - (i + 3))) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    have key : ((↑(i + 1) + 1 : ℝ) * (-1) ^ (n - (i + 3) + 1) *
          elementarySum x (n - (i + 3) + 1)) ^ 2 -
        4 * ((i + 1 : ℝ) * (-1) ^ (n - (i + 3) + 2) * elementarySum x (n - (i + 3) + 2)) *
          ((↑(i + 2) + 1 : ℝ) * (-1) ^ (n - (i + 3)) * elementarySum x (n - (i + 3))) =
        (i + 2 : ℝ) ^ 2 * elementarySum x (n - (i + 3) + 1) ^ 2 -
          4 * (i + 1 : ℝ) * (i + 3 : ℝ) * elementarySum x (n - (i + 3) + 2) *
            elementarySum x (n - (i + 3)) := by
      push_cast
      linear_combination ((i + 2 : ℝ) ^ 2 * elementarySum x (n - (i + 3) + 1) ^ 2 -
          4 * (i + 1 : ℝ) * (i + 3 : ℝ) * elementarySum x (n - (i + 3) + 2) *
            elementarySum x (n - (i + 3))) * hs
    rw [key, sub_nonneg]
