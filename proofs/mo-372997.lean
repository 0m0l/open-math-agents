import OMAStatements.S_mo_372997
import Mathlib

open Polynomial OMA.S_mo_372997

private lemma hPoly3_eq (V E F : ℕ) (m : Fin F → ℕ)
    (heuler : (V : ℤ) - (E : ℤ) + (F : ℤ) = 2)
    (hhand : (∑ i : Fin F, (m i : ℤ)) = 2 * (E : ℤ)) :
    hPoly3 V E m = 1 + C ((V : ℤ) - 3) * X + C ((V : ℤ) - 3) * X ^ 2 + X ^ 3 := by
  unfold hPoly3 gPoly2
  have hsum : ∑ i : Fin F, (1 + C ((m i : ℤ) - 3) * (X : Polynomial ℤ)) =
      C (F : ℤ) + C (2 * (E : ℤ) - 3 * (F : ℤ)) * X := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.sum_mul, ← map_sum]
    have hcoeff : ∑ i : Fin F, ((m i : ℤ) - 3) = 2 * (E : ℤ) - 3 * (F : ℤ) := by
      rw [Finset.sum_sub_distrib, hhand, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [hcoeff]
    simp
  rw [hsum]
  have hF : (F : ℤ) = 2 + (E : ℤ) - (V : ℤ) := by linarith
  rw [hF]
  simp only [map_sub, map_add, map_mul, map_ofNat]
  ring

private lemma coeff_C_mul_X_pow_eq (a : ℤ) (k n : ℕ) :
    (C a * X ^ k : Polynomial ℤ).coeff n = if n = k then a else 0 := by
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_372997.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m
    have heq : hPoly2 m = 1 + C ((m : ℤ) - 2) * X + X ^ 2 := by
      unfold hPoly2; simp only [map_sub, map_ofNat]; ring
    refine ⟨heq, ?_, ?_⟩
    · unfold hPoly2; simp
    · rw [heq]
      simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  · refine ⟨?_, ?_⟩
    · unfold gPoly2; simp
    · unfold gPoly2; simp only [Nat.cast_ofNat, show (4 : ℤ) - 3 = 1 by norm_num, map_one, one_mul]
  · intro V E F m heuler hhand
    have heq := hPoly3_eq V E F m heuler hhand
    refine ⟨heq, ?_, ?_, ?_⟩
    · rw [heq]
      simp only [coeff_add, coeff_one, coeff_C_mul_X_pow_eq, coeff_X_pow]
      rw [show (C ((V : ℤ) - 3) * X : Polynomial ℤ).coeff 3 = 0 by
        rw [coeff_C_mul, coeff_X]; simp]
      simp
    · rw [heq]
      simp only [coeff_add, coeff_one, coeff_C_mul_X_pow_eq, coeff_X_pow]
      rw [show (C ((V : ℤ) - 3) * X : Polynomial ℤ).coeff 1 = (V : ℤ) - 3 by
            rw [coeff_C_mul, coeff_X]; simp,
          show (C ((V : ℤ) - 3) * X : Polynomial ℤ).coeff 2 = 0 by
            rw [coeff_C_mul, coeff_X]; simp]
      simp
    · rw [heq]; simp; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hPoly3_eq 4 6 4 (fun _ => 3) (by norm_num) (by simp)]
      simp only [Nat.cast_ofNat, show (4 : ℤ) - 3 = 1 by norm_num, map_one, one_mul]
    · rw [hPoly3_eq 6 12 8 (fun _ => 3) (by norm_num) (by simp)]
      simp only [Nat.cast_ofNat, show (6 : ℤ) - 3 = 3 by norm_num, map_ofNat]
      ring
    · rw [hPoly3_eq 5 8 5 ![4, 3, 3, 3, 3] (by norm_num) (by
        rw [Fin.sum_univ_five]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four])]
      simp only [Nat.cast_ofNat, show (5 : ℤ) - 3 = 2 by norm_num, map_ofNat]
    · rw [hPoly3_eq 8 12 6 (fun _ => 4) (by norm_num) (by simp)]
      simp only [Nat.cast_ofNat, show (8 : ℤ) - 3 = 5 by norm_num, map_ofNat]
  · have hnaive : naiveH3 8 12 6 = 1 - X + 5 * X ^ 2 + X ^ 3 := by
      unfold naiveH3; simp only [Nat.cast_ofNat, map_ofNat]; ring
    refine ⟨hnaive, ?_⟩
    rw [hnaive]
    have h1 : (1 - X + 5 * X ^ 2 + X ^ 3 : Polynomial ℤ).coeff 1 = -1 := by
      simp only [coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]
      rw [show (5 * X ^ 2 : Polynomial ℤ) = C 5 * X ^ 2 by simp [map_ofNat], coeff_C_mul_X_pow_eq]
      norm_num
    have h2 : (1 - X + 5 * X ^ 2 + X ^ 3 : Polynomial ℤ).coeff 2 = 5 := by
      simp only [coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]
      rw [show (5 * X ^ 2 : Polynomial ℤ) = C 5 * X ^ 2 by simp [map_ofNat], coeff_C_mul_X_pow_eq]
      norm_num
    rw [h1, h2]; norm_num
