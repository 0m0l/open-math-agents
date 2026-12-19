import OMAStatements.S_mo_385665
import Mathlib

namespace OMA.W234
open Polynomial OMA.S_mo_385665

theorem en (A : Matrix (Fin 4) (Fin 4) ℝ) (s : Multiset ℝ)
    (h : A.charpoly = (s.map (fun a => X - C a)).prod) :
    energy A = (s.map (fun x => |x|)).sum := by
  unfold energy
  rw [h, Polynomial.roots_multiset_prod_X_sub_C]

theorem quad (a b : ℝ) : (X - C a) * (X - C b) = (X ^ 2 - C (a + b) * X + C (a * b) : ℝ[X]) := by
  simp only [map_add, map_mul]; ring

theorem C2 : (C (2:ℝ) : ℝ[X]) = 2 := map_ofNat C 2
theorem C3 : (C (3:ℝ) : ℝ[X]) = 3 := map_ofNat C 3
theorem C4 : (C (4:ℝ) : ℝ[X]) = 4 := map_ofNat C 4

theorem c0 : G0.charpoly = (X - 3) * (X + 1) ^ 3 := by
  unfold Matrix.charpoly G0
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.charmatrix_apply, Fin.succAbove]
  ring
theorem c1 : G1.charpoly = X * (X + 1) * (X ^ 2 - X - 4) := by
  unfold Matrix.charpoly G1
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.charmatrix_apply, Fin.succAbove]
  ring
theorem c2 : G2.charpoly = X * X * (X - 2) * (X + 2) := by
  unfold Matrix.charpoly G2
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.charmatrix_apply, Fin.succAbove]
  ring
theorem c3 : G3.charpoly = (X ^ 2 - X - 1) * (X ^ 2 + X - 1) := by
  unfold Matrix.charpoly G3
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.charmatrix_apply, Fin.succAbove]
  ring
theorem c4 : G4.charpoly = X * X * (X ^ 2 - 2) := by
  unfold Matrix.charpoly G4
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.charmatrix_apply, Fin.succAbove]
  ring
theorem c5 : G5.charpoly = X * X * (X - 1) * (X + 1) := by
  unfold Matrix.charpoly G5
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.charmatrix_apply, Fin.succAbove]
  ring

theorem e0 : energy G0 = 6 := by
  rw [en G0 {3, -1, -1, -1} (by rw [c0]; simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton, map_neg, map_one, C3]; ring)]
  simp; norm_num
theorem e2 : energy G2 = 4 := by
  rw [en G2 {2, -2, 0, 0} (by rw [c2]; simp [C2]; ring)]
  simp; norm_num
theorem e5 : energy G5 = 2 := by
  rw [en G5 {1, -1, 0, 0} (by rw [c5]; simp; ring)]
  simp; norm_num
theorem e1 : energy G1 = 1 + Real.sqrt 17 := by
  have h17 : Real.sqrt 17 * Real.sqrt 17 = 17 := Real.mul_self_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 17 := by nlinarith [Real.sqrt_nonneg 17]
  rw [en G1 {0, -1, (1 + Real.sqrt 17) / 2, (1 - Real.sqrt 17) / 2} (by
    rw [c1]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton]
    rw [quad, show (1 + Real.sqrt 17) / 2 + (1 - Real.sqrt 17) / 2 = 1 by ring,
      show (1 + Real.sqrt 17) / 2 * ((1 - Real.sqrt 17) / 2) = -4 by nlinarith]
    simp [C4]; ring)]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  rw [abs_of_nonneg (show (0:ℝ) ≤ (1 + Real.sqrt 17) / 2 by linarith),
    abs_of_neg (show (1 - Real.sqrt 17) / 2 < 0 by linarith)]
  norm_num; ring
theorem e3 : energy G3 = 2 * Real.sqrt 5 := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  rw [en G3 {(1 + Real.sqrt 5) / 2, (1 - Real.sqrt 5) / 2, (-1 + Real.sqrt 5) / 2,
      (-1 - Real.sqrt 5) / 2} (by
    rw [c3]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton]
    rw [← mul_assoc, quad, quad, show (1 + Real.sqrt 5) / 2 + (1 - Real.sqrt 5) / 2 = 1 by ring,
      show (1 + Real.sqrt 5) / 2 * ((1 - Real.sqrt 5) / 2) = -1 by nlinarith,
      show (-1 + Real.sqrt 5) / 2 + (-1 - Real.sqrt 5) / 2 = -1 by ring,
      show (-1 + Real.sqrt 5) / 2 * ((-1 - Real.sqrt 5) / 2) = -1 by nlinarith]
    simp; ring)]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  rw [abs_of_nonneg (show (0:ℝ) ≤ (1 + Real.sqrt 5) / 2 by linarith),
    abs_of_neg (show (1 - Real.sqrt 5) / 2 < 0 by linarith),
    abs_of_nonneg (show (0:ℝ) ≤ (-1 + Real.sqrt 5) / 2 by linarith),
    abs_of_neg (show (-1 - Real.sqrt 5) / 2 < 0 by linarith)]
  ring
theorem e4 : energy G4 = 2 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [en G4 {0, 0, Real.sqrt 2, -Real.sqrt 2} (by
    rw [c4]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton]
    rw [quad, show Real.sqrt 2 + -Real.sqrt 2 = 0 by ring,
      show Real.sqrt 2 * -Real.sqrt 2 = -2 by nlinarith]
    simp [C2]; ring)]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  rw [abs_of_nonneg h1.le, abs_neg, abs_of_nonneg h1.le]
  simp; ring

end OMA.W234

theorem OMA.solution : type_of% @OMA.S_mo_385665.main :=
  ⟨OMA.W234.e0, OMA.W234.e1, OMA.W234.e2, OMA.W234.e3, OMA.W234.e4, OMA.W234.e5⟩
