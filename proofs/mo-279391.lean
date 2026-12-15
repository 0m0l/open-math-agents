import OMAStatements.S_mo_279391
import Mathlib

/-!
A determinant-one two by two involution equals its adjugate and hence is scalar.
Two explicit half turns in three dimensions fail to commute.
-/

open OMA.S_mo_279391 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279391.main) := by
  rintro ⟨e⟩
  have central (x : SU2) (hx : x * x = 1) (y : SU2) : x * y = y * x := by
    let A := x.val.val
    have h : A * A = 1 := congrArg (fun z : SU2 => z.val.val) hx
    have hd : A.det = 1 := x.property
    have he : A.adjugate = A := by
      calc
        _ = A.adjugate * (A * A) := by rw [h, mul_one]
        _ = A := by rw [← mul_assoc, Matrix.adjugate_mul, hd, one_smul, one_mul]
    rw [Matrix.adjugate_fin_two] at he
    have h00 := congrArg (fun M => M 0 0) he
    have h01 := congrArg (fun M => M 0 1) he
    have h10 := congrArg (fun M => M 1 0) he
    change A 1 1 = A 0 0 at h00
    change -A 0 1 = A 0 1 at h01
    change -A 1 0 = A 1 0 at h10
    have off (z : ℂ) (hz : -z = z) : z = 0 := by
      apply (mul_eq_zero.mp (show (2 : ℂ) * z = 0 by linear_combination -hz)).resolve_left
      norm_num
    have hs : A = A 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [off _ h01, off _ h10, h00]
    apply Subtype.ext
    apply Subtype.ext
    change A * y.val.val = y.val.val * A
    rw [hs, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  let P : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0; 0,-1,0; 0,0,-1]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := !![0,1,0; 1,0,0; 0,0,-1]
  have hp : P * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  let p : SO3 := ⟨⟨P, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hs : star P = P := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.star_eq_conjTranspose, P]
    rwa [hs]⟩, by
      change P.det = 1
      rw [Matrix.det_fin_three]
      change (1 : ℝ) * (-1) * (-1) - 1 * 0 * 0 - 0 * 0 * (-1) + 0 * 0 * 0 + 0 * 0 * 0 - 0 * (-1) * 0 = 1
      norm_num⟩
  let q : SO3 := ⟨⟨Q, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Matrix.star_eq_conjTranspose]⟩,
    by
      change Q.det = 1
      rw [Matrix.det_fin_three]
      change (0 : ℝ) * 0 * (-1) - 0 * 0 * 0 - 1 * 1 * (-1) + 1 * 0 * 0 + 0 * 1 * 0 - 0 * 0 * 0 = 1
      norm_num⟩
  have hp' : p * p = 1 := Subtype.ext (Subtype.ext hp)
  have hc : p * q = q * p := by
    apply e.symm.injective
    rw [map_mul, map_mul]
    exact central _ (by rw [← map_mul, hp', map_one]) _
  have bad := congrArg (fun z : SO3 => z.val.val 0 1) hc
  change (P * Q) 0 1 = (Q * P) 0 1 at bad
  norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_succ] at bad
