import OMAStatements.S_mo_176812

-- Credit: @mjkang-estrella

namespace OMA.P_mo_176812

open Matrix

lemma inv_eq_adj (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det = 1) : A⁻¹ = A.adjugate := by
  rw [Matrix.inv_def, hA, Ring.inverse_one, one_smul]

/-- Fricke's trace identity in `SL(2,ℝ)`. -/
lemma fricke (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det = 1) (hB : B.det = 1) :
    (A * B * A⁻¹ * B⁻¹).trace =
      A.trace ^ 2 + B.trace ^ 2 + (A * B).trace ^ 2 - A.trace * B.trace * (A * B).trace - 2 := by
  rw [inv_eq_adj A hA, inv_eq_adj B hB, Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
  rw [Matrix.det_fin_two] at hA hB
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_cons]
  linear_combination ((B 0 0 + B 1 1) ^ 2 - 2) * hA +
    (A 0 0 ^ 2 + 2 * A 0 1 * A 1 0 + A 1 1 ^ 2) * hB

lemma comm_ne_neg_one (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det = 1) (hB : B.det = 1)
    (hz : (A * B).trace ≠ 0) : A * B * A⁻¹ * B⁻¹ ≠ -1 := by
  intro h
  have hAu : IsUnit A.det := by rw [hA]; exact isUnit_one
  have hBu : IsUnit B.det := by rw [hB]; exact isUnit_one
  have key : A * B = -(B * A) := by
    calc A * B = A * B * A⁻¹ * B⁻¹ * (B * A) := by
          rw [Matrix.mul_assoc (A * B * A⁻¹), ← Matrix.mul_assoc B⁻¹ B A,
            Matrix.nonsing_inv_mul B hBu, Matrix.one_mul, Matrix.mul_assoc (A * B),
            Matrix.nonsing_inv_mul A hAu, Matrix.mul_one]
      _ = -(B * A) := by rw [h, neg_one_mul]
  have ht : (A * B).trace = -(A * B).trace := by
    calc (A * B).trace = (-(B * A)).trace := by rw [← key]
      _ = -(A * B).trace := by rw [Matrix.trace_neg, Matrix.trace_mul_comm]
  exact hz (by linarith)

end OMA.P_mo_176812

open OMA.P_mo_176812 in
theorem OMA.solution : type_of% @OMA.S_mo_176812.main := by
  refine ⟨fun A B hA hB => ?_, fun x y z hx hxyz => ?_⟩
  · rw [fricke A B hA hB]
    constructor <;> intro h <;> linarith
  · set s := Real.sqrt (x ^ 2 - 4) with hs
    have hs2 : s ^ 2 = x ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    have hspos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
    set l := (x + s) / 2
    set m := (x - s) / 2
    have hlm : l * m = 1 := by simp only [l, m]; nlinarith
    have hlm' : l - m = s := by simp only [l, m]; ring
    set p := (z - m * y) / s
    set q := y - p
    have hp : p * s = z - m * y := by simp only [p]; field_simp
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![l, 0; 0, m]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![p, 1; p * q - 1, q]
    have hA : A.det = 1 := by simp [A, Matrix.det_fin_two, hlm]
    have hB : B.det = 1 := by simp [B, Matrix.det_fin_two]
    have htA : A.trace = x := by simp [A, Matrix.trace_fin_two, l, m]; ring
    have htB : B.trace = y := by simp [B, Matrix.trace_fin_two, q]
    have htAB : (A * B).trace = z := by
      simp [A, B, Matrix.trace_fin_two, q]
      rw [← hlm'] at hp; linear_combination hp
    have hz : z ≠ 0 := by
      rintro rfl; nlinarith
    refine ⟨A, B, hA, hB, htA, htB, htAB, ?_, comm_ne_neg_one A B hA hB (by rw [htAB]; exact hz)⟩
    rw [fricke A B hA hB, htA, htB, htAB]; linarith
