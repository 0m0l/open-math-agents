import OMAStatements.S_mo_145622
import Mathlib

open Matrix Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_145622.main := by
  intro n A B _ _ _ _ _ _ P s _
  have hm : (evalRingHom s).mapMatrix P = s • A + B := by
    ext i j; show eval s (X * C (A i j) + C (B i j)) = s * A i j + B i j
    simp; ring
  have hd : P.det.eval s = (s • A + B).det := by rw [← hm, ← RingHom.map_det]; rfl
  refine ⟨by rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hd], fun _ i j => ?_⟩
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hd, div_eq_inv_mul, ← hm,
    ← RingHom.map_adjugate]
  rfl
