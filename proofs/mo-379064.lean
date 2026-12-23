import OMAStatements.S_mo_379064
import Mathlib

namespace OMA.P_mo_379064
open OMA.S_mo_379064

def uB : Bend := fun p => cond p.1 (cond p.2 5 3) (cond p.2 1 1)
noncomputable def aB : Bend := fun p => cond p.1 (cond p.2 (1/2) (-3/2)) (cond p.2 (-1/2) (5/2))
noncomputable def Rm (x y : ℂ) : Crossing := fun p q => x * (if p = q then 1 else 0) + y * (uB p * aB q)

end OMA.P_mo_379064

open OMA.P_mo_379064 OMA.S_mo_379064 in
set_option maxHeartbeats 4000000 in
/-- Kauffman bracket at A^4 = -1: R = A + A⁻¹E, S = A⁻¹ + AE with E the cup-cap of a
non-symmetric 2x2 pairing u = [[1,1],[3,5]] of zero loop value; t = A⁻¹, z = A + A⁻¹, δ = 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_379064.main := by
  obtain ⟨A, hA⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by norm_num : 0 < 4)
  have h5 : A ^ 5 = -A := by rw [pow_succ, hA]; ring
  have h6 : A ^ 6 = -A ^ 2 := by rw [show 6 = 4 + 2 by rfl, pow_add, hA]; ring
  have h7 : A ^ 7 = -A ^ 3 := by rw [show 7 = 4 + 3 by rfl, pow_add, hA]; ring
  have h8 : A ^ 8 = 1 := by rw [show 8 = 4 + 4 by rfl, pow_add, hA]; ring
  have h9 : A ^ 9 = A := by rw [show 9 = 8 + 1 by rfl, pow_add, h8]; ring
  have hA0 : A ≠ 0 := by rintro rfl; norm_num at hA
  have hinv : (-A ^ 3)⁻¹ = A := inv_eq_of_mul_eq_one_right (by linear_combination -hA)
  have hz : -A ^ 3 + A ≠ 0 := by
    intro h
    have h1 : A * (1 - A ^ 2) = 0 := by linear_combination h
    have : A ^ 2 = 1 := by
      have := (mul_eq_zero.mp h1).resolve_left hA0; linear_combination -this
    have : A ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, this]; ring
    rw [hA] at this; norm_num at this
  refine ⟨-A ^ 3 + A, -A ^ 3, 0, uB, aB, Rm A (-A ^ 3), Rm (-A ^ 3) A, hz,
    by simpa using hA0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hinv, show -A ^ 3 + A = -A ^ 3 + A from rfl, div_self hz]; ring
  all_goals first
    | (intro a h
       have := congrFun (congrFun h (false, false)) (false, true)
       simp [Rm, uB, aB] at this
       exact hA0 (by simpa using this))
    | (ext x y
       all_goals first
        | (obtain ⟨x1, x2, x3⟩ := x; obtain ⟨y1, y2, y3⟩ := y
           cases x1 <;> cases x2 <;> cases x3 <;> cases y1 <;> cases y2 <;> cases y3)
        | (obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2, y3⟩ := y
           cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases y3)
        | (obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
           cases x1 <;> cases x2 <;> cases y1 <;> cases y2)
        | (cases x <;> obtain ⟨y1, y2, y3⟩ := y <;> cases y1 <;> cases y2 <;> cases y3)
        | (cases x <;> cases y)
       all_goals
        simp [Rm, uB, aB, snakeLeft, snakeRight, capLeft, capRight, curlLeft, curlRight, cupCap,
          onLeft, onRight, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.one_apply, hinv]
       all_goals ring_nf
       all_goals simp only [hA, h5, h6, h7, h8, h9]
       all_goals ring_nf)
    | (simp [loop, uB, aB, Fintype.sum_prod_type]; norm_num)
