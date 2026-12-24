import OMAStatements.S_mo_328282

open OMA.S_mo_328282
open Function

theorem OMA.solution : type_of% @OMA.S_mo_328282.main := by
  intro E _ _ _ _ _ K hK m X hX δ C hδ hC h p
  induction p with
  | zero =>
    intro s u
    simp
  | succ p ih =>
    intro s u
    rw [iterate_succ_apply', pow_succ, Nat.cast_succ]
    have hs : s + (↑p + 1) * δ = (s + δ) + ↑p * δ := by ring
    rw [hs, mul_comm (C ^ p) C, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (s + δ) u) hC.le).trans
      (h s ((sumSquares hK X hX)^[p] u))
