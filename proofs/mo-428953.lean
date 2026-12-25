import OMAStatements.S_mo_428953
import Mathlib

open OMA.S_mo_428953

theorem OMA.solution : type_of% @OMA.S_mo_428953.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g n d h
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos g) h
  · intro g n1 n2
    exact (mul_pow n1 n2 g).symm
  · intro g n M
    refine ⟨Matrix.det_one, fun h => ?_⟩
    have hd := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one, ← sq] at hd
    exact hd
  · intro a b
    dsimp only
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring
    · exact (Matrix.det_fin_two (Matrix.of ![![a, -b], ![b, a]])).trans (by simp; ring)
  · intro p g hp hpr hg
    refine ⟨by simp [Fintype.card_fun, Fintype.card_fin, ZMod.card], ?_⟩
    have hp2 : 2 ≤ p := hpr.two_le
    calc 1 < p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ g := Nat.pow_le_pow_right (by omega) hg
