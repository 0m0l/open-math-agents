import OMAStatements.S_mo_237583
import Mathlib.LinearAlgebra.Basis.VectorSpace

open TensorProduct.AlgebraTensorModule

theorem OMA.solution : type_of% @OMA.S_mo_237583.main := by
  constructor
  · intro k _ A _ _ _ X Y _ _ _ _ _ _ hA hX hY
    constructor
    intro e
    have h := e.finrank_eq
    simp only [Module.finrank_tensorProduct] at h
    rw [← mul_assoc (Module.finrank k A) (Module.finrank k X) (Module.finrank k Y)] at h
    have ha : 1 < Module.finrank k A := hA
    have hy := Nat.mul_lt_mul_of_pos_right ha hY
    rw [one_mul] at hy
    exact (Nat.mul_lt_mul_of_pos_left hy
      (Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one ha) hX)).ne h.symm
  · intro k _ A _ _ X Y _ _ _ _
    exact ⟨distribBaseChange k A X Y, fun a x y => distribBaseChange_tmul k A x y a⟩
