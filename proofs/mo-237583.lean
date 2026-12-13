import OMAStatements.S_mo_237583
import Mathlib.LinearAlgebra.Basis.VectorSpace

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_237583.main := by
  constructor
  · intro k _ A _ _ _ X Y _ _ _ _ _ _ hA hX hY
    refine ⟨fun e => ?_⟩
    have hfin := e.finrank_eq
    rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct,
      Module.finrank_tensorProduct, Module.finrank_tensorProduct,
      Module.finrank_tensorProduct] at hfin
    set dA := Module.finrank k A
    set dX := Module.finrank k X
    set dY := Module.finrank k Y
    have hXY : 0 < dX * dY := Nat.mul_pos hX hY
    have hmul : (dA * dA) * (dX * dY) = dA * (dX * dY) := by
      calc
        (dA * dA) * (dX * dY) = dA * dX * (dA * dY) := by ring
        _ = dA * (dX * dY) := hfin
    have hsq : dA * dA = dA := Nat.eq_of_mul_eq_mul_right hXY hmul
    have hlt : dA < dA * dA := by
      have : dA * 1 < dA * dA := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      simpa using this
    omega
  · intro k _ A _ _ X Y _ _ _ _
    refine ⟨TensorProduct.AlgebraTensorModule.distribBaseChange k A X Y, fun a x y => ?_⟩
    simp [TensorProduct.AlgebraTensorModule.distribBaseChange]
