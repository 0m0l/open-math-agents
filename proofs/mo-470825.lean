import OMAStatements.S_mo_470825
import Mathlib
-- Credit: @pankajarm

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_470825.main := by
  intro p hp
  have := Fact.mk hp
  refine ⟨fun x g hg => ?_, fun h => ?_⟩
  · rw [ZMod.pow_card] at hg
    rw [hg, one_mul]
  · have hr : (AdjoinRoot.root (X ^ p - 1 : (ZMod p)[X])) ^ p = 1 := by
      have := AdjoinRoot.eval₂_root (X ^ p - 1 : (ZMod p)[X])
      simp [eval₂_sub] at this
      exact sub_eq_zero.mp this
    have := h _ hr
    rw [map_one, mul_one] at this
    rw [← AdjoinRoot.mk_X, ← map_one (AdjoinRoot.mk (X ^ p - 1 : (ZMod p)[X])),
      AdjoinRoot.mk_eq_mk] at this
    have hne : (X - 1 : (ZMod p)[X]) ≠ 0 := X_sub_C_ne_zero 1
    have hd := natDegree_le_of_dvd this hne
    rw [← C_1, natDegree_X_sub_C, natDegree_sub_C, natDegree_X_pow] at hd
    exact absurd hd (by have := hp.two_le; omega)
