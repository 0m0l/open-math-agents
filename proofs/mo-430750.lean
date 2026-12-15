import OMAStatements.S_mo_430750
import Mathlib

-- Credit: @Oceanswave

open OMA.S_mo_430750

theorem OMA.solution : type_of% @OMA.S_mo_430750.main := by
  constructor
  · rintro W X Y _ _ f g h ⟨_, A, B, hA, _, hqe⟩ ⟨C, hC⟩
    refine ⟨A * C + B, fun w => ?_⟩
    have h1 : dist (f w) (g w) ≤ A * dist (h (f w)) (h (g w)) + B := hqe (f w) (g w)
    have h2 : dist (h (f w)) (h (g w)) ≤ C := hC w
    nlinarith
  · refine ⟨id, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨1, 0, le_rfl, le_rfl, fun x y => by simp⟩
    · exact ⟨1, 0, le_rfl, le_rfl, fun x y => by simp⟩
    · exact ⟨1, 0, le_rfl, le_rfl, fun x y => by simp⟩
    · exact ⟨0, fun _ => by simp⟩
    · rintro ⟨C, hC⟩
      have h := hC (max C 0 + 1)
      rw [id_eq, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [le_max_right C 0])] at h
      linarith [le_max_left C 0]
