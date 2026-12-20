import OMAStatements.S_mo_77039
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_77039.main := by
  refine ⟨?_, ?_⟩
  · intro G _ h x y
    have hi : ∀ z : G, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (h z)
    calc x * y = (x * y)⁻¹ := (hi _).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev _ _
      _ = y * x := by rw [hi, hi]
  · intro A _ h
    exact ⟨AddCommGroup.zmodModule (n := 2) (fun x => by rw [two_nsmul]; exact h x)⟩
