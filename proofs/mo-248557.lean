import OMAStatements.S_mo_248557
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248557.main := by
  intro X _ p q a b ha hb
  refine ⟨fun x y => ?_, ?_⟩
  · have t : dist p q ≤ dist x p + dist x y + dist y q := by
      have := dist_triangle4 p x y q; rw [dist_comm p x] at this; linarith
    have m1 := min_le_left a b; have m2 := min_le_right a b
    have hm : 0 ≤ min a b := le_min ha hb
    nlinarith [dist_nonneg (x:=x) (y:=y), dist_nonneg (x:=x) (y:=p), dist_nonneg (x:=y) (y:=q), dist_nonneg (x:=p) (y:=q)]
  · rcases le_total a b with h | h
    · exact ⟨p, q, by simp [min_eq_left h]⟩
    · exact ⟨p, p, by simp [min_eq_right h]⟩
