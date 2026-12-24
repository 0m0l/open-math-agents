import OMAStatements.S_mo_438685
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open OMA.S_mo_438685

theorem OMA.solution : type_of% @OMA.S_mo_438685.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q ux vx uy vy l m a b d hp hq hd hu hv hn
    by_contra h
    have hl : p*l*(ux*vy-uy*vx) = 0 := by linear_combination vy*hu - uy*hv
    have hm : q*m*(ux*vy-uy*vx) = 0 := by linear_combination ux*hv - vx*hu
    have z := (mul_eq_zero.mp ((mul_eq_zero.mp hl).resolve_right h)).resolve_left hp
    have w := (mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right h)).resolve_left hq
    rw [z,w] at hn
    linarith
  · intro l m lx ly my a b c d cx cy dy ay byy ha hb hd he hf hn hd' hy
    have x : d*lx = c*cx*l - cy*m := by
      linear_combination he - c*hf + lx*hd'
    have y : d*my = c*cy*m - cx*l := by
      linear_combination hf - c*he + my*hd'
    refine ⟨(eq_div_iff hb).mpr (by linear_combination hn), ?_, ?_⟩
    · unfold P Q
      field_simp
      linear_combination b*x - cy*hn
    · unfold R S
      field_simp
      linear_combination d*b*hy - b*b*y - (d*byy + b*c*cy)*hn
  · intro l lx ly p q r s py qy rx sx hx hy he
    rw [hx,hy] at he
    constructor
    · intro h
      rw [h] at he
      linarith
    · intro h
      apply (eq_div_iff (sub_ne_zero.mpr h)).mpr
      linear_combination he
