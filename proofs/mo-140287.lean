import OMAStatements.S_mo_140287
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_140287.main := by
  intro h hc hd h0 x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have := hc.slope_lt_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ 0) hlt hd
    rw [slope_def_field, h0] at this
    have hx' : (0:ℝ) - x > 0 := by linarith
    rw [div_lt_iff₀ hx'] at this
    linarith
  · have := hc.lt_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ x) hgt hd
    rw [slope_def_field, h0] at this
    have hx' : x - 0 > 0 := by linarith
    rw [lt_div_iff₀ hx'] at this
    linarith
