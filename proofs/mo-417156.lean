import OMAStatements.S_mo_417156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_417156.main := by
  intro x y t dx dy hx hy hpos
  intro r dr
  have hq : HasDerivAt (fun s => x s ^ 2 + y s ^ 2) (2 * x t * dx + 2 * y t * dy) t :=
    ((hx.pow 2).add (hy.pow 2)).congr_deriv (by norm_num)
  have hs : HasDerivAt (fun s => √(x s ^ 2 + y s ^ 2))
      ((2 * x t * dx + 2 * y t * dy) / (2 * √(x t ^ 2 + y t ^ 2))) t := hq.sqrt hpos.ne'
  have hr : √(x t ^ 2 + y t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨hx.div hs hr, hy.div hs hr, ?_⟩
  show (x t / √(x t ^ 2 + y t ^ 2)) ^ 2 + (y t / √(x t ^ 2 + y t ^ 2)) ^ 2 = 1
  rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le]
  exact div_self hpos.ne'
