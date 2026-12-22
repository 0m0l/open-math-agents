import OMAStatements.S_mo_417156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_417156.main := by
  intro x y t dx dy hx hy hp
  dsimp only
  have hsum : HasDerivAt (fun s => (x s)^2 + (y s)^2) (2*x t*dx + 2*y t*dy) t := by
    have h := (hx.pow 2).add (hy.pow 2)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
    exact h
  have hr := hsum.sqrt (ne_of_gt hp)
  have hn := (Real.sqrt_pos.2 hp).ne'
  refine ⟨?_, ?_, ?_⟩
  · exact hx.div hr hn
  · exact hy.div hr hn
  · rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hp.le, div_self hp.ne']
