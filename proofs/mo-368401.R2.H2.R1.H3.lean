import OMAReductions.R_mo_368401_R2_H2_R1

open OMA.S_mo_368401

theorem OMA.solution : OMA.R_mo_368401_R2_H2_R1.H3 := by
  let x : Fin 5 → ℚ := ![0, -1/72, -1/48, 1/46, 1/70]
  let y : Fin 5 → ℚ := ![-1/308, -1/58, -1, 1/56, 1/306]
  let r : Fin 5 → ℚ := ![1, -7/3, -65/24, 65/23, 12/5]
  let s : Fin 5 → ℚ := ![531/236390, 8/8265, 3337/17499, -2/1995, -59/26095]
  refine ⟨x, y, r, s, ?_, ?_⟩
  · dsimp only [x, y]
    decide +kernel
  · dsimp only [x, y, r, s]
    decide +kernel
