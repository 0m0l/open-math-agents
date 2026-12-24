import OMAReductions.R_mo_368401_R2_H2_R1

open OMA.S_mo_368401

theorem OMA.solution : OMA.R_mo_368401_R2_H2_R1.H1 := by
  let x : Fin 3 → ℚ := ![1, 0, 1/2]
  let y : Fin 3 → ℚ := ![1/4, 3/5, 2]
  let r : Fin 3 → ℚ := ![1, 1, -1/2]
  let s : Fin 3 → ℚ := ![-3/14, 6/35, -6/7]
  refine ⟨x, y, r, s, ?_, ?_⟩
  · dsimp only [x, y]
    decide +kernel
  · dsimp only [x, y, r, s]
    decide +kernel
