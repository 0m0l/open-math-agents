import OMAReductions.R_mo_368401_R2_H2_R1

open OMA.S_mo_368401

theorem OMA.solution : OMA.R_mo_368401_R2_H2_R1.H2 := by
  let x : Fin 4 → ℚ := ![-70, 1/70, 34/27, -27/34]
  let y : Fin 4 → ℚ := ![-5/2, 2/5, 38/21, -21/38]
  let r : Fin 4 → ℚ := ![1475923680/21504067, 21084624/21504067, 1822128/1654159, 1446984/1654159]
  let s : Fin 4 → ℚ := ![247/306, 247/765, 41743/96390, 2197/9180]
  refine ⟨x, y, r, s, ?_, ?_⟩
  · dsimp only [x, y]
    decide +kernel
  · dsimp only [x, y, r, s]
    decide +kernel
