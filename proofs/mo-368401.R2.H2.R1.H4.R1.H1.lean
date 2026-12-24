import OMAReductions.R_mo_368401_R2_H2_R1_H4_R1

open OMA.S_mo_368401

theorem OMA.solution : OMA.R_mo_368401_R2_H2_R1_H4_R1.H1 := by
  let x : Fin 6 → ℚ := ![3/2, -5/7, 1/11, 2/5, -7, -3/11]
  let s : Fin 6 → ℚ := ![1, 4/7, 4/11, 62/185, 124/37, 124/407]
  refine ⟨x, fun i => -x i, fun i => (197505/212381) * s i, s, ?_, ?_⟩
  · dsimp only [x]
    decide +kernel
  · dsimp only [x, s]
    decide +kernel
