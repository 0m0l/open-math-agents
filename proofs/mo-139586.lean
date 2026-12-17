import OMAStatements.S_mo_139586
open OMA.S_mo_139586 Matrix Complex

-- Unfold everything with simp, then grind does the polynomial and field algebra (with I^2 = -1 for the matrix part).
theorem OMA.solution : type_of% @OMA.S_mo_139586.main := by
  refine ⟨?_, ?_, ?_, ?_, !![1, I, I; 1, -I, I; 0, 0, -I], ?_⟩ <;>
    simp [singular, F, f, S, T, det_fin_three, mulVec, dotProduct, Fin.sum_univ_succ] <;> grind [I_sq]
