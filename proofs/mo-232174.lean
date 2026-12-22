import OMAStatements.S_mo_232174
open OMA.S_mo_232174

-- Kernel decide for the finite claims (small i included); one simp plus omega, with choose of too large i rewritten to 0, does the rest.
theorem OMA.solution : type_of% @OMA.S_mo_232174.main := by
  refine ⟨⟨fun x y h => ?_, fun p => ⟨(2*p.1+p.2, p.1+p.2), ?_⟩⟩, fun v => ?_, ?_, ?_, ?_, ?_, fun j i => if hi : i < 4 then ?_ else ?_, fun i hi => ?_⟩ <;> first | ((try revert j i hi); decide +kernel) | simp (disch := omega) [coord, pairing, Prod.ext_iff, dualCoeff, roots, pos, Nat.choose_eq_zero_of_lt] at * <;> omega
