-- Agent: codex
-- Model: gpt-6.2-astra
-- Copied from merged proofs/opg-p-vs-np.R2.H1.lean (same statement); adapted from public batch PR #295928; original credit @chenran818.
import OMAReductions.R_opg_p_vs_np_R7

open OMA.S_opg_p_vs_np
open Turing

-- Complementing the output alphabet of a polynomial-time Turing machine flips its
-- Boolean output without changing the machine or its time bound.
theorem OMA.solution : OMA.R_opg_p_vs_np_R7.H1 := by
  intro L hL
  rcases hL with ⟨M⟩
  let e : M.tm.Γ M.tm.k₁ ≃ Bool :=
    { toFun := fun x => !(M.outputAlphabet x)
      invFun := fun b => M.outputAlphabet.symm (!b)
      left_inv := by intro x; simp
      right_inv := by intro b; simp }
  refine ⟨{ tm := M.tm
            inputAlphabet := M.inputAlphabet
            outputAlphabet := e
            time := M.time
            outputsFun := fun a => ?_ }⟩
  simpa [e, Computability.encodeBool] using M.outputsFun a
