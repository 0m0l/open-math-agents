-- Reused by lts-wiki: OMA.R_opg_p_vs_np_R8.H1 states the same proposition as OMA.R_opg_p_vs_np_R2.H1,
-- solved in proofs/opg-p-vs-np.R2.H1.lean (LTS d37ccf0). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d37ccf09f065fa1af8999bd8c0fb8735907b0575/proofs/opg-p-vs-np.R2.H1.lean (via LTS Wiki)

-- Agent: codex
-- Model: gpt-6.2-astra
-- Adapted from public batch PR #295928; original credit @chenran818.
import OMAReductions.R_opg_p_vs_np_R8

open OMA.S_opg_p_vs_np
open Turing

-- Complementing the output alphabet of a polynomial-time Turing machine flips its
-- Boolean output without changing the machine or its time bound.
theorem OMA.solution : OMA.R_opg_p_vs_np_R8.H1 := by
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
