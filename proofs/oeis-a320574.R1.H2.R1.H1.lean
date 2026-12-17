import OMAReductions.R_oeis_a320574_R1_H2_R1
import Mathlib
-- Credit: @Oceanswave
open OMA.S_oeis_a320574


-- A three-cycle on the four-board and an adjacent transposition on the
-- five-board both beat every placement fixed by the half-turn.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private lemma four : ∀ σ : Equiv.Perm (Fin 4), Fin.revPerm * σ * Fin.revPerm = σ →
    numD 4 σ < numD 4 (Equiv.swap 0 1 * Equiv.swap 1 2) := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private lemma five : ∀ σ : Equiv.Perm (Fin 5), Fin.revPerm * σ * Fin.revPerm = σ →
    numD 5 σ < numD 5 (Equiv.swap 0 1) := by decide

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1.H1 := by
  intro n hn hn' σ hs
  interval_cases n
  · exact ⟨_,four σ hs⟩
  · exact ⟨_,five σ hs⟩
