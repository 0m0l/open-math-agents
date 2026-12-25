import OMAReductions.R_oeis_a014092_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a014092

private def leftPrime : List ℕ := [11,13,3,5,7,3,5,3,5,7,3,5,7,19,3,5,3,5,7,13,3,5,3,5,7,13,11,13,19,3,5,3,5,7,3,3,5,3,5,7,3,3,5,7,3,5,7,17,11,3,5,7,19,11,13,31,17,19,31,3,5,7,3,5,3,3,5,7,11,11,13,17,17,19,23,23,31,3,5,3,3,5,7,11,11,3,5,7,19,11,13,3,3,5,7,11,11,3,5,7,19,3,5,7,3,5,7,3,5,7,3,5,7,47,11,13,41,17,19,3,5,7,3,5,3,3,5,7,11,11,13,3,5,7,23,11,3,5,7,19,11,13,3,5,7,31,3,5,7,17]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem certified : ∀ i : Fin 150, let a := leftPrime[i.val]?.getD 0; let b := 1542 + 2*i.val - a
    (2 ≤ a ∧ a.minFac = a) ∧ (2 ≤ b ∧ b.minFac = b) ∧ a+b = 1542 + 2*i.val := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a014092_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi h
  by_cases he : n % 2 = 0
  · let i : Fin 150 := ⟨(n-1542)/2,by omega⟩
    have hi : n = 1542 + 2*i.val := by dsimp [i]; omega
    obtain ⟨ha,hb,hs⟩ := certified i
    exact (h _ _ (Nat.prime_def_minFac.mpr ha) (Nat.prime_def_minFac.mpr hb) (hs.trans hi.symm)).elim
  · exact ⟨n/2,by omega⟩
