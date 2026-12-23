import OMAReductions.R_oeis_a366032_R1

-- Step oeis-a366032.R1.H1: hypothesis H1 of reduction oeis-a366032.R1
-- Credit: @circular-reference-101

open OMA.S_oeis_a366032 in
theorem OMA.solution : OMA.R_oeis_a366032_R1.H1 := by
  intro n hn ⟨k, hk, hd⟩ hG
  have hkp : k = primeAt n := by omega
  have hmem := hk.1
  rw [hkp] at hmem
  exact hmem.2.2 (hG n (by omega))
