import OMAStatements.S_oeis_a103152

-- Source: https://oeis.org/A103152
-- D. S. McNeil's counterexample, formalized in PR #33141 by @Genbox.
-- Check just the odd multiples of three that could be the minimum.
open OMA.S_oeis_a103152

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a103152.main) := by
  intro h
  let S := {m : ℕ | Odd m ∧ representations m = 23}
  have hw : 725 ∈ S := by
    change Odd 725 ∧ representations 725 = 23
    simp only [representations,Nat.prime_def_minFac,Nat.odd_iff]
    decide +kernel
  have := Nat.sInf_le hw
  obtain ⟨⟨k,e⟩,c⟩ := Nat.sInf_mem (s:=S) ⟨_,hw⟩
  have hd : 3 ∣ sInf S := h 23 (by decide) (by decide) (by decide) (by decide)
  have cut : ∀ j < 121, representations (6*j+3) ≠ 23 := by
    simp only [representations,Nat.prime_def_minFac,Nat.odd_iff]
    decide +kernel
  exact cut (sInf S/6) (by omega) (by rwa [show 6*(sInf S/6)+3=sInf S by omega])
