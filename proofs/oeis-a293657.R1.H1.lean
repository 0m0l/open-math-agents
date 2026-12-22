import OMAReductions.R_oeis_a293657_R1

-- Step oeis-a293657.R1.H1: hypothesis H1 of reduction oeis-a293657.R1
-- 1013 has base-4 digits 33311; all five rotations are prime, and the digits differ.

open OMA.S_oeis_a293657 in
theorem OMA.solution : OMA.R_oeis_a293657_R1.H1 := by
  show 1013 ∈ {n : ℕ | IsCircularPrime n ∧ ¬ HasEqualDigits n}
  have hd : Nat.digits 4 1013 = [1, 1, 3, 3, 3] := by norm_num
  refine ⟨?_, ?_⟩
  · intro k
    rw [hd, ← List.rotate_mod]
    have hk : k % List.length [1, 1, 3, 3, 3] < 5 := Nat.mod_lt _ (by norm_num)
    generalize k % List.length [1, 1, 3, 3, 3] = j at hk
    revert j
    decide +kernel
  · unfold HasEqualDigits
    rw [hd]
    decide
