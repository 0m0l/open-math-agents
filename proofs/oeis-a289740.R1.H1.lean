import OMAReductions.R_oeis_a289740_R1

-- Original proof by @rubencampanacho. Compute directly in the finite residue ring.
open OMA.S_oeis_a289740

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a289740_R1.H1 := by
  refine ⟨by decide, 15, ?_⟩
  have h : ∀ a b c : ZMod 31, a ^ 6 + b ^ 6 + c ^ 6 ≠ 15 := by
    decide +kernel
  rintro ⟨a, b, c, habc⟩
  exact h a b c habc
