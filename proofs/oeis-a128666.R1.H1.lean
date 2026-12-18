import OMAReductions.R_oeis_a128666_R1
import Mathlib

-- Step oeis-a128666.R1.H1: hypothesis H1 of reduction oeis-a128666.R1

/-!
Finite range `n ≤ 7`, with the generalized Wilson primes `5, 2, 7, 10429, 5, 11, 17` for
`n = 1, ..., 7`. Primality is shown by `norm_num`, and the divisibility of
`(n - 1)! (p - n)! - (-1) ^ n` by `p ^ 2` is evaluated by the kernel.
-/

open OMA.S_oeis_a128666 in
theorem OMA.solution : OMA.R_oeis_a128666_R1.H1 := by
  unfold OMA.R_oeis_a128666_R1.H1
  intro n h1 h7
  interval_cases n
  · exact ⟨5, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨7, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨10429, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨5, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨11, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨17, by norm_num, by norm_num, by decide +kernel⟩
