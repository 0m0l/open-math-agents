import OMAReductions.R_oeis_a096469_R1
import Mathlib

set_option maxRecDepth 1000000 in
theorem OMA.solution : OMA.R_oeis_a096469_R1.H1 := by
  intro n h1 h3
  have e1 : OMA.S_oeis_a096469.concatPowers 1 1 = 11 := by
    simp [OMA.S_oeis_a096469.concatPowers, List.range_succ, Nat.ofDigits_cons, Nat.ofDigits_nil]
  have e2 : OMA.S_oeis_a096469.concatPowers 3 2 = 139 := by
    simp [OMA.S_oeis_a096469.concatPowers, List.range_succ, Nat.ofDigits_cons, Nat.ofDigits_nil]
  have e3 : OMA.S_oeis_a096469.concatPowers 33 3 = 133108935937 := by
    simp [OMA.S_oeis_a096469.concatPowers, List.range_succ, Nat.ofDigits_cons, Nat.ofDigits_nil]
  interval_cases n
  · exact ⟨1, le_refl _, by rw [e1]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [e2]; norm_num⟩
  · exact ⟨33, by norm_num, by rw [e3]; norm_num⟩
