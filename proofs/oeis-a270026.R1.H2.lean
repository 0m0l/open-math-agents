import OMAReductions.R_oeis_a270026_R1
import Mathlib

open OMA.S_oeis_a270026 in
theorem OMA.solution : OMA.R_oeis_a270026_R1.H2 := by
  unfold OMA.R_oeis_a270026_R1.H2 a
  have h : ∃ b : ℕ, 2 ≤ b ∧ 0 ∈ Nat.digits b 7 := ⟨7, by norm_num, by norm_num⟩
  rw [dif_pos h, Nat.find_eq_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  intro b hb ⟨h2, h0⟩
  interval_cases b <;> norm_num at h0
