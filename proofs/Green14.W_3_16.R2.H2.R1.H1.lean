import OMAReductions.R_Green14_W_3_16_R2_H2_R1

/-! A reflection-symmetric coloring of the interval of length 236, checked by the kernel. -/

def Green16Palindrome.color (i : Nat) : Bool :=
  (20792044773536508121720047001436160 : Nat).testBit (min i (235 - i))

set_option maxHeartbeats 0 in
open Green16Palindrome in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H2_R1.H1 := by
  refine ⟨color, by decide +kernel, fun b a d hd h => ?_⟩
  exact (by decide +kernel : ∀ b : Bool, ∀ a < 236, ∀ d < 236, 0 < d →
    a + ((if b then 16 else 3) - 1) * d < 236 → ∃ t < (if b then 16 else 3), color (a + t * d) = b)
    b a (by omega) d (by cases b <;> simp at h <;> omega) hd h
