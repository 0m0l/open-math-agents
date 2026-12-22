import OMAReductions.R_Green14_W_3_16_R2_H1_R1

-- Step Green14.W_3_16.R2.H1.R1.H1: hypothesis H1 of reduction Green14.W_3_16.R2.H1.R1.
-- An explicit reflection-symmetric 2-coloring of {0, ..., 230} (found with a SAT solver): the
-- `true` positions contain no 3-term progression and the `false` positions no 16-term one,
-- checked by the kernel.

def OMA.G14W316H1b.col (i : Nat) : Bool :=
  (105415954105051622863246535537913902584431136677165610424602738688 : Nat).testBit i

open OMA.G14W316H1b in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H1_R1.H1 := by
  refine ⟨col, by decide +kernel, fun b a d hd h => ?_⟩
  exact (by decide +kernel : ∀ b : Bool, ∀ a < 231, ∀ d < 231, 0 < d →
    a + ((if b then 16 else 3) - 1) * d < 231 → ∃ t < (if b then 16 else 3), col (a + t * d) = b)
    b a (by omega) d (by cases b <;> simp at h <;> omega) hd h
