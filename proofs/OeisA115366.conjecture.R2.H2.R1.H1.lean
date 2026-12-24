import OMAReductions.R_OeisA115366_conjecture_R2_H2_R1

-- @green1052's positivity step under @dogaozden's R2.
-- The same denominator estimate appears in OeisA115366.conjecture.R1.H2.R1.H1
-- (file credit @eltociear, recorded solution @faddat, PR 204429).
theorem OMA.solution : OMA.R_OeisA115366_conjecture_R2_H2_R1.H1 := by
  intro k hk
  refine ⟨1, fun _ _ n hn => ?_⟩
  have h : 10 ^ 1 ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) hn
  exact lt_of_lt_of_le (by decide : 0 < Nat.primeCounting' (10 ^ 1))
    (Nat.monotone_primeCounting' h)
