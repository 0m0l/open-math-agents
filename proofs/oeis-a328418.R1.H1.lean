import OMAReductions.R_oeis_a328418_R1

-- Step oeis-a328418.R1.H1
/-! Dirichlet: there is a prime p ≡ −1 (mod 2g); then p + 1 = 2g·x with x > 0 and p = 2gx − 1. -/

theorem OMA.solution : OMA.R_oeis_a328418_R1.H1 := by
  intro g hg
  have : NeZero (2 * g) := ⟨by omega⟩
  obtain ⟨p, -, hp, hpm⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 2 * g) (a := -1) isUnit_one.neg 0
  have hd : 2 * g ∣ p + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hpm]; ring
  obtain ⟨x, hx⟩ := hd
  refine ⟨x, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos x with h | h
    · subst h; omega
    · exact h
  · rw [← mul_assoc, ← hx]; simpa using hp
