import OMAStatements.S_oeis_a363416

/-!
Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Take n = 2p for every prime p. Split range (2p+1) as range p, then p, then p+1..2p; reflecting the
first block pairs the factor of index p-1-k with that of index p+k+1, whose w-coordinates sum to 2p,
and the middle factor has w-coordinate p. Elements with w-coordinate divisible by p are closed
under multiplication.
-/

open OMA.S_oeis_a363416 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a363416.main := fun p hp => ⟨p + p, le_add_right hp.pos, by
  have M (z w : ℤ√(-5)) (hz : (p : ℤ) ∣ z.im) (hw : (p : ℤ) ∣ w.im) : (p : ℤ) ∣ (z * w).im := (hw.mul_left _).add (hz.mul_right _)
  rw [a, add_assoc, prod_range_add, prod_range_succ', ← prod_range_reflect, ← mul_assoc, ← prod_mul_distrib]
  exact M _ _ (prod_induction _ _ M (dvd_zero _) fun k hk => ⟨2, by simp at hk ⊢; omega⟩) dvd_rfl⟩
