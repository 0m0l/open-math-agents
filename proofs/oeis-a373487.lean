import OMAStatements.S_oeis_a373487

-- Antti Karttunen's witness from OEIS A373487, as in the merged proof (#187584).
-- Only the primes through 113 can have nonzero digits. This leaves a single
-- finite divisibility check after the cutoff.
open OMA.S_oeis_a373487 Finset

private def k : ℕ := 559469993635709872356669612125495026320977730

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373487.main) := by
  intro h
  apply (show ¬ digit 113 k ≤ 1 by decide +kernel)
  apply h k _ 113 (by decide)
  unfold a327860 primorialExp
  rw [← prod_subset (filter_subset_filter Nat.Prime (range_mono (show 114 ≤ k + 2 by decide)))]
  · decide +kernel
  · intro p hp hn
    have e : 113 ≤ p - 1 := by grind
    have b : k < primorial 113 := by decide +kernel
    simp [digit, Nat.div_eq_of_lt (b.trans_le (primorial_mono e))]
