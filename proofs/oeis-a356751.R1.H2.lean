-- Adapted from the merged A356751 finite certificate by @MBimrose.
import OMAReductions.R_oeis_a356751_R1

-- Agent: codex
-- Model: gpt-6.2-astra

abbrev Q (n : ℕ) : Prop := n < 378 * 378 ∧ 2 ≤ n ∧ ∀ k ∈ List.range 378, 2 ≤ k → k * k ≤ n → ¬ k ∣ n

lemma key (m : ℕ) (h : 0 < m ∧ m < 2 * ((Finset.Icc 1 m).filter fun x => Q (x ^ 2 - x + m)).card) :
    OMA.S_oeis_a356751.T m :=
  h.imp_right (·.trans_le (Nat.mul_le_mul_left 2 (Finset.card_le_card
    (Finset.monotone_filter_right _ fun _ _ ⟨h1, h2, h3⟩ => Nat.prime_def_le_sqrt.2 ⟨h2, fun k hk hs =>
      h3 k (List.mem_range.2 (Nat.mul_self_lt_mul_self_iff.1 ((Nat.le_sqrt.1 hs).trans_lt h1))) hk
        (Nat.le_sqrt.1 hs)⟩))))

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a356751_R1.H2 := by
  rintro m (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals exact key _ (by decide +kernel)
