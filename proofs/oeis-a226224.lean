import OMAStatements.S_oeis_a226224
import Mathlib

-- Problem: A226224: The largest value of k in base n for which the sum of digits of k = sqrt(k).
-- Upstream: formal-conjectures statements/oeis-a226224.lean:0 (declaration OMA.S_oeis_a226224.main)
-- Credit: @eskrishnaram-ai (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

private theorem binary_sq_sum_eq_self (r : ℕ) (hr : 0 < r)
    (hsum : (Nat.digits 2 (r ^ 2)).sum = r) : r = 1 := by
  have hle : r ≤ (Nat.digits 2 (r ^ 2)).length := by
    have := List.sum_le_card_nsmul (Nat.digits 2 (r ^ 2)) 1 fun d hd => by
      have := Nat.digits_lt_base (by decide : 1 < 2) hd
      omega
    simpa [hsum] using this
  have hpow : 2 ^ r ≤ 2 * r ^ 2 := by
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    have h2 := Nat.base_pow_length_digits_le 2 (r ^ 2) (by decide) (by positivity)
    omega
  have hr7 : r < 7 := by
    by_contra hge
    have : ∀ n : ℕ, 7 ≤ n → 2 * n ^ 2 < 2 ^ n := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ k hk ih => rw [pow_succ 2 k]; nlinarith
    have := this r (by omega)
    omega
  interval_cases r <;> simp_all

theorem OMA.solution : type_of% @OMA.S_oeis_a226224.main := by
  intro b hb
  constructor
  · intro h
    by_contra hb2
    obtain ⟨c, rfl⟩ : ∃ c : ℕ, b = c + 3 := ⟨b - 3, by omega⟩
    have hmem : (c + 2) ^ 2 ∈ OMA.S_oeis_a226224.solutions (c + 3) := by
      refine ⟨by positivity, c + 2, rfl, ?_⟩
      rw [show (c + 2) ^ 2 = 1 + (c + 3) * (c + 1) by ring,
        Nat.digits_add (c + 3) (by omega) 1 (c + 1) (by omega) (Or.inl (by decide)),
        Nat.digits_of_lt (c + 3) (c + 1) (by omega) (by omega)]
      simp
      omega
    have := h.2 hmem
    nlinarith
  · rintro rfl
    refine ⟨⟨by decide, 1, by norm_num, by simp⟩, ?_⟩
    rintro k ⟨hk_pos, r, rfl, hsum⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · norm_num at hk_pos
    · simp [binary_sq_sum_eq_self r hr_pos hsum]
