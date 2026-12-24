import OMAStatements.S_oeis_a389536
import Mathlib
open OMA.S_oeis_a389536

-- St: mod 4 only the last summand of the recursion survives; R: strong induction over n = 2m or 2m+1, stated in the shape of main.
theorem St (n : ℕ) (hn : 0 < n) : b n % 4 = term b n (n / 2) % 4 := by
  cases n with
  | zero => omega
  | succ n =>
  rw [b.eq_2, List.sum_range_succ]
  refine ((Nat.modEq_zero_iff_dvd.2 (List.dvd_sum fun x hx => ?_)).add_right _).trans ?_
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact Dvd.dvd.mul_left (pow_dvd_pow 2 (by simp at hk; omega : 2 ≤ n + 1 - 2 * k)) _
  · rw [zero_add, term, term, dif_pos (Nat.div_lt_self n.succ_pos one_lt_two)]

theorem R (n : ℕ) : 0 < n → (∃ k, n = 2 ^ k) ∧ b n % 4 = 2 ∨ (¬∃ k, n = 2 ^ k) ∧ b n % 4 = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  have := St n hn
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · simp [term] at this
    rw [this, show (∃ k, 2 * m = 2 ^ k) ↔ ∃ k, m = 2 ^ k from ⟨fun ⟨k, h⟩ => ⟨k - 1, by cases k <;> simp [pow_succ] at h ⊢; omega⟩, fun ⟨k, h⟩ => ⟨k + 1, by rw [pow_succ]; omega⟩⟩]
    exact ih m (by omega) (by omega)
  · simp [term, show (2 * m + 1) / 2 = m by omega] at this
    rcases m.eq_zero_or_pos with rfl | hm
    · exact .inl ⟨⟨0, rfl⟩, by simpa [b.eq_1] using this⟩
    · refine .inr ⟨fun ⟨k, h⟩ => by cases k <;> simp [pow_succ] at h <;> omega, ?_⟩
      obtain ⟨c, hc⟩ : 2 ∣ b m := by rcases ih m (by omega) hm with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
      rw [this, hc]; ring_nf; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a389536.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  simpa [a] using R (m + 1) (by omega)
