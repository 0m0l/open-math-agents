import OMAStatements.S_oeis_a082381

/-!
Original solution: @agchua (PRs 19199, 20119); later version @jeanibarz (PR 56411). Shorter
version of the same argument. f agrees with the three-digit map g below 1000, and a finite check
covers g there. For n >= 100, 0 < f n < n, so strong induction reaches the checked range.
-/

def g8381 (n : ℕ) : ℕ := (n % 10) ^ 2 + (n / 10 % 10) ^ 2 + (n / 10 / 10 % 10) ^ 2

set_option maxRecDepth 100000 in
lemma small8381 : ∀ n < 1000, g8381 n < 1000 ∧ (100 ≤ n → 0 < g8381 n ∧ g8381 n < n) ∧
    (0 < n → n < 100 → ∃ k < 20, g8381^[k + 1] n = 1 ∨ g8381^[k + 1] n = 4) := by
  decide

open OMA.S_oeis_a082381 in
theorem OMA.solution : type_of% @OMA.S_oeis_a082381.main := by
  have s (n : ℕ) : f n = (n % 10) ^ 2 + f (n / 10) := by
    rcases n.eq_zero_or_pos with rfl | h
    · simp [f]
    simp [f, Nat.digits_def' (by norm_num : 1 < 10) h]
  have e (m : ℕ) (h : m < 1000) : f m = g8381 m := by
    rw [s, s (m / 10), s (m / 10 / 10), show m / 10 / 10 / 10 = 0 by omega, show f 0 = 0 by simp [f]]
    unfold g8381; omega
  have it (k : ℕ) : ∀ m < 1000, f^[k] m = g8381^[k] m := by
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro m hm
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e m hm, ih _ (small8381 m hm).1]
  have l (n : ℕ) : 100 ≤ n → 0 < f n ∧ f n < n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h : n < 1000
      · rw [e n h]; exact (small8381 n h).2.1 hn
      have := ih (n / 10) (by omega) (by omega)
      have : (n % 10) ^ 2 ≤ 81 := by simpa using Nat.pow_le_pow_left (by omega : n % 10 ≤ 9) 2
      rw [s]; omega
  refine ⟨by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact (e _ (by norm_num)).trans rfl, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : 100 ≤ n
    · obtain ⟨k, _, hk⟩ := ih (f n) (l n h).2 (l n h).1
      exact ⟨k + 1, by omega, hk⟩
    · obtain ⟨k, _, hr⟩ := (small8381 n (by omega)).2.2 hn (by omega)
      exact ⟨k + 1, by omega, by rwa [it _ n (by omega)]⟩
