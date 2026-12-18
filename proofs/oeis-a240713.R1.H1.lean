import OMAReductions.R_oeis_a240713_R1
-- Step oeis-a240713.R1.H1: hypothesis H1 of reduction oeis-a240713.R1
-- Credit: @muhuuh

/-!
A finite check: for each `n ≤ 300` outside the listed exceptions, two explicit Goldbach pairs
of `2n` whose smaller parts differ by 6 or 12 (by `norm_num`).
-/
-- Primality is certified by trial division up to the square root; the witnesses come from a kernel-checked search.

def Q (p : ℕ) : Prop := 1 < p ∧ p < 1000 ∧ ∀ d < 32, 1 < d → d * d ≤ p → p % d ≠ 0

instance : DecidablePred Q := fun p =>
  inferInstanceAs (Decidable (1 < p ∧ p < 1000 ∧ ∀ d < 32, 1 < d → d * d ≤ p → p % d ≠ 0))

lemma P {p : ℕ} (h : Q p) : p.Prime := by
  obtain ⟨h1, h2, h3⟩ := h
  by_contra hn
  have := Nat.minFac_sq_le_self (by omega) hn
  have := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  exact h3 _ (by nlinarith) this (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

def G (m p : ℕ) : Prop := Q p ∧ Q (m - p) ∧ p ≤ m - p

instance (m : ℕ) : DecidablePred (G m) := fun p =>
  inferInstanceAs (Decidable (Q p ∧ Q (m - p) ∧ p ≤ m - p))

lemma GP {m p : ℕ} (h : G m p) : OMA.S_oeis_a240713.IsGoldbachPair m p (m - p) := by
  unfold OMA.S_oeis_a240713.IsGoldbachPair; exact ⟨P h.1, P h.2.1, h.2.2, by have := h.2.2; omega⟩

theorem OMA.solution : OMA.R_oeis_a240713_R1.H1 := by
  have h : ∀ n < 301, 1 ≤ n → n ∉ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 34, 76, 229] →
      ∃ p < 2 * n, G (2 * n) p ∧ (G (2 * n) (p + 6) ∨ G (2 * n) (p + 12)) := by
    decide +kernel
  intro n h1 hex hn
  obtain ⟨p, hp, a, b | b⟩ := h n (by omega) h1 (by simpa using hex)
  · exact ⟨_, _, _, _, GP a, GP b, .inl (by simp)⟩
  · exact ⟨_, _, _, _, GP a, GP b, .inr (by simp)⟩
