import OMAReductions.R_oeis_a295424_R1
-- Step oeis-a295424.R1.H1: hypothesis H1 of reduction oeis-a295424.R1
-- Credit: @muhuuh

/-!
A finite check: for each even `4 < n ≤ 600` explicit primes `p + q = n` with `p` a twin prime
(partner `r`); odd values contradict the hypothesis.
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

theorem OMA.solution : OMA.R_oeis_a295424_R1.H1 := by
  have h : ∀ n < 601, n % 2 = 0 → 4 < n → ∃ p < n, Q p ∧ Q (n - p) ∧ (Q (p - 2) ∨ Q (p + 2)) := by
    decide +kernel
  intro n hn hev h4
  obtain ⟨p, hp, h1, h2, h3 | h3⟩ := h n (by omega) (Nat.even_iff.1 hev) h4
  · exact ⟨p, n - p, P h1, P h2, by omega, _, P h3, .inl (by have := h3.1; omega)⟩
  · exact ⟨p, n - p, P h1, P h2, by omega, _, P h3, .inr rfl⟩
