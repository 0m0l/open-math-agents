import OMAReductions.R_oeis_a269329_R1
-- Step oeis-a269329.R1.H1: hypothesis H1 of reduction oeis-a269329.R1
-- Credit: @muhuuh

/-!
A finite check: for each `6 < n ≤ 300` explicit distinct primes with `n = p + q` (even `n`)
or `n = 2p + q` (odd `n`); the other parity case is vacuous.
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

theorem OMA.solution : OMA.R_oeis_a269329_R1.H1 := by
  have h : ∀ n < 301, n % 2 = 0 → 6 < n → ∃ p < n, Q p ∧ Q (n - p) ∧ p ≠ n - p := by decide +kernel
  have g : ∀ n < 301, n % 2 = 1 → 6 < n → ∃ p < n, Q p ∧ Q (n - 2 * p) ∧ p ≠ n - 2 * p := by
    decide +kernel
  intro n hn h6
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · obtain ⟨p, hp, h1, h2, h3⟩ := h n (by omega) (Nat.even_iff.1 he) h6
    exact ⟨p, n - p, P h1, P h2, h3, by omega⟩
  · obtain ⟨p, hp, h1, h2, h3⟩ := g n (by omega) (Nat.odd_iff.1 ho) h6
    exact ⟨p, n - 2 * p, P h1, P h2, h3, by have := h2.1; omega⟩
