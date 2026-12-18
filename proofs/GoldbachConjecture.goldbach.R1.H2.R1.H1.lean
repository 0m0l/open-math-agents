import OMAReductions.R_GoldbachConjecture_goldbach_R1_H2_R1

-- Proof of GoldbachConjecture.goldbach.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
Proves `GoldbachConjecture.goldbach.R1.H2.R1.H1`: lifts the half-range mod-6 wheel and
bounded Eratosthenes `√`-sieve condition on `p, 2m - p` back to primality in `goldbach.R1.H2`.
-/

private lemma P {k : ℕ} (hk : 2 ≤ k) (hc : k.Coprime 6)
    (h : ∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 ≤ k → ¬ r ∣ k) : k.Prime := by
  by_contra hn
  have hp := Nat.minFac_prime (show k ≠ 1 by omega)
  refine h _ hp (by_contra fun h5 => ?_) (Nat.minFac_sq_le_self (by omega) hn) k.minFac_dvd
  have := Nat.Coprime.coprime_dvd_left k.minFac_dvd hc
  have := hp.two_le
  interval_cases k.minFac <;> norm_num at *

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R1_H2_R1.H1 := by
  rintro hs n hn ⟨m, rfl⟩
  obtain ⟨p, h3, hm, hp | hp, hq, hps, hqs⟩ := hs m (by omega)
  all_goals refine ⟨p, 2 * m - p, Nat.prime_iff.1 ?_, Nat.prime_iff.1 (P (by omega) hq hqs), by omega⟩
  exacts [hp ▸ Nat.prime_three, P (by omega) hp hps]
