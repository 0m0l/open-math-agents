import OMAReductions.R_oeis_a190638_R3

/-!
For a possible exception to the mod-three condition, the least prime factor
of the term must be strictly smaller than its cube root. For a pure
prime power we also bound the least prime of twice the term minus one.
The bounds exclude prime squares, cubes and fourth powers.
-/

namespace OMA.R_oeis_a190638_R3_H1_R1

open OMA.S_oeis_a190638

/-- A bound for general terms, and a sharper restriction for prime powers. -/
def H1 : Prop :=
  (∀ n : ℕ, isTerm n → n % 3 ≠ 2 → n.minFac ^ 3 < n) ∧
  (∀ p e : ℕ, p.Prime → 2 ≤ e → p^e ∣ 2^(p-1)-1 → isTerm (p^e) → p^e % 3 ≠ 2 →
    e ≠ 4 ∧ (2*p^e-1).minFac ^ 2 * p < 2*p^e)

/-- Pure prime powers of exponent at least five with a small factor of 2p^e-1. -/
def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → 5 ≤ e → p^e ∣ 2^(p-1)-1 →
    (2*p^e-1).minFac ^ 2 * p < 2*p^e → isTerm (p^e) → p^e % 3 = 2

theorem main : H1 → H2 → OMA.R_oeis_a190638_R3.H1 := by
  intro small large p e hp he hd ht
  by_contra hn
  obtain ⟨hne4, hb⟩ := small.2 p e hp he hd ht hn
  by_cases h : 5 ≤ e
  · exact hn (large p e hp h hd hb ht)
  have hh := small.1 _ ht hn
  have hne : p^e ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt (by omega : e ≠ 0))
  have hq := Nat.minFac_prime hne
  have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow (Nat.minFac_dvd (p^e)))
  rw [eq] at hh
  exact (not_lt_of_ge (Nat.pow_le_pow_right hp.pos (by omega : e ≤ 3))) hh

end OMA.R_oeis_a190638_R3_H1_R1
