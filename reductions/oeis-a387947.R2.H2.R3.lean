import OMAReductions.R_oeis_a387947_R2

-- Reduction oeis-a387947.R2.H2.R3 of step oeis-a387947.R2.H2
-- Credit: @green-notes
-- For even n = 2*m > 100, factoring out the factor of 2 splits H2 by the arithmetic
-- structure of the half m > 50 into three independent branches:
--   H1: m is prime (n = 2*p): distinct-prime Goldbach representation for 2*p + 2.
--   H2: m is even (4 | n): taking d = 2, e = m uses parity of odd primes (2 | r - s)
--       automatically, leaving only m | r + s - 2 with odd primes 2 < s < r <= 2*m.
--   H3: m is odd composite: writing m = a*b with 1 < a, 1 < b and setting d = 2*a,
--       e = b lifts a | r - s to 2*a | r - s via coprimality of 2 and the odd factor a.

namespace OMA.R_oeis_a387947_R2_H2_R3

private lemma two_dvd_sub_of_odd_primes {r s : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hs2 : 2 < s) (hsr : s < r) : 2 ∣ r - s := by
  have hro : Odd r := hr.odd_of_ne_two (by omega)
  have hso : Odd s := hs.odd_of_ne_two (by omega)
  rcases hro with ⟨kr, rfl⟩
  rcases hso with ⟨ks, rfl⟩
  refine ⟨kr - ks, ?_⟩
  omega

private lemma coprime_two_of_odd_mul_left {m a b : ℕ}
    (hm : Odd m) (heq : m = a * b) : Nat.Coprime 2 a := by
  rw [Nat.prime_two.coprime_iff_not_dvd]
  intro h2a
  have h2m : 2 ∣ m := by
    rw [heq]
    exact dvd_mul_of_dvd_left h2a b
  rcases hm with ⟨k, hk⟩
  rcases h2m with ⟨j, hj⟩
  omega

/-- Prime half case (n = 2*p with p > 50 prime): distinct-prime Goldbach representation
for 2*p + 2. -/
def H1 : Prop :=
  ∀ p : ℕ, 50 < p → p.Prime →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2

/-- Doubly-even case (n = 2*m with m > 50 even): odd primes 2 < s < r <= 2*m
satisfying m | r + s - 2. -/
def H2 : Prop :=
  ∀ m : ℕ, 50 < m → Even m →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ m ∣ r + s - 2

/-- Odd composite half case (n = 2*m with m > 50 odd composite): nontrivial factorization
m = a*b and odd primes 2 < s < r <= 2*m with a | r - s and b | r + s - 2. -/
def H3 : Prop :=
  ∀ m : ℕ, 50 < m → Odd m → ¬ m.Prime →
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a387947_R2.H2 := by
  intro h1 h2 h3 n hn hneven hno
  rcases hneven with ⟨m, hm⟩
  have hnm : n = 2 * m := by omega
  have hm50 : 50 < m := by omega
  rcases Nat.even_or_odd m with hmeven | hmodd
  · obtain ⟨r, s, hr, hs, hs2, hsr, hrle, hmdvd⟩ := h2 m hm50 hmeven
    refine ⟨2, m, r, s, by omega, by omega, hnm, hr, hs, hs2, hsr, ?_, ?_, hmdvd⟩
    · omega
    · exact two_dvd_sub_of_odd_primes hr hs hs2 hsr
  · by_cases hmp : m.Prime
    · exfalso
      apply hno
      obtain ⟨r, s, hr, hs, hsr, hsum⟩ := h1 m hm50 hmp
      exact ⟨r, s, hr, hs, hsr, by omega⟩
    · obtain ⟨a, b, r, s, ha1, hb1, hmab, hr, hs, hs2, hsr, hrle, hadvd, hbdvd⟩ :=
        h3 m hm50 hmodd hmp
      have h2dvd : 2 ∣ r - s := two_dvd_sub_of_odd_primes hr hs hs2 hsr
      have hcop : Nat.Coprime 2 a := coprime_two_of_odd_mul_left hmodd hmab
      have h2advd : 2 * a ∣ r - s := hcop.mul_dvd_of_dvd_of_dvd h2dvd hadvd
      refine ⟨2 * a, b, r, s, by omega, hb1, ?_, hr, hs, hs2, hsr, ?_, h2advd, hbdvd⟩
      · rw [hnm, hmab, Nat.mul_assoc]
      · omega

end OMA.R_oeis_a387947_R2_H2_R3
