import OMAStatements.S_oeis_a234567

-- Reduction oeis-a234567.R1 of A234567: Number of ways to write n = k + m with k > 0 and m > 0
-- such that p = phi(k) + phi(m)/2 + 1 and P(p-1) are both prime.
-- H1 isolates partition-primality of the six base primes covering (727, 2500].
-- H2 isolates the pure Euler-totient covering of (727, 2500] by those six primes (no partitions).
-- H3 isolates the asymptotic tail n > 2500 in simplified witness form (removing 2 | phi(m)).

namespace OMA.R_oeis_a234567_R1

lemma basePrimes_prime : ∀ p ∈ ({367, 499, 547, 659, 1087, 1297} : Finset ℕ), p.Prime := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma a_pos_of_witness {n k m p : ℕ} (hk : 0 < k) (hm : 3 ≤ m) (hkm : k + m = n)
    (hp_eq : p = Nat.totient k + Nat.totient m / 2 + 1)
    (hp : p.Prime) (hPp : (OMA.S_oeis_a234567.P (p - 1)).Prime) :
    0 < OMA.S_oeis_a234567.a n := by
  classical
  have hsub : n - k = m := by omega
  have hkn : k < n := by omega
  have heven : 2 ∣ Nat.totient (n - k) := by
    rw [hsub]
    exact (Nat.totient_even (by omega)).two_dvd
  have hgood : OMA.S_oeis_a234567.Good n k := by
    refine ⟨heven, ?_, ?_⟩
    · rw [hsub, ← hp_eq]
      exact hp
    · rw [hsub, ← hp_eq]
      exact hPp
  unfold OMA.S_oeis_a234567.a
  rw [Finset.card_pos]
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk, hkn⟩, hgood⟩⟩

/-- H1: Each of the six base primes p in {367, 499, 547, 659, 1087, 1297} has P(p - 1) prime. -/
def H1 : Prop :=
  ∀ p ∈ ({367, 499, 547, 659, 1087, 1297} : Finset ℕ), (OMA.S_oeis_a234567.P (p - 1)).Prime

/-- H2: Every integer n with 727 < n <= 2500 has a positive k with k + 3 <= n such that
phi(k) + phi(n - k) / 2 + 1 belongs to {367, 499, 547, 659, 1087, 1297}. -/
def H2 : Prop :=
  ∀ n : ℕ, 727 < n → n ≤ 2500 →
    ∃ k : ℕ, 0 < k ∧ k + 3 ≤ n ∧
      Nat.totient k + Nat.totient (n - k) / 2 + 1 ∈ ({367, 499, 547, 659, 1087, 1297} : Finset ℕ)

/-- H3: Every integer n > 2500 admits k > 0 and m >= 3 with k + m = n such that
p = phi(k) + phi(m) / 2 + 1 and P(p - 1) are both prime. -/
def H3 : Prop :=
  ∀ n : ℕ, 2500 < n →
    ∃ k m p : ℕ, 0 < k ∧ 3 ≤ m ∧ k + m = n ∧
      p = Nat.totient k + Nat.totient m / 2 + 1 ∧
      p.Prime ∧ (OMA.S_oeis_a234567.P (p - 1)).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a234567.main := by
  intro h1 h2 h3 n hn
  by_cases hle : n ≤ 2500
  · obtain ⟨k, hk, hkm, hmem⟩ := h2 n hn hle
    exact a_pos_of_witness hk (by omega : 3 ≤ n - k) (by omega : k + (n - k) = n)
      rfl (basePrimes_prime _ hmem) (h1 _ hmem)
  · obtain ⟨k, m, p, hk, hm, hkm, hp_eq, hp, hPp⟩ := h3 n (by omega)
    exact a_pos_of_witness hk hm hkm hp_eq hp hPp

end OMA.R_oeis_a234567_R1
