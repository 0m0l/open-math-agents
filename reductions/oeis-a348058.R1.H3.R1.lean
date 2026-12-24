import OMAReductions.R_oeis_a348058_R1

/-! For odd inputs, pass from an even witness to its odd part. Two explicit
families come from choosing that part to be a prime or a product of two
distinct odd primes. The second hypothesis is the complementary search. -/

namespace OMA.R_oeis_a348058_R1_H3_R1

/-- Removing the factor two splits off its contribution to the sum. -/
theorem sum_twice_odd {s : ℕ} (hs : s % 2 = 1) :
    (∑ p ∈ (2*s).primeFactors, (2*s) / p) =
      s + 2 * ∑ p ∈ s.primeFactors, s/p := by
  have hs0 : s ≠ 0 := by omega
  have h2 : 2 ∉ s.primeFactors := fun h => by
    have hd := Nat.dvd_of_mem_primeFactors h
    omega
  rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) hs0, Nat.prime_two.primeFactors,
    Finset.singleton_union, Finset.sum_insert h2, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun p hp => Nat.mul_div_assoc 2 (Nat.dvd_of_mem_primeFactors hp)

/-- At an odd input, an odd part yields the original even witness exactly
when it satisfies the congruence with the factor 2 removed. -/
theorem odd_part_iff {m s : ℕ} (hm : m % 2 = 1) (hs : s % 2 = 1) :
    (2*s ∣ (∑ p ∈ (2*s).primeFactors, (2*s)/p) + m) ↔
    s ∣ 2 * (∑ p ∈ s.primeFactors, s/p) + m := by
  rw [sum_twice_odd hs, Nat.add_assoc]
  constructor
  · intro h
    have h' : s ∣ s + (2 * (∑ p ∈ s.primeFactors, s/p) + m) :=
      dvd_trans (dvd_mul_left s 2) h
    exact Nat.dvd_add_self_left.mp h'
  · intro h
    have hc : Nat.Coprime 2 s := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hs)
    exact hc.mul_dvd_of_dvd_of_dvd (by omega) (dvd_add (dvd_refl s) h)

/-- An odd input excludes witnesses divisible by four. Thus the odd-part
congruence characterizes every positive even candidate. -/
theorem even_witness_iff {m s : ℕ} (hm : m % 2 = 1) (hpos : s ≠ 0) :
    (2*s ∣ (∑ p ∈ (2*s).primeFactors, (2*s)/p) + m) ↔
    s % 2 = 1 ∧ s ∣ 2 * (∑ p ∈ s.primeFactors, s/p) + m := by
  by_cases ho : s % 2 = 1
  · rw [odd_part_iff hm ho]
    simp [ho]
  · have he : 2 ∣ s := by omega
    have h2 : 2 ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he, hpos⟩
    have hpf : (2*s).primeFactors = s.primeFactors := by
      rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) hpos, Nat.prime_two.primeFactors,
        Finset.singleton_union, Finset.insert_eq_of_mem h2]
    have hsum : (∑ p ∈ (2*s).primeFactors, (2*s)/p) = 2 * ∑ p ∈ s.primeFactors, s/p := by
      rw [hpf, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p hp => Nat.mul_div_assoc 2 (Nat.dvd_of_mem_primeFactors hp)
    constructor
    · intro hd
      have htwo := (dvd_mul_right 2 s).trans hd
      rw [hsum] at htwo
      omega
    · intro h
      exact (ho h.1).elim

/-- A prime odd part with m < 2s is forced to equal m+2. -/
theorem prime_part_forced {m s : ℕ} (hm : m % 2 = 1) (hp : s.Prime)
    (hlt : m < 2*s) (hd : s ∣ 2 * (∑ p ∈ s.primeFactors, s/p) + m) : s = m+2 := by
  have hdiv : s ∣ m+2 := by
    simpa [hp.primeFactors, Nat.div_self hp.pos, Nat.add_comm] using hd
  obtain ⟨t, ht⟩ := hdiv
  have hs := hp.two_le
  have ht3 : t < 3 := by
    by_contra! ht3
    have := Nat.mul_le_mul_left s ht3
    omega
  interval_cases t <;> omega

/-- Explicit witnesses with one or two distinct odd prime factors. -/
def H1 : Prop := ∀ m : ℕ, m % 2 = 1 →
    ((m+2).Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ m+2*(p+q) = p*q) →
    ∃ s : ℕ, s % 2 = 1 ∧ m < 2*s ∧ s ∣ 2 * (∑ p ∈ s.primeFactors, s/p) + m

/-- For inputs outside the explicit families it suffices to find an odd
composite modulus, with no prime 2 remaining in the sum. -/
def H2 : Prop := ∀ m : ℕ, m % 2 = 1 → ¬ (m+2).Prime →
    (∀ p q : ℕ, p.Prime → q.Prime → 2 < p → p < q → m+2*(p+q) ≠ p*q) →
    ∃ s : ℕ, s % 2 = 1 ∧ 1 < s ∧ ¬ s.Prime ∧ m < 2*s ∧
      s ∣ 2 * (∑ p ∈ s.primeFactors, s/p) + m

theorem main : H1 → H2 → OMA.R_oeis_a348058_R1.H3 := by
  intro easy residual m hm
  have lift (s : ℕ) (hs : s % 2 = 1) (hmk : m < 2*s)
      (hdiv : s ∣ 2 * (∑ p ∈ s.primeFactors, s/p) + m) :
      ∃ k : ℕ, m < k ∧ 2 ∣ k ∧ k ∣ (∑ p ∈ k.primeFactors, k/p) + m :=
    ⟨2*s, hmk, dvd_mul_right 2 s, (even_witness_iff hm (by omega)).mpr ⟨hs, hdiv⟩⟩
  by_cases family : (m+2).Prime ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ m+2*(p+q) = p*q
  · obtain ⟨s, hs, hmk, hdiv⟩ := easy m hm family
    exact lift s hs hmk hdiv
  · have hmissing p q (hp : Nat.Prime p) (hq : Nat.Prime q) (hp2 : 2 < p) (hpq : p < q) :
        m+2*(p+q) ≠ p*q := fun he => family (.inr ⟨p, q, hp, hq, hp2, hpq, he⟩)
    obtain ⟨s, hs, _, _, hmk, hdiv⟩ := residual m hm (fun hp => family (.inl hp)) hmissing
    exact lift s hs hmk hdiv

end OMA.R_oeis_a348058_R1_H3_R1
