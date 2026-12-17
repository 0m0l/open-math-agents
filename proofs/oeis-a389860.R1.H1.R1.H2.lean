import OMAReductions.R_oeis_a389860_R1_H1_R1

-- Credit: @LRC07
-- Step H2 of @josephabickel's reduction of the totient problem.
-- The hypotheses are inconsistent: at this 2-adic valuation an odd preimage always exists.
namespace OMA.TotientCompanion

/-- Every positive t divisible by four with φ(t) ≡ 4 mod 8 has an odd companion. -/
theorem odd_companion (t : ℕ) (ht : 0 < t) (h4 : 4 ∣ t)
    (hk : t.totient % 8 = 4) :
    ∃ z : ℕ, 0 < z ∧ Odd z ∧ z.totient = t.totient := by
  have small (h : t.totient = 4) : ∃ z : ℕ, 0 < z ∧ Odd z ∧ z.totient = t.totient :=
    ⟨5, by decide, by decide, by rw [h, Nat.totient_prime (by decide : Nat.Prime 5)]⟩
  have only (m : ℕ) (h : 2 < m) (e : t.totient = 4 * m.totient) : False := by
    obtain ⟨j, hj⟩ := Nat.totient_even h
    omega
  obtain ⟨a, rfl⟩ := h4
  have dbl : (4 * a).totient = 2 * (2 * a).totient := by
    rw [show 4 * a = 2 * (2 * a) by omega, Nat.totient_two_mul_of_even (even_two_mul a)]
  rcases Nat.even_or_odd a with he | ho
  · rw [Nat.totient_two_mul_of_even he] at dbl
    by_cases h : 2 < a
    · exact (only a h (by omega)).elim
    have : a = 2 := by obtain ⟨i,hi⟩ := he; omega
    apply small
    subst a
    rw [Nat.totient_two] at dbl
    omega
  rw [Nat.totient_two_mul_of_odd ho] at dbl
  by_cases h3 : 3 ∣ a
  · obtain ⟨v,rfl⟩ := h3
    have hv : Odd v := by exact (Nat.odd_mul.mp ho).2
    by_cases h : 3 ∣ v
    · have h7 : ¬ 7 ∣ v := by
        intro h7
        have u : 84 ∣ 4 * (3 * v) := by omega
        have w := Nat.totient_dvd_of_dvd u
        have h84 : Nat.totient 84 = 24 := by decide +kernel
        rw [h84] at w
        omega
      refine ⟨7 * v, by omega, (by decide : Odd 7).mul hv, ?_⟩
      rw [Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) h] at dbl
      rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) h7]
      omega
    rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) h] at dbl
    by_cases h2 : 2 < v
    · exact (only v h2 (by omega)).elim
    have : v = 1 := by obtain ⟨i,hi⟩ := hv; omega
    apply small
    subst v
    rw [Nat.totient_one] at dbl
    omega
  exact ⟨3 * a, by omega, (by decide : Odd 3).mul ho, by
    rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) h3]
    omega⟩

theorem no_all_four (k : ℕ) (hk : k % 8 = 4) (s : Finset ℕ)
    (hs : ∀ t : ℕ, t ∈ s ↔ 0 < t ∧ t.totient = k) (hne : s.Nonempty)
    (hdiv : ∀ t ∈ s, 4 ∣ t) : False := by
  obtain ⟨t, h⟩ := hne
  obtain ⟨hp, he⟩ := (hs t).mp h
  obtain ⟨z,hz,⟨q, hq⟩,heq⟩ := odd_companion t hp (hdiv t h) (he.symm ▸ hk)
  have := hdiv z ((hs z).mpr ⟨hz,heq.trans he⟩)
  omega

end OMA.TotientCompanion

theorem OMA.solution : OMA.R_oeis_a389860_R1_H1_R1.H2 := by
  intro k hk s hs hne hdiv
  exact (OMA.TotientCompanion.no_all_four k hk s hs hne hdiv).elim
