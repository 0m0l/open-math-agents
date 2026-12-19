import FormalConjectures.Wikipedia.EulerSumOfPowers

-- Reduction EulerSumOfPowers.eulers_sum_of_powers_conjecture.R2 of Euler's sum of powers conjecture
-- Credit: @sparklesviii23
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2

/-- The prime exponent case. -/
def H1 : Prop :=
  ∀ (n p b : ℕ), 1 < n → 5 < p → p.Prime → n < p →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → ∑ i, a i ^ p ≠ b ^ p

/-- Only composite exponents just above the threshold in the divisibility order. -/
def H2 : Prop :=
  ∀ (n d b : ℕ), 1 < n → 5 < d → ¬ d.Prime → n < d →
    (∀ e, e ∣ d → e < d → e ≤ max n 5) →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → ∑ i, a i ^ d ≠ b ^ d

theorem main : H1 → H2 → type_of% @EulerSumOfPowers.eulers_sum_of_powers_conjecture := by
  classical
  intro hp hc n k b hn hk a ha heq
  by_contra! hnk
  have hex : ∃ d : ℕ, max n 5 < d ∧ d ∣ k :=
    ⟨k, max_lt hnk hk, dvd_refl k⟩
  let d := Nat.find hex
  obtain ⟨hd, hdiv⟩ := Nat.find_spec hex
  have hminimal : ∀ e, e ∣ d → e < d → e ≤ max n 5 := by
    intro e hed hlt
    by_contra! h
    exact (Nat.find_min hex hlt) ⟨h, hed.trans hdiv⟩
  obtain ⟨t, ht⟩ := hdiv
  have htd : t * d = k := (Nat.mul_comm t d).trans ht.symm
  have raised : ∑ i, (a i ^ t) ^ d = (b ^ t) ^ d := by
    simpa only [← pow_mul, htd] using heq
  have hpos (i : Fin n) : 0 < a i ^ t := pow_pos (ha i) _
  obtain ⟨hnd, h5d⟩ := max_lt_iff.mp hd
  by_cases hprime : d.Prime
  · exact hp n d _ hn h5d hprime hnd _ hpos raised
  · exact hc n d _ hn h5d hprime hnd hminimal _ hpos raised

end OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2
