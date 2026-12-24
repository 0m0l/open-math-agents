import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R1
import Mathlib.NumberTheory.Bertrand

-- Credit: @longvvy

/-! A lower bound for the primorial preceding a prime, via Bertrand's postulate. -/

theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R1.H2 := by
  intro q hq h5
  obtain ⟨k, rfl⟩ := hq.odd_of_ne_two (by omega)
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have := Nat.le_of_dvd (Finset.prod_pos fun p h => (Finset.mem_filter.1 h).2.pos)
    (Finset.prod_dvd_prod_of_subset {2, 3, p} ((Finset.range (2 * k + 1)).filter Nat.Prime) id (by
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [hp, Nat.prime_two, Nat.prime_three] <;> omega))
  rw [Finset.prod_insert (by simp; omega), Finset.prod_pair (show 3 ≠ p by omega)] at this
  simp at this
  omega
