import OMAReductions.R_Green59_green_59_R1_H2_R1
import Mathlib

-- Step Green59.green_59.R1.H2.R1.H1: a prime factor of p * a is p or a prime factor of a, and both kinds satisfy the bound
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Green59_green_59_R1_H2_R1.H1 := by
  show ∀ j N p a : ℕ, p.Prime → p ^ j ≤ N → 0 < a → (∀ q ∈ a.primeFactors, q ^ j ≤ N) → ∀ q ∈ (p * a).primeFactors, q ^ j ≤ N
  intro j N p a hp hpj ha hq q hqm
  have hq' := Nat.mem_primeFactors.mp hqm
  rcases (Nat.Prime.dvd_mul hq'.1).mp hq'.2.1 with h | h
  · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq'.1 hp).mp h
    rw [hqp]; exact hpj
  · exact hq q (Nat.mem_primeFactors.mpr ⟨hq'.1, h, by omega⟩)
