import OMAReductions.R_oeis_a020700_R2
import Mathlib

theorem OMA.solution : OMA.R_oeis_a020700_R2.H2 := by
  intro a r ha hr
  have hprod : ([3, a] ++ r.primeFactorsList).prod = 3 * a * r := by
    rw [List.prod_append]
    simp [Nat.prod_primeFactorsList (by omega : r ≠ 0), mul_assoc]
  have hmem : ∀ p ∈ ([3, a] ++ r.primeFactorsList), p.Prime := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | hp
    · exact Nat.prime_three
    · exact ha
    · exact hp.1
  have hperm := Nat.primeFactorsList_unique hprod hmem
  have hsum := hperm.sum_eq.symm
  simpa [add_assoc] using hsum
