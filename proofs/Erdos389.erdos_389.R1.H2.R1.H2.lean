import OMAReductions.R_Erdos389_erdos_389_R1_H2_R1
open Nat
open Finset

-- Compare prime exponents in the factorizations of the two nonzero products.
theorem OMA.solution : OMA.R_Erdos389_erdos_389_R1_H2_R1.H2 := by
  intro n k hn _ hval
  have hleft : (∏ i ∈ range k, (n + i)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => by omega
  have hright : (∏ i ∈ range k, (n + k + i)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => by omega
  apply (factorization_le_iff_dvd hleft hright).1
  intro p
  by_cases hp : p.Prime
  · simpa only [factorization_def _ hp] using hval p hp
  · simp [factorization_eq_zero_of_not_prime _ hp]
