import OMAStatements.S_mo_30247
import Mathlib
open OMA.S_mo_30247

theorem OMA.solution : type_of% @OMA.S_mo_30247.main := by
  have e : curve.Δ = -368 := by decide
  refine ⟨by rw [e]; decide, fun ⟨d, hd, hs, hr, hi⟩ => ?_⟩
  have : d ∣ 46 := by
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    refine Finset.prod_primes_dvd 46 (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    have := hr p hp' (Nat.dvd_of_mem_primeFactors hp)
    rw [e] at this
    exact (hp'.dvd_mul.1 (show p ∣ 16 * 23 by exact_mod_cast Int.dvd_neg.1 this)).elim
      (fun h => (hp'.dvd_of_dvd_pow (show p ∣ 2 ^ 4 from h)).trans (by norm_num)) fun h => h.trans (by norm_num)
  have h3 := hi 3 (by norm_num) (by norm_num) (by rw [e]; decide)
  have h5 := hi 5 (by norm_num) (by norm_num) (by rw [e]; decide)
  rcases (show d = 1 ∨ d = 2 ∨ d = 23 ∨ d = 46 by have := Nat.le_of_dvd (by norm_num) this; interval_cases d <;> omega) with rfl | rfl | rfl | rfl <;>
    first | exact absurd (h3 (by decide) (by decide)) (by decide) | exact absurd (h5 (by decide) (by decide)) (by decide)
