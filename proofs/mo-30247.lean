import OMAStatements.S_mo_30247
import Mathlib

open OMA.S_mo_30247

private theorem discr : curve.Δ = -368 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_30247.main := by
  refine ⟨by rw [discr]; decide, fun ⟨d, hd, hs, hr, hi⟩ => ?_⟩
  have hf : d ∣ 46 := by
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    refine Finset.prod_primes_dvd 46 (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hq := hr p hp' (Nat.dvd_of_mem_primeFactors hp)
    rw [discr] at hq
    exact (hp'.dvd_mul.1 (show p ∣ 8 * 46 by simpa using Int.natAbs_dvd_natAbs.mpr hq)).elim
      (fun hh => (hp'.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hh)).trans (by decide)) id
  have := Nat.le_of_dvd (by decide) hf
  interval_cases d <;> norm_num at hf <;> first
    | exact (by decide : affineCount 3 ≠ 3) (hi 3 (by decide) (by decide) (by rw [discr]; decide) (by decide) (by decide))
    | exact (by decide : affineCount 5 ≠ 5) (hi 5 (by decide) (by decide) (by rw [discr]; decide) (by decide) (by decide))
