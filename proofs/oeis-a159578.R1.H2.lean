import OMAReductions.R_oeis_a159578_R1
import Mathlib

open OMA.S_oeis_a159578

theorem OMA.solution : OMA.R_oeis_a159578_R1.H2 := by
  intro k _ hsq hlt
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hsub : (primeSum k).primeFactors ⊆ (Finset.range k).image (Nat.nth Nat.Prime) := by
    intro p hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have heq := Nat.nth_count hprime
    refine Finset.mem_image.mpr ⟨Nat.count Nat.Prime p, Finset.mem_range.mpr ?_, heq⟩
    apply hmono.lt_iff_lt.mp
    rw [heq]
    exact hlt p hprime hdvd
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub
  rw [Nat.prod_primeFactors_of_squarefree hsq, Finset.prod_image hmono.injective.injOn] at h
  exact h
