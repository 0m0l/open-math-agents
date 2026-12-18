import OMAReductions.R_Erdos396_erdos_396_R3
open Nat Finset

-- Shorter proof of the existing Kummer carry criterion; original proof credited to its authors.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3.H1 := by
  intro k n hk h
  have hn : ∀ i ∈ range (k+1), n-i ≠ 0 := by
    intro i hi
    have := mem_range.mp hi
    omega
  rw [descFactorial_eq_prod_range, centralBinom_eq_two_mul_choose, two_mul,
    ← factorization_prime_le_iff_dvd (prod_ne_zero_iff.mpr hn)
      (choose_pos (by omega)).ne']
  intro p hp
  rw [factorization_prod hn, Finsupp.finsetSum_apply,
    factorization_choose' (b := 2*n+1) hp (by have := log_le_self p (n+n); omega)]
  simpa only [factorization_def _ hp, two_mul] using h p hp
