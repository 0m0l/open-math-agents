import OMAStatements.S_oeis_a267185

open OMA.S_oeis_a267185 PowerSeries Nat

theorem K : ∀ n, a n = n/2 + n%2*3 - (3-n)%3
  | 0 | 1 | 2 | 3 | 4 => by decide +kernel
  | n+5 => by
    have := K (n+3); rw [a, T] at *; rw [T]; grind

theorem OMA.solution : type_of% @OMA.S_oeis_a267185.main := by
  simp only [K, neg_one_pow_eq_ite, even_iff, odd_iff]
  and_intros <;> try omega
  ext (_|_|_|_|_|_|n) <;> simp [show (3 : ℤ⟦X⟧) = 1+1+1 by ring, pow_succ, ← mul_assoc, mul_add, mul_sub, coeff_X] <;> omega
