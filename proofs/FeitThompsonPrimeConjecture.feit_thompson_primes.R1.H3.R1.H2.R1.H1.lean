import OMAReductions.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1

/-!
The geometric-sum identity is also used in the merged
proofs/FeitThompsonPrimeConjecture.feit_thompson_primes.R1.H1.lean (Apache-2.0).
-/

theorem OMA.solution : OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1.H1 := by
  intro h p q hp hq hpq hmod hfour hfac
  by_cases hp2 : p = 2
  · subst p
    exact (hmod (hq.eq_two_or_odd.resolve_left (by omega))).elim
  rw [← Nat.geomSum_eq hq.two_le] at hfac ⊢
  rw [← Nat.geomSum_eq hp.two_le]
  exact h p q (lt_of_le_of_ne hp.two_le (Ne.symm hp2)) hp hq hpq hmod hfour hfac
