import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R1

theorem OMA.solution :
    OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R1.H1 := by
  intro hcore n hn
  unfold CramerConjecture.cramerRatio primeGap
  have hp : (Nat.nth Nat.Prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime n
  have hmono : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self n)
  have hlog_pos : 0 < Real.log (Nat.nth Nat.Prime n : ℝ) :=
    Real.log_pos (by exact_mod_cast hp.one_lt)
  have hsq_pos : 0 < (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
  rw [div_lt_one hsq_pos, Nat.cast_sub hmono.le]
  have hlt := hcore n hn
  linarith
