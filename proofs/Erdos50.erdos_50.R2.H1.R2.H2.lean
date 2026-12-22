import OMAReductions.R_Erdos50_erdos_50_R2_H1_R2

open UniqueFactorizationMonoid

-- Step Erdos50.erdos_50.R2.H1.R2.H2: hypothesis H2 of reduction Erdos50.erdos_50.R2.H1.R2
-- Credit: @Asynonymous
-- The squarefree kernel r = radical d of d has the same prime factors and hence the same
-- totient ratio.

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H1_R2.H2 := by
  intro d hd
  let r : ℕ := radical d
  have hr : r = radical d := rfl
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · rw [hr]
    exact UniqueFactorizationMonoid.squarefree_radical
  · rw [hr]
    exact Nat.radical_pos d
  · rw [hr, Nat.radical_le_self_iff]
    exact hd.ne'
  · have hpf : r.primeFactors = d.primeFactors := by
      rw [hr]
      exact Nat.primeFactors_radical d
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hrQ : (r : ℚ) ≠ 0 := by
      rw [hr]
      exact_mod_cast (Nat.radical_pos d).ne'
    have hq : (Nat.totient r : ℚ) / (r : ℚ) = (Nat.totient d : ℚ) / (d : ℚ) := by
      rw [Nat.totient_eq_mul_prod_factors, Nat.totient_eq_mul_prod_factors, hpf]
      field_simp
    have hqR : (((Nat.totient r : ℚ) / (r : ℚ) : ℚ) : ℝ) =
        (((Nat.totient d : ℚ) / (d : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hq
    simpa using hqR
