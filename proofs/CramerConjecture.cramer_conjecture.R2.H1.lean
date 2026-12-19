import OMAReductions.R_CramerConjecture_cramer_conjecture_R2

/-!
# Bridge from binary-logarithm integer prime gap bound to Cramér's big-O bound

Proves `H1` of `CramerConjecture.cramer_conjecture.R2`.
-/

open Filter Asymptotics

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_R2.H1 := by
  rintro ⟨C, N, hCN⟩
  refine IsBigO.of_bound (4 * (C : ℝ)) (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
  set p := Nat.nth Nat.Prime n
  set k := Nat.log 2 p
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime n
  have hpow : (2 : ℝ) ^ k ≤ (p : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hp.ne_zero
  have hlog : (k : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hpow
    rwa [Real.log_pow] at h1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hk_le : (k : ℝ) ≤ 2 * Real.log (p : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hk_sq : (k : ℝ) ^ 2 ≤ 4 * (Real.log (p : ℝ)) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hgap : (primeGap n : ℝ) ≤ (C : ℝ) * (k : ℝ) ^ 2 := by
    exact_mod_cast hCN n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [Nat.cast_nonneg (α := ℝ) C]
