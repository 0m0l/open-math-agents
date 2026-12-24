import OMAStatements.S_mo_415025
import Mathlib

theorem mo_fact_dvd (p : ℕ) [Fact p.Prime] (N : ℕ) : (p : ℤ) ^ (N / p) ∣ ((N.factorial : ℕ) : ℤ) := by
  have h1 : p ^ (N / p) ∣ (p * (N / p)).factorial := by
    have hv : N / p ≤ padicValNat p (p * (N / p)).factorial := by
      rw [padicValNat_factorial_mul]; omega
    exact (pow_dvd_pow p hv).trans pow_padicValNat_dvd
  have h2 : p ^ (N / p) ∣ N.factorial :=
    h1.trans (Nat.factorial_dvd_factorial (Nat.mul_div_le N p))
  exact_mod_cast h2

theorem mo_fact_tendsto (p : ℕ) [Fact p.Prime] :
    Filter.Tendsto (fun N : ℕ => ((N.factorial : ℕ) : ℚ_[p])) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlim : Filter.Tendsto (fun N : ℕ => ((p : ℝ)⁻¹) ^ (N / p)) Filter.atTop (nhds 0) := by
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)).comp ?_
    exact Nat.tendsto_div_const_atTop (Fact.out : p.Prime).ne_zero
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hlim
  have := (Padic.norm_int_le_pow_iff_dvd (p := p) ((N.factorial : ℕ) : ℤ) (N / p)).2 (mo_fact_dvd p N)
  rw [zpow_neg, zpow_natCast, ← inv_pow] at this
  exact this

theorem mo_sum1 (p : ℕ) [Fact p.Prime] (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p]) = ((N.factorial : ℕ) : ℚ_[p]) - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

theorem mo_sum2 (p : ℕ) [Fact p.Prime] (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p]) =
      (((N.factorial : ℕ) * ((N : ℤ) - 1) : ℤ) : ℚ_[p]) + 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_415025.main := by
  intro p _
  refine ⟨?_, ?_⟩
  · simp only [mo_sum1]
    simpa using (mo_fact_tendsto p).sub_const 1
  · simp only [mo_sum2]
    have h0 : Filter.Tendsto (fun N : ℕ => (((N.factorial : ℕ) * ((N : ℤ) - 1) : ℤ) : ℚ_[p]))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 (mo_fact_tendsto p))
      push_cast
      rw [norm_mul]
      have := Padic.norm_int_le_one (p := p) ((N : ℤ) - 1)
      push_cast at this
      calc _ ≤ ‖((N.factorial : ℕ) : ℚ_[p])‖ * 1 := by gcongr
        _ = _ := mul_one _
    simpa using h0.add_const 1
