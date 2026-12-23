import OMAStatements.S_mo_415025
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Topology

lemma OMA.aux_pow_dvd (p : ℕ) (hp : 0 < p) : ∀ k : ℕ, p ^ k ∣ (p * k).factorial := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : p * (k + 1) = (p * k + p - 1) + 1 := by
      rw [mul_add, mul_one]; omega
    rw [h1, Nat.factorial_succ, pow_succ, mul_comm (p ^ k) p]
    apply mul_dvd_mul
    · exact ⟨k + 1, by rw [← h1]⟩
    · exact ih.trans (Nat.factorial_dvd_factorial (by omega))

lemma OMA.aux_tendsto (p : ℕ) [hp : Fact p.Prime] (f : ℕ → ℕ)
    (hf : ∀ N, N.factorial ∣ f N) :
    Tendsto (fun N => ((f N : ℕ) : ℚ_[p])) atTop (𝓝 0) := by
  have pp := hp.out
  have hp0 : 0 < p := pp.pos
  have hbound : ∀ N, ‖((f N : ℕ) : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ (N / p) := by
    intro N
    have hd : p ^ (N / p) ∣ f N :=
      (OMA.aux_pow_dvd p hp0 (N / p)).trans
        ((Nat.factorial_dvd_factorial (Nat.mul_div_le N p)).trans (hf N))
    have := (Padic.norm_int_le_pow_iff_dvd (p := p) ((f N : ℕ) : ℤ) (N / p)).2
      (by exact_mod_cast hd)
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    exact_mod_cast this
  apply squeeze_zero_norm hbound
  have h1 : Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_lt_one
    · positivity
    · exact inv_lt_one_of_one_lt₀ (by exact_mod_cast pp.one_lt)
  exact h1.comp (Nat.tendsto_div_const_atTop pp.ne_zero)

lemma OMA.aux_sum1 (N : ℕ) : ∑ n ∈ Finset.range N, n * n.factorial + 1 = N.factorial := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    nlinarith

lemma OMA.aux_sum2 (N : ℕ) :
    ∑ n ∈ Finset.range N, n.factorial * (n ^ 2 + 1) + N.factorial = N.factorial * N + 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_415025.main := by
  intro p _
  constructor
  · have h : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p])
        = ((N.factorial : ℕ) : ℚ_[p]) - 1 := by
      intro N
      rw [← OMA.aux_sum1 N]
      push_cast
      ring
    simp_rw [h]
    have := (OMA.aux_tendsto p (fun N => N.factorial) (fun N => dvd_rfl)).sub_const (1 : ℚ_[p])
    simpa using this
  · have h : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p])
        = ((N.factorial * N : ℕ) : ℚ_[p]) + 1 - ((N.factorial : ℕ) : ℚ_[p]) := by
      intro N
      have key := congrArg (fun x : ℕ => (x : ℚ_[p])) (OMA.aux_sum2 N)
      simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_one, Nat.cast_pow] at key ⊢
      rw [eq_sub_iff_add_eq]; exact key
    simp_rw [h]
    have := ((OMA.aux_tendsto p (fun N => N.factorial * N) (fun N => dvd_mul_right _ _)).add_const
      (1 : ℚ_[p])).sub (OMA.aux_tendsto p (fun N => N.factorial) (fun N => dvd_rfl))
    simpa using this
