import OMAReductions.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `DensityHypothesis.density_hypothesis_zeta_zeros.R2.H2.R1.H1`

We prove:
1. `N(1, T) = 0` for all `T : ℝ` by `Complex.zeroCountOn_eq_zero_of_forall_ne_zero` and
   `riemannZeta_ne_zero_of_one_le_re`.
2. Monotonicity of `Complex.zeroCountOn riemannZeta` on zero-counting boxes `{σ ≤ Re s ≤ 1,
   0 < Im s ≤ T}` via `dh_finite_zero_support`.
3. Dyadic height bracketing: for every `T ≥ 2`, choosing `k = Nat.log 2 ⌊T⌋₊ + 1` gives `1 ≤ k`,
   `T ≤ 2 ^ k`, and `2 ^ k ≤ 2 * T`, transferring dyadic bounds at `(q, m)` to continuous `T ≥ 2`
   at `(σ, ε)` with constant `C' = C * 2 ^ (2 * (1 - q) + 1 / (m + 1))`.
-/

private lemma q1 {σ₁ σ₂ T₁ T₂ : ℝ} (hσ : σ₁ ≤ σ₂) (hT : T₁ ≤ T₂) :
    Complex.zeroCountOn riemannZeta
      {s : ℂ | σ₂ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T₁} ≤
    Complex.zeroCountOn riemannZeta
      {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T₂} := by
  let A : Set ℂ := {s : ℂ | σ₂ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T₁}
  let B : Set ℂ := {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T₂}
  have z2 : A ⊆ B := fun s hs => ⟨hσ.trans hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.trans hT⟩
  have z0 : (B ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
    OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2.dh_finite_zero_support
      (σ := σ₁) (T := T₂) (S := B) Set.Subset.rfl
  have z1 : (A ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
    z0.subset fun s hs => ⟨z2 hs.1, hs.2⟩
  change Complex.zeroCountOn riemannZeta A ≤ Complex.zeroCountOn riemannZeta B
  unfold Complex.zeroCountOn
  rw [finsum_mem_eq_sum _ z1, finsum_mem_eq_sum _ z0]
  refine Finset.sum_le_sum_of_subset fun s hs => ?_
  rw [Set.Finite.mem_toFinset] at hs ⊢
  exact ⟨z2 hs.1, hs.2⟩

theorem OMA.solution : OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro T
    exact Complex.zeroCountOn_eq_zero_of_forall_ne_zero fun s hs =>
      riemannZeta_ne_zero_of_one_le_re hs.1
  · intro q m σ ε C _ z17 z18 z12 hC z9
    let α : ℝ := 2 * (1 - (q : ℝ)) + 1 / ((m : ℝ) + 1)
    have z19 : (q : ℝ) < 1 := by exact_mod_cast z17
    have z8 : 0 < α := by
      have h1 : 0 < 2 * (1 - (q : ℝ)) := by linarith
      have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    refine ⟨C * (2 : ℝ) ^ α, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) α), ?_⟩
    intro T hT
    have z11 : 0 < T := by linarith
    have z14 : (1 : ℝ) ≤ T := by linarith
    have z13 : 2 ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
    have z6 : ⌊T⌋₊ ≠ 0 := by omega
    let k : ℕ := Nat.log 2 ⌊T⌋₊ + 1
    have z16 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le (Nat.log 2 ⌊T⌋₊))
    have z3 : T ≤ (2 : ℝ) ^ k := by
      have z7 : ⌊T⌋₊ < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) ⌊T⌋₊
      have z0 : ⌊T⌋₊ + 1 ≤ 2 ^ k := z7
      have z1 : (⌊T⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast z0
      exact (Nat.lt_floor_add_one T).le.trans z1
    have z2 : (2 : ℝ) ^ k ≤ 2 * T := by
      have z0 : 2 ^ Nat.log 2 ⌊T⌋₊ ≤ ⌊T⌋₊ := Nat.pow_log_le_self 2 z6
      have z1 : (2 : ℝ) ^ Nat.log 2 ⌊T⌋₊ ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast z0
      have z15 : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le z11.le
      calc (2 : ℝ) ^ k = (2 : ℝ) ^ Nat.log 2 ⌊T⌋₊ * 2 := by rw [pow_succ]
        _ ≤ T * 2 := by nlinarith
        _ = 2 * T := by ring
    have z10 :
        (Complex.zeroCountOn riemannZeta
          {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T} : ℝ) ≤
        (Complex.zeroCountOn riemannZeta
          {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ (2 : ℝ) ^ k} : ℝ) := by
      exact_mod_cast q1 z18 z3
    have z5 : ((2 : ℝ) ^ k) ^ α ≤ (2 : ℝ) ^ α * T ^ α := by
      calc ((2 : ℝ) ^ k) ^ α ≤ (2 * T) ^ α :=
            Real.rpow_le_rpow (by positivity) z2 z8.le
        _ = (2 : ℝ) ^ α * T ^ α := Real.mul_rpow (by norm_num) z11.le
    have z4 : T ^ α ≤ T ^ (2 * (1 - σ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le z14 z12
    calc (Complex.zeroCountOn riemannZeta
            {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T} : ℝ)
        ≤ (Complex.zeroCountOn riemannZeta
            {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ (2 : ℝ) ^ k} : ℝ) := z10
      _ ≤ C * ((2 : ℝ) ^ k) ^ α := z9 k z16
      _ ≤ C * ((2 : ℝ) ^ α * T ^ α) := mul_le_mul_of_nonneg_left z5 hC.le
      _ = (C * (2 : ℝ) ^ α) * T ^ α := by ring
      _ ≤ (C * (2 : ℝ) ^ α) * T ^ (2 * (1 - σ) + ε) :=
            mul_le_mul_of_nonneg_left z4 (by positivity)
