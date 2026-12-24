import OMAReductions.R_mo_479382_R1

-- Step mo-479382.R1.H1: hypothesis H1 of reduction mo-479382.R1
-- Credit: @aren209

private lemma le_two_mul_bigM {k : ℕ} (hk : 5 ≤ k) :
    k ≤ 2 * OMA.S_mo_479382.bigM k := by
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul ((k - 1) / 2) (by omega)
  have hp_lt : p < k := by omega
  have h2p : k ≤ 2 * p := by omega
  have hsq : k < p ^ 2 := by
    have h4 : 4 * k < k * k := by nlinarith
    have h4p : k * k ≤ 4 * p ^ 2 := by nlinarith
    omega
  have hp_mem : p ∈ OMA.S_mo_479382.bigPrimes k :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hp_prime, hsq⟩
  have hp_le_M : p ≤ OMA.S_mo_479382.bigM k := by
    unfold OMA.S_mo_479382.bigM
    exact Finset.single_le_prod' (f := fun q : ℕ => q)
      (fun q hq => (Finset.mem_filter.mp hq).2.1.one_le) hp_mem
  omega

private lemma w_bounds (δ : ℝ) (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 8) (p : ℕ) (hp : 4 ≤ p) :
    1 ≤ ⌊((p : ℝ) ^ (1 - δ) - 1) / 2⌋ ∧ ⌊((p : ℝ) ^ (1 - δ) - 1) / 2⌋ < (p : ℤ) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hpow_nat : (3 : ℕ) ^ 8 ≤ p ^ 7 := by
    have h34 : (3 : ℕ) ^ 8 ≤ 4 ^ 7 := by norm_num
    exact le_trans h34 (Nat.pow_le_pow_left hp 7)
  have hpow_real : (3 : ℝ) ^ (8 : ℕ) ≤ (p : ℝ) ^ (7 : ℕ) := by exact_mod_cast hpow_nat
  have hpow_eq : ((p : ℝ) ^ (7 / 8 : ℝ)) ^ (8 : ℕ) = (p : ℝ) ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ (7 / 8 : ℝ)) 8, ← Real.rpow_mul hp0]
    rw [show (7 / 8 : ℝ) * ((8 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3le : (3 : ℝ) ≤ (p : ℝ) ^ (7 / 8 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) ?_
    rw [hpow_eq]
    exact hpow_real
  have hrpow : (p : ℝ) ^ (7 / 8 : ℝ) ≤ (p : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hW1 : (1 : ℤ) ≤ ⌊((p : ℝ) ^ (1 - δ) - 1) / 2⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith
  have hceil1 := OMA.R_mo_479382_R1.W_spec_ceil δ p
  have hceil2 := OMA.R_mo_479382_R1.ceil_le_self δ hδ0 p (by omega)
  exact ⟨hW1, by omega⟩

private lemma l_bounds (ε : ℝ) (N : ℕ) (hNpos : 0 < N) (hNε : 1 ≤ (N : ℝ) * ε)
    (M : ℕ) (hM : 2 ^ N ≤ M) :
    1 ≤ ⌊(M : ℝ) ^ ε / 2⌋.toNat ∧ 2 * (⌊(M : ℝ) ^ ε / 2⌋.toNat : ℝ) ≤ (M : ℝ) ^ ε := by
  have hMpow_nonneg : (0 : ℝ) ≤ (M : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg M) ε
  have hfl_nonneg : (0 : ℤ) ≤ ⌊(M : ℝ) ^ ε / 2⌋ := Int.floor_nonneg.mpr (by linarith)
  have htoNat : (⌊(M : ℝ) ^ ε / 2⌋.toNat : ℤ) = ⌊(M : ℝ) ^ ε / 2⌋ :=
    Int.toNat_of_nonneg hfl_nonneg
  have hNrpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hinv_le : 1 / (N : ℝ) ≤ ε := (div_le_iff₀ hNrpos).mpr (by linarith)
  have h2pow_le : (2 : ℝ) ^ (N : ℕ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h2_le_inv : (2 : ℝ) ≤ (M : ℝ) ^ (1 / (N : ℝ)) := by
    have hpow : ((2 : ℝ) ^ (N : ℕ)) ^ (1 / (N : ℝ)) ≤ (M : ℝ) ^ (1 / (N : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h2pow_le (by positivity)
    have h2eq : ((2 : ℝ) ^ (N : ℕ)) ^ (1 / (N : ℝ)) = 2 := by
      rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul (by norm_num)]
      rw [mul_one_div_cancel hNrpos.ne', Real.rpow_one]
    linarith
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
    have h1N : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    exact_mod_cast le_trans h1N hM
  have h2_le : (2 : ℝ) ≤ (M : ℝ) ^ ε :=
    le_trans h2_le_inv (Real.rpow_le_rpow_of_exponent_le hM1 hinv_le)
  have hfl1 : (1 : ℤ) ≤ ⌊(M : ℝ) ^ ε / 2⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith
  have hL1 : 1 ≤ ⌊(M : ℝ) ^ ε / 2⌋.toNat := by omega
  have hL_real : (⌊(M : ℝ) ^ ε / 2⌋.toNat : ℝ) = (⌊(M : ℝ) ^ ε / 2⌋ : ℝ) := by
    rw [← Int.cast_natCast, htoNat]
  have hL_le : 2 * (⌊(M : ℝ) ^ ε / 2⌋.toNat : ℝ) ≤ (M : ℝ) ^ ε := by
    rw [hL_real]
    have := Int.floor_le ((M : ℝ) ^ ε / 2)
    linarith
  exact ⟨hL1, hL_le⟩

theorem OMA.solution : OMA.R_mo_479382_R1.H1 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hNpos : 0 < N := by
    have h0 : (0 : ℝ) < 1 / ε := div_pos one_pos hε
    exact_mod_cast lt_trans h0 hN
  have hNε : 1 ≤ (N : ℝ) * ε := by
    have h := (div_lt_iff₀ hε).mp hN
    linarith
  refine ⟨max 16 (2 * 2 ^ N), ?_⟩
  intro k hk
  have hk16 : 16 ≤ k := le_trans (le_max_left _ _) hk
  have hkM : 2 * 2 ^ N ≤ k := le_trans (le_max_right _ _) hk
  have hδ0 : 0 < min (ε / 2) (1 / 8) := lt_min (by linarith) (by norm_num)
  have hδle : min (ε / 2) (1 / 8) ≤ 1 / 8 := min_le_right _ _
  refine ⟨?_, ?_⟩
  · intro p hp
    have hsq : k < p ^ 2 := (Finset.mem_filter.mp hp).2.2
    have hp4 : 4 ≤ p := by nlinarith
    exact w_bounds (min (ε / 2) (1 / 8)) hδ0 hδle p hp4
  · have hk_bigM : k ≤ 2 * OMA.S_mo_479382.bigM k := le_two_mul_bigM (by omega)
    have hM_ge : 2 ^ N ≤ OMA.S_mo_479382.bigM k := by omega
    exact l_bounds ε N hNpos hNε (OMA.S_mo_479382.bigM k) hM_ge
