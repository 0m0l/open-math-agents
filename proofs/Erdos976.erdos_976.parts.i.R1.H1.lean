import OMAReductions.R_Erdos976_erdos_976_parts_i_R1

open Filter Asymptotics Polynomial

theorem OMA.solution :
    OMA.R_Erdos976_erdos_976_parts_i_R1.H1 := by
  intro hcore f hf hd
  obtain ⟨k, C, N₀, hk1, hC1, hN⟩ := hcore f hf hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  have hno_root : ∀ z : ℤ, f.eval z ≠ 0 := by
    intro z hz
    have hdvd : X - Polynomial.C z ∣ f := Polynomial.dvd_iff_isRoot.mpr hz
    rcases hdvd with ⟨q, hq⟩
    have hunit := hf.isUnit_or_isUnit hq
    rcases hunit with hlin | hq_unit
    · have hdeg : (X - Polynomial.C z).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hlin
      have hdeg1 : (X - Polynomial.C z).natDegree = 1 := Polynomial.natDegree_X_sub_C z
      omega
    · have hdegq : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
      have hne1 : X - Polynomial.C z ≠ 0 := Polynomial.X_sub_C_ne_zero z
      have hneq : q ≠ 0 := hq_unit.ne_zero
      have hdegf : f.natDegree = (X - Polynomial.C z).natDegree + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul hne1 hneq]
      have hdeg1 : (X - Polynomial.C z).natDegree = 1 := Polynomial.natDegree_X_sub_C z
      omega
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), eventually_atTop.mpr ⟨max N₀ 1, fun n hn => ?_⟩⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨m, hm1, hmn, p, hp, hdvd_m, hpow⟩ := hN n hn0
  set P : ℤ := ∏ j ∈ Finset.Icc 1 n, f.eval (j : ℤ)
  have hP_ne : P ≠ 0 := by
    dsimp only [P]
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact hno_root (j : ℤ)
  have hdvd_P : (p : ℤ) ∣ P := by
    dsimp only [P]
    exact dvd_trans hdvd_m (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hm1, hmn⟩))
  have hdvd_nat : p ∣ P.natAbs := by
    exact_mod_cast Int.natAbs_dvd_natAbs.mpr hdvd_P
  have hp_le_F : p ≤ Erdos976.F f n := by
    unfold Erdos976.F
    exact Nat.le_maxPrimeFac (Int.natAbs_ne_zero.mpr hP_ne) hp hdvd_nat
  have hpowR : (n : ℝ) ^ (k + 1) ≤ ((C : ℝ) * (p : ℝ)) ^ k := by
    exact_mod_cast hpow
  have hpow_rpow : ((n : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k ≤ ((C : ℝ) * (p : ℝ)) ^ k := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 + 1 / (k : ℝ))) k,
      ← Real.rpow_mul (Nat.cast_nonneg n)]
    have hexp : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hk_pos.ne']
    rw [hexp, Real.rpow_natCast]
    exact hpowR
  have hle_Cp : (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (C : ℝ) * (p : ℝ) :=
    le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity) hpow_rpow
  have hle_CF : (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (C : ℝ) * (Erdos976.F f n : ℝ) :=
    le_trans hle_Cp (mul_le_mul_of_nonneg_left (by exact_mod_cast hp_le_F) (Nat.cast_nonneg C))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hle_CF
