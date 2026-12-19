import OMAReductions.R_Erdos995_erdos_995_R1

open MeasureTheory Filter Asymptotics Set

theorem OMA.solution :
    OMA.R_Erdos995_erdos_995_R1.H1 := by
  intro hcore n hn f hf hint
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  set c : ℝ := (eLpNorm f 2 μ).toReal + 1
  have hc_ge1 : 1 ≤ c := by
    dsimp only [c]
    linarith [ENNReal.toReal_nonneg (a := eLpNorm f 2 μ)]
  have hc_pos : 0 < c := by linarith
  set g : ℝ → ℝ := fun x => c⁻¹ * f x
  have hg_mem : MemLp g 2 μ := hf.const_mul c⁻¹
  have hg_norm : eLpNorm g 2 μ ≤ 1 := by
    have hsmul : g = c⁻¹ • f := by ext x; simp [g]
    rw [hsmul, eLpNorm_const_smul]
    have hfin : eLpNorm f 2 μ ≠ ⊤ := hf.eLpNorm_lt_top.ne
    have hc_enn : (‖c⁻¹‖ₑ : ENNReal) = ENNReal.ofReal c⁻¹ := by
      rw [Real.enorm_eq_ofReal (by positivity)]
    rw [hc_enn, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hc_pos]
    dsimp only [c]
    linarith
  have hg_int : ∫ x in (0 : ℝ)..1, g x = 0 := by
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul, hint, mul_zero]
  have hae := hcore n hn g hg_mem hg_norm hg_int
  filter_upwards [hae] with α hα
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  obtain ⟨K0, hK0⟩ := exists_nat_gt (2 * c / ε)
  set K : ℕ := max K0 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have h2cK : 2 * c / (K : ℝ) ≤ ε := by
    have hK0' : 2 * c / ε < (K : ℝ) := lt_of_lt_of_le hK0 (by exact_mod_cast le_max_left K0 1)
    rw [div_le_iff₀ hK_pos]
    have := (div_lt_iff₀ hε).mp hK0'
    linarith
  obtain ⟨N₀, hN₀⟩ := hα K hK1
  refine eventually_atTop.mpr ⟨max N₀ 16, fun N hN => ?_⟩
  have hNN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hbound := hN₀ N hNN0
  have hps_eq : Erdos995.partialSum n g α N = c⁻¹ * Erdos995.partialSum n f α N := by
    unfold Erdos995.partialSum
    dsimp only [g]
    rw [← Finset.mul_sum]
  rw [hps_eq] at hbound
  have hnatlog : ∀ m : ℕ, 1 ≤ m → (Nat.log 2 m : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := by
    intro m hm
    rw [le_div_iff₀ hlog2_pos]
    have hpow : (2 : ℝ) ^ (Nat.log 2 m) ≤ (m : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at hlog
  have hlogN_ge1 : 1 ≤ Nat.log 2 N := by
    have h4 : 4 ≤ Nat.log 2 N := by
      rw [Nat.le_log_iff_pow_le (by omega) (by omega)]
      norm_num
      omega
    omega
  have hlogN_gt_e : Real.exp 1 < Real.log (N : ℝ) := by
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    have hlog16 : Real.log 16 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h16
    have h16eq : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have he := Real.exp_one_lt_d9
    have hl2 := Real.log_two_gt_d9
    linarith
  have hloglog_gt1 : 1 < Real.log (Real.log (N : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hlogN_gt_e
  have hloglog_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hnatlog_le_2log : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h1 := hnatlog N (by omega)
    have h2 : Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by linarith [Real.exp_pos 1]
      nlinarith
    exact le_trans h1 h2
  have hloglog_nat : (Nat.log 2 (Nat.log 2 N) : ℝ) ≤ 4 * Real.log (Real.log (N : ℝ)) := by
    have h1 := hnatlog (Nat.log 2 N) hlogN_ge1
    have h2 : Real.log (Nat.log 2 N : ℝ) ≤ Real.log (2 * Real.log (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < Nat.log 2 N)) hnatlog_le_2log
    rw [Real.log_mul (by norm_num) (by linarith [Real.exp_pos 1])] at h2
    have hl2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h3 : Real.log (Nat.log 2 N : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)) := by linarith
    have h4 : Real.log (Nat.log 2 N : ℝ) / Real.log 2 ≤ 2 * Real.log (Nat.log 2 N : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]
      have hnn : 0 ≤ Real.log (Nat.log 2 N : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hlogN_ge1)
      nlinarith
    linarith
  have hsq : (Erdos995.partialSum n f α N) ^ 2 ≤
      (ε * ((N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ))))) ^ 2 := by
    have h1 : (K : ℝ) ^ 2 * (c⁻¹ * Erdos995.partialSum n f α N) ^ 2 ≤
        (N : ℝ) ^ 2 * (4 * Real.log (Real.log (N : ℝ))) :=
      le_trans hbound (mul_le_mul_of_nonneg_left hloglog_nat (by positivity))
    have h2 : (Erdos995.partialSum n f α N) ^ 2 ≤
        (2 * c / (K : ℝ)) ^ 2 * ((N : ℝ) ^ 2 * Real.log (Real.log (N : ℝ))) := by
      have hrew : (K : ℝ) ^ 2 * (c⁻¹ * Erdos995.partialSum n f α N) ^ 2 =
          ((K : ℝ) / c) ^ 2 * (Erdos995.partialSum n f α N) ^ 2 := by
        field_simp [hc_pos.ne']
      rw [hrew] at h1
      have hKc_pos : 0 < ((K : ℝ) / c) ^ 2 := by positivity
      have hdiv := div_le_div_of_nonneg_right h1 hKc_pos.le
      have hL : ((K : ℝ) / c) ^ 2 * (Erdos995.partialSum n f α N) ^ 2 / ((K : ℝ) / c) ^ 2 =
          (Erdos995.partialSum n f α N) ^ 2 := by
        field_simp [hK_pos.ne', hc_pos.ne']
      have hR : (N : ℝ) ^ 2 * (4 * Real.log (Real.log (N : ℝ))) / ((K : ℝ) / c) ^ 2 =
          (2 * c / (K : ℝ)) ^ 2 * ((N : ℝ) ^ 2 * Real.log (Real.log (N : ℝ))) := by
        field_simp [hK_pos.ne', hc_pos.ne']
        ring
      linarith
    have h3 : (2 * c / (K : ℝ)) ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2cK 2
    have h4 : (ε * ((N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ))))) ^ 2 =
        ε ^ 2 * ((N : ℝ) ^ 2 * Real.log (Real.log (N : ℝ))) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hloglog_pos.le]
    rw [h4]
    exact le_trans h2 (mul_le_mul_of_nonneg_right h3 (by positivity))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  rw [← sq_abs] at hsq
  exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) hsq
