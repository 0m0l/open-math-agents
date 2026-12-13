import OMAReductions.R_oeis_a269238_R1

open OMA.S_oeis_a269238

theorem OMA.solution :
    OMA.R_oeis_a269238_R1.H1 := by
  intro hcore
  have himp : ∀ n : ℕ, a n < 4 * Nat.log 3 (e n) ^ 2 → (a n : ℝ) < 4 * Real.log (e n) ^ 2 := by
    intro n hn
    have hlog_pos : 0 < Nat.log 3 (e n) := by
      by_contra h0; push_neg at h0
      have : Nat.log 3 (e n) = 0 := by omega
      rw [this] at hn; simp at hn
    have he_ne : e n ≠ 0 := by
      intro h0; rw [h0] at hlog_pos; simp at hlog_pos
    have hlog3_le : (Nat.log 3 (e n) : ℝ) ≤ Real.log (e n) := by
      have hpow : (3 : ℝ) ^ Nat.log 3 (e n) ≤ (e n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 3 he_ne
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      have h1 : 1 ≤ Real.log 3 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        exact Real.exp_one_lt_three.le
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 3 (e n))]
    have hnR : (a n : ℝ) < 4 * (Nat.log 3 (e n) : ℝ) ^ 2 := by exact_mod_cast hn
    have hsq : (Nat.log 3 (e n) : ℝ) ^ 2 ≤ Real.log (e n) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hlog3_le 2
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcore tendsto_const_nhds ?_ ?_
  · refine Filter.Eventually.of_forall fun N => ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    have hsub1 : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ a n < 4 * Nat.log 3 (e n) ^ 2} ⊆
        {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (a n : ℝ) < 4 * Real.log (e n) ^ 2} :=
      fun n hn => ⟨hn.1, hn.2.1, himp n hn.2.2⟩
    have hfin : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (a n : ℝ) < 4 * Real.log (e n) ^ 2}.Finite :=
      (Set.finite_Icc 1 N).subset fun n hn => ⟨hn.1, hn.2.1⟩
    exact_mod_cast Set.ncard_le_ncard hsub1 hfin
  · refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    rw [div_le_one hNpos]
    have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (a n : ℝ) < 4 * Real.log (e n) ^ 2} ⊆ Set.Icc 1 N :=
      fun n hn => ⟨hn.1, hn.2.1⟩
    have hle := Set.ncard_le_ncard hsub (Set.finite_Icc 1 N)
    have hIcc : (Set.Icc 1 N).ncard = N := by
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
    rw [hIcc] at hle
    exact_mod_cast hle
