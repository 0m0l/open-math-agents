import OMAReductions.R_OeisA115366_conjecture_R2

open Filter Topology

theorem OMA.solution :
    OMA.R_OeisA115366_conjecture_R2.H1 := by
  intro hcore
  let u : ℕ → ℝ := fun n => (OeisA115366.a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ)
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, Nat.cast_zero] at hk
      linarith [div_pos one_pos hε]
    have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    obtain ⟨N, hN⟩ := hcore k hk_pos
    refine ⟨N, fun m hm n hn => ?_⟩
    obtain ⟨hpn, _, _, hdiff⟩ := hN m hm n hn
    obtain ⟨hpm, _, _, _⟩ := hN n hn m hm
    have hpmR : (0 : ℝ) < (Nat.primeCounting' (10 ^ m) : ℝ) := Nat.cast_pos.mpr hpm
    have hpnR : (0 : ℝ) < (Nat.primeCounting' (10 ^ n) : ℝ) := Nat.cast_pos.mpr hpn
    rw [Real.dist_eq]
    have hsub : u m - u n =
        ((OeisA115366.a m : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) -
          (OeisA115366.a n : ℝ) * (Nat.primeCounting' (10 ^ m) : ℝ)) /
        ((Nat.primeCounting' (10 ^ m) : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ)) := by
      dsimp only [u]
      field_simp [hpmR.ne', hpnR.ne']
    rw [hsub, abs_div, abs_of_pos (mul_pos hpmR hpnR)]
    have hdiffR : (k : ℝ) * |(OeisA115366.a m : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) -
        (OeisA115366.a n : ℝ) * (Nat.primeCounting' (10 ^ m) : ℝ)| ≤
        (Nat.primeCounting' (10 ^ m) : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) := by
      exact_mod_cast hdiff
    have hle : |(OeisA115366.a m : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) -
        (OeisA115366.a n : ℝ) * (Nat.primeCounting' (10 ^ m) : ℝ)| /
        ((Nat.primeCounting' (10 ^ m) : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ)) ≤
        1 / (k : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hpmR hpnR) hk_posR]
      linarith
    have hlt : 1 / (k : ℝ) < ε := by
      rw [div_lt_iff₀ hk_posR]
      have h1 := (div_lt_iff₀ hε).mp hk
      linarith
    exact lt_of_le_of_lt hle hlt
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨N1, hN1⟩ := hcore 1 Nat.one_pos
  have hlo : ∀ᶠ n in atTop, (1.77 : ℝ) ≤ u n := by
    rw [eventually_atTop]
    refine ⟨N1, fun n hn => ?_⟩
    obtain ⟨hpn, h177, _, _⟩ := hN1 n hn n hn
    have hpnR : (0 : ℝ) < (Nat.primeCounting' (10 ^ n) : ℝ) := Nat.cast_pos.mpr hpn
    dsimp only [u]
    rw [le_div_iff₀ hpnR]
    have h177R : (177 : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) ≤
        100 * (OeisA115366.a n : ℝ) := by exact_mod_cast h177
    linarith
  have hhi : ∀ᶠ n in atTop, u n ≤ (1.78 : ℝ) := by
    rw [eventually_atTop]
    refine ⟨N1, fun n hn => ?_⟩
    obtain ⟨hpn, _, h178, _⟩ := hN1 n hn n hn
    have hpnR : (0 : ℝ) < (Nat.primeCounting' (10 ^ n) : ℝ) := Nat.cast_pos.mpr hpn
    dsimp only [u]
    rw [div_le_iff₀ hpnR]
    have h178R : (100 : ℝ) * (OeisA115366.a n : ℝ) ≤
        178 * (Nat.primeCounting' (10 ^ n) : ℝ) := by exact_mod_cast h178
    linarith
  exact ⟨L, hL, ge_of_tendsto hL hlo, le_of_tendsto hL hhi⟩
