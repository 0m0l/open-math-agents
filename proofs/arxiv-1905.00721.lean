import OMAStatements.S_arxiv_1905_00721

open OMA.S_arxiv_1905_00721 Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00721.main := by
  intro d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have ha_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro v hv0 hrec
    have hv_pos : ∀ k, 0 < v k := by
      intro k
      induction k with
      | zero => linarith
      | succ k ih =>
        rw [hrec k]
        positivity
    have hinv : ∀ k, (v k)⁻¹ - ((d : ℝ) * ((d : ℝ) + 1))⁻¹ =
        (((d : ℝ) + 1)⁻¹) ^ k * ((v 0)⁻¹ - ((d : ℝ) * ((d : ℝ) + 1))⁻¹) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hvk : v k ≠ 0 := ne_of_gt (hv_pos k)
        have hda : (d : ℝ) + 1 ≠ 0 := ne_of_gt ha_pos
        have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
        have hdenom : (d : ℝ) + 1 + v k ≠ 0 := by linarith [hv_pos k]
        have hstep : (v (k + 1))⁻¹ = ((d : ℝ) + 1)⁻¹ * (v k)⁻¹ + (((d : ℝ) + 1) ^ 2)⁻¹ := by
          rw [hrec k]
          field_simp
        have hdiff : (v (k + 1))⁻¹ - ((d : ℝ) * ((d : ℝ) + 1))⁻¹ =
            ((d : ℝ) + 1)⁻¹ * ((v k)⁻¹ - ((d : ℝ) * ((d : ℝ) + 1))⁻¹) := by
          rw [hstep]
          field_simp
          ring
        rw [hdiff, ih, pow_succ']
        ring
    have hpow : Tendsto (fun k : ℕ => (((d : ℝ) + 1)⁻¹) ^ k) atTop (𝓝 0) := by
      apply tendsto_pow_atTop_nhds_zero_of_lt_one
      · positivity
      · have h1 : (1 : ℝ) < (d : ℝ) + 1 := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        exact inv_lt_one_of_one_lt₀ h1
    have hinv_tendsto : Tendsto (fun k => (v k)⁻¹) atTop (𝓝 (((d : ℝ) * ((d : ℝ) + 1))⁻¹)) := by
      have h1 : Tendsto (fun k => (((d : ℝ) + 1)⁻¹) ^ k * ((v 0)⁻¹ - ((d : ℝ) * ((d : ℝ) + 1))⁻¹) +
          ((d : ℝ) * ((d : ℝ) + 1))⁻¹) atTop
          (𝓝 (0 * ((v 0)⁻¹ - ((d : ℝ) * ((d : ℝ) + 1))⁻¹) + ((d : ℝ) * ((d : ℝ) + 1))⁻¹)) :=
        (hpow.mul_const _).add tendsto_const_nhds
      rw [zero_mul, zero_add] at h1
      refine h1.congr fun k => ?_
      linarith [hinv k]
    have hv_tendsto : Tendsto v atTop (𝓝 ((d : ℝ) * ((d : ℝ) + 1))) := by
      have hne : ((d : ℝ) * ((d : ℝ) + 1))⁻¹ ≠ 0 := by positivity
      have h1 := hinv_tendsto.inv₀ hne
      rw [inv_inv] at h1
      exact h1.congr fun k => inv_inv (v k)
    refine ⟨hv_tendsto, ?_⟩
    have hnum : Tendsto (fun k => ((d : ℝ) + 1) * v k) atTop
        (𝓝 (((d : ℝ) + 1) * ((d : ℝ) * ((d : ℝ) + 1)))) :=
      hv_tendsto.const_mul _
    have hden : Tendsto (fun k => ((d : ℝ) + 1) + v k) atTop
        (𝓝 (((d : ℝ) + 1) + (d : ℝ) * ((d : ℝ) + 1))) :=
      tendsto_const_nhds.add hv_tendsto
    have hden_ne : ((d : ℝ) + 1) + (d : ℝ) * ((d : ℝ) + 1) ≠ 0 := by positivity
    have hdiv := hnum.div hden hden_ne
    have hval : ((d : ℝ) + 1) * ((d : ℝ) * ((d : ℝ) + 1)) /
        (((d : ℝ) + 1) + (d : ℝ) * ((d : ℝ) + 1)) = (d : ℝ) := by
      field_simp
      ring
    rw [hval] at hdiv
    exact hdiv
  · have hfac_succ : (((d + 1).factorial : ℕ) : ℝ) = ((d : ℝ) + 1) * ((d.factorial : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac_pos : (0 : ℝ) < ((d.factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos d
    have hden_pos : (0 : ℝ) < 1 + ((d.factorial : ℕ) : ℝ) := by linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold harmonicDegree
      rw [hfac_succ]
      have h1 : ((d : ℝ) + 1) * ((d.factorial : ℕ) : ℝ) + ((d : ℝ) + 1) ≠ 0 := by positivity
      have h2 : 1 + ((d.factorial : ℕ) : ℝ) ≠ 0 := ne_of_gt hden_pos
      field_simp
      ring
    · rw [le_div_iff₀ hden_pos, hfac_succ]
      have hd_le_fac : (d : ℝ) ≤ ((d.factorial : ℕ) : ℝ) := by
        cases d with
        | zero => omega
        | succ m =>
          rw [Nat.factorial_succ]
          have hm : (1 : ℝ) ≤ ((m.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos m
          push_cast
          nlinarith
      nlinarith
    · rw [div_lt_iff₀ hden_pos, hfac_succ]
      linarith
  · intro n v hn hv
    unfold harmonicDegree
    have hnv_pos : 0 < n + v := by linarith
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hnv_pos]
    nlinarith
