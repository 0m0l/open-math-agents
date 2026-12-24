import OMAStatements.S_mo_457855

/-!
Source: https://mathoverflow.net/questions/457855
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Tail decay of n^k exp(-n) and the bound exp x at least x + 1.
-/

open OMA.S_mo_457855 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_457855.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k ε hε
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 := h.eventually (eventually_le_nhds hε)
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp h2
    refine ⟨N0, fun N hN n => ?_⟩
    unfold trunc
    split_ifs with hn
    · simpa using hε.le
    · have := hN0 n (by omega)
      simpa [a] using this
  · intro N t n h
    simp [evolve, trunc, not_le.mpr h]
  · intro t ht C
    obtain ⟨n, hn⟩ := exists_nat_gt (max (2 / t) C)
    have h1 : 2 / t < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
    have h2 : C < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    have h3 : 2 < (n : ℝ) * t := by rwa [div_lt_iff₀ ht] at h1
    have hn0 : (0 : ℝ) < n := by
      have : (0 : ℝ) < 2 / t := by positivity
      linarith
    refine ⟨n, ?_⟩
    have h4 : evolve a t n = Real.exp ((n : ℝ) ^ 2 * t - n) := by
      unfold evolve a
      rw [← Real.exp_add]
      ring_nf
    have h5 := Real.add_one_le_exp ((n : ℝ) ^ 2 * t - n)
    rw [h4]
    nlinarith [mul_pos hn0 (by linarith : (0 : ℝ) < (n : ℝ) * t - 2)]
