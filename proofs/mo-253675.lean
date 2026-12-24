import OMAStatements.S_mo_253675

open OMA.S_mo_253675

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253675.main) := by
  intro h
  have hb : Bornology.IsBounded ((fun q : ℚ => (q:ℝ)) '' Set.Icc (0:ℚ) 1) := by
    apply (Metric.isBounded_Icc (0:ℝ) 1).subset
    rintro _ ⟨q, ⟨h0, h1⟩, rfl⟩
    exact ⟨(by exact_mod_cast h0 : (0:ℝ) ≤ (q:ℝ)), (by exact_mod_cast h1 : (q:ℝ) ≤ 1)⟩
  have hd : dimH ((fun q : ℚ => (q:ℝ)) '' Set.Icc (0:ℚ) 1) = 0 :=
    ((Set.to_countable _).image _).dimH_zero
  obtain ⟨C, hC, δ, hδ, hε⟩ := h _ hb hd
  have hε0 : 0 < min (δ/2) (1/(2*(C+1))) := lt_min (by linarith) (by positivity)
  have hεδ : min (δ/2) (1/(2*(C+1))) < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεC : min (δ/2) (1/(2*(C+1))) ≤ 1/(2*(C+1)) := min_le_right _ _
  generalize min (δ/2) (1/(2*(C+1))) = ε at hε0 hεδ hεC
  have key := hε ε hε0 hεδ
  have hsub : Set.Icc (0:ℝ) 1 ⊆
      {x : ℝ | ∃ y ∈ (fun q : ℚ => (q:ℝ)) '' Set.Icc (0:ℚ) 1, dist x y < ε} := by
    rintro x ⟨hx0, hx1⟩
    have hlt : max 0 (x - ε) < min 1 (x + ε) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨by norm_num, by linarith⟩, by linarith, by linarith⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    rw [max_lt_iff] at hq1
    rw [lt_min_iff] at hq2
    refine ⟨(q:ℝ), ⟨q, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · exact_mod_cast hq1.1.le
    · exact_mod_cast hq2.1.le
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hq1.2, hq2.2]
  have h1 : (1:ENNReal) ≤ ENNReal.ofReal (C * ε) := by
    have hm := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
    rw [Real.volume_Icc] at hm
    simpa using hm.trans key
  have hCε : C * ε < 1 := by
    calc C * ε ≤ C * (1/(2*(C+1))) := mul_le_mul_of_nonneg_left hεC hC
      _ < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
  have hlt1 : ENNReal.ofReal (C*ε) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hCε
  exact absurd h1 (not_le.2 hlt1)
