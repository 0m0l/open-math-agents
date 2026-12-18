import OMAStatements.S_mo_286295
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_286295.main := by
  open MeasureTheory Filter in
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := h 1
    norm_num at h1
  · intro u
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · have hne : u ≠ 0 := ne_of_lt hlt
      have hng : ¬ (0 < u) := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hne, hng]
      norm_num
    · simp
    · have hne : u ≠ 0 := ne_of_gt hgt
      have hnl : ¬ (u < 0) := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hne, hnl]
  · intro t C ht hIntU hIntS hle1 hvan
    have hbound : ∀ ε > 0, ∫ s in Set.Icc 0 t, ∫ u in Set.Icc 0 t, C ε s u ≤ 2 * ε * t := by
      intro ε hε
      have hinner : ∀ s ∈ Set.Icc 0 t, ∫ u in Set.Icc 0 t, C ε s u ≤ 2 * ε := by
        intro s hs
        let ind : ℝ → ℝ := Set.indicator (Set.Icc (s - ε) (s + ε)) (fun _ => (1 : ℝ))
        have hpw : ∀ u ∈ Set.Icc 0 t, C ε s u ≤ ind u := by
          intro u _
          by_cases hu : u ∈ Set.Icc (s - ε) (s + ε)
          · simp only [ind, Set.indicator_of_mem hu]
            exact hle1 ε hε s u
          · simp only [ind, Set.indicator_of_notMem hu]
            have habs : ε ≤ |s - u| := by
              simp only [Set.mem_Icc, not_and_or, not_le] at hu
              rcases hu with h1 | h2
              · rw [abs_of_pos (by linarith)]; linarith
              · rw [abs_of_neg (by linarith)]; linarith
            rw [hvan ε hε s u habs]
        have hind_int : IntegrableOn ind (Set.Icc 0 t) := by
          have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 t) :=
            integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          exact h1.indicator measurableSet_Icc
        have hstep1 : ∫ u in Set.Icc 0 t, C ε s u ≤ ∫ u in Set.Icc 0 t, ind u :=
          setIntegral_mono_on (hIntU ε hε s hs) hind_int measurableSet_Icc hpw
        have hstep2 : ∫ u in Set.Icc 0 t, ind u ≤ 2 * ε := by
          rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real_def]
          have hsub : Set.Icc (0 : ℝ) t ∩ Set.Icc (s - ε) (s + ε) ⊆ Set.Icc (s - ε) (s + ε) :=
            Set.inter_subset_right
          have hvol_le : volume (Set.Icc (0 : ℝ) t ∩ Set.Icc (s - ε) (s + ε)) ≤
              volume (Set.Icc (s - ε) (s + ε)) := measure_mono hsub
          have hfin : volume (Set.Icc (s - ε) (s + ε)) ≠ ⊤ := by
            rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
          have hreal := ENNReal.toReal_mono hfin hvol_le
          rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hreal
          linarith
        exact le_trans hstep1 hstep2
      have hconst_int : IntegrableOn (fun _ : ℝ => 2 * ε) (Set.Icc 0 t) :=
        integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      calc
        ∫ s in Set.Icc 0 t, ∫ u in Set.Icc 0 t, C ε s u
            ≤ ∫ _s in Set.Icc 0 t, (2 * ε) :=
              setIntegral_mono_on (hIntS ε hε) hconst_int measurableSet_Icc hinner
        _ = 2 * ε * t := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
                ENNReal.toReal_ofReal (by linarith)]
              ring
    refine ⟨hbound, ?_⟩
    intro hnonneg
    have hlim_rhs : Tendsto (fun ε : ℝ => 2 * ε * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcont : Continuous (fun ε : ℝ => 2 * ε * t) :=
        (continuous_const.mul continuous_id).mul continuous_const
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hnonneg ε hε
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hbound ε hε
