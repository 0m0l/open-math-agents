import OMAReductions.R_mo_400861_R1_H2_R1

open MeasureTheory

theorem OMA.solution : OMA.R_mo_400861_R1_H2_R1.H1 := by
  intro opt hopt
  let ν : Measure ℝ := ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1)
  let μrow : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 => ν
  let μ : Measure (Fin 2 → Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 => μrow
  have hvol_Icc : (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) = 2 := by
    rw [Real.volume_Icc]
    norm_num
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    change ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) Set.univ = 1
    rw [ProbabilityTheory.cond_apply (by simp : MeasurableSet (Set.Icc (-1 : ℝ) 1))]
    rw [Set.inter_univ, hvol_Icc]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  haveI : IsProbabilityMeasure ν := hν_prob
  haveI : IsProbabilityMeasure μrow := inferInstance
  haveI : IsProbabilityMeasure μ := inferInstance
  let B0 : Set (Fin 2 → ℝ) :=
    Set.univ.pi fun j : Fin 2 => if j = 0 then Set.Ioo (1 / 2 : ℝ) 1 else Set.Ioo (-1 : ℝ) (-1 / 2)
  let B1 : Set (Fin 2 → ℝ) :=
    Set.univ.pi fun j : Fin 2 => if j = 0 then Set.Ioo (-1 : ℝ) (-1 / 2) else Set.Ioo (1 / 2 : ℝ) 1
  let B : Set (Fin 2 → Fin 2 → ℝ) :=
    Set.univ.pi fun i : Fin 2 => if i = 0 then B0 else B1
  have hB0_meas : MeasurableSet B0 := by
    refine MeasurableSet.univ_pi fun j => ?_
    fin_cases j <;> simp [measurableSet_Ioo]
  have hB1_meas : MeasurableSet B1 := by
    refine MeasurableSet.univ_pi fun j => ?_
    fin_cases j <;> simp [measurableSet_Ioo]
  have hB_meas : MeasurableSet B := by
    refine MeasurableSet.univ_pi fun i => ?_
    fin_cases i <;> simp [hB0_meas, hB1_meas]
  have hν_pos_pos : 0 < ν (Set.Ioo (1 / 2 : ℝ) 1) := by
    change 0 < ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) (Set.Ioo (1 / 2 : ℝ) 1)
    rw [ProbabilityTheory.cond_apply (by simp : MeasurableSet (Set.Icc (-1 : ℝ) 1))]
    have hsub : Set.Icc (-1 : ℝ) 1 ∩ Set.Ioo (1 / 2 : ℝ) 1 = Set.Ioo (1 / 2 : ℝ) 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioo]; constructor
      · exact And.right
      · intro h; exact ⟨⟨by linarith, by linarith⟩, h⟩
    rw [hsub, hvol_Icc, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by norm_num)) (by norm_num)
  have hν_neg_pos : 0 < ν (Set.Ioo (-1 : ℝ) (-1 / 2)) := by
    change 0 < ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) (Set.Ioo (-1 : ℝ) (-1 / 2))
    rw [ProbabilityTheory.cond_apply (by simp : MeasurableSet (Set.Icc (-1 : ℝ) 1))]
    have hsub : Set.Icc (-1 : ℝ) 1 ∩ Set.Ioo (-1 : ℝ) (-1 / 2) = Set.Ioo (-1 : ℝ) (-1 / 2) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioo]; constructor
      · exact And.right
      · intro h; exact ⟨⟨by linarith, by linarith⟩, h⟩
    rw [hsub, hvol_Icc, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by norm_num)) (by norm_num)
  have hB0_pos : 0 < μrow B0 := by
    rw [Measure.pi_pi]
    rw [Fin.prod_univ_two]
    exact ENNReal.mul_pos hν_pos_pos.ne' hν_neg_pos.ne'
  have hB1_pos : 0 < μrow B1 := by
    rw [Measure.pi_pi]
    rw [Fin.prod_univ_two]
    exact ENNReal.mul_pos hν_neg_pos.ne' hν_pos_pos.ne'
  have hB_pos : 0 < μ B := by
    rw [Measure.pi_pi]
    rw [Fin.prod_univ_two]
    exact ENNReal.mul_pos hB0_pos.ne' hB1_pos.ne'
  -- Pointwise lower bound: 1 + indicator_B 1 <= support card of opt A
  have hpt : ∀ A : Fin 2 → Fin 2 → ℝ,
      (1 : ENNReal) + B.indicator (fun _ => (1 : ENNReal)) A ≤
        ((Finset.univ.filter fun i => opt A i ≠ 0).card : ENNReal) := by
    intro A
    obtain ⟨hnonneg, hsum, hoptA⟩ := hopt A
    have hge1 : 1 ≤ (Finset.univ.filter fun i => opt A i ≠ 0).card := by
      by_contra hlt
      have hempty : (Finset.univ.filter fun i => opt A i ≠ 0) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      have hall0 : ∀ i : Fin 2, opt A i = 0 := by
        intro i
        by_contra hne
        have : i ∈ Finset.univ.filter fun i => opt A i ≠ 0 := by simp [hne]
        rw [hempty] at this
        simp at this
      have : ∑ i : Fin 2, opt A i = 0 := by simp [hall0]
      linarith
    by_cases hA : A ∈ B
    · rw [Set.indicator_of_mem hA]
      have hge2 : 2 ≤ (Finset.univ.filter fun i => opt A i ≠ 0).card := by
        have hA00 : 1 / 2 < A 0 0 := (hA 0 (Set.mem_univ 0) 0 (Set.mem_univ 0)).1
        have hA01 : A 0 1 < -1 / 2 := (hA 0 (Set.mem_univ 0) 1 (Set.mem_univ 1)).2
        have hA10 : A 1 0 < -1 / 2 := (hA 1 (Set.mem_univ 1) 0 (Set.mem_univ 0)).2
        have hA11 : 1 / 2 < A 1 1 := (hA 1 (Set.mem_univ 1) 1 (Set.mem_univ 1)).1
        have hA01_lo : -1 < A 0 1 := (hA 0 (Set.mem_univ 0) 1 (Set.mem_univ 1)).1
        have hA10_lo : -1 < A 1 0 := (hA 1 (Set.mem_univ 1) 0 (Set.mem_univ 0)).1
        let x : Fin 2 → ℝ := fun _ => 1 / 2
        obtain ⟨y, hy_nn, hy_sum, hy_ineq⟩ := hoptA x (fun _ => by norm_num) (by simp [x])
        have hval_x : -1 / 4 < ∑ i : Fin 2, ∑ j : Fin 2, x i * A i j * y j := by
          have hy0 : 0 ≤ y 0 := hy_nn 0
          have hy1 : 0 ≤ y 1 := hy_nn 1
          have hys : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hy_sum
          simp only [x, Fin.sum_univ_two]
          have hc0 : -1 / 4 < (1 / 2) * A 0 0 + (1 / 2) * A 1 0 := by linarith
          have hc1 : -1 / 4 < (1 / 2) * A 0 1 + (1 / 2) * A 1 1 := by linarith
          have hrw : 1 / 2 * A 0 0 * y 0 + 1 / 2 * A 0 1 * y 1 + (1 / 2 * A 1 0 * y 0 + 1 / 2 * A 1 1 * y 1) =
              ((1 / 2) * A 0 0 + (1 / 2) * A 1 0) * y 0 + ((1 / 2) * A 0 1 + (1 / 2) * A 1 1) * y 1 := by ring
          rw [hrw]
          by_cases hy0p : 0 < y 0
          · nlinarith
          · have hy0z : y 0 = 0 := by linarith
            have hy11 : y 1 = 1 := by linarith
            rw [hy0z, hy11]; linarith
        have hne0 : opt A 0 ≠ 0 := by
          intro h0
          have h1 : opt A 1 = 1 := by
            have := hsum; simp only [Fin.sum_univ_two] at this; linarith
          have hineq := hy_ineq (fun j => if j = 0 then 1 else 0)
            (fun j => by fin_cases j <;> norm_num)
            (by simp)
          simp only [x, Fin.sum_univ_two, h0, h1] at hineq hval_x
          norm_num at hineq
          linarith
        have hne1 : opt A 1 ≠ 0 := by
          intro h1
          have h0 : opt A 0 = 1 := by
            have := hsum; simp only [Fin.sum_univ_two] at this; linarith
          have hineq := hy_ineq (fun j => if j = 1 then 1 else 0)
            (fun j => by fin_cases j <;> norm_num)
            (by simp)
          simp only [x, Fin.sum_univ_two, h0, h1] at hineq hval_x
          norm_num at hineq
          linarith
        have hfull : (Finset.univ.filter fun i => opt A i ≠ 0) = Finset.univ := by
          ext i; fin_cases i <;> simp [hne0, hne1]
        rw [hfull, Finset.card_univ, Fintype.card_fin]
      have : (1 : ENNReal) + 1 = 2 := by norm_num
      rw [this]
      exact_mod_cast hge2
    · rw [Set.indicator_of_notMem hA, add_zero]
      exact_mod_cast hge1
  have hLHS : (2 : ENNReal) / 2 = 1 := by
    exact ENNReal.div_self (by norm_num) (by norm_num)
  rw [hLHS]
  calc (1 : ENNReal)
      < 1 + μ B := by
        simpa [add_zero] using (ENNReal.add_lt_add_left (ENNReal.one_ne_top) hB_pos)
    _ = ∫⁻ _A, (1 : ENNReal) ∂μ + ∫⁻ A, B.indicator (fun _ => (1 : ENNReal)) A ∂μ := by
        rw [lintegral_const, measure_univ, mul_one, lintegral_indicator hB_meas,
          setLIntegral_one]
    _ = ∫⁻ A, ((1 : ENNReal) + B.indicator (fun _ => (1 : ENNReal)) A) ∂μ := by
        rw [← lintegral_add_left measurable_const]
    _ ≤ ∫⁻ A, ((Finset.univ.filter fun i => opt A i ≠ 0).card : ENNReal) ∂μ :=
        lintegral_mono hpt
