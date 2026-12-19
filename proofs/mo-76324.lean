import OMAStatements.S_mo_76324
import Mathlib

open OMA.S_mo_76324 MeasureTheory in
theorem X76324_half (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (c : ℝ × ℝ)
    (hμ : μ.map (reflection c) = μ) (L : ℝ × ℝ → ℝ) (hL : Continuous L)
    (hR : ∀ x, L (reflection c x) = 2 * L c - L x) :
    (L c ≤ 0 → (1 / 2 : ENNReal) ≤ μ {x | L x ≤ 0}) ∧
    (L c < 0 → [μ.IsOpenPosMeasure] → (1 / 2 : ENNReal) < μ {x | L x < 0}) := by
  have hRc : Continuous (reflection c) := by
    unfold reflection; fun_prop
  have hRm : Measurable (reflection c) := hRc.measurable
  have hpre : ∀ T : Set (ℝ × ℝ), MeasurableSet T → μ (reflection c ⁻¹' T) = μ T := by
    intro T hT
    rw [← Measure.map_apply hRm hT, hμ]
  constructor
  · intro hc
    set S := {x | L x ≤ 0} with hS
    have hSm : MeasurableSet S := measurableSet_le hL.measurable measurable_const
    have hsub : reflection c ⁻¹' Sᶜ ⊆ S := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_compl_iff, hS, Set.mem_ofPred_eq, not_le, hR] at hx
      simp only [hS, Set.mem_ofPred_eq]; linarith
    have h1 : μ Sᶜ ≤ μ S := by
      rw [← hpre Sᶜ hSm.compl]; exact measure_mono hsub
    have h2 : μ S + μ Sᶜ = 1 := by rw [measure_add_measure_compl hSm, measure_univ]
    apply ENNReal.div_le_of_le_mul
    calc (1 : ENNReal) = μ S + μ Sᶜ := h2.symm
      _ ≤ μ S + μ S := by gcongr
      _ = μ S * 2 := by rw [mul_two]
  · intro hc _
    set S := {x | L x < 0} with hS
    have hSm : MeasurableSet S := measurableSet_lt hL.measurable measurable_const
    set P := reflection c ⁻¹' Sᶜ with hP
    have hPm : MeasurableSet P := hRm hSm.compl
    have hsub : P ⊆ S := by
      intro x hx
      simp only [hP, Set.mem_preimage, Set.mem_compl_iff, hS, Set.mem_ofPred_eq, not_lt, hR] at hx
      simp only [hS, Set.mem_ofPred_eq]; linarith
    set U := {x | 2 * L c < L x ∧ L x < 0} with hU
    have hUo : IsOpen U :=
      (isOpen_lt continuous_const hL).inter (isOpen_lt hL continuous_const)
    have hUne : U.Nonempty := ⟨c, by simp only [hU, Set.mem_ofPred_eq]; constructor <;> linarith⟩
    have hUsub : U ⊆ S \ P := by
      intro x hx
      simp only [hU, Set.mem_ofPred_eq] at hx
      refine ⟨by simp only [hS, Set.mem_ofPred_eq]; exact hx.2, ?_⟩
      simp only [hP, Set.mem_preimage, Set.mem_compl_iff, hS, Set.mem_ofPred_eq, not_lt, hR, not_le]
      linarith
    have hpos : 0 < μ (S \ P) := lt_of_lt_of_le (hUo.measure_pos μ hUne) (measure_mono hUsub)
    have hsplit : μ S = μ P + μ (S \ P) := by
      rw [measure_sdiff hsub hPm.nullMeasurableSet (measure_ne_top μ _)]
      rw [add_tsub_cancel_of_le (measure_mono hsub)]
    have h1 : μ Sᶜ < μ S := by
      rw [← hpre Sᶜ hSm.compl, ← hP, hsplit]
      exact ENNReal.lt_add_right (measure_ne_top μ _) hpos.ne'
    have h2 : μ S + μ Sᶜ = 1 := by rw [measure_add_measure_compl hSm, measure_univ]
    apply ENNReal.div_lt_of_lt_mul
    calc (1 : ENNReal) = μ S + μ Sᶜ := h2.symm
      _ < μ S + μ S := ENNReal.add_lt_add_left (measure_ne_top μ _) h1
      _ = μ S * 2 := by rw [mul_two]

open OMA.S_mo_76324 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_76324.main := by
  intro μ _ _ c a hμ
  have key : ∀ i j : Fin 3, ∀ x,
      (fun y => squaredDistance y (a i) - squaredDistance y (a j)) (reflection c x) =
      2 * (fun y => squaredDistance y (a i) - squaredDistance y (a j)) c -
        (fun y => squaredDistance y (a i) - squaredDistance y (a j)) x := by
    intro i j x
    simp only [squaredDistance, reflection]; ring
  have hcont : ∀ i j : Fin 3,
      Continuous (fun y => squaredDistance y (a i) - squaredDistance y (a j)) := by
    intro i j; unfold squaredDistance; fun_prop
  constructor
  · obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
      (fun k => squaredDistance c (a k)) Finset.univ_nonempty
    refine ⟨i, fun j => ?_⟩
    have h := (X76324_half μ c hμ _ (hcont i j) (key i j)).1
      (by show _ - _ ≤ (0:ℝ); linarith [hi j (Finset.mem_univ _)])
    have e : {x | squaredDistance x (a i) ≤ squaredDistance x (a j)} =
        {x | squaredDistance x (a i) - squaredDistance x (a j) ≤ 0} := by
      ext x; simp only [Set.mem_ofPred_eq, sub_nonpos]
    rw [e]; exact h
  · intro i hi j hj
    have h := (X76324_half μ c hμ _ (hcont i j) (key i j)).2
      (by show _ - _ < (0:ℝ); linarith [hi j hj])
    have e : {x | squaredDistance x (a i) < squaredDistance x (a j)} =
        {x | squaredDistance x (a i) - squaredDistance x (a j) < 0} := by
      ext x; simp only [Set.mem_ofPred_eq, sub_neg]
    rw [e]; exact h
