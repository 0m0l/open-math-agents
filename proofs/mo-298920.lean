import OMAStatements.S_mo_298920

open MeasureTheory ProbabilityTheory OMA.S_mo_298920
open scoped NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298920.main) := by
  intro h
  obtain ⟨F, hF⟩ := h 1
  let P : Measure ℝ := gaussianReal 0 1
  have hlaw_id : HasLaw (id : ℝ → ℝ) P P :=
    ⟨aemeasurable_id, by simp⟩
  have hlaw_neg : HasLaw (fun x : ℝ => -x) P P := by
    refine ⟨measurable_neg.aemeasurable, ?_⟩
    simpa [P] using gaussianReal_map_neg (μ := 0) (v := 1)
  have h1 := hF ℝ P (fun _ => 0) (fun _ => 1) ![id, id]
    (fun i => by fin_cases i <;> exact hlaw_id)
  have h2 := hF ℝ P (fun _ => 0) (fun _ => 1) ![id, fun x => -x]
    (fun i => by fin_cases i; exact hlaw_id; exact hlaw_neg)
  have hzero : ∫ x, |x| ∂P = 0 := by
    simpa [sampleMax, ← abs_eq_max_neg, P, integral_id_gaussianReal] using
      congrArg Prod.fst (h2.symm.trans h1)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg x)
    (IsGaussian.integrable_id (μ := P)).norm).mp hzero
  have hv : variance (id : ℝ → ℝ) P = 0 :=
    (variance_congr (hae.mono fun _ e => abs_eq_zero.mp e)).trans (variance_zero P)
  simp [P, variance_id_gaussianReal] at hv
