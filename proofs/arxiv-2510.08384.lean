import OMAStatements.S_arxiv_2510_08384
import Mathlib

open OMA.S_arxiv_2510_08384 MeasureTheory

private lemma matAct_add (M : Matrix (Fin 2) (Fin 2) ℤ) (p q : T2) :
    matAct M (p + q) = matAct M p + matAct M q := by
  ext <;> simp [matAct] <;> abel

private lemma matAct_one (p : T2) : matAct (1 : Matrix (Fin 2) (Fin 2) ℤ) p = p := by
  ext <;> simp [matAct]

private lemma matAct_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (p : T2) :
    matAct M (matAct N p) = matAct (M * N) p := by
  apply Prod.ext
  · simp only [matAct, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [zsmul_add, add_zsmul, mul_zsmul]
    abel
  · simp only [matAct, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [zsmul_add, add_zsmul, mul_zsmul]
    abel

private lemma continuous_matAct (M : Matrix (Fin 2) (Fin 2) ℤ) : Continuous (matAct M) := by
  unfold matAct
  refine Continuous.prodMk ?_ ?_
  · exact (continuous_zsmul (M 0 0)).comp continuous_fst |>.add
      ((continuous_zsmul (M 0 1)).comp continuous_snd)
  · exact (continuous_zsmul (M 1 0)).comp continuous_fst |>.add
      ((continuous_zsmul (M 1 1)).comp continuous_snd)

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_08384.main := by
  intro A
  let φ : T2 ≃+ T2 :=
    { toFun := matAct A.1
      invFun := matAct (A⁻¹).1
      left_inv := fun p => by
        rw [matAct_mul]
        have hmul : (A⁻¹).1 * A.1 = 1 := by
          change (A⁻¹ * A).1 = 1
          rw [inv_mul_cancel]
          rfl
        rw [hmul, matAct_one]
      right_inv := fun p => by
        rw [matAct_mul]
        have hmul : A.1 * (A⁻¹).1 = 1 := by
          change (A * A⁻¹).1 = 1
          rw [mul_inv_cancel]
          rfl
        rw [hmul, matAct_one]
      map_add' := matAct_add A.1 }
  have hcont : Continuous φ := continuous_matAct A.1
  have hcont_symm : Continuous φ.symm := continuous_matAct (A⁻¹).1
  let e : T2 ≃ₜ+ T2 :=
    { toAddEquiv := φ
      continuous_toFun := hcont
      continuous_invFun := hcont_symm }
  have hprob_circle : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp only [ENNReal.ofReal_one, one_smul]
    infer_instance
  have hhaar_circle : Measure.IsAddHaarMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp only [ENNReal.ofReal_one, one_smul]
    infer_instance
  have hprob_T2 : IsProbabilityMeasure (volume : Measure T2) := by
    refine ⟨?_⟩
    rw [show (Set.univ : Set T2) = Set.univ ×ˢ Set.univ from Set.univ_prod_univ.symm]
    exact by
      change ((volume : Measure (AddCircle (1 : ℝ))).prod
        (volume : Measure (AddCircle (1 : ℝ)))) (Set.univ ×ˢ Set.univ) = 1
      rw [Measure.prod_prod, measure_univ, mul_one]
  have hhaar_T2 : Measure.IsAddHaarMeasure (volume : Measure T2) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hhaar_map : Measure.IsAddHaarMeasure ((volume : Measure T2).map e) :=
    e.isAddHaarMeasure_map volume
  have hprob_map : IsProbabilityMeasure ((volume : Measure T2).map e) := by
    refine ⟨?_⟩
    have hmeas_e : Measurable (⇑e) := hcont.measurable
    rw [Measure.map_apply hmeas_e MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hmap_eq : (volume : Measure T2).map e = volume :=
    Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure ((volume : Measure T2).map e) volume
  have hmp_T2 : MeasurePreserving φ volume volume :=
    ⟨hcont.measurable, hmap_eq⟩
  have hmp_prod : MeasurePreserving (Prod.map φ (id : UnitI → UnitI)) volume volume :=
    hmp_T2.prod (MeasurePreserving.id volume)
  refine ⟨φ, fun _ => rfl, hcont, hcont_symm, hmp_T2, hmp_prod, ?_⟩
  intro B p
  exact matAct_mul A.1 B.1 p
