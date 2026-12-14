import OMAStatements.S_mo_308849

open OMA.S_mo_308849
open MeasureTheory Set
open scoped ENNReal Function

theorem OMA.solution : type_of% @OMA.S_mo_308849.main := by
  classical
  intro Q hprob hcount hnonatomic
  letI : MeasurableSpace Cantor := borel Cantor
  letI : BorelSpace Cantor := ⟨rfl⟩
  have hA : IsSetAlgebra openAlgebra := isSetAlgebra_generateSetAlgebra
  have hgen : borel Cantor = MeasurableSpace.generateFrom openAlgebra := by
    unfold openAlgebra
    rw [generateFrom_generateSetAlgebra_eq]
    rfl
  have hsub := isSigmaSubadditive_of_addContent_iUnion_eq_tsum hA.isSetRing hcount
  let μ : Measure Cantor := Q.measure hA.isSetRing.isSetSemiring hgen.le hsub
  have hμ (s : Set Cantor) (hs : s ∈ openAlgebra) : μ s = Q s :=
    Q.measure_eq hA.isSetRing.isSetSemiring hgen hsub hs
  have huniv : μ univ = 1 := (hμ univ hA.univ_mem).trans hprob
  letI : IsFiniteMeasure μ := ⟨by rw [huniv]; exact ENNReal.one_lt_top⟩
  let F : BorelSet → ℝ := fun s => μ.real s.val
  have hF1 : μ.real univ = 1 := by simp [Measure.real, huniv]
  have hF : F ∈ extensions Q := by
    refine ⟨by simp [F, Measure.real], hF1, fun s => measureReal_nonneg, ?_, ?_⟩
    · intro s t hst
      exact measureReal_union hst t.property
    · intro s hs
      change (μ s.val).toReal = (Q s.val).toReal
      rw [hμ _ hs]
  have huniq (P : BorelSet → ℝ) (hP : P ∈ extensions Q) : P = F := by
    rcases hP with ⟨hzero, hone, hnonneg, hadd, hext⟩
    have hmono (s t : BorelSet) (hst : s.val ⊆ t.val) : P s ≤ P t := by
      let d : BorelSet := ⟨t.val \ s.val, t.property.diff s.property⟩
      have he : (⟨s.val ∪ d.val, s.property.union d.property⟩ : BorelSet) = t := by
        apply Subtype.ext
        exact union_sdiff_cancel hst
      have ha := hadd s d disjoint_sdiff_right
      rw [he] at ha
      linarith [hnonneg d]
    have hupper (s : BorelSet) : P s ≤ F s := by
      by_contra! hlt
      have hr : μ s.val < ENNReal.ofReal (P s) := by
        apply (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mp
        rw [ENNReal.toReal_ofReal (hnonneg s)]
        exact hlt
      obtain ⟨U, hsu, hU, hltU⟩ := s.val.exists_isOpen_lt_of_lt _ hr
      let u : BorelSet := ⟨U, hU.measurableSet⟩
      have hu : U ∈ openAlgebra := self_subset_generateSetAlgebra hU
      have he : P u = (μ U).toReal := by
        rw [hμ _ hu]
        exact hext u hu
      have hlt' := (ENNReal.toReal_lt_toReal (measure_ne_top μ U) ENNReal.ofReal_ne_top).mpr hltU
      rw [ENNReal.toReal_ofReal (hnonneg s), ← he] at hlt'
      exact (not_lt_of_ge (hmono s u hsu)) hlt'
    funext s
    apply le_antisymm (hupper s)
    let c : BorelSet := ⟨s.valᶜ, s.property.compl⟩
    have he : (⟨s.val ∪ c.val, s.property.union c.property⟩ : BorelSet) =
        ⟨univ, MeasurableSet.univ⟩ := by
      apply Subtype.ext
      exact union_compl_self _
    have ha := hadd s c disjoint_compl_right
    rw [he, hone] at ha
    have hf := measureReal_add_measureReal_compl (μ := μ) s.property
    rw [hF1] at hf
    change F s + F c = 1 at hf
    linarith [hupper c]
  have hset : extensions Q = {F} := by
    ext P
    constructor
    · exact fun hp => Set.mem_singleton_iff.mpr (huniq P hp)
    · intro hp
      rw [Set.mem_singleton_iff.mp hp]
      exact hF
  rw [hset, extremePoints_singleton, encard_singleton]
