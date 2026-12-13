import OMAStatements.S_mo_124188
import Mathlib

open MeasureTheory ProbabilityTheory Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124188.main) := by
  classical
  intro hmain
  -- the law: fair coin on Bool
  set μ : Measure Bool := (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false) with hμ
  have : IsProbabilityMeasure μ := by
    constructor
    simp only [hμ, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem,
      Set.mem_univ, smul_eq_mul]
    rw [one_add_one_eq_two]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  obtain ⟨Ω, mΩ, P, Y, hYm, hYlaw, hYind, hP⟩ := exists_iid (ℕ × ℕ) μ
  let s : Bool → ℂ := fun b => if b then 1 else -1
  have hs : Measurable s := measurable_of_countable _
  let X : ℕ × ℕ → Ω → ℂ := fun i ω => s (Y i ω)
  have hXm : ∀ i, Measurable (X i) := fun i => hs.comp (hYm i)
  have hXind : iIndepFun X P := hYind.comp (fun _ => s) (fun _ => hs)
  have hXid : ∀ i, IdentDistrib (X i) (X (0, 0)) P P := by
    intro i
    have h : IdentDistrib (Y i) (Y (0, 0)) P P :=
      ⟨(hYm i).aemeasurable, (hYm (0, 0)).aemeasurable,
        (hYlaw i).map_eq.trans (hYlaw (0, 0)).map_eq.symm⟩
    exact h.comp hs
  have hmean : (∫ ω, X (0, 0) ω ∂P) = 0 := by
    have := (hYlaw (0, 0)).integral_comp (f := s) hs.aestronglyMeasurable
    simp only [Function.comp_def] at this
    show (∫ ω, s (Y (0, 0) ω) ∂P) = 0
    rw [this, hμ, integral_smul_measure, integral_add_measure, integral_dirac, integral_dirac]
    · simp [s]
    · exact integrable_dirac (by simp)
    · exact integrable_dirac (by simp)
  have hnorm : ∀ b, ‖s b‖ = 1 := by intro b; cases b <;> simp [s]
  have hvar : (∫ ω, ‖X (0, 0) ω‖ ^ 2 ∂P) = 1 := by
    simp [X, hnorm]
  -- the countable set of all possible eigenvalues
  let A : (n : ℕ) → (Fin n → Fin n → Bool) → Matrix (Fin n) (Fin n) ℂ :=
    fun n M i j => s (M i j) / (Real.sqrt (n : ℝ) : ℂ)
  let S : Set ℂ := ⋃ n : ℕ, ⋃ M : Fin n → Fin n → Bool, {z | z ∈ (A n M).charpoly.roots}
  have hS : S.Countable := by
    refine Set.countable_iUnion fun n => Set.countable_iUnion fun M => ?_
    exact (Multiset.finite_toSet _).countable
  have hS0 : volume S = 0 := hS.measure_zero _
  have hB : volume (Metric.closedBall (0 : ℂ) 1) = (NNReal.pi : ENNReal) := by
    rw [Complex.volume_closedBall]; simp
  have hpi : (0 : ENNReal) < (NNReal.pi : ENNReal) := by
    simp [NNReal.pi_pos]
  obtain ⟨U, hSU, hU, hUlt⟩ := S.exists_isOpen_lt_of_lt _ (hS0 ▸ hpi)
  have hF : IsClosed Uᶜ := hU.isClosed_compl
  have key := hmain Ω P X hXm hXind hXid hmean hvar Uᶜ hF
  have hzero : ∀ ω n, OMA.S_mo_124188.spectralMass X n ω Uᶜ = 0 := by
    intro ω n
    have hroots : ∀ z ∈ (A n (fun i j => Y (i.val, j.val) ω)).charpoly.roots, z ∉ Uᶜ := by
      intro z hz hzU
      exact hzU (hSU (Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨_, hz⟩⟩))
    unfold OMA.S_mo_124188.spectralMass
    simp only
    rw [div_eq_zero_iff]; left
    norm_cast
    rw [Multiset.card_eq_zero]
    convert (Multiset.filter_eq_nil (p := fun z => z ∈ Uᶜ)).2 (fun z hz => hroots z hz)
  obtain ⟨ω, hω⟩ := key.exists
  simp only [hzero] at hω
  have hlim := tendsto_nhds_unique hω tendsto_const_nhds
  have hpos : 0 < (volume (Uᶜ ∩ Metric.closedBall (0 : ℂ) 1)).toReal / Real.pi := by
    apply div_pos _ Real.pi_pos
    have hle : volume (Metric.closedBall (0 : ℂ) 1) ≤ volume (Uᶜ ∩ Metric.closedBall (0 : ℂ) 1) + volume U := by
      calc volume (Metric.closedBall (0 : ℂ) 1) ≤ volume ((Uᶜ ∩ Metric.closedBall (0 : ℂ) 1) ∪ U) := by
            apply measure_mono
            intro z hz
            by_cases h : z ∈ U
            · exact Or.inr h
            · exact Or.inl ⟨h, hz⟩
        _ ≤ _ := measure_union_le _ _
    have hne : volume (Uᶜ ∩ Metric.closedBall (0 : ℂ) 1) ≠ 0 := by
      intro h0
      rw [h0, zero_add, hB] at hle
      exact absurd hUlt (not_lt.2 hle)
    have hfin : volume (Uᶜ ∩ Metric.closedBall (0 : ℂ) 1) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hB]; simp) (measure_mono Set.inter_subset_right)
    exact ENNReal.toReal_pos hne hfin
  linarith
