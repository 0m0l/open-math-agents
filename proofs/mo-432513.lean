import OMAStatements.S_mo_432513

open MeasureTheory ProbabilityTheory Set Finset

theorem OMA.solution : type_of% @OMA.S_mo_432513.main := by
  classical
  intro Ω _ μ _ M X hI hX hLaw times b
  let D : Set (ℕ → ℝ) := {f | ∀ t ∈ times, b t < f t}
  have hD : MeasurableSet D := by
    change MeasurableSet {f : ℕ → ℝ | ∀ t ∈ times, b t < f t}
    rw [show {f : ℕ → ℝ | ∀ t ∈ times, b t < f t} =
        ⋂ t ∈ times, (fun f : ℕ → ℝ => f t) ⁻¹' Ioi (b t) by ext; simp]
    exact times.measurableSet_biInter fun t _ => (measurable_pi_apply t) measurableSet_Ioi
  have he :
      {ω | ∀ t ∈ times, b t < univ.inf' univ_nonempty (fun i : Fin (M + 1) => X i ω t)} =
        ⋂ i, (X i) ⁻¹' D := by
    ext ω
    simp [D, lt_inf'_iff]
    grind
  rw [he, hI.meas_iInter (s := fun i => X i ⁻¹' D) (fun i => ⟨D, hD, rfl⟩)]
  have hh (i : Fin (M+1)) : μ (X i ⁻¹' D) = μ (X 0 ⁻¹' D) := by
    rw [← Measure.map_apply (hX i) hD, hLaw i, Measure.map_apply (hX 0) hD]
  simp only [hh, prod_const, card_univ, Fintype.card_fin]
  rfl
