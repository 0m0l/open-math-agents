import OMAStatements.S_mo_198038

open OMA.S_mo_198038 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_198038.main := by
  classical
  intro Ω _ μ _ A hA c d U V hU hV hV0
  have hP : payoff μ A c d U V = c * ∫ ω in A, U ω ∂μ - d * ∫ ω in A, V ω ∂μ := by
    unfold payoff
    rw [integral_piecewise hA (hU.const_mul c).integrableOn
      (hV.const_mul d).integrableOn]
    rw [integral_const_mul, integral_const_mul,
      setIntegral_compl hA hV, hV0]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hP, integral_sub (hU.const_mul c).integrableOn
      (hV.const_mul d).integrableOn, integral_const_mul,
      integral_const_mul]
  · intro h
    rw [hP, h]
    ring
  · intro Z z hZm hZ hmeas
    have hB : MeasurableSet {ω | z ≤ Z ω} := measurableSet_le measurable_const hZm
    have hf : Integrable (fun ω => Z ω - z) μ :=
      hZ.sub (integrable_const z)
    have key : (∫ ω in A, (Z ω - z) ∂μ) ≤ ∫ ω in {ω | z ≤ Z ω}, (Z ω - z) ∂μ := by
      rw [← integral_indicator hA, ← integral_indicator hB]
      apply integral_mono (hf.indicator hA) (hf.indicator hB)
      intro ω
      by_cases h1 : ω ∈ A <;> by_cases h2 : z ≤ Z ω
      · have h2' : ω ∈ {ω | z ≤ Z ω} := h2
        simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2']
      · have h2' : ω ∉ {ω | z ≤ Z ω} := h2
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2']
        linarith [not_le.mp h2]
      · have h2' : ω ∈ {ω | z ≤ Z ω} := h2
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2']
        linarith
      · have h2' : ω ∉ {ω | z ≤ Z ω} := h2
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2']
    rw [integral_sub hZ.integrableOn (integrable_const z),
      integral_sub hZ.integrableOn (integrable_const z),
      setIntegral_const, setIntegral_const, hmeas] at key
    linarith
