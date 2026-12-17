import OMAStatements.S_mo_135615
open MeasureTheory OMA.S_mo_135615

theorem OMA.solution : type_of% @OMA.S_mo_135615.main := by
  constructor
  · intro μ h
    obtain ⟨hp,hx⟩ := h
    letI := hp
    have hi := hx.integrable (by norm_num)
    have hm (a : ℝ) : mean (shift a μ) = mean μ + a := by
      unfold mean shift
      rw [integral_map (by fun_prop) (by fun_prop)]
      simp [integral_add hi (integrable_const a)]
    have undo (a b : ℝ) (hab : a + b = 0) : shift b (shift a μ) = μ := by
      unfold shift
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have he : (fun x : ℝ => x + b) ∘ (fun x => x + a) = id := by
        funext x
        simp [Function.comp_def, add_assoc, hab]
      rw [he, Measure.map_id]
    refine ⟨⟨Measure.isProbabilityMeasure_map (by fun_prop), ?_⟩, ?_, ?_, ?_⟩
    · apply (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2
      exact hx.add (memLp_const _)
    · intro a
      rw [hm]
      constructor <;> intro ha <;> linarith
    · unfold feedback
      rw [hm]
      apply undo
      ring
    · unfold feedback
      rw [hm]
      apply undo
      ring
  · intro Ω _ P _ X V hX hV hX2 hV2
    have hiX := hX2.integrable (by norm_num)
    have hiV := hV2.integrable (by norm_num)
    have he (t : ℝ) : mean (P.map (fun ω => X ω + t * V ω)) =
        (∫ ω, X ω ∂P) + t * ∫ ω, V ω ∂P := by
      unfold mean
      rw [integral_map (by fun_prop) (by fun_prop), integral_add hiX (hiV.const_mul t), integral_const_mul]
    simp_rw [he]
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (∫ ω, V ω ∂P)).const_add (∫ ω, X ω ∂P))
