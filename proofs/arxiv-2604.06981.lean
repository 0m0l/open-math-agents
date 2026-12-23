import OMAStatements.S_arxiv_2604_06981

open OMA.S_arxiv_2604_06981

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_06981.main := by
  intro n ε hε
  have hpos : ∀ x : Exterior n ε, 0 < ‖x.val‖ := fun x => lt_of_lt_of_le hε x.2
  have hvec : ∀ (x : Exterior n ε) (i : Fin n),
      generator i x = ((‖x.val‖ ^ 2)⁻¹ • x.val) i := by
    intro x i
    rw [PiLp.smul_apply, smul_eq_mul, generator, div_eq_inv_mul]
  refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold generator
    refine Continuous.div ?_ ?_ (fun x => (pow_pos (hpos x) 2).ne')
    · exact (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    · exact (continuous_norm.comp continuous_subtype_val).pow 2
  · have hcl : IsClosed {y : Space n | ε ≤ ‖y‖} :=
      isClosed_le continuous_const continuous_norm
    have h1 : Tendsto (fun y : Exterior n ε => ‖y.val‖) (cocompact (Exterior n ε)) atTop :=
      tendsto_norm_cocompact_atTop.comp hcl.isClosedEmbedding_subtypeVal.tendsto_cocompact
    have h2 : Tendsto (fun y : Exterior n ε => ‖y.val‖⁻¹) (cocompact (Exterior n ε)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h1
    refine squeeze_zero_norm (fun y => ?_) h2
    have hy := hpos y
    rw [generator, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hy 2)]
    have hle : |y.val i| ≤ ‖y.val‖ := by
      have := PiLp.norm_apply_le y.val i
      rwa [Real.norm_eq_abs] at this
    rw [div_le_iff₀ (pow_pos hy 2)]
    calc |y.val i| ≤ ‖y.val‖ := hle
      _ = ‖y.val‖⁻¹ * ‖y.val‖ ^ 2 := by field_simp
  · intro x y hxy
    by_contra h
    push_neg at h
    apply hxy
    have heq : (‖x.val‖ ^ 2)⁻¹ • x.val = (‖y.val‖ ^ 2)⁻¹ • y.val := by
      ext i
      rw [← hvec, ← hvec]
      exact h i
    have hx := hpos x
    have hy := hpos y
    have hn : ‖x.val‖ = ‖y.val‖ := by
      have := congrArg norm heq
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (pow_pos hx 2)), abs_of_pos (inv_pos.mpr (pow_pos hy 2))] at this
      field_simp at this
      nlinarith [this]
    rw [hn] at heq
    have hne : (‖y.val‖ ^ 2)⁻¹ ≠ 0 := (inv_pos.mpr (pow_pos hy 2)).ne'
    exact Subtype.ext (smul_right_injective _ hne heq)
  · intro x
    by_contra h
    push_neg at h
    have hx := hpos x
    have h0 : x.val = 0 := by
      have : (‖x.val‖ ^ 2)⁻¹ • x.val = 0 := by
        ext i
        rw [← hvec]
        simpa using h i
      rcases smul_eq_zero.mp this with h' | h'
      · exact absurd h' (inv_pos.mpr (pow_pos hx 2)).ne'
      · exact h'
    rw [h0, norm_zero] at hx
    exact lt_irrefl 0 hx
