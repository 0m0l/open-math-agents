import OMAStatements.S_mo_44753

open Filter OMA.S_mo_44753
open scoped Topology

namespace OMA.Mo44753Proof

/-- Without the quotient rule, the dual evaluation is the value and derivative at `0`. -/
theorem plain (e : Expr) (a b : ℂ) (u : Bool) (h : DualEval e a b u) :
    u = false → (∀ᶠ z in 𝓝 (0 : ℂ), e.DefinedAt z) ∧ e.eval 0 = a ∧ HasDerivAt e.eval b 0 := by
  induction h with
  | var =>
    intro _
    exact ⟨Eventually.of_forall fun _ => trivial, rfl, hasDerivAt_id 0⟩
  | const c =>
    intro _
    exact ⟨Eventually.of_forall fun _ => trivial, rfl, hasDerivAt_const 0 c⟩
  | add hf hg ihf ihg =>
    intro hu
    simp only [Bool.or_eq_false_iff] at hu
    obtain ⟨d1, v1, h1⟩ := ihf hu.1
    obtain ⟨d2, v2, h2⟩ := ihg hu.2
    refine ⟨d1.and d2, ?_, ?_⟩
    · simp only [Expr.eval, v1, v2]
    · exact h1.add h2
  | neg hf ihf =>
    intro hu
    obtain ⟨d1, v1, h1⟩ := ihf hu
    exact ⟨d1, by simp only [Expr.eval, v1], h1.neg⟩
  | mul hf hg ihf ihg =>
    intro hu
    simp only [Bool.or_eq_false_iff] at hu
    obtain ⟨d1, v1, h1⟩ := ihf hu.1
    obtain ⟨d2, v2, h2⟩ := ihg hu.2
    refine ⟨d1.and d2, ?_, ?_⟩
    · simp only [Expr.eval, v1, v2]
    · have := h1.mul h2
      rw [v1, v2] at this
      exact this
  | @div f g a' b' c d u v hf hg hc ihf ihg =>
    intro hu
    simp only [Bool.or_eq_false_iff] at hu
    obtain ⟨d1, v1, h1⟩ := ihf hu.1
    obtain ⟨d2, v2, h2⟩ := ihg hu.2
    have hne : ∀ᶠ z in 𝓝 (0 : ℂ), g.eval z ≠ 0 := by
      have := h2.continuousAt.eventually_ne (by rw [v2]; exact hc)
      exact this
    refine ⟨(d1.and (d2.and hne)).mono fun z hz => hz, ?_, ?_⟩
    · simp only [Expr.eval, v1, v2]
    · have := h1.div h2 (by rw [v2]; exact hc)
      rw [v1, v2] at this
      exact this
  | cancel hf hg hd ihf ihg =>
    intro hu
    exact absurd hu (by simp)
  | exp hf ihf =>
    intro hu
    obtain ⟨d1, v1, h1⟩ := ihf hu
    refine ⟨d1, by simp only [Expr.eval, v1], ?_⟩
    have := h1.cexp
    rw [v1] at this
    exact this
  | @log f a' b' u hf ha ihf =>
    intro hu
    obtain ⟨d1, v1, h1⟩ := ihf hu
    have hs : ∀ᶠ z in 𝓝 (0 : ℂ), f.eval z ∈ Complex.slitPlane :=
      h1.continuousAt.eventually_mem (by rw [v1]; exact Complex.isOpen_slitPlane.mem_nhds ha)
    refine ⟨(d1.and hs).mono fun z hz => hz, by simp only [Expr.eval, v1], ?_⟩
    have := h1.clog (by rw [v1]; exact ha)
    rw [v1] at this
    exact this

theorem general (e : Expr) (a b : ℂ) (u : Bool) (h : DualEval e a b u) :
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), e.DefinedAt z) ∧ Tendsto e.eval (𝓝[≠] 0) (𝓝 a) := by
  induction h with
  | var =>
    exact ⟨Eventually.of_forall fun _ => trivial,
      (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds⟩
  | const c =>
    exact ⟨Eventually.of_forall fun _ => trivial, tendsto_const_nhds⟩
  | add hf hg ihf ihg =>
    exact ⟨ihf.1.and ihg.1, ihf.2.add ihg.2⟩
  | neg hf ihf =>
    exact ⟨ihf.1, ihf.2.neg⟩
  | mul hf hg ihf ihg =>
    exact ⟨ihf.1.and ihg.1, ihf.2.mul ihg.2⟩
  | div hf hg hc ihf ihg =>
    exact ⟨(ihf.1.and (ihg.1.and (ihg.2.eventually_ne hc))).mono fun z hz => hz,
      ihf.2.div ihg.2 hc⟩
  | @cancel f g b d hf hg hd ihf ihg =>
    obtain ⟨d1, v1, h1⟩ := plain _ _ _ _ hf rfl
    obtain ⟨d2, v2, h2⟩ := plain _ _ _ _ hg rfl
    have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g.eval z ≠ 0 := h2.eventually_ne hd
    refine ⟨((d1.filter_mono nhdsWithin_le_nhds).and
      ((d2.filter_mono nhdsWithin_le_nhds).and hne)).mono
      fun z hz => hz, ?_⟩
    have s1 := hasDerivAt_iff_tendsto_slope.1 h1
    have s2 := hasDerivAt_iff_tendsto_slope.1 h2
    have := s1.div s2 hd
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ 0 := hz
    rw [Pi.div_apply, slope_def_field, slope_def_field, v1, v2, sub_zero, sub_zero, sub_zero,
      div_div_div_cancel_right₀ hz']
    rfl
  | exp hf ihf =>
    exact ⟨ihf.1, (Complex.continuous_exp.tendsto _).comp ihf.2⟩
  | log hf ha ihf =>
    exact ⟨(ihf.1.and (ihf.2.eventually (Complex.isOpen_slitPlane.mem_nhds ha))).mono
      fun z hz => hz, (continuousAt_clog ha).tendsto.comp ihf.2⟩

end OMA.Mo44753Proof

open OMA.Mo44753Proof

theorem OMA.solution : type_of% @OMA.S_mo_44753.main := by
  intro e a b used h
  exact general e a b used h
