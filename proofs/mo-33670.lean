import OMAStatements.S_mo_33670
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open OMA.S_mo_33670

theorem OMA.solution : type_of% @OMA.S_mo_33670.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro f S hf K hKS hK
    refine ⟨fun z hz => hf z (hKS hz), ((MeromorphicOn.divisor f K).finiteSupport hK).subset ?_⟩
    intro z hz
    exact ne_of_lt hz
  · have hs : MeromorphicOn Complex.sin Set.univ :=
      Complex.analyticOnNhd_sin.meromorphicOn
    refine ⟨hs.inv, ?_⟩
    intro h
    let zeros : ℕ → ℂ := fun n => n * (Real.pi : ℂ)
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hinj : Function.Injective zeros := by
      intro m n hmn
      have hcast : (m : ℂ) = (n : ℂ) := mul_right_cancel₀ hπ hmn
      exact_mod_cast hcast
    apply (Set.infinite_range_of_injective hinj).mono _ h.2
    rintro z ⟨n, rfl⟩
    have hzero : Complex.sin (zeros n) = 0 := Complex.sin_nat_mul_pi n
    have hpos : 0 < meromorphicOrderAt Complex.sin (zeros n) := by
      apply (tendsto_zero_iff_meromorphicOrderAt_pos (hs _ (Set.mem_univ _))).1
      rw [← hzero]
      exact (Complex.analyticAt_sin (x := zeros n)).continuousAt.continuousWithinAt
    have hfinite : meromorphicOrderAt Complex.sin (zeros n) ≠ ⊤ := by
      apply hs.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
        (Set.mem_univ ((Real.pi : ℂ) / 2)) (Set.mem_univ _)
      have horder : meromorphicOrderAt Complex.sin ((Real.pi : ℂ) / 2) = 0 := by
        rw [Complex.analyticAt_sin.meromorphicOrderAt_eq,
          Complex.analyticAt_sin.analyticOrderAt_eq_zero.mpr (by simp [Complex.sin_pi_div_two])]
        simp
      simp [horder]
    have hpositive : 0 < (meromorphicOrderAt Complex.sin (zeros n)).untop₀ := by
      have hcoe := WithTop.coe_untop₀_of_ne_top hfinite
      rw [← hcoe] at hpos
      exact_mod_cast hpos
    change MeromorphicOn.divisor Complex.sin⁻¹ Set.univ (zeros n) < 0
    simpa [MeromorphicOn.divisor_inv, hs.divisor_apply (Set.mem_univ (zeros n))] using hpositive
  · intro c
    have hw : Window c = {c} := by
      ext d
      by_cases h : d = c
      · subst d
        simp [Window, meromorphicOrderAt_const]
      · simp [Window, meromorphicOrderAt_const, sub_eq_zero, h]
    refine ⟨⟨fun z _ => MeromorphicAt.const c z, ?_⟩, hw, ?_⟩
    · simp [MeromorphicOn.divisor_const]
    · rw [hw]
      exact not_isOpen_singleton c
