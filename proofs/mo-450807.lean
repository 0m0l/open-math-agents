import OMAStatements.S_mo_450807
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_450807.main := by
  have hq : ∀ (f : ℝ →ₗ[ℚ] ℝ) (q : ℚ), f (q : ℝ) = q * f 1 := by
    intro f q
    conv_lhs => rw [← Rat.smul_one_eq_cast ℝ q]
    rw [map_smul, Rat.smul_def]
  refine ⟨fun f hf x => ?_, ?_⟩
  · have hc : 0 ≤ f 1 := by
      have := hf (show (0:ℝ) ≤ 1 by norm_num); simpa using this
    rcases lt_trichotomy (f x) (x * f 1) with h | h | h
    · exfalso
      rcases hc.eq_or_lt with hc0 | hcpos
      · obtain ⟨q, hq1⟩ := exists_rat_lt x
        have := hf hq1.le
        rw [hq, ← hc0] at this; rw [← hc0] at h; linarith
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show f x / f 1 < x by rwa [div_lt_iff₀ hcpos])
        have := hf hq2.le
        rw [hq] at this
        rw [div_lt_iff₀ hcpos] at hq1
        linarith
    · exact h
    · exfalso
      rcases hc.eq_or_lt with hc0 | hcpos
      · obtain ⟨q, hq1⟩ := exists_rat_gt x
        have := hf hq1.le
        rw [hq, ← hc0] at this; rw [← hc0] at h; linarith
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < f x / f 1 by rwa [lt_div_iff₀ hcpos])
        have := hf hq1.le
        rw [hq] at this
        rw [lt_div_iff₀ hcpos] at hq2
        linarith
  · set p : Submodule ℚ ℝ := Submodule.span ℚ {(1:ℝ)} with hp
    have hv : p.mkQ (Real.sqrt 2) ≠ 0 := by
      rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hp, Submodule.mem_span_singleton]
      rintro ⟨a, ha⟩
      apply irrational_sqrt_two
      exact ⟨a, by rw [← ha, Rat.smul_one_eq_cast]⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ (ℝ ⧸ p), φ (p.mkQ (Real.sqrt 2)) ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hv ((Module.forall_dual_apply_eq_zero_iff ℚ _).mp hc)
    refine ⟨(Algebra.linearMap ℚ ℝ).comp (φ.comp p.mkQ), 0, fun q => ?_, ?_⟩
    · have : (q:ℝ) ∈ p := by
        rw [← Rat.smul_one_eq_cast ℝ q]
        exact Submodule.smul_mem _ q (Submodule.subset_span rfl)
      simp [(Submodule.Quotient.mk_eq_zero p).mpr this]
    · simpa using hφ
