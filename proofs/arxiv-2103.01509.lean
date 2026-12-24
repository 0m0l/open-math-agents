import OMAStatements.S_arxiv_2103_01509
import Mathlib

open MeasureTheory OMA.S_arxiv_2103_01509

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_01509.main := by
  intro d φ ψ hφ hψ
  have ftc : ∀ c : ℝ → Fin d → ℝ, ContDiff ℝ 1 c → (∫ t in (0 : ℝ)..1, φ (deriv c t)) = φ (c 1) - φ (c 0) := by
    intro c hc
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => φ (c t))
    · intro t _
      exact φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ((hc.differentiable one_ne_zero) t).hasDerivAt
    · exact (φ.toContinuousLinearMap.continuous.comp (hc.continuous_deriv le_rfl)).intervalIntegrable _ _
  have eig : ∀ c : ℝ → Fin d → ℝ, ContDiff ℝ 1 c → heckeEig φ c = Complex.exp ((2 * Real.pi * Complex.I) * ((φ (c 1) - φ (c 0) : ℝ) : ℂ)) := by
    intro c hc
    unfold heckeEig
    rw [← ftc c hc]
    simp only [intervalIntegral.integral_ofReal]
  have per : ∀ x : Fin d → ℝ, ∀ v ∈ periodLattice d, fourierHarmonic φ (x + v) = fourierHarmonic φ x := by
    intro x v hv
    obtain ⟨k, hk⟩ := hφ v hv
    unfold fourierHarmonic
    rw [map_add, hk]
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm (2 * (Real.pi:ℂ) * Complex.I) (k:ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have nrm : ∀ (χ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (x : Fin d → ℝ), ‖fourierHarmonic χ x‖ = 1 := by
    intro χ x
    unfold fourierHarmonic
    rw [Complex.norm_exp]
    simp
  refine ⟨per, nrm φ, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro h
    subst h
    have : ∀ x, fourierHarmonic φ x * star (fourierHarmonic φ x) = 1 := by
      intro x
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, nrm]
      simp
    simp only [this]
    rw [setIntegral_const]
    rw [Set.pi_univ_Icc, Measure.real, Real.volume_Icc_pi]
    simp
  · intro hne
    have hm : ∀ i : Fin d, ∃ k : ℤ, (φ - ψ) (Pi.single i 1) = k := by
      intro i
      have hs : (Pi.single i 1 : Fin d → ℝ) ∈ periodLattice d := by
        intro j
        by_cases h : j = i
        · exact ⟨1, by subst h; simp⟩
        · exact ⟨0, by simp [h]⟩
      obtain ⟨a, ha⟩ := hφ _ hs
      obtain ⟨b, hb⟩ := hψ _ hs
      exact ⟨a - b, by simp [ha, hb]⟩
    choose m hm using hm
    have hsum : ∀ x : Fin d → ℝ, (φ - ψ) x = ∑ i, x i * (m i : ℝ) := by
      intro x
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp only [map_sum, map_smul, hm, smul_eq_mul]
    have hprod : ∀ x, fourierHarmonic φ x * star (fourierHarmonic ψ x) = ∏ i, Complex.exp ((2 * Real.pi * Complex.I * (m i : ℂ)) * (x i : ℂ)) := by
      intro x
      unfold fourierHarmonic
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_sum]
      congr 1
      have := congrArg (fun r : ℝ => (r : ℂ)) (hsum x)
      simp only [LinearMap.sub_apply] at this
      push_cast at this
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [show ∑ i, 2 * (Real.pi:ℂ) * Complex.I * (m i : ℂ) * (x i : ℂ) = 2 * Real.pi * Complex.I * ∑ i, (x i : ℂ) * (m i : ℂ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring), ← this]
      ring
    have hi : ∃ i, m i ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      apply LinearMap.ext
      intro x
      have := hsum x
      simp [h] at this
      linarith
    obtain ⟨i, hi⟩ := hi
    simp only [hprod]
    rw [volume_pi, Measure.restrict_pi_pi]
    rw [integral_fintype_prod_eq_prod (fun i (t : ℝ) => Complex.exp ((2 * Real.pi * Complex.I * (m i : ℂ)) * (t : ℂ)))]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hc : (2 * Real.pi * Complex.I * (m i : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hi]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_exp_mul_complex hc]
    have : Complex.exp (2 * Real.pi * Complex.I * (m i : ℂ) * ((1:ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, mul_comm, Complex.exp_int_mul_two_pi_mul_I]
    rw [this]
    simp
  · intro c hc x
    rw [eig c hc]
    unfold heckeOp fourierHarmonic
    rw [← Complex.exp_add]
    congr 1
    rw [map_add, map_sub]
    push_cast
    ring
  · intro c₁ c₂ h1 h2 h0 hl
    rw [eig _ h1, eig _ h2]
    obtain ⟨k, hk⟩ := hφ _ hl
    rw [map_sub] at hk
    have : φ (c₁ 1) - φ (c₁ 0) = (φ (c₂ 1) - φ (c₂ 0)) + k := by rw [h0]; linarith
    rw [this]
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm (2 * (Real.pi:ℂ) * Complex.I) (k:ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · intro c hc s
    have hcont : Continuous (fun t => φ (deriv c t)) :=
      φ.toContinuousLinearMap.continuous.comp (hc.continuous_deriv le_rfl)
    have h := ((hcont.integral_hasStrictDerivAt 0 s).hasDerivAt.ofReal_comp.const_mul (2 * Real.pi * Complex.I)).cexp
    simp only [intervalIntegral.integral_ofReal]
    convert h using 1
    ring
