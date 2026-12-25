import OMAStatements.S_mo_396847
import Mathlib

open OMA.S_mo_396847

theorem OMA.solution : type_of% @OMA.S_mo_396847.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Nonvanishing, L-periodicity, modulus
    intro L τ t hL
    have hne : cylMap L τ t ≠ 0 := Complex.exp_ne_zero _
    have hper : cylMap L τ (t + L) = cylMap L τ t := by
      unfold cylMap
      have harg : ((2 * Real.pi / L : ℝ) : ℂ) * ((τ : ℂ) + Complex.I * ((t + L : ℝ) : ℂ)) =
          ((2 * Real.pi / L : ℝ) : ℂ) * ((τ : ℂ) + Complex.I * (t : ℂ)) + 2 * Real.pi * Complex.I := by
        push_cast; field_simp [show (L : ℂ) ≠ 0 by exact_mod_cast hL.ne']; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hnorm : ‖cylMap L τ t‖ = Real.exp (2 * Real.pi / L * τ) := by
      unfold cylMap; rw [Complex.norm_exp]
      congr 1; simp [Complex.mul_re, Complex.mul_im]
    exact ⟨hne, hper, hnorm⟩
  · -- (2) Injectivity modulo L ℤ
    intro L τ₁ t₁ τ₂ t₂ hL
    unfold cylMap
    rw [Complex.exp_eq_exp_iff_exists_int]
    have hc_ne : ((2 * Real.pi / L : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi / L : ℝ) ≠ 0)
    constructor
    · rintro ⟨m, hm⟩
      have hre := congr_arg Complex.re hm
      have him := congr_arg Complex.im hm
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at hre him
      have hrate : 0 < 2 * Real.pi / L := by positivity
      have hτ : τ₁ = τ₂ := by nlinarith
      have ht : t₁ - t₂ = (m : ℝ) * L := by
        have : 2 * Real.pi / L * (t₁ - t₂) = (m : ℝ) * (2 * Real.pi) := by linarith
        field_simp [hL.ne'] at this
        have : t₁ - t₂ = (m : ℝ) * L := by nlinarith [Real.pi_pos]
        exact this
      exact ⟨hτ, m, ht⟩
    · rintro ⟨rfl, m, hm⟩
      refine ⟨m, ?_⟩
      have ht : (t₁ : ℂ) = (t₂ : ℂ) + (m : ℂ) * (L : ℂ) := by
        have : t₁ = t₂ + (m : ℝ) * L := by linarith
        exact_mod_cast this
      rw [ht]; push_cast
      field_simp [show (L : ℂ) ≠ 0 by exact_mod_cast hL.ne']; ring
  · -- (3) Holomorphic nonvanishing derivative
    intro L z hL
    have hin : HasDerivAt (fun w : ℂ => ((2 * Real.pi / L : ℝ) : ℂ) * w)
        ((2 * Real.pi / L : ℝ) : ℂ) z := by
      simpa using (hasDerivAt_id' z).const_mul ((2 * Real.pi / L : ℝ) : ℂ)
    have h := hin.cexp
    have hmul : Complex.exp (((2 * Real.pi / L : ℝ) : ℂ) * z) * ((2 * Real.pi / L : ℝ) : ℂ) =
        ((2 * Real.pi / L : ℝ) : ℂ) * Complex.exp (((2 * Real.pi / L : ℝ) : ℂ) * z) := mul_comm _ _
    have hne : ((2 * Real.pi / L : ℝ) : ℂ) * Complex.exp (((2 * Real.pi / L : ℝ) : ℂ) * z) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (by positivity : (2 * Real.pi / L : ℝ) ≠ 0))
        (Complex.exp_ne_zero _)
    exact ⟨hmul ▸ h, hne⟩
  · -- (4) Puncture limits at τ → ±∞
    intro L t hL
    have hnorm : ∀ τ : ℝ, ‖cylMap L τ t‖ = Real.exp (2 * Real.pi / L * τ) := fun τ => by
      unfold cylMap; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
    simp_rw [hnorm]
    have hrate : 0 < 2 * Real.pi / L := by positivity
    exact ⟨Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atBot hrate Filter.tendsto_id),
      Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hrate Filter.tendsto_id)⟩
  · -- (5) Conformal Dirichlet energy Jacobian cancellation
    intro w c hc
    rw [map_mul]
    exact mul_div_cancel_right₀ _ (Complex.normSq_pos.mpr hc).ne'
  · -- (6) Punctured-disk decomposition under inversion w = z⁻¹
    intro z hz
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    refine ⟨?_, ?_⟩
    · rcases lt_trichotomy ‖z‖ 1 with h | h | h
      · exact Or.inl ⟨hpos, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rw [norm_inv]
      exact ⟨fun h => ⟨inv_pos.mpr hpos, inv_lt_one_of_one_lt₀ h⟩,
        fun ⟨_, h⟩ => (inv_lt_one_iff₀.mp h).resolve_left (by linarith)⟩
