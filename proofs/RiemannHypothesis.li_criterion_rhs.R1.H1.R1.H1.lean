import OMAReductions.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1
import Mathlib

/-! A zero `ρ` with `0 < ρ.re < 1/2` reflects (conjugation, then the functional equation
`riemannZeta_one_sub`) to the zero `1 - conj ρ` with real part in `(1/2, 1)` and positive imaginary
part; zeros with `ρ.re > 1/2` are excluded directly. -/

open ComplexConjugate

theorem OMA.solution : OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1.H1 := by
  intro h ρ hρ
  obtain ⟨h0, h1, him, hz⟩ := hρ
  rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hsre : (conj ρ).re = ρ.re := Complex.conj_re ρ
    have hsim : (conj ρ).im = -ρ.im := Complex.conj_im ρ
    have hzs : riemannZeta (conj ρ) = 0 := by rw [riemannZeta_conj, hz, map_zero]
    have hn : ∀ n : ℕ, conj ρ ≠ -n := by
      intro n hn
      have h2 := congrArg Complex.re hn
      rw [hsre, Complex.neg_re, Complex.natCast_re] at h2
      have := n.cast_nonneg (α := ℝ)
      linarith
    have h1' : conj ρ ≠ 1 := by
      intro e
      have h2 := congrArg Complex.re e
      rw [hsre, Complex.one_re] at h2
      linarith
    have hfe := riemannZeta_one_sub hn h1'
    rw [hzs, mul_zero] at hfe
    exact h (1 - conj ρ) (by rw [Complex.sub_re, Complex.one_re, hsre]; linarith)
      (by rw [Complex.sub_re, Complex.one_re, hsre]; linarith)
      (by rw [Complex.sub_im, Complex.one_im, hsim]; linarith) hfe
  · exact heq
  · exact absurd hz (h ρ hgt h1 him)
