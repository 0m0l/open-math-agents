import Mathlib
/-! # Integrating over the real points of an algebraic variety
https://mathoverflow.net/questions/69426

Necessary specialization of an intrinsic integration map to the affine real
circle x²+y²=1. A pair of polynomial coefficients represents P dx + Q dy.
An intrinsic map must be invariant under the real algebraic reflection, and
ordinary integration must agree with a traversal in one of the two orientations.
-/
namespace OMA.S_mo_69426
abbrev Poly := MvPolynomial (Fin 2) ℝ
noncomputable def pull (p : Poly) : Poly := MvPolynomial.aeval (![MvPolynomial.X 0, -MvPolynomial.X 1] : Fin 2 → Poly) p
noncomputable def period (p q : Poly) : ℝ := ∫ t in (0:ℝ)..2*Real.pi,
  MvPolynomial.eval ![Real.cos t, Real.sin t] p * (-Real.sin t) + MvPolynomial.eval ![Real.cos t, Real.sin t] q * Real.cos t

theorem main : ∃ (I : Poly → Poly → ℝ) (s : ℝ), (s = 1 ∨ s = -1) ∧
    (∀ p q, I p q = s * period p q) ∧ (∀ p q, I (pull p) (-pull q) = I p q) := by sorry
end OMA.S_mo_69426
