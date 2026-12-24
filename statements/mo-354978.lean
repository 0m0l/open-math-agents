import Mathlib

/-!
# Pseudo-Laplacians / Eisenstein series on the critical line: unitarity of the scattering coefficient

Source: https://mathoverflow.net/questions/354978
Question (quoted): "There is an open problem in end of Bombieri's lecture i.e. find an asymptotic formula for
$$\frac{1}{4πi}\int_{(1/2)}|E_s(D)|^2\frac{ds}{λ_s^2}$$ What's the status of this problem ?"
Proved here: for the non-holomorphic Eisenstein series `E_s` of `SL₂(ℤ)`, whose constant term is
`y^s + φ(s) y^(1-s)` with scattering coefficient `φ(s) = Λ(2s-1)/Λ(2s)` (`Λ` = completed Riemann zeta),
we prove that on the critical line `s = 1/2 + i t`, `t ≠ 0`, one has `‖φ(s)‖ = 1`, and the constant term
satisfies the exact identity `‖y^s + φ(s) y^(1-s)‖² = 2 y (1 + Re(φ(s) y^(-2 i t)))`; in particular
`‖y^s + φ(s) y^(1-s)‖ ≤ 2 √y` for every `y > 0`.
Relation to the question: a lemma about the Eisenstein series in the integrand on the line of
integration `Re s = 1/2`: the scattering coefficient is unitary there, and the squared modulus of the
constant term of `E_s` is at most `4y`, with the exact oscillating formula above. It is only a
standard ingredient; it does not give the requested asymptotic formula.
Not settled here: the asymptotic formula for the integral itself, and the status question; the
non-constant Fourier terms of `E_s` are not treated.
Modelling choices: `E_s` is not in Mathlib; we model only its constant term
`constTerm s y = y^s + φ(s) y^(1-s)` (`y = Im z > 0`), with `φ` the classical scattering coefficient
`completedRiemannZeta (2s-1) / completedRiemannZeta (2s)` (Mathlib's `completedRiemannZeta` is
`π^(-s/2) Γ(s/2) ζ(s)`). The point `t = 0` (where `Λ` has poles) is excluded.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_354978

/-- The scattering coefficient `φ(s) = Λ(2s-1)/Λ(2s)` of the `SL₂(ℤ)` Eisenstein series. -/
noncomputable def phi (s : ℂ) : ℂ :=
  completedRiemannZeta (2 * s - 1) / completedRiemannZeta (2 * s)

/-- The constant term `y^s + φ(s) y^(1-s)` of the Eisenstein series `E_s(x + i y)`. -/
noncomputable def constTerm (s : ℂ) (y : ℝ) : ℂ :=
  (y : ℂ) ^ s + phi s * (y : ℂ) ^ (1 - s)

theorem main : ∀ t : ℝ, t ≠ 0 →
    ‖phi (1 / 2 + t * Complex.I)‖ = 1 ∧
    ∀ y : ℝ, 0 < y →
      ‖constTerm (1 / 2 + t * Complex.I) y‖ ^ 2 =
          2 * y * (1 + (phi (1 / 2 + t * Complex.I) * (y : ℂ) ^ (-2 * t * Complex.I)).re) ∧
      ‖constTerm (1 / 2 + t * Complex.I) y‖ ≤ 2 * Real.sqrt y := by
  sorry

end OMA.S_mo_354978
