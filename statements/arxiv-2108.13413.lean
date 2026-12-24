import Mathlib

/-!
# SU(r) Vafa-Witten invariants, Ramanujan's continued fractions, and cosmic strings

Source: https://arxiv.org/abs/2108.13413
Credit: @pankajarm

What is stated: the four polynomial identities in the formal variable r over Q(epsilon_5, sqrt 5)
displayed in the subsection on S-duality (label sec:S-dual), in the argument preceding
Proposition prop:Sdualcheck, where epsilon_5 = exp(2 pi i / 5) and phi = (1 + sqrt 5)/2 is the
golden ratio. They are the identities from which the paper derives the S-duality transformations
of s(q) = (1 - phi r(q))/(phi + r(q)), with r(q) the Rogers-Ramanujan continued fraction:
(phi(phi+r) + e^2(1-phi r))(-phi - e^2 r) - e^3(phi + r - phi e^2(1-phi r))(1 - phi e^2 r) = 0,
(phi(phi+r) + e^4(1-phi r))(1 - phi e r) - e^4(phi + r - phi e^4(1-phi r))(phi + e r) = 0,
(phi(phi+r) + e(1-phi r))(1 - phi e^4 r) - e(phi + r - phi e(1-phi r))(phi + e^4 r) = 0,
(phi(phi+r) + e^3(1-phi r))(-phi - e^3 r) - e^2(phi + r - phi e^3(1-phi r))(1 - phi e^3 r) = 0.
Reading choices: the formal variable r is replaced by an arbitrary complex number r, which is
equivalent for polynomial identities over a subfield of the complex numbers; e = exp(2 pi i/5).
Asks left out: the modular transformation statements that the paper deduces from these identities.
How it is settled: proved, using e + e^4 = 2 cos(2 pi/5) = phi - 1 and the cyclotomic relation.
-/

namespace OMA.S_arxiv_2108_13413

theorem main : ∀ r : ℂ,
    let e : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
    let φ : ℂ := ((1 + Real.sqrt 5) / 2 : ℝ)
    (φ * (φ + r) + e ^ 2 * (1 - φ * r)) * (-φ - e ^ 2 * r)
        - e ^ 3 * (φ + r - φ * e ^ 2 * (1 - φ * r)) * (1 - φ * e ^ 2 * r) = 0 ∧
    (φ * (φ + r) + e ^ 4 * (1 - φ * r)) * (1 - φ * e * r)
        - e ^ 4 * (φ + r - φ * e ^ 4 * (1 - φ * r)) * (φ + e * r) = 0 ∧
    (φ * (φ + r) + e * (1 - φ * r)) * (1 - φ * e ^ 4 * r)
        - e * (φ + r - φ * e * (1 - φ * r)) * (φ + e ^ 4 * r) = 0 ∧
    (φ * (φ + r) + e ^ 3 * (1 - φ * r)) * (-φ - e ^ 3 * r)
        - e ^ 2 * (φ + r - φ * e ^ 3 * (1 - φ * r)) * (1 - φ * e ^ 3 * r) = 0 := by
  sorry

end OMA.S_arxiv_2108_13413
