import Mathlib

/-!
# Crandall-Lions Viscosity Solutions for Path-Dependent PDEs: The Case of Heat Equation

Source: Andrea Cosso, Francesco Russo, *Crandall-Lions Viscosity Solutions for
Path-Dependent PDEs: The Case of Heat Equation*, the two explicit constants of the smoothing
in Section 3: the formula for C_ζ (display labelled C_zeta) in Lemma 3.1 (label L:rho_infty), in dimension d = 1, and
the equality used in Step III of the proof of Lemma 3.2 (label L:Smoothing_rho_infty,
Appendix C) for the mollifier η(s) = s e^(-s) (display labelled eta).
https://arxiv.org/abs/1911.13095
Credit: @pankajarm

What is stated: (1) for the standard normal density ζ(z) = (2π)^(-1/2) e^(-z²/2) on ℝ,
C_ζ = ∫ |z| ζ(z) dz equals √2 Γ(d/2 + 1/2)/Γ(d/2) at d = 1, as the paper states, and this value is √(2/π)
(the constant also used for the bound of the second vertical derivatives in Lemma 3.1);
(2) for η(s) = s e^(-s), ∫₀^∞ |η'(s)| ds = 2/e, the constant bounding the horizontal
derivative in item 3 of Lemma 3.2.
Reading choices: d = 1 for the C_ζ formula; η' is the derivative `deriv` of η; integrals are
Lebesgue (Bochner) integrals over ℝ and over (0, ∞).
Asks left out: the C_ζ formula for d ≥ 2.
How it is settled: proved by explicit antiderivatives, in the proof file.
-/

namespace OMA.S_arxiv_1911_13095

open Real

theorem main :
    ((∫ z : ℝ, |z| * (1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * z ^ 2)))
        = Real.sqrt 2 * Real.Gamma ((1 : ℝ) / 2 + 1 / 2) / Real.Gamma ((1 : ℝ) / 2) ∧
      Real.sqrt 2 * Real.Gamma ((1 : ℝ) / 2 + 1 / 2) / Real.Gamma ((1 : ℝ) / 2)
        = Real.sqrt (2 / π)) ∧
    (∫ s in Set.Ioi (0 : ℝ), |deriv (fun s : ℝ => s * Real.exp (-s)) s|) = 2 / Real.exp 1 := by
  sorry

end OMA.S_arxiv_1911_13095
