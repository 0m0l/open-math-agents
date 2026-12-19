import Mathlib

/-!
# Analytic continuation of a Dirichlet series with several complex variables

Source: https://mathoverflow.net/questions/307789
Credit: @bufoproover

Let `w₁, w₂, z₁, z₂` be complex, with `Re(w₁) > 0` and `Re(w₂) > 0`.
Define `U(w₁,w₂;z₁,z₂)` by the product over all positive primes `p` of
`1 - exp(z₁)/p^(1+w₁) - exp(z₂)/p^(1+w₂) + exp(z₁+z₂)/p^(1+w₁+w₂)`.
The product is taken as the limit over finite sets of primes. The source
also gives `U` by the double Dirichlet series over all pairs of positive
integers `n₁,n₂`, with summand
`μ(n₁) exp(z₁ ω(n₁)) μ(n₂) exp(z₂ ω(n₂)) / (lcm(n₁,n₂) n₁^w₁ n₂^w₂)`.
Here `μ` is the Möbius function and `ω` counts distinct prime factors.
Powers of positive integers use their real logarithms.

Let `V` be the product of the Riemann zeta values at `1+w₁`, `1+w₂`,
and `1+w₁+w₂` raised to the powers `-exp(z₁)`, `-exp(z₂)`, and
`exp(z₁+z₂)`, respectively. For `Re(s) > 1`, the power `ζ(s)^a` means
`exp(a L(s))`, where `L(s)` is the Euler-product logarithm
`∑ₚ -log(1 - p^(-s))`, using the principal complex logarithm in each
summand, not the principal logarithm of `ζ(s)` itself.

The proposed extension is a single jointly holomorphic function on the
open subset of `ℂ⁴` given by `Re(w₁) > -1/2` and `Re(w₂) > -1/2`, with
no restriction on `z₁,z₂`. It must agree with `U/V` at every point of
the original domain. Coordinates are ordered as `(w₁,w₂,z₁,z₂)`.
-/

namespace OMA.S_mo_307789

open scoped BigOperators

abbrev Point := ℂ × ℂ × ℂ × ℂ

noncomputable def U (w₁ w₂ z₁ z₂ : ℂ) : ℂ :=
  ∏' p : Nat.Primes,
    let q : ℂ := ((p : ℕ) : ℂ)
    1 - Complex.exp z₁ / Complex.cpow q (1 + w₁)
      - Complex.exp z₂ / Complex.cpow q (1 + w₂)
      + Complex.exp (z₁ + z₂) / Complex.cpow q (1 + w₁ + w₂)

noncomputable def eulerZetaLog (s : ℂ) (hs : 1 < s.re) :
    {l : ℂ // Complex.exp l = riemannZeta s} :=
  ⟨(∑' p : Nat.Primes, -Complex.log (1 - Complex.cpow ((p : ℕ) : ℂ) (-s))), by
    have hs₀ : s ≠ 0 := by
      intro h
      subst s
      norm_num at hs
    exact (EulerProduct.exp_tsum_primes_log_eq_tsum
      (f := riemannZetaSummandHom hs₀)
      (summable_riemannZetaSummand hs)).trans (tsum_riemannZetaSummand hs)⟩

noncomputable def zetaPower (s a : ℂ) (hs : 1 < s.re) : ℂ :=
  Complex.exp (a * (eulerZetaLog s hs).val)

noncomputable def V (w₁ w₂ z₁ z₂ : ℂ) (h₁ : 0 < w₁.re) (h₂ : 0 < w₂.re) : ℂ :=
  zetaPower (1 + w₁) (-Complex.exp z₁) (by
    simp only [Complex.add_re, Complex.one_re]
    linarith) *
  zetaPower (1 + w₂) (-Complex.exp z₂) (by
    simp only [Complex.add_re, Complex.one_re]
    linarith) *
  zetaPower (1 + w₁ + w₂) (Complex.exp (z₁ + z₂)) (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)

theorem main :
    ∃ F : Point → ℂ,
      AnalyticOnNhd ℂ F
        {x : Point | -(1 / 2 : ℝ) < x.1.re ∧ -(1 / 2 : ℝ) < x.2.1.re} ∧
      ∀ (w₁ w₂ z₁ z₂ : ℂ) (h₁ : 0 < w₁.re) (h₂ : 0 < w₂.re),
        F (w₁, w₂, z₁, z₂) = U w₁ w₂ z₁ z₂ / V w₁ w₂ z₁ z₂ h₁ h₂ := by
  sorry

end OMA.S_mo_307789
