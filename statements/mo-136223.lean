import Mathlib

/-!
# Inverse Fourier Transform involving a Bessel Function, Exponential, and Power

Source: https://mathoverflow.net/questions/136223
Credit: @bufoproover

Evaluate analytically, as a function of r, the expression
\[
\frac{2\pi}{r^{p/2}-1}\int_0^\infty
  \exp\!\left(-\frac{(s-\mu)^2}{2\sigma^2}\right)
  J_{p/2-1}(2\pi r s)\,s^{p/2}\,ds.
\]
The Gaussian has no normalization factor, and the denominator is
\(r^{p/2}-1\) as printed. The parameters p, σ, μ, and r are real, with
p > 0, σ > 0, r > 0, and r ≠ 1. The shift μ is unrestricted.
The integral is with respect to Lebesgue measure on (0, ∞), and powers
with real exponents are real powers.

An exact, absolutely convergent series counts as an analytic evaluation;
no finite closed form is required. Set \(\nu=p/2-1\),
\(q=1/(\sqrt{2}\sigma)\), \(w=\pi r/q\), and \(z=w^2\).
The evaluation is the printed prefactor times
\[
\frac{w^\nu\exp(-(q\mu)^2-z)}{2q^{\nu+2}}
\sum_{n=0}^\infty
  \frac{\Gamma(\nu+1+n/2)(2q\mu)^n}{n!}
  M_{\mathrm{reg}}(-n/2,\nu+1,z).
\]
Here \(J_\nu\) is the Bessel function of the first kind, defined by its
power series for positive arguments, and
\(M_{\mathrm{reg}}(a,b,z)={}_1F_1(a;b;z)/\Gamma(b)\) is the regularized
Kummer function. Its series uses the rising factorial \((a)_k\), with
\((a)_0=1\). Both defining series start at k = 0, the evaluation series
starts at n = 0, and n/2 in the parameters denotes real division.
-/

namespace OMA.S_mo_136223

open MeasureTheory

noncomputable def besselJ (ν x : ℝ) : ℝ :=
  Real.rpow (x / 2) ν *
    (∑' k : ℕ, (-((x / 2) ^ (2 : ℕ))) ^ k /
      ((Nat.factorial k : ℝ) * Real.Gamma (ν + (k : ℝ) + 1)))

noncomputable def regularizedKummer (a b z : ℝ) : ℝ :=
  ∑' k : ℕ, Polynomial.eval a (ascPochhammer ℝ k) * z ^ k /
    ((Nat.factorial k : ℝ) * Real.Gamma (b + (k : ℝ)))

theorem main :
    ∀ (p σ μ r : ℝ), 0 < p → 0 < σ → 0 < r → r ≠ 1 →
      let ν : ℝ := p / 2 - 1
      let q : ℝ := 1 / (Real.sqrt 2 * σ)
      let w : ℝ := Real.pi * r / q
      let z : ℝ := w ^ (2 : ℕ)
      let f : ℝ → ℝ := fun s =>
        Real.exp (-((s - μ) ^ (2 : ℕ) / (2 * σ ^ (2 : ℕ)))) *
          besselJ ν (2 * Real.pi * r * s) *
          Real.rpow s (p / 2)
      let c : ℕ → ℝ := fun n =>
        Real.Gamma (ν + 1 + (n : ℝ) / 2) * (2 * q * μ) ^ n *
          regularizedKummer (-(n : ℝ) / 2) (ν + 1) z /
          (Nat.factorial n : ℝ)
      let prefactor : ℝ := 2 * Real.pi / (Real.rpow r (p / 2) - 1)
      IntegrableOn f (Set.Ioi (0 : ℝ)) ∧
        Summable (fun n : ℕ => |c n|) ∧
        prefactor * (∫ s in Set.Ioi (0 : ℝ), f s) =
          prefactor *
            (Real.rpow w ν * Real.exp (-((q * μ) ^ (2 : ℕ)) - z) /
              (2 * Real.rpow q (ν + 2))) * tsum c := by
  sorry

end OMA.S_mo_136223
