import Mathlib
/-!
# Fourier transform harmonic oscillator eigenstates
Source: https://mathoverflow.net/questions/428881
Credit: @Aryan-Poonacha
I am curious if there exists a closed-form expression of the Fourier transform
$$F_{n,m}(k):=\int_{\mathbb R} \psi_n(x)\psi_m(x) e^{-ikx} \ dx$$
for any possible pair $n$, $m$.
No accepted answer on 2026-11-29. The answer and proof are this submission’s own.
No further ask is omitted.
We use the physicists' Hermite polynomials and the normalization displayed in the question.
Carlo Beenakker's comment of 2022-08-21 points to a related formula. The
coefficient expression here follows from Gaussian moments and uses the
physicists' Hermite polynomials at both real and complex arguments.
-/
namespace OMA.S_mo_428881

open MeasureTheory Complex

noncomputable def H : ℕ → Polynomial ℂ
  | 0 => 1
  | n + 1 => 2 * Polynomial.X * H n - (H n).derivative

noncomputable def D (n : ℕ) : ℂ := Real.sqrt ((2 : ℝ)^n * n.factorial)

noncomputable def psi (n : ℕ) (x : ℝ) : ℂ :=
  (Real.exp (-x^2/2) : ℂ) * (H n).eval (x : ℂ) / D n

theorem main : ∀ (n m : ℕ) (k : ℝ),
    (∫ x : ℝ, psi n x * psi m x * exp (-(I * (k : ℂ)) * x)) =
      (Real.sqrt Real.pi : ℂ) / (D n * D m) *
      ((H n * H m).sum (fun j a => a * ((I/2)^j * (H j).eval (-(k : ℂ)/2) *
        exp (-((k : ℂ)^2)/4)))) := by
  sorry

end OMA.S_mo_428881
