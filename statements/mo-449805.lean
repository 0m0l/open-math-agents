import Mathlib

/-!
Source: https://mathoverflow.net/questions/449805

What are the explicit logarithmic coefficients of the main term for the rational
additive twist of the threefold divisor function? We compute the Perron residue
specified in the question. H_r is the Dirichlet series of positive integers in
residue class r, continued by Mathlib's periodic L-function. Its triple product
counts ordered factorizations and the standard additive character twists their product.

The answer uses only divisor sums, logarithms, and the first two universal Stieltjes
constants. The arithmetic weight is two ordinary Möbius inversions of the test
q ∣ axy; the formula also works for an unreduced fraction. The parameter t is log x.
The residue is normalized by x, so multiplying the result by q gives the coefficients
in the question's normalization. For a pole of order at most three the Laurent
coefficient of degree minus one is half the second derivative of the regularization.
There is no posted MathOverflow answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_449805

noncomputable def progression {q : ℕ} [NeZero q] (r : ZMod q) (s : ℂ) :=
  ZMod.LFunction (fun j => if j = r then (1:ℂ) else 0) s

noncomputable def triple {q : ℕ} [NeZero q] (a : ℕ) (f g h : ZMod q → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, (ZMod.stdAddChar ((a : ZMod q)*i*j*k) : ℂ) * f i * g j * h k

noncomputable def series {q : ℕ} [NeZero q] (a : ℕ) (s : ℂ) : ℂ :=
  triple a (progression (q := q) · s) (progression · s) (progression · s)

noncomputable def mob (f : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ z ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius z.1 : ℂ) * f z.2

noncomputable def weight (q a d e : ℕ) : ℂ :=
  mob (fun u => mob (fun v => if q ∣ a*u*v then 1 else 0) e) d

noncomputable def reg (s : ℂ) := if s = 1 then 1 else (s-1)*riemannZeta s

noncomputable def gamma0 := deriv reg 1
noncomputable def gamma1 := -(deriv (deriv reg) 1)/2

noncomputable def quadratic (z : ℂ) : ℂ :=
  z^2/2 + (3*gamma0-1)*z + 1-3*gamma0+3*gamma0^2-3*gamma1

noncomputable def answer (q a : ℕ) (t : ℝ) : ℂ :=
  ∑ d ∈ q.divisors, ∑ e ∈ q.divisors, weight q a d e / ((d : ℂ)*e) *
    (3*quadratic ((t-Real.log d-Real.log e : ℝ) : ℂ) -
     3*quadratic ((t-Real.log d : ℝ) : ℂ) + quadratic (t : ℂ))

theorem main : ∀ (q : ℕ) [NeZero q] (a : ℕ) (t : ℝ),
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 1 ∧
      (∀ s : ℂ, 1 < s.re → H s = (s-1)^3 * Complex.exp ((s-1)*(t : ℂ)) / s * series (q := q) a s) ∧
      deriv (deriv H) 1 / 2 = answer q a t := by
  sorry

end OMA.S_mo_449805

