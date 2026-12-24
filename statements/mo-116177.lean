import Mathlib

/-!
# Real part of a function on a circle in the complex plane

Source: https://mathoverflow.net/questions/116177
Credit: @jaredwilder

READING CHOICES:
- H(z) is the sum of principal complex logarithms of z^k+(k-1)
  for the integer indices k=1,...,n.
- The parameter y lies strictly between 0 and 1.
- The parameter alpha is a real sequence asymptotic to y with
  alpha(n)-y=O(y/(log n)^2), exactly as the question specifies.
- xi(n)=(log n+log alpha(n))/(alpha(n)*n).
- The claimed peak at theta=0 means a global maximum of the real part
  over real theta, for all sufficiently large n.
- The original expression is undefined if one summand has a zero
  argument. In Lean Complex.log is total; this formalization permits
  those points, and the final inequality remains valid there.
-/

namespace OMA.S_mo_116177

noncomputable def H (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, Complex.log (z ^ k + ((k - 1 : ℕ) : ℂ))

noncomputable def xi (alpha : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Real.log (n:ℝ) + Real.log (alpha n)) / (alpha n * (n:ℝ))

theorem main :
    ∀ (y : ℝ), y ∈ Set.Ioo (0:ℝ) 1 →
      ∀ (alpha : ℕ → ℝ),
        Asymptotics.IsBigO Filter.atTop
          (fun n : ℕ => alpha n - y)
          (fun n : ℕ => y / (Real.log (n:ℝ)) ^ 2) →
        ∀ᶠ n : ℕ in Filter.atTop,
          ∀ theta : ℝ,
            (H n (Complex.exp ((xi alpha n : ℂ) + (theta:ℂ) * Complex.I))).re ≤
            (H n (Complex.exp (xi alpha n : ℂ))).re := by
  sorry

end OMA.S_mo_116177
