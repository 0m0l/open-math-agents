import Mathlib

/-!
Source: https://mathoverflow.net/questions/138998

Can the expansion of a globally bounded G-function at a singular point have a
logarithmic term, even for a diagonal of a rational function? We ask for a
witness over the rationals with integer Taylor coefficients. Integrality gives
at least unit radius at every finite place. The scaled coefficient bound gives
positive radius at the Archimedean place. The witness satisfies a second-order
linear differential equation over the polynomial ring. We write this equation
using the Euler derivative x d/dx. Its leading coefficient vanishes at r.

A three-variable rational diagonal is encoded by expanding first in z with
polynomial coefficients in y and x. Clearing a denominator with nonzero
constant term gives a polynomial, and the n-th diagonal coefficient is the
coefficient of x^n y^n z^n. The real radial expansion at r has a nonzero
multiple of the logarithm and a remainder tending to a finite limit.
The statement covers the branching and diagonal questions. The post also asks
a further question about irreducible operators and their monodromy. Daniel
Litt gave an affirmative answer to the branching question on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_138998

open Filter PowerSeries
open scoped Topology

noncomputable def series (a : ℕ → ℤ) : PowerSeries ℚ := mk fun n => (a n : ℚ)

noncomputable def theta (F : PowerSeries ℚ) : PowerSeries ℚ :=
  X * derivative ℚ F

def RationalDiagonal (a : ℕ → ℤ) : Prop :=
  ∃ (H : PowerSeries (Polynomial (Polynomial ℚ)))
    (P Q : Polynomial (Polynomial (Polynomial ℚ))),
    ((Q.coeff 0).coeff 0).coeff 0 ≠ 0 ∧ (Q : PowerSeries (Polynomial (Polynomial ℚ))) * H = P ∧
    ∀ n, ((coeff n H).coeff n).coeff n = (a n : ℚ)

theorem main : ∃ (a : ℕ → ℤ) (r : ℚ), 0 < r ∧ RationalDiagonal a ∧
    (∃ M : ℝ, ∀ n, |(a n : ℝ)| * (r : ℝ) ^ n ≤ M) ∧
    (∃ p q u : Polynomial ℚ, p ≠ 0 ∧ p.eval r = 0 ∧
      (p : PowerSeries ℚ) * theta (theta (series a)) +
      (q : PowerSeries ℚ) * theta (series a) + (u : PowerSeries ℚ) * series a = 0) ∧
    ∃ c d : ℝ, 0 < c ∧ Tendsto
      (fun x : ℝ => (∑' n : ℕ, (a n : ℝ) * ((r : ℝ) * x) ^ n) +
        c * Real.log (1 - x)) (𝓝[<] 1) (𝓝 d) := by
  sorry

end OMA.S_mo_138998

