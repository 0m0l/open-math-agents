import Mathlib

/-!
# Zagier's `L_2(f, 3)` Formula: Functional Equation, Constants, Bessel Tail Decay, and Euler Factor

Source: https://mathoverflow.net/q/366972 (question body on Zagier's formula
for `L_2(f, 3) = zeta(2) L(Sym^2 E, 3)` using the completed function
`L_2^*(f, s) = (2 pi)^(-2s) N^s Gamma(s) Gamma(s - 1) L_2(f, s)`, the Bessel
integrals `G_1(x) = ∫_x^∞ t^4 K_1(t) dt`, `G_2(x) = ∫_x^∞ t^(-2) K_1(t) dt`,
and the constants `C = 2 pi^2 N^(-1) L(Sym^2 E, 2)` and `2^8 pi^6 / N^3`).

This statement formalizes four exact analytic/algebraic identities from the
question:

1. Completed functional-equation symmetry and Zagier constants:
   - The reflection `s ↦ 3 - s` is an involution fixing `Re(s) = 3/2`,
     pairing `3 ↔ 0` and `2 ↔ 1`.
   - Under `Gamma(s) Gamma(s - 1) = 2^(3 - 2s) ∫_0^∞ K_1(2t) (2t)^(2s-1) dt/t`,
     the inverse of `(2 pi)^(-6) N^3 * 2^(-3)` divided by `2` equals Zagier's
     exact coefficient `2^8 * pi^6 / N^3`, and `2^(3 - 6) * (2 pi)^(-6) * N^3 = N^3 / (2^9 * pi^6)`.
   - Dividing `prefac N 2 = N^2 / (16 * pi^4)` by `prefac N 3 = N^3 / (32 * pi^6)`
     gives Zagier's exact residue coefficient `2 * pi^2 / N`.
2. Exact antiderivative and exponential tail bounds for `G_1(x)` and `G_2(x)`:
   for any `M ≥ 0`, `x ≥ 1`, and continuous `K : ℝ → ℝ` satisfying
   `0 ≤ K t ≤ M * exp(-t)` on `[x, ∞)`:
   - `t ↦ t^4 * K t` and `t ↦ t^(-2) * K t` are integrable on `Ioi x`,
   - `0 ≤ ∫ t in Ioi x, t^(-2) * K t ≤ M * exp(-x)`,
   - `0 ≤ ∫ t in Ioi x, t^4 * K t ≤ M * (x^4 + 4*x^3 + 12*x^2 + 24*x + 24) * exp(-x)`.
3. Degree-4 local Euler factor of `L_2(f, s) = zeta(s - 1) * L(Sym^2 E, s)`
   at a good prime `p` (`alpha * beta = 1`, `a_p = alpha + beta`):
   `(1 - p * X) * (1 - alpha^2 * X) * (1 - X) * (1 - beta^2 * X)` has
   constant term `1`, linear coefficient `-(p + a_p^2 - 1)`, and `X^4`
   coefficient `p`.
4. Exact positivity and strict decay check on the exponential majorant:
   `t ↦ -(t^4 + 4*t^3 + 12*t^2 + 24*t + 24) * exp(-t)` has derivative `t^4 * exp(-t)`
   everywhere on `ℝ` and tends to `0` as `t → ∞`.

What is not formalized: the full derivation of Zagier's `L_2(f, 3)` identity
from inverse Mellin transform and contour shifting (Lavrik's method), or the
definition/asymptotics of the modified Bessel function `K_1(t)` in Mathlib.

Credit: @yhay81
-/

namespace OMA.S_mo_366972

/-- Completed prefactor `(2 pi)^(-2s) * N^s * Gamma(s) * Gamma(s - 1)` at integer `s`. -/
noncomputable def prefac (N : ℝ) (s : ℤ) : ℝ :=
  (2 * Real.pi) ^ (-(2 * s)) * N ^ s * Real.Gamma (s : ℝ) * Real.Gamma ((s : ℝ) - 1)

/-- Elementary antiderivative `-P_4(t) exp(-t)` of `t^4 exp(-t)`. -/
noncomputable def tailAntideriv (t : ℝ) : ℝ :=
  -(t ^ 4 + 4 * t ^ 3 + 12 * t ^ 2 + 24 * t + 24) * Real.exp (-t)

theorem main :
    ((∀ s : ℂ, (3 - (3 - s) = s) ∧ ((3 - s).re = s.re ↔ s.re = 3 / 2)) ∧
      (∀ N : ℝ, 0 < N →
        prefac N 2 / prefac N 3 = 2 * Real.pi ^ 2 / N ∧
        ((2 * Real.pi) ^ (-6 : ℤ) * N ^ (3 : ℤ) * (2 : ℝ) ^ (-3 : ℤ))⁻¹ / 2 =
          2 ^ 8 * Real.pi ^ 6 / N ^ 3 ∧
        (2 : ℝ) ^ (3 - 2 * (3 : ℤ)) * (2 * Real.pi) ^ (-6 : ℤ) * N ^ (3 : ℤ) =
          N ^ 3 / (2 ^ 9 * Real.pi ^ 6))) ∧
    (∀ t : ℝ,
      HasDerivAt tailAntideriv (t ^ 4 * Real.exp (-t)) t ∧
      Filter.Tendsto tailAntideriv Filter.atTop (nhds 0)) ∧
    (∀ (M x : ℝ) (K : ℝ → ℝ), 0 ≤ M → 1 ≤ x → ContinuousOn K (Set.Ici x) →
      (∀ t : ℝ, x ≤ t → 0 ≤ K t ∧ K t ≤ M * Real.exp (-t)) →
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℤ) * K t) (Set.Ioi x) ∧
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ 4 * K t) (Set.Ioi x) ∧
      0 ≤ ∫ t in Set.Ioi x, t ^ (-2 : ℤ) * K t ∧
      ∫ t in Set.Ioi x, t ^ (-2 : ℤ) * K t ≤ M * Real.exp (-x) ∧
      0 ≤ ∫ t in Set.Ioi x, t ^ 4 * K t ∧
      ∫ t in Set.Ioi x, t ^ 4 * K t ≤
        M * (x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 24 * x + 24) * Real.exp (-x)) ∧
    (∀ (α β p X : ℂ), α * β = 1 →
      (1 - p * X) * (1 - α ^ 2 * X) * (1 - X) * (1 - β ^ 2 * X) =
        1 - (p + (α + β) ^ 2 - 1) * X +
          (p * ((α + β) ^ 2 - 1) + (α + β) ^ 2 - 1) * X ^ 2 -
          (p * ((α + β) ^ 2 - 1) + 1) * X ^ 3 +
          p * X ^ 4) := by
  sorry

end OMA.S_mo_366972
