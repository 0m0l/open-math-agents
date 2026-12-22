import Mathlib

/-!
# Cesàro summation of a Dirichlet series associated with ζ(s)

Source: https://mathoverflow.net/questions/182088

Let `ρ = β + i γ` range over the non-trivial zeros of the Riemann zeta function `ζ(s)`
(`0 < Re ρ < 1` and `ζ(ρ) = 0`), and consider the logarithmic Cesàro (Riesz) mean of the
Dirichlet series `∑ (Λ(n) - 1) / n^s`:

  `S(s, x) = ∑_{1 ≤ n ≤ x} (1 - log n / log x) * (Λ(n) - 1) / n^s`.

The post states that for every `s ∈ ℂ` with `Re s ≥ sup β` (i.e. `Re ρ ≤ Re s` for every
non-trivial zero `ρ`):
* away from the zeros of `ζ` (and away from the removable singularity at `s = 1`, where
  `-ζ'(s)/ζ(s)` and `ζ(s)` each have a simple pole of residue `1` that cancels),
  `S(s, x) = -ζ'(s)/ζ(s) - ζ(s) + O(1 / log x)` as `x → ∞`;
* when `s = ρ` is a non-trivial zero of `ζ` with `Re ρ = sup β`, `S(s, x)` diverges at
  exact rate `Θ(log x)` as `x → ∞`.
-/

namespace OMA.S_mo_182088

open Asymptotics Filter

/-- A complex number `ρ` is a non-trivial zero of the Riemann zeta function if
`ζ(ρ) = 0` and `0 < Re ρ < 1`. -/
def IsNontrivialZero (ρ : ℂ) : Prop :=
  riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

/-- The logarithmic Cesàro mean
`∑_{1 ≤ n ≤ x} (1 - log n / log x) * (Λ(n) - 1) / n^s`. -/
noncomputable def cesaroSum (s : ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    ((1 - Real.log (n : ℝ) / Real.log x : ℝ) : ℂ) *
      (((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ) / (n : ℂ) ^ s)

theorem main :
    ∀ s : ℂ, s ≠ 1 → (∀ ρ : ℂ, IsNontrivialZero ρ → ρ.re ≤ s.re) →
      (riemannZeta s ≠ 0 →
        (fun x : ℝ => cesaroSum s x - (-deriv riemannZeta s / riemannZeta s - riemannZeta s))
          =O[atTop] (fun x : ℝ => (1 : ℝ) / Real.log x)) ∧
      (riemannZeta s = 0 →
        cesaroSum s =Θ[atTop] Real.log) := by
  sorry

end OMA.S_mo_182088
