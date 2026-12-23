import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Parabolic cylinder functions: explicit estimates

Source: https://mathoverflow.net/questions/115792

For every strip width $B$, the estimate applies to all complex $a,z$ with
$|\operatorname{Re}a| \le 1/2$, $|\operatorname{Re}z| \le B$, and
$|\operatorname{Im}a| \ge \max(200,10|\operatorname{Im}z|)$.
The entire even and odd series are DLMF equations 12.4.1, 12.4.3 and 12.4.4.
Their normalizations at zero are DLMF equations 12.2.6 and 12.2.7.

The approximation is a finite truncation with an explicit absolute error.
The initial cutoff depends only on $a,z$. Each extra term in both series
halves the guaranteed error, starting from twice the sum of the magnitudes
of the two weighted terms at the initial cutoff.
-/

namespace OMA.S_mo_115792

/-- The term of degree $2n+j$ after extracting the Gaussian factor.
The indices $j=0$ and $j=1$ give the even and odd series. -/
noncomputable def seriesTerm (a z : ℂ) (j n : ℕ) : ℂ :=
  (∏ k ∈ Finset.range n, (a + (2 * (k : ℂ) + (j : ℂ) + 1 / 2))) *
    z ^ (2 * n + j) / ((2 * n + j).factorial : ℂ)

/-- The Gaussian times $U(a,0)$. -/
noncomputable def evenFactor (a z : ℂ) : ℂ :=
  Complex.exp (-(z ^ 2) / 4) * (Real.sqrt Real.pi : ℂ) /
    ((2 : ℂ) ^ (a / 2 + 1 / 4) * Complex.Gamma (3 / 4 + a / 2))

/-- The Gaussian times the $z$-derivative of $U(a,z)$ at zero. -/
noncomputable def oddFactor (a z : ℂ) : ℂ :=
  -(Complex.exp (-(z ^ 2) / 4) * (Real.sqrt Real.pi : ℂ)) /
    ((2 : ℂ) ^ (a / 2 - 1 / 4) * Complex.Gamma (1 / 4 + a / 2))

/-- Whittaker's parabolic cylinder function $U(a,z)$ in its entire series representation. -/
noncomputable def cylinderU (a z : ℂ) : ℂ :=
  evenFactor a z * (∑' n : ℕ, seriesTerm a z 0 n) +
    oddFactor a z * (∑' n : ℕ, seriesTerm a z 1 n)

/-- The sum of the first $n$ terms from each of the two series. -/
noncomputable def approximation (a z : ℂ) (n : ℕ) : ℂ :=
  evenFactor a z * (∑ k ∈ Finset.range n, seriesTerm a z 0 k) +
    oddFactor a z * (∑ k ∈ Finset.range n, seriesTerm a z 1 k)

/-- A cutoff past which each term has at most half the magnitude of its predecessor. -/
noncomputable def cutoff (a z : ℂ) : ℕ :=
  ⌈2 * ‖z‖ ^ 2 + Real.sqrt ‖a‖ * ‖z‖⌉₊

/-- Twice the sum of the magnitudes of the first omitted weighted terms. -/
noncomputable def errorBound (a z : ℂ) (n : ℕ) : ℝ :=
  2 * (‖evenFactor a z * seriesTerm a z 0 n‖ +
    ‖oddFactor a z * seriesTerm a z 1 n‖)

theorem main :
    ∀ (B : ℝ) (a z : ℂ), |a.re| ≤ 1 / 2 → |z.re| ≤ B →
      max 200 (10 * |z.im|) ≤ |a.im| → ∀ k : ℕ,
        ‖cylinderU a z - approximation a z (cutoff a z + k)‖ ≤
          errorBound a z (cutoff a z) * (1 / 2 : ℝ) ^ k := by sorry

end OMA.S_mo_115792
