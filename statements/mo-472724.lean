import Mathlib

/-!
# Mellin transforms and the Dirichlet series of odd-weight Eisenstein series

Source: https://mathoverflow.net/questions/472724

For a Fourier expansion in nonnegative integral powers of q, remove the constant
term and restrict to q = exp(-2πt). Absolute convergence of the Dirichlet series
suffices for the Mellin identity, regardless of the transformation law.
A finite power expansion at zero gives a meromorphic continuation to a
half-plane determined by the exponent of the remainder. If the expansion can
be truncated at arbitrarily large exponents, the half-plane continuations
agree on overlaps by uniqueness and give a continuation to the plane.

For the Eisenstein series of odd integral weight k ≥ 3, the coefficients in
the normalized nonconstant part are the divisor sums σ_(k-1). The Dirichlet
series converges for Re(s) > k, and its continuation to the complex plane is
the product ζ(s)ζ(s-(k-1)), as suggested by Henri Cohen in the discussion.
-/

open Complex Filter MeasureTheory Set
open scoped Asymptotics Topology

namespace OMA.S_mo_472724

noncomputable section

/-- The normalized nonconstant Fourier expansion along the imaginary axis. -/
def qSeed (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, a n * (Real.exp (-((2 * Real.pi) * n) * t) : ℂ)

/-- The factor that multiplies the Dirichlet series in the Mellin transform. -/
def mellinFactor (s : ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Gamma s

/-- A finite power expansion subtracted on the interval from zero to one. -/
def powerPart {m : ℕ} (coeff exponent : Fin m → ℂ) (t : ℝ) : ℂ :=
  ∑ j, coeff j * (Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ exponent j) t

/-- Mellin integral with a finite power expansion subtracted at zero and integrated explicitly. -/
def regularizedMellin {m : ℕ} (f : ℝ → ℂ)
    (coeff exponent : Fin m → ℂ) (s : ℂ) : ℂ :=
  mellin (fun t => f t - powerPart coeff exponent t) s +
    ∑ j, coeff j / (s + exponent j)

/-- A zeta factor expressed using the pole-subtracted theta Mellin integral. -/
def zetaIntegral (s : ℂ) : ℂ :=
  let theta := (HurwitzZeta.hurwitzEvenFEPair 0).f_modif
  (s * (mellin theta (s / 2) / 2) - 1 - s / (1 - s)) /
    (2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2 + 1))

/-- Fourier coefficients after removing the constant and dividing by the common factor. -/
def eisensteinCoeff (k n : ℕ) : ℂ :=
  ArithmeticFunction.sigma (k - 1) n

/-- The entire-plane meromorphic continuation of the normalized L-series. -/
def eisensteinL (k : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s * riemannZeta (s - (k - 1 : ℕ))

theorem main :
    (∀ (a : ℕ → ℂ) (s : ℂ), a 0 = 0 → 0 < s.re → LSeriesSummable a s →
      (∀ t : ℝ, 0 < t →
        HasSum (fun n : ℕ => a n * (Real.exp (-((2 * Real.pi) * n) * t) : ℂ))
          (qSeed a t)) ∧
      HasMellin (qSeed a) s (mellinFactor s * LSeries a s)) ∧
    (∀ {m : ℕ} (f : ℝ → ℂ) (coeff exponent : Fin m → ℂ) (B decay : ℝ),
      let rem := fun t => f t - powerPart coeff exponent t
      0 < decay → LocallyIntegrableOn rem (Ioi 0) →
      (rem =O[atTop] fun t => Real.exp (-decay * t)) →
      (rem =O[𝓝[>] 0] fun t : ℝ => t ^ B) →
      MeromorphicOn (regularizedMellin f coeff exponent) {s | -B < s.re} ∧
      ∀ s : ℂ, -B < s.re → (∀ j, 0 < s.re + (exponent j).re) →
        HasMellin f s (regularizedMellin f coeff exponent s)) ∧
    (∀ k : ℕ, 3 ≤ k → Odd k →
      Meromorphic (eisensteinL k) ∧
      ∀ s : ℂ, (k : ℝ) < s.re →
        LSeriesHasSum (eisensteinCoeff k) s (eisensteinL k s) ∧
        mellin (qSeed (eisensteinCoeff k)) s / mellinFactor s = eisensteinL k s) ∧
    (∀ (k : ℕ) (s : ℂ),
      eisensteinL k s = zetaIntegral s * zetaIntegral (s - (k - 1 : ℕ))) := by
  sorry

end

end OMA.S_mo_472724
