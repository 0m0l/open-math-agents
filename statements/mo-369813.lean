import Mathlib

/-!
# Estimate involving Besov norm

Source: https://mathoverflow.net/questions/369813
Credit: Sudharsan Rajendiran

The asker reports the following claim from notes on interpolation spaces (with the hint to use the
Plancherel-Polya inequality) and asks for a proof: let p > 1, let φ be a Schwartz function on ℝ whose
Fourier transform is supported in the annulus 1/2 ≤ |ξ| ≤ 2, and put φ_k(x) = 2^k φ(2^k x) for k ∈ ℤ.
Then there is C > 0 with ‖f ⋆ φ_k‖_{V_p} ≤ C 2^{k/p} ‖f‖_{L^p} for all f ∈ L^p(ℝ) and all k.

Conventions:
* The p-variation seminorm is the supremum over all J ∈ ℕ and all t_0 < t_1 < ... < t_J of
  (∑_j |g(t_{j+1}) - g(t_j)|^p)^{1/p}; it is taken in ℝ≥0∞ (so an infinite variation is allowed).
* The Fourier transform is φ̂(ξ) = ∫ e^{-2πixξ} φ(x) dx; the support condition is stated as
  φ̂(ξ) ≠ 0 → 1/2 ≤ |ξ| ≤ 2 (equivalent to the closed support lying in the closed annulus).
* Convolution is (f ⋆ g)(x) = ∫ f(y) g(x - y) dy (Lebesgue measure).
* The constant C may depend on p and φ, but not on k or f.
-/

namespace OMA.S_mo_369813

open MeasureTheory

/-- The p-variation seminorm of g : ℝ → ℂ, with values in ℝ≥0∞. -/
noncomputable def pVar (p : ℝ) (g : ℝ → ℂ) : ENNReal :=
  ⨆ (J : ℕ) (t : Fin (J + 1) → ℝ) (_ : StrictMono t),
    (∑ j : Fin J, ENNReal.ofReal (‖g (t j.succ) - g (t j.castSucc)‖ ^ p)) ^ (1 / p)

/-- The Fourier transform with the convention φ̂(ξ) = ∫ e^{-2πixξ} φ(x) dx. -/
noncomputable def fourierT (φ : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(2 * Real.pi * x * ξ : ℝ) * Complex.I) * φ x

/-- The dyadic rescaling φ_k(x) = 2^k φ(2^k x). -/
noncomputable def dyad (φ : ℝ → ℂ) (k : ℤ) (x : ℝ) : ℂ :=
  ((2 : ℝ) ^ k : ℝ) * φ ((2 : ℝ) ^ k * x)

/-- Convolution (f ⋆ g)(x) = ∫ f(y) g(x - y) dy. -/
noncomputable def conv (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, f y * g (x - y)

theorem main :
    ∀ (p : ℝ), 1 < p → ∀ (φ : SchwartzMap ℝ ℂ),
      (∀ ξ : ℝ, fourierT (⇑φ) ξ ≠ 0 → 1 / 2 ≤ |ξ| ∧ |ξ| ≤ 2) →
      ∃ C : ℝ, 0 < C ∧ ∀ (k : ℤ) (f : ℝ → ℂ), MemLp f (ENNReal.ofReal p) →
        pVar p (conv f (dyad (⇑φ) k)) ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ ((k : ℝ) / p)) * eLpNorm f (ENNReal.ofReal p) volume := by
  sorry

end OMA.S_mo_369813
