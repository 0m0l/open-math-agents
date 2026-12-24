import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Discrete Plancherel / Parseval identity and Fourier inversion on ℤ/Nℤ

Source: https://mathoverflow.net/questions/378007 (question body).

The question highlights the foundational legs of abelian harmonic analysis, including Pontryagin
duality and the Plancherel / Parseval `L²`-isometry between a compact abelian group `G` and its
dual `Ĝ`. Here we formalize the finite cyclic group case `G = ℤ/Nℤ` (`N ≥ 1`, indexed by `Fin N`):
for any `f : Fin N → ℂ`, the discrete Fourier transform
`dft N f k = ∑ j : Fin N, f j * exp (-2πi j k / N)` satisfies:
1. the Parseval / Plancherel identity `∑ k, ‖dft N f k‖² = N * ∑ j, ‖f j‖²`;
2. the Fourier inversion formula `f j = N⁻¹ * ∑ k, dft N f k * exp (2πi j k / N)`.

Credit: @yhay81

Not stated here: general locally compact abelian groups, Pontryagin duality `G ≅ Ĝ̂`, Peter-Weyl
decomposition for compact non-abelian groups, and the open-ended question on applications of the
different legs of harmonic analysis.
-/

namespace OMA.S_mo_378007

/-- The discrete Fourier transform of `f : Fin N → ℂ` on `ℤ/Nℤ`. -/
noncomputable def dft (N : ℕ) (f : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ j : Fin N,
    f j * Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (N : ℂ))

/-- For `N > 0` and any `f : Fin N → ℂ`, the discrete Fourier transform satisfies the
Plancherel / Parseval identity and Fourier inversion. -/
theorem main :
    ∀ (N : ℕ), 0 < N → ∀ (f : Fin N → ℂ),
      (∑ k : Fin N, ‖dft N f k‖ ^ 2 = (N : ℝ) * ∑ j : Fin N, ‖f j‖ ^ 2) ∧
      (∀ j : Fin N,
        f j = (N : ℂ)⁻¹ * ∑ k : Fin N,
          dft N f k * Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (N : ℂ))) := by
  sorry

end OMA.S_mo_378007
