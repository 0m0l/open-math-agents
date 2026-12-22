import Mathlib

/-!
# Spherical harmonic rearrangement for giant vesicle membrane flickering

Source: https://mathoverflow.net/questions/212523
Credit: @dr-jun

What is stated: in the spherical harmonic expansion of giant vesicle membrane fluctuations
from Meleard, Pott, Bouvrais, and Ipsen (Eur. Phys. J. E 34, 1-14, 2011), the complex
expansion over modes `2 <= n <= nMax` and `-n <= m <= n` rearranges into the real sine-cosine
series of equation (3) once the zonal coefficient `m = 0` is kept unhalved (`U n 0 = a n 0`,
consistent with equation (4), `|U n 0|^2 = |a n 0|^2`) and each negative-order term `-m`
is paired as the complex conjugate of the positive-order term `m` (reflecting reality of the
membrane radius function).

How it is settled: proved in `proofs/mo-212523.lean`.
-/

namespace OMA.S_mo_212523

open Finset Complex

/-- Rearrangement of the complex spherical harmonic sum of a real membrane profile into
its real trigonometric form (equations (2)-(4) of Meleard et al. 2011). -/
theorem main :
    ∀ (nMax : ℕ) (φ : ℝ) (U Y : ℕ → ℤ → ℂ) (a b P : ℕ → ℤ → ℝ),
      (∀ n, U n 0 = (a n 0 : ℂ)) →
      (∀ n, Y n 0 = (P n 0 : ℂ)) →
      (∀ n (m : ℤ), 0 < m → U n m = ((a n m : ℂ) - I * (b n m : ℂ)) / 2) →
      (∀ n (m : ℤ), 0 < m → Y n m = (P n m : ℂ) * exp (((m : ℝ) * φ : ℝ) * I)) →
      (∀ n (m : ℤ), 0 < m → U n (-m) * Y n (-m) = starRingEnd ℂ (U n m * Y n m)) →
      (∑ n ∈ Icc 2 nMax, ∑ m ∈ Icc (-(n : ℤ)) (n : ℤ), U n m * Y n m) =
        ∑ n ∈ Icc 2 nMax,
          (((a n 0 * P n 0 : ℝ) : ℂ) +
            ∑ m ∈ Icc (1 : ℤ) (n : ℤ),
              (((a n m * Real.cos ((m : ℝ) * φ) + b n m * Real.sin ((m : ℝ) * φ)) *
                P n m : ℝ) : ℂ)) := by
  sorry

end OMA.S_mo_212523
