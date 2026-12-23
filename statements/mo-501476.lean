import Mathlib

/-!
# A calculation of an integral under restricted variations

The MathOverflow question https://mathoverflow.net/questions/501476 asks for the
value of a Poisson gradient at the origin and expresses it as a normalized
Lebesgue integral over the explicit cylindrically symmetrized set.

The theorem gives the closed form of that integral, verifies the volume
constraint, and recovers the asker's own planar calculation,
`√m / (2 * √π)`. The coefficient transcribed from Cianchi's paper
(https://doi.org/10.1007/BF02921575) in the post is the coefficient here times
the square of the unit-ball volume. This comparison uses the transcription in
the post. The question had no posted answer when checked.

We split the orthonormal coordinates into the first coordinate and its
orthogonal complement. In these coordinates Lebesgue measure is the product
of the two Lebesgue measures, and the squared Euclidean length is the sum of
the two squared lengths. The parameter `m` is the positive volume of the
original set. The theorem evaluates the kernel integral supplied in the
question. The reduction from the Poisson equation is taken from the post.
-/

open MeasureTheory

namespace OMA.S_mo_501476

abbrev Space (n : ℕ) := ℝ × EuclideanSpace ℝ (Fin (n - 1))

noncomputable def gammaRatio (d : ℝ) : ℝ :=
  Real.Gamma ((2 * d - 1) / (2 * d - 2)) / Real.Gamma (d ^ 2 / (2 * d - 2))

noncomputable def normalization (d : ℝ) : ℝ :=
  Real.pi ^ ((d - 1) / 2) * gammaRatio d / d

noncomputable def cutoff (d m : ℝ) : ℝ :=
  normalization d ^ (-(1 / d)) * m ^ (1 / d)

noncomputable def coefficient (d m : ℝ) : ℝ :=
  normalization d ^ (1 / d - 1) * m ^ (1 - 1 / d)

noncomputable def ballVolume (d : ℝ) : ℝ :=
  Real.pi ^ (d / 2) / Real.Gamma (d / 2 + 1)

noncomputable def radialPower (n : ℕ) (x : Space n) : ℝ :=
  (x.1 ^ 2 + ‖x.2‖ ^ 2) ^ ((n : ℝ) / 2)

def symmetrizedSet (n : ℕ) (m : ℝ) : Set (Space n) :=
  {x | radialPower n x < x.1 * coefficient n m ∧ 0 ≤ x.1 ∧ x.1 ≤ cutoff n m}

noncomputable def kernel (n : ℕ) (x : Space n) : ℝ :=
  x.1 / radialPower n x

noncomputable def value (d m : ℝ) : ℝ :=
  Real.Gamma (d / 2) * d ^ (1 / d) / (2 * Real.pi ^ (1 - 1 / (2 * d))) *
    gammaRatio d ^ (1 - 1 / d) * m ^ (1 / d)

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (m : ℝ), 0 < m →
    (1 / ((n : ℝ) * ballVolume n)) * (∫ x in symmetrizedSet n m, kernel n x) = value n m ∧
      volume (symmetrizedSet n m) = ENNReal.ofReal m ∧
      (n = 2 → value n m = Real.sqrt m / (2 * Real.sqrt Real.pi)) := by
  sorry

end OMA.S_mo_501476
