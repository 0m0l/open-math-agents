import Mathlib

/-!
Source: https://mathoverflow.net/questions/366130

Equation (4) asks for the proposed bound `‖T_k‖₁ ≲ 2^k`. For a dimension
`n ≥ 1` and an even complex-valued Schwartz profile `K` equal to 1 for `|r| < 100`,
the kernel at radius `r` is
`(K(r / 2^k) - K(r / 2^(k-1))) * σ̂(r)`. Here `σ` is surface measure on
the unit sphere and the frequency convention is the one in the post,
with phase `x · θ`. The constant in (4) may depend on `n` and `K`, but
must be independent of the integer `k ≥ 1`.

We use probability surface measure. In dimension one its transform is
`cos r`. In dimension at least two, the projection of surface measure
onto the axis of the frequency has density proportional to
`(1 - t²)^((n - 3)/2)` on `(-1, 1)`. Symmetry leaves only the
cosine in the Fourier integral. The weighted radial integral is the
Euclidean L¹ norm divided by the area of the unit sphere. Both
normalizations are by fixed positive dimension-dependent constants
and leave the proposed bound equivalent to (4).
-/

namespace OMA.S_mo_366130

open MeasureTheory Set
open scoped ENNReal

noncomputable def latitudeWeight (n : ℕ) (t : ℝ) : ℝ :=
  (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)

noncomputable def sphereTransform (n : ℕ) (r : ℝ) : ℝ :=
  if n = 1 then Real.cos r else
    (∫ t in (-1 : ℝ)..1, Real.cos (r * t) * latitudeWeight n t) /
      (∫ t in (-1 : ℝ)..1, latitudeWeight n t)

noncomputable def dyadicKernel (n : ℕ) (K : SchwartzMap ℝ ℂ) (k : ℕ) (r : ℝ) : ℂ :=
  (K (r / 2 ^ k) - K (r / 2 ^ (k - 1))) * (sphereTransform n r : ℂ)

noncomputable def kernelL1 (n : ℕ) (K : SchwartzMap ℝ ℂ) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) * ‖dyadicKernel n K k r‖)

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ K : SchwartzMap ℝ ℂ,
      (∀ r : ℝ, K (-r) = K r) → (∀ r : ℝ, |r| < 100 → K r = 1) →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ k : ℕ, 1 ≤ k → kernelL1 n K k ≤ ENNReal.ofReal (C * (2 : ℝ) ^ k) := by
  sorry

end OMA.S_mo_366130
