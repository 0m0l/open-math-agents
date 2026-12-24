import Mathlib

/-!
# Thurston measure of a Dehn–Thurston ball

Source: https://mathoverflow.net/questions/382443

For a pants decomposition of a surface of genus `g` with `n` punctures, put
`k = 3g - 3 + n`, the number of cuffs. The question asks for the Thurston measure of
the closed sup-norm ball of radius `r > 0` about the Dehn–Thurston coordinates of
a measured lamination `γ`, or for an asymptotic as `r` decreases to zero.

We use the Dehn–Thurston coordinate model of measured laminations. Each cuff has
an intersection coordinate `m ≥ 0` and a real twist coordinate `t`. When `m = 0`,
the representative must satisfy `t ≥ 0`. In these coordinates, Thurston measure is
a constant multiple of Lebesgue measure restricted to the coordinate domain.
See Arana-Herrera and Athreya, Theorem 2.4 and the paragraph that follows it,
https://doi.org/10.1017/fms.2019.49. For the normalization by counting all integral
multicurves on a connected surface, the constant is `2^(-(2g - 3 + n))`.
The post suggests counting simple closed curves. The formula in terms of the
unit ball uses the same normalization for both balls. The coordinate model is
used for each fixed marking and hyperbolic structure.

The exact ball measure is the coordinate normalization times `(2r)^k` times
the product of `r + min(r, mᵢ(γ))` over cuffs. Equivalently, in any normalization,
it is the measure of the radius-one ball about zero times `r^k` times the same
product. The formula covers every measured lamination, including multicurves.
The cuffs are reindexed by `Fin k`. The count `k` is used directly, so no natural
subtraction enters the coordinate definitions. The case `k = 0` uses empty products.
-/

namespace OMA.S_mo_382443

open MeasureTheory
open scoped ENNReal BigOperators

/-- The left indices are intersections and the right indices are twists. -/
abbrev Coordinates (k : ℕ) := (Fin k ⊕ Fin k) → ℝ

def coordinateDomain (k : ℕ) : Set (Coordinates k) :=
  {x | ∀ i : Fin k, 0 ≤ x (Sum.inl i) ∧ (x (Sum.inl i) = 0 → 0 ≤ x (Sum.inr i))}

def zeroCenter (k : ℕ) : coordinateDomain k :=
  ⟨0, fun _ => ⟨le_rfl, fun _ => le_rfl⟩⟩

def ball (k : ℕ) (center : coordinateDomain k) (r : ℝ) : Set (Coordinates k) :=
  {x ∈ coordinateDomain k | ‖x - center.val‖ ≤ r}

noncomputable def thurstonMeasure (k : ℕ) (scale : ℝ≥0∞) : Measure (Coordinates k) :=
  scale • (volume.restrict (coordinateDomain k))

theorem main : ∀ (k : ℕ) (scale : ℝ≥0∞) (center : coordinateDomain k) (r : ℝ),
    0 < scale → scale < ⊤ → 0 < r →
    (thurstonMeasure k scale (ball k center r) =
      scale * ENNReal.ofReal (2 * r) ^ k *
        ∏ i : Fin k, ENNReal.ofReal (r + min r (center.val (Sum.inl i)))) ∧
    (thurstonMeasure k scale (ball k center r) =
      thurstonMeasure k scale (ball k (zeroCenter k) 1) * ENNReal.ofReal r ^ k *
        ∏ i : Fin k, ENNReal.ofReal (r + min r (center.val (Sum.inl i)))) := by
  sorry

end OMA.S_mo_382443
