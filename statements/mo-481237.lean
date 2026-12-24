import Mathlib

/-!
# Isoperimetric inequality for the Bergman ball

Source: https://mathoverflow.net/questions/481237/isoperimetric-inequality-for-k%C3%A4hler-manifolds
Author: user67184 (CC BY-SA 4.0)

Question: On the open unit ball `Bⁿ ⊂ ℂⁿ` (`n ≥ 1`) endowed with its Bergman Kähler metric, let
`F ⊂ Bⁿ` be a smooth bounded (relatively compact) domain with Bergman volume `V` and Bergman
boundary area `A`. If `B(0, ρ)` is the Bergman ball centered at `0` whose boundary has the same
Bergman area `A`, must `V ≤ Vol(B(0, ρ))` hold?

Conventions:
* `Bⁿ` is modeled as `Ball n := {z : EuclideanSpace ℂ (Fin n) // ‖z‖ < 1}`.
* The Bergman Riemannian metric is derived from the Kähler potential `-(n + 1) log(1 - ‖z‖²)`:
    `g_z(u, v) = (n + 1) · Re(⟨u, v⟩ / (1 - ‖z‖²) + ⟨u, z⟩ ⟨z, v⟩ / (1 - ‖z‖²)²)`.
  For `n = 1` this gives `g_z(u, u) = 2 |u|² / (1 - |z|²)²` on the Poincaré disk.
* `bergmanEDist n x y` is the infimum of the Bergman lengths of `C¹` curves `γ : ℝ → Ball n`
  joining `x` to `y` on `[0, 1]`. Volume and boundary area are measured by Mathlib's Hausdorff
  measures `μH[2n]` and `μH[2n - 1]` with respect to this exact Bergman metric (any universal
  normalization constant cancels identically between `F` and `ballρ`).
* By radial symmetry, Bergman balls centered at `0` are precisely Euclidean balls `{z | ‖z‖ < ρ}`
  for `0 < ρ < 1`.
* `IsSmoothBoundedDomain n F` requires `F` to be a nonempty open set relatively compact in `Bⁿ`
  whose frontier is locally cut out as a regular level set `{φ = 0}` with `F = {φ < 0}` for a
  smooth real function `φ`.
* The theorem body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_mo_481237

open MeasureTheory
open scoped ContDiff ENNReal MeasureTheory RealInnerProductSpace

/-- Ambient complex Euclidean space `ℂⁿ`. -/
abbrev Cn (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- The open unit ball `Bⁿ ⊂ ℂⁿ`. -/
def Ball (n : ℕ) := {z : Cn n // ‖z‖ < 1}

/-- The Bergman Riemannian inner product on `T_z Bⁿ ≅ ℂⁿ`. -/
noncomputable def bergmanInner (n : ℕ) (z : Ball n) (u v : Cn n) : ℝ :=
  let s : ℝ := 1 - ‖z.val‖ ^ 2
  ((n + 1 : ℝ) *
    (inner ℂ u v / (s : ℂ) +
      inner ℂ u z.val * inner ℂ z.val v / ((s ^ 2 : ℝ) : ℂ))).re

/-- Bergman length of a curve `γ : ℝ → Ball n` over `[0, 1]`. -/
noncomputable def bergmanLen (n : ℕ) (γ : ℝ → Ball n) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc (0 : ℝ) 1,
    ENNReal.ofReal
      (Real.sqrt
        (bergmanInner n (γ t)
          (deriv (fun s => (γ s).val) t)
          (deriv (fun s => (γ s).val) t)))

/-- Bergman intrinsic extended distance on `Bⁿ`. -/
noncomputable def bergmanEDist (n : ℕ) (x y : Ball n) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → Ball n) (_ : ContDiff ℝ 1 (fun s => (γ s).val))
    (_ : γ 0 = x) (_ : γ 1 = y), bergmanLen n γ

/-- `F ⊂ Bⁿ` is a nonempty relatively compact open set with smooth boundary. -/
def IsSmoothBoundedDomain (n : ℕ) [TopologicalSpace (Ball n)] (F : Set (Ball n)) : Prop :=
  IsOpen F ∧
  F.Nonempty ∧
  (∃ R : ℝ, R < 1 ∧ ∀ z ∈ F, ‖z.val‖ ≤ R) ∧
  ∀ p ∈ frontier F, ∃ (U : Set (Ball n)) (φ : Cn n → ℝ),
    IsOpen U ∧ p ∈ U ∧
    ContDiffOn ℝ (∞ : WithTop ℕ∞) φ (Subtype.val '' U) ∧
    F ∩ U = {q ∈ U | φ q.val < 0} ∧
    frontier F ∩ U = {q ∈ U | φ q.val = 0} ∧
    ∀ q ∈ U, φ q.val = 0 → fderiv ℝ φ q.val ≠ 0

theorem main :
    ∀ (n : ℕ) [MetricSpace (Ball n)] [MeasurableSpace (Ball n)] [BorelSpace (Ball n)],
      1 ≤ n →
      (∀ x y : Ball n, edist x y = bergmanEDist n x y) →
      ∀ (F : Set (Ball n)),
        IsSmoothBoundedDomain n F →
        ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
          μH[((2 * n - 1 : ℕ) : ℝ)] (frontier ({z : Ball n | ‖z.val‖ < ρ})) =
            μH[((2 * n - 1 : ℕ) : ℝ)] (frontier F) →
          μH[((2 * n : ℕ) : ℝ)] F ≤
            μH[((2 * n : ℕ) : ℝ)] ({z : Ball n | ‖z.val‖ < ρ}) := by
  sorry

end OMA.S_mo_481237
