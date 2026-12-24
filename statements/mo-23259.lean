import Mathlib

/-!
# Whitney's four-lines example: topological triviality vs non-existence of C^1 trivializations

Source: https://mathoverflow.net/questions/23259 (answer, score 1)

The answer gives Whitney's classic stratified family in R^3 over z in (0, 1):
the four hypersurfaces x = 0, y = 0, x = y, and x = z * y, with 1-skeleton x = y = 0
and projection (x, y, z) |-> z. Each fiber R^2 is stratified by four concurrent lines
through the origin, whose cross-ratio varies with z. We formalize both halves:
1. Positive (topological trivialization): there exists a jointly continuous map
   `H : Real x (Real x Real) -> Real x Real` with jointly continuous inverse `Hinv` on
   `(0, 1) x R^2` that fixes the origin, equals the identity at `z = 1/2`, and maps each
   of the four lines at `z = 1/2` onto the corresponding line at `z` for every `z in (0, 1)`.
2. Negative (failure of differentiable / C^1 trivialization):
   - Ordered: for any `z1, z2 in (0, 1)` with `z1 != z2`, no map `phi : R^2 -> R^2` fixing
     `(0, 0)` that is differentiable at `(0, 0)` with injective `fderiv` can map a
     neighborhood of `(0, 0)` in each line at `z1` into the corresponding line at `z2`.
   - Unordered (cross-ratio rigidity): for `z1, z2 in (0, 1)`, there exists a continuous
     linear equivalence `L : R^2 equivL R^2` sending the union of the four lines at `z1`
     onto the union at `z2` if and only if `z2 = z1` or `z2 = 1 - z1`. Hence, whenever
     `z2 != z1` and `z2 != 1 - z1`, no map `phi : R^2 -> R^2` fixing `(0, 0)` that is
     differentiable at `(0, 0)` with injective `fderiv` (in particular, no local
     differentiable diffeomorphism admitting a differentiable local left inverse) can map
     a neighborhood of `(0, 0)` in the union of the four lines at `z1` into the union at `z2`.

Conventions mapped to Mathlib:
- Fibers are modeled as `Real x Real` with standard norm topology and `fderiv Real`.
- Individual strata are `line z i` for `i : Fin 4` and their union is `fourLines z`.

Not formalized here:
- Restriction to the compact disk `x^2 + y^2 <= 1` with boundary stratification, or the
  general o-minimal / Coste-Shiota versions of Thom's first isotopy lemma.

Credit: @yhay81
-/

namespace OMA.S_mo_23259

/-- The i-th line through the origin in the fiber over z: x = 0, y = 0, x = y, or x = z * y. -/
def line (z : ℝ) : Fin 4 → Set (ℝ × ℝ)
  | 0 => { p | p.1 = 0 }
  | 1 => { p | p.2 = 0 }
  | 2 => { p | p.1 = p.2 }
  | 3 => { p | p.1 = z * p.2 }

/-- The union of the four lines through the origin in the fiber over z. -/
def fourLines (z : ℝ) : Set (ℝ × ℝ) :=
  ⋃ i : Fin 4, line z i

theorem main :
    (∃ H Hinv : ℝ × (ℝ × ℝ) → ℝ × ℝ,
      ContinuousOn H (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) ∧
      ContinuousOn Hinv (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) ∧
      (∀ z ∈ Set.Ioo (0 : ℝ) 1, ∀ p : ℝ × ℝ, Hinv (z, H (z, p)) = p) ∧
      (∀ z ∈ Set.Ioo (0 : ℝ) 1, ∀ p : ℝ × ℝ, H (z, Hinv (z, p)) = p) ∧
      (∀ p : ℝ × ℝ, H (1 / 2, p) = p) ∧
      (∀ z ∈ Set.Ioo (0 : ℝ) 1, H (z, (0, 0)) = (0, 0)) ∧
      (∀ z ∈ Set.Ioo (0 : ℝ) 1, ∀ i : Fin 4, ∀ p : ℝ × ℝ,
        H (z, p) ∈ line z i ↔ p ∈ line (1 / 2) i) ∧
      (∀ z ∈ Set.Ioo (0 : ℝ) 1, ∀ p : ℝ × ℝ,
        H (z, p) ∈ fourLines z ↔ p ∈ fourLines (1 / 2))) ∧
    (∀ z1 ∈ Set.Ioo (0 : ℝ) 1, ∀ z2 ∈ Set.Ioo (0 : ℝ) 1, z1 ≠ z2 →
      ¬ ∃ φ : ℝ × ℝ → ℝ × ℝ,
        φ (0, 0) = (0, 0) ∧
        DifferentiableAt ℝ φ (0, 0) ∧
        Function.Injective (fderiv ℝ φ (0, 0)) ∧
        ∃ r : ℝ, 0 < r ∧ ∀ i : Fin 4, ∀ p ∈ line z1 i, ‖p‖ < r → φ p ∈ line z2 i) ∧
    (∀ z1 ∈ Set.Ioo (0 : ℝ) 1, ∀ z2 ∈ Set.Ioo (0 : ℝ) 1,
      (∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ p : ℝ × ℝ, L p ∈ fourLines z2 ↔ p ∈ fourLines z1) ↔
        (z2 = z1 ∨ z2 = 1 - z1)) ∧
    (∀ z1 ∈ Set.Ioo (0 : ℝ) 1, ∀ z2 ∈ Set.Ioo (0 : ℝ) 1, z2 ≠ z1 → z2 ≠ 1 - z1 →
      ¬ ∃ φ : ℝ × ℝ → ℝ × ℝ,
        φ (0, 0) = (0, 0) ∧
        DifferentiableAt ℝ φ (0, 0) ∧
        Function.Injective (fderiv ℝ φ (0, 0)) ∧
        ∃ r : ℝ, 0 < r ∧ ∀ p ∈ fourLines z1, ‖p‖ < r → φ p ∈ fourLines z2) ∧
    (∀ z1 ∈ Set.Ioo (0 : ℝ) 1, ∀ z2 ∈ Set.Ioo (0 : ℝ) 1, z2 ≠ z1 → z2 ≠ 1 - z1 →
      ¬ ∃ φ ψ : ℝ × ℝ → ℝ × ℝ,
        φ (0, 0) = (0, 0) ∧
        ψ (0, 0) = (0, 0) ∧
        DifferentiableAt ℝ φ (0, 0) ∧
        DifferentiableAt ℝ ψ (0, 0) ∧
        (∃ r : ℝ, 0 < r ∧ ∀ p : ℝ × ℝ, ‖p‖ < r → ψ (φ p) = p) ∧
        (∃ r : ℝ, 0 < r ∧ ∀ p ∈ fourLines z1, ‖p‖ < r → φ p ∈ fourLines z2)) := by
  sorry

end OMA.S_mo_23259
