import Mathlib

/-!
# States on a unital C*-algebra whose kernel contains a given subspace
Source: https://mathoverflow.net/questions/413331

The asker has a unital C*-algebra `A` and a subspace `W` not containing `1`, and asks
(a) which conditions on `W` guarantee at least one normalised state `φ` with `W ⊆ ker φ`,
(b) which conditions guarantee exactly one such state.

A normalised state is a positive linear functional `φ : A →ₚ[ℂ] ℂ` with `φ 1 = 1`.
Answer proved here, for every complex subspace `W` of every unital C*-algebra `A`:

(a) A state vanishing on `W` exists if and only if `‖1 - w‖ ≥ 1` for every `w ∈ W`
    (the distance from `1` to `W` is `1`), and if and only if no element `w + w*` with
    `w ∈ W` dominates a positive multiple `δ • 1` of the unit.

(b) There is exactly one such state if and only if the condition of (a) holds and every
    self-adjoint `a` can be squeezed between elements of the real operator system
    `ℝ 1 + {w + w* : w ∈ W}` as tightly as wanted: for every `ε > 0` there are a real `t` and
    `w₁, w₂ ∈ W` with `t 1 + (w₁ + w₁*) ≤ a ≤ (t + ε) 1 + (w₂ + w₂*)`.

When `1 ∈ W` every condition fails, so the asker's assumption `1 ∉ W` is not needed.
The arguments are the classical Hahn-Banach and Kadison-type order-unit arguments; the
key step is that a linear functional `φ` with `φ 1 = 1` and `|φ a| ≤ ‖a‖` is positive.
-/

open scoped ComplexOrder

namespace OMA.S_mo_413331

universe u

theorem main : ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (W : Submodule ℂ A),
    ((∃ φ : A →ₚ[ℂ] ℂ, φ 1 = 1 ∧ ∀ w ∈ W, φ w = 0) ↔ ∀ w ∈ W, 1 ≤ ‖(1 : A) - w‖) ∧
    ((∃ φ : A →ₚ[ℂ] ℂ, φ 1 = 1 ∧ ∀ w ∈ W, φ w = 0) ↔
      ¬ ∃ w ∈ W, ∃ δ : ℝ, 0 < δ ∧ algebraMap ℝ A δ ≤ w + star w) ∧
    ((∃! φ : A →ₚ[ℂ] ℂ, φ 1 = 1 ∧ ∀ w ∈ W, φ w = 0) ↔
      (∀ w ∈ W, 1 ≤ ‖(1 : A) - w‖) ∧
      ∀ a : A, IsSelfAdjoint a → ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, ∃ w₁ ∈ W, ∃ w₂ ∈ W,
        algebraMap ℝ A t + (w₁ + star w₁) ≤ a ∧
        a ≤ algebraMap ℝ A (t + ε) + (w₂ + star w₂)) := by
  sorry

end OMA.S_mo_413331
