import Mathlib

/-!
# Local sublevel sets do not determine the global Morse filtration

Source: https://mathoverflow.net/questions/441305

This answers the second question about recovering sublevel homotopy types from the
individual members of a finite open cover. Both functions live on the standard unit circle.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace OMA.S_mo_441305

/-- The one dimensional Morse condition in a genuine smooth local coordinate.
At each point the first two derivatives in that coordinate cannot both vanish. -/
def CircleMorse (h : Circle → ℝ) : Prop :=
  ContMDiff (𝓡 1) 𝓘(ℝ) ∞ h ∧
    ∀ z : Circle, ∃ (chart : Circle → ℝ) (parameter : ℝ → Circle),
      parameter 0 = z ∧
      ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞ chart z ∧
      ContMDiffAt 𝓘(ℝ) (𝓡 1) ∞ parameter 0 ∧
      (∀ᶠ t : ℝ in 𝓝 0, chart (parameter t) = t) ∧
      (∀ᶠ w : Circle in 𝓝 z, parameter (chart w) = w) ∧
      (deriv (h ∘ parameter) 0 ≠ 0 ∨ deriv (deriv (h ∘ parameter)) 0 ≠ 0)

/-- The local homeomorphisms preserve the height on each entire patch, and therefore
agree with the inclusions of its sublevels as the threshold varies. -/
theorem main : ∃ (f g : Circle → ℝ) (U V : Fin 4 → Set Circle),
    CircleMorse f ∧ CircleMorse g ∧
    (∀ i, IsOpen (U i) ∧ IsOpen (V i)) ∧
    (⋃ i, U i) = univ ∧ (⋃ i, V i) = univ ∧
    (∀ i, ∃ e : U i ≃ₜ V i, ∀ z : U i, g z = f (e z)) ∧
    (∀ i (c : ℝ), Nonempty
      ((U i ∩ {z | g z ≤ c} : Set Circle) ≃ₜ (V i ∩ {z | f z ≤ c} : Set Circle))) ∧
    ¬ Nonempty (ContinuousMap.HomotopyEquiv {z | f z ≤ 0} {z | g z ≤ 0}) := by
  sorry

end OMA.S_mo_441305
