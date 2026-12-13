import Mathlib

open MeasureTheory
open scoped InnerProductSpace

namespace OMA.S_mo_391022

noncomputable abbrev RealL2 := Lp ℝ 2 (volume : Measure ℝ)

/-- Testing against every vector is weak continuity in the real Hilbert space. -/
def WeaklyContinuous (v : ℝ → RealL2) : Prop :=
  ∀ w : RealL2, Continuous fun t => ⟪v t, w⟫_ℝ

/-- The quartic estimate and weak continuity alone allow a jump to the large branch.
Continuity of the norm permits the intermediate value argument. For the quintic
equation, `u` is the solution and `v` is its spatial derivative in real `L²`.
The locally absolutely continuous representative of each `H¹` slice satisfies
the displayed spatial fundamental theorem for its square. The last clause
uses this identity and conserved mass and energy to give the uniform bound. -/
theorem main :
    (∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ v : ℝ → RealL2, WeaklyContinuous v ∧ v 0 = 0 ∧
        (∀ t, ‖v t‖ ^ 2 ≤ ε * (1 + ‖v t‖ ^ 4)) ∧
        (∀ t ≠ 0, ‖v t‖ = Real.sqrt ε⁻¹ ∧ 1 < ‖v t‖)) ∧
    (∀ (ε : ℝ) (v : ℝ → RealL2), 0 < ε → ε < 1 / 2 →
      Continuous (fun t => ‖v t‖) → ‖v 0‖ ≤ 1 →
      (∀ t, ‖v t‖ ^ 2 ≤ ε * (1 + ‖v t‖ ^ 4)) →
      ∀ t, ‖v t‖ ^ 2 ≤ 2 * ε) ∧
    (∀ (u v : ℝ → RealL2) (uRep : ℝ → ℝ → ℝ),
      (∀ t, uRep t =ᵐ[volume] ⇑(u t)) →
      (∀ t a b, uRep t b ^ 2 - uRep t a ^ 2 =
        2 * (∫ x in a..b, u t x * v t x)) →
      (∀ t, ‖u t‖ = ‖u 0‖) → 4 / 3 * ‖u 0‖ ^ 4 ≤ 1 / 2 →
      (∀ t, ‖v t‖ ^ 2 - (∫ x, u t x ^ 6) / 3 =
        ‖v 0‖ ^ 2 - (∫ x, u 0 x ^ 6) / 3) →
      ∀ t, ‖v t‖ ^ 2 ≤ 2 * ‖v 0‖ ^ 2 ∧
        ‖u t‖ + ‖v t‖ ≤ 2 * (‖u 0‖ + ‖v 0‖)) := by
  sorry

end OMA.S_mo_391022
