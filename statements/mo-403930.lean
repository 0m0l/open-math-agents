import Mathlib

/-!
# Uniqueness of smooth whole-space Leray solutions

Question 2 asks whether two smooth solutions of the unforced incompressible
three-dimensional Navier–Stokes equations in the Leray energy class agree
when they have the same initial velocity. Smoothness is imposed up to the
initial time as well as at positive times. We use the pressure formulation
and the standard Leray–Hopf energy inequality from almost every starting
time and from time zero. We require finite energy at every time.

Source: https://mathoverflow.net/questions/403930
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_403930

open MeasureTheory Set
open scoped ContDiff ENNReal

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def axis (i : Fin 3) : Space :=
  EuclideanSpace.single i 1

/-- Spatial partial derivative in a coordinate direction. -/
noncomputable def partialDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (f : Space → F) (x : Space) : F :=
  fderiv ℝ f x (axis i)

noncomputable def energy (v : ℝ → Space → Space) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖v t x‖ ^ 2)

noncomputable def dissipation (v : ℝ → Space → Space) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (∑ i : Fin 3, ‖partialDeriv i (v t) x‖ ^ 2)

/-- A smooth velocity-pressure solution with the Leray–Hopf energy bounds. -/
def SmoothLeray (ν T : ℝ) (v : ℝ → Space → Space) : Prop :=
  ∃ p : ℝ → Space → ℝ,
    ContDiffOn ℝ ∞ (Function.uncurry v) (Icc 0 T ×ˢ (univ : Set Space)) ∧
    ContDiffOn ℝ ∞ (Function.uncurry p) (Ioo 0 T ×ˢ (univ : Set Space)) ∧
    (∀ t ∈ Ioo 0 T, ∀ x : Space,
      (∑ i : Fin 3, (partialDeriv i (v t) x) i) = 0 ∧
      deriv (fun s : ℝ ↦ v s x) t + fderiv ℝ (v t) x (v t x) +
        (WithLp.toLp 2 fun i : Fin 3 ↦ partialDeriv i (p t) x) =
        ν • ∑ i : Fin 3, partialDeriv i (partialDeriv i (v t)) x) ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ Icc 0 T, energy v t ≤ C) ∧
    (∫⁻ t in Icc 0 T, dissipation v t) < ⊤ ∧
    (∀ t ∈ Icc 0 T,
      energy v t + ENNReal.ofReal (2 * ν) * (∫⁻ s in Icc 0 t, dissipation v s)
        ≤ energy v 0) ∧
    (∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ t ∈ Icc s T,
      energy v t + ENNReal.ofReal (2 * ν) * (∫⁻ q in Icc s t, dissipation v q)
        ≤ energy v s)

theorem main :
    ∀ (ν T : ℝ), 0 < ν → 0 < T →
      ∀ v w : ℝ → Space → Space,
        SmoothLeray ν T v → SmoothLeray ν T w → v 0 = w 0 →
          EqOn v w (Icc 0 T) := by
  sorry

end OMA.S_mo_403930
