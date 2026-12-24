import Mathlib

/-!
# Vanishing of finite-energy solutions of a Poisson equation at infinity

Source: https://mathoverflow.net/questions/57258
Credit: @dzako

Patrícia Cunha asks about decay for the equation with a potential in real
dimension three, with coefficients and right-hand side in L^p for an
exponent between one and three. We give an averaged decay consequence
throughout this range, a sufficient condition for uniform pointwise decay,
and a smooth counterexample to unconditional pointwise decay. For every
subcritical exponent between one inclusive and three halves exclusive,
the counterexample works both with zero potential and with a strictly
positive potential. In fact one can prescribe any potential in that L^p
space and still obtain a right-hand side in the same space.

The homogeneous energy class is represented by its L^6 representative and
an L^2 differential. Smooth compactly supported approximants converge to
the representative in L^6 and their derivatives converge to the differential
in L^2. The Laplacian is Mathlib's Euclidean Laplacian.
-/

noncomputable section
namespace OMA.S_mo_57258
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)
end OMA.S_mo_57258
end

noncomputable section
namespace OMA.S_mo_57258
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff

def EnergyClass (u : E → ℝ) : Prop :=
  MemLp u 6 volume ∧ ∃ (g : E → E →L[ℝ] ℝ) (v : ℕ → E → ℝ),
    MemLp g 2 volume ∧ (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n)) ∧
    Tendsto (fun n => ∫ x, |u x-v n x|^6) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, ‖g x - fderiv ℝ (v n) x‖^2) atTop (𝓝 0)
end OMA.S_mo_57258
end

noncomputable section
namespace OMA.S_mo_57258
open Set Filter MeasureTheory Metric Laplacian
open scoped ENNReal Topology ContDiff InnerProductSpace

theorem main :
    (∀ u : E → ℝ, EnergyClass u →
      Tendsto (fun N : ℕ => ∫ x in {x : E | (N:ℝ) ≤ ‖x‖}, |u x|^6) atTop (𝓝 0) ∧
      (UniformContinuous u → ∀ ε : ℝ, 0<ε → ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → |u x| < ε)) ∧
    ∃ (u A : E → ℝ), ContDiff ℝ ∞ u ∧ EnergyClass u ∧
      (∀ R : ℝ, ∃ x : E, R ≤ ‖x‖ ∧ u x=1) ∧
      (∀ R : ℝ, 0 < volume {x : E | R < ‖x‖ ∧ 1/2 < u x}) ∧
      (∀ x, 0<A x) ∧ (∀ p : ℝ, 1≤p → MemLp A (ENNReal.ofReal p) volume) ∧
      ∀ p : ℝ, 1≤p → p<3/2 → ∀ a : E → ℝ, MemLp a (ENNReal.ofReal p) volume →
        ∃ b : E → ℝ, MemLp b (ENNReal.ofReal p) volume ∧ ∀ x, -Δ u x+a x*u x=b x := by
  sorry
end OMA.S_mo_57258
end
