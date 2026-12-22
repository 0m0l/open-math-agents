import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# An obstruction to ordinary corner charts for Sobolev mapping spaces

Source: Somnath Basu, https://mathoverflow.net/questions/384321 (CC BY-SA).
Credit: @NotAnonymous33

A negative answer in general, even when the two manifolds coincide.
The counterexample is M = N = [0,1], with their Euclidean metrics.
We consider smooth structures compatible with the Sobolev realization,
as in the question about corners. No assertion about abstract
homeomorphisms or arbitrary unrelated smooth structures is intended.

In dimension one use the absolutely continuous representative
u(x) = u(0) + ∫₀ˣ g, with g in Lᵖ. Point evaluations are continuous
linear on the ambient scalar Sobolev space. The condition on the
target gives one pair of linear inequalities per point.

Any compatible finite-corner chart at the constant zero map would
give the data ruled out below. Center the chart there and retain
the k active faces, allowing k = 0. Each evaluation of the inverse
chart extends differentiably at 0. Near 0 in the orthant its values
give admissible maps. Every ray s ↦ s u for an admissible u is smooth
in the ambient Sobolev space and feasible for 0 ≤ s ≤ 1. Its coordinates
must have a right derivative. These necessary conditions alone are
inconsistent, for every p including the two endpoints.
-/

namespace OMA.S_mo_384321

open Filter Set Topology MeasureTheory
open scoped ENNReal
noncomputable section

abbrev I := ↥(Set.Icc (0 : ℝ) 1)

def maps (p : ℝ≥0∞) : Set (I → ℝ) :=
  {u | (∀ x, u x ∈ Set.Icc (0 : ℝ) 1) ∧
    ∃ g : ℝ → ℝ, MemLp g p (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      ∀ x : I, u x = u ⟨0,left_mem_Icc.mpr zero_le_one⟩ + ∫ t in (0 : ℝ)..x.val, g t}

def corner {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (l : Fin k → E →L[ℝ] ℝ) : Set E := {v | ∀ j, 0 ≤ l j v}

theorem main : ∀ (p : ℝ≥0∞), 1 ≤ p →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
      (l : Fin k → E →L[ℝ] ℝ) (f : E → I → ℝ),
    f 0 = 0 → (∀ x, DifferentiableAt ℝ (fun z => f z x) 0) →
    (∀ᶠ z in 𝓝 (0 : E), z ∈ corner l → f z ∈ maps p) →
    ¬ (∀ u ∈ maps p, ∃ (c : ℝ → E) (v : E), c 0 = 0 ∧
      HasDerivWithinAt c v (Set.Ici 0) 0 ∧
      ∀ᶠ s in 𝓝[≥] 0, c s ∈ corner l ∧ ∀ x, f (c s) x = s * u x) := by
  sorry

end
end OMA.S_mo_384321
