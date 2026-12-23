import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Factorization of an integral operator with a common cut point

Source: https://mathoverflow.net/questions/88611
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The inner integral has upper endpoint x, as written in the source.
For a continuously differentiable kernel, two conditions characterize
factorizations with continuous kernels. The second factor is explicitly
the negative derivative of the original kernel in its first variable.
-/

namespace OMA.S_mo_88611

open MeasureTheory Set
open scoped ContDiff

noncomputable section

def Factors (G L R : ℝ → ℝ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → ∀ x ∈ Icc (0 : ℝ) 1,
    (∫ v in (0 : ℝ)..1, G x v * f v) =
      ∫ u in x..1, L x u * (∫ v in (0 : ℝ)..x, R u v * f v)

def TriangularAndZeroAtOne (G : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, x < v → G x v = 0) ∧
    ∀ v ∈ Icc (0 : ℝ) 1, G 1 v = 0

def rightFactor (G : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  -deriv (fun s => G s v) u

theorem main :
    ∀ G : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry G) →
      ((∃ L R : ℝ → ℝ → ℝ,
        Continuous (Function.uncurry L) ∧ Continuous (Function.uncurry R) ∧ Factors G L R) ↔
        TriangularAndZeroAtOne G) ∧
      (TriangularAndZeroAtOne G →
        Continuous (Function.uncurry (rightFactor G)) ∧
          Factors G (fun _ _ => 1) (rightFactor G)) := by
  sorry

end

end OMA.S_mo_88611
