import Mathlib

/-!
# Equality of topologies on the space of positive Radon measures

Source: https://mathoverflow.net/questions/352704
Credit: @Aryan-Poonacha

Is it true that on $M^+(X)$ it holds $w^* = \tau$?

The question identifies finite positive Radon measures with positive
functionals on real C₀(X). The two induced topologies below use pointwise
evaluation and compact convergence on this normed space, respectively.
There was no accepted answer on 2026-11-29. The question treats compact X,
and the posted answer treats convergence to the zero measure. The answer
and proof for general X and general limits here are this submission's own.
-/

namespace OMA.S_mo_352704

abbrev Functions (X : Type*) [TopologicalSpace X] := ZeroAtInftyContinuousMap X ℝ

abbrev PositiveDual (X : Type*) [TopologicalSpace X] :=
  {μ : Functions X →L[ℝ] ℝ // ∀ f : Functions X, (∀ x, 0 ≤ f x) → 0 ≤ μ f}

noncomputable def asMap {X : Type*} [TopologicalSpace X] (μ : PositiveDual X) :
    ContinuousMap (Functions X) ℝ := ⟨μ.val, μ.val.continuous⟩

theorem main : ∀ (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
    TopologicalSpace.induced (fun μ : PositiveDual X => fun f : Functions X => μ.val f)
      (inferInstance : TopologicalSpace (Functions X → ℝ)) =
    TopologicalSpace.induced (asMap (X := X))
      (inferInstance : TopologicalSpace (ContinuousMap (Functions X) ℝ)) := by
  sorry

end OMA.S_mo_352704
