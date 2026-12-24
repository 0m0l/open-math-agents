import Mathlib

/-!
# Fibre volume by contraction for a submersion

https://mathoverflow.net/questions/392414

At a point of a fibre, the tangent map of a submersion is surjective and
the fibre tangent space is its kernel. The two ambient volume forms determine
a unique nonzero top form on this kernel. Evaluating it after choosing any
lifts of a unit frame in the target gives the contraction in the answer.
The identity below also covers target frames of arbitrary volume.
-/

namespace OMA.S_mo_392414

open Module

theorem main :
    ∀ {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
      [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
      (D : E →ₗ[ℝ] F), Function.Surjective D →
    ∀ (sourceVolume : E [⋀^ (Fin (finrank ℝ F) ⊕ Fin (finrank ℝ D.ker))]→ₗ[ℝ] ℝ)
      (targetVolume : F [⋀^Fin (finrank ℝ F)]→ₗ[ℝ] ℝ),
    sourceVolume ≠ 0 → targetVolume ≠ 0 →
    ∃! fibreVolume : D.ker [⋀^Fin (finrank ℝ D.ker)]→ₗ[ℝ] ℝ,
      fibreVolume ≠ 0 ∧
      ∀ (v : Fin (finrank ℝ F) → E) (w : Fin (finrank ℝ D.ker) → D.ker),
        sourceVolume (Sum.elim v (fun i => (w i : E))) =
          targetVolume (D ∘ v) * fibreVolume w := by
  sorry

end OMA.S_mo_392414
