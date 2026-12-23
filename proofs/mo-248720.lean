import OMAStatements.S_mo_248720
import Mathlib

open Manifold MulAction
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248720.main) := by
  intro h
  let _ : MulAction Circle Empty :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty := ChartedSpace.empty _ _
  have : IsManifold (𝓡 0) ∞ Empty := IsManifold.empty _
  have : ContMDiffSMul (𝓡 1) (𝓡 0) ∞ Circle Empty := ⟨by intro p; exact p.2.elim⟩
  have : IsEmpty (orbitRel.Quotient Circle Empty) :=
    ⟨fun q => Quotient.inductionOn' q (fun x => x.elim)⟩
  have h2 := h 1 0 0 Circle Empty (fun _ x => x.elim) inferInstance inferInstance
    (ChartedSpace.empty _ _)
  omega
