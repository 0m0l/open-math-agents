import OMAStatements.S_mo_278101
import Mathlib

-- Problem: mo-278101
-- Upstream: https://mathoverflow.net/questions/278101
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped Manifold
open Set Topology


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278101.main) := by
  intro h
  have hemb : OMA.S_mo_278101.IsC1Embedding (E := PUnit) (F := PUnit) (fun x : PUnit => x) :=
    ⟨IsEmbedding.id, contMDiff_id, fun a x y _ => (rfl : (x : PUnit) = y)⟩
  obtain ⟨W, _, _, _, _, _, g, _, hinj, himg⟩ := h (E := PUnit) (F := PUnit) (A := PUnit)
    (M := PUnit) (fun x => x) (fun x => x) hemb hemb
    ⟨fun p => p.1, contMDiff_fst, fun _ => rfl, fun _ => rfl⟩
  have hne : (PUnit.unit : PUnit) ∈ g '' (OMA.S_mo_278101.cobordismModel PUnit).boundary W := by
    rw [himg]; exact Or.inl ⟨PUnit.unit, rfl⟩
  obtain ⟨w, _, _⟩ := hne
  have := @hinj w ((0 : PUnit), EuclideanSpace.single 0 (1 : ℝ)) 0 (rfl : (_ : PUnit) = _)
  have h2 := congrArg (fun p : PUnit × EuclideanSpace ℝ (Fin 1) => p.2 0) this
  simp at h2
  exact one_ne_zero h2
