import OMAStatements.S_mo_456677
import Mathlib.GroupTheory.FiniteAbelian.Basic

open OMA.S_mo_456677

theorem OMA.solution : type_of% @OMA.S_mo_456677.main := by
  intro G _ _
  classical
  obtain ⟨ι, inst, m, hm, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => m (e.symm i), fun i => Nat.zero_lt_of_lt (hm _), ?_⟩
  let reindex : (∀ i : ι, ZMod (m i)) ≃+ (∀ i : Fin (Fintype.card ι), ZMod (m (e.symm i))) :=
    { toEquiv := Equiv.piCongrLeft' (fun i => ZMod (m i)) e
      map_add' := fun _ _ => rfl }
  exact ⟨f.trans ((DirectSum.addEquivProd _).trans reindex)⟩
