import OMAStatements.S_mo_456677
import Mathlib

/-- Mathlib's structure theorem gives a direct sum of ZMod (p i ^ e i) over a fintype; convert the direct sum to a pi type and reindex by Fin n. -/
theorem OMA.solution : type_of% @OMA.S_mo_456677.main := by
  intro G _ _
  obtain ⟨ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  classical
  let eq : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => p (eq.symm i) ^ e (eq.symm i), fun i => pow_pos (hp _).pos _, ⟨?_⟩⟩
  exact f.trans ((DirectSum.linearEquivFunOnFintype ℤ ι (fun i => ZMod (p i ^ e i))).toAddEquiv.trans
    (LinearEquiv.piCongrLeft' ℤ (fun i => ZMod (p i ^ e i)) eq).toAddEquiv)
