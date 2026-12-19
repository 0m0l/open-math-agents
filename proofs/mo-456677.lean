import OMAStatements.S_mo_456677
import Mathlib.GroupTheory.FiniteAbelian.Basic

theorem OMA.solution : type_of% @OMA.S_mo_456677.main := by
  intro G _ _
  obtain ⟨ι, hι, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let : Fintype ι := hι
  classical
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let d : Fin (Fintype.card ι) → ℕ := fun k => p (σ.symm k) ^ e (σ.symm k)
  refine ⟨Fintype.card ι, d, fun k => pow_pos (hp (σ.symm k)).pos _, ?_⟩
  let e1 : (DirectSum ι fun i => ZMod (p i ^ e i)) ≃+ (∀ i : ι, ZMod (p i ^ e i)) :=
    (DirectSum.linearEquivFunOnFintype ℤ ι (fun i => ZMod (p i ^ e i))).toAddEquiv
  let e2 : (∀ i : ι, ZMod (p i ^ e i)) ≃+ (∀ k : Fin (Fintype.card ι), ZMod (d k)) :=
    { Equiv.piCongrLeft' (fun i => ZMod (p i ^ e i)) σ with
      map_add' := fun _ _ => rfl }
  exact ⟨(f.trans e1).trans e2⟩
