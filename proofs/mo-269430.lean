import OMAStatements.S_mo_269430

open Equiv Function

theorem OMA.inv_iff {α β : Type} (f : Perm α →* Perm β) (hf : Injective f) (σ : Perm α) :
    Involutive σ ↔ Involutive (f σ) := by
  have h (γ : Type) (τ : Perm γ) : Involutive τ ↔ τ * τ = 1 := (Equiv.ext_iff (f := τ * τ) (g := 1)).symm
  rw [h, h, ← map_mul, ← map_one f, hf.eq_iff]

theorem OMA.solution : type_of% @OMA.S_mo_269430.main := fun n => by
  classical
  rw [Nat.card_sigma]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => Nat.card_congr ?_
  let S := Set.Ioi i
  let e : Fin (Fin.revPerm i) ≃ S :=
    (Fintype.equivFinOfCardEq (by simp [S, Fin.val_rev]; omega)).symm
  exact ((subtypeEquiv e.permCongrHom.toEquiv fun σ =>
    OMA.inv_iff e.permCongrHom.toMonoidHom e.permCongrHom.injective σ).trans
    ((subtypeEquiv (Perm.subtypeEquivSubtypePerm (· ∈ S)) fun τ =>
      OMA.inv_iff Perm.ofSubtype Perm.ofSubtype_injective τ).trans
    ((subtypeSubtypeEquivSubtypeInter (fun π : Perm (Fin n) => ∀ a ∉ S, π a = a) fun π => Involutive π).trans
    (subtypeEquivRight fun π => by simp [S, and_comm])))).symm
