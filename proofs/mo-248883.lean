import OMAStatements.S_mo_248883

open Equiv MonoidHom

-- Use the sign of a permutation on five letters to act on the other two.
private def tau : ℤˣ →* Perm (Fin 2) where
  toFun u := if u = 1 then 1 else swap 0 1
  map_one' := by simp
  map_mul' := by decide

private def blk : Perm (Fin 2) × Perm (Fin 5) →* Perm (Fin 7) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp (Perm.sumCongrHom (Fin 2) (Fin 5))

private def psi : Perm (Fin 2) →* Perm (Fin 7) := blk.comp (inl _ _)
private def phi : Perm (Fin 5) →* Perm (Fin 7) := blk.comp ((tau.comp Perm.sign).prod (MonoidHom.id _))

-- The twisted five-letter action has no common fixed point.
private lemma moves : ∀ x : Fin 7, ∃ a b : Fin 5, phi (swap a b) x ≠ x := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248883.main) := by
  intro h
  have binj : Function.Injective blk := finSumFinEquiv.permCongrHom.injective.comp Perm.sumCongrHom_injective
  obtain ⟨-, T, hT, hmem⟩ := h 7 (by decide) (by decide) 2 (by decide) psi.range phi.range
    ⟨(MonoidHom.ofInjective (f := psi) (fun _ _ e => by simpa using binj e)).symm⟩
    ⟨(MonoidHom.ofInjective (f := phi) (fun _ _ e => (Prod.mk.inj (binj e)).2)).symm⟩ (by
      rintro _ ⟨p, rfl⟩ _ ⟨s, rfl⟩
      exact (Commute.prod ((by unfold Commute SemiconjBy; decide : ∀ a b : Perm (Fin 2), Commute a b) p _)
        (Commute.one_left s)).map blk)
  obtain ⟨x, hx⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, b, hs⟩ := moves x
  exact hs ((hmem (phi (swap a b))).1 ⟨swap a b, rfl⟩ x hx)
