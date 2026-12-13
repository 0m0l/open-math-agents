import OMAStatements.S_mo_106442

open CategoryTheory MonoidalCategory OMA.S_mo_106442

/-- Swapping two factors and applying a permutation to the new first factor
satisfies the braid relation. -/
private theorem twistedSwap_braid {X : Type} (p : Equiv.Perm X) :
    BraidRelation (TypeCat.ofHom (fun xy : X × X => (p xy.2, xy.1))) := by
  unfold BraidRelation
  apply ConcreteCategory.hom_ext
  intro xyz
  rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106442.main) := by
  intro h
  let p := Equiv.swap (0 : Fin 3) 1
  let g := (Equiv.swap (1 : Fin 3) 2).toIso
  let r : (Fin 3 : Type) ⊗ (Fin 3 : Type) ⟶ (Fin 3 : Type) ⊗ (Fin 3 : Type) :=
    TypeCat.ofHom (fun xy => (p xy.2, xy.1))
  have hTransport := h Type (Fin 3) r (twistedSwap_braid p) (Fin 3) (Iso.refl _) g
  have hValue := congrArg (fun f : (Fin 3 × Fin 3 : Type) ⟶ (Fin 3 × Fin 3 : Type) =>
    (f (0, 0)).1) hTransport
  change (1 : Fin 3) = 2 at hValue
  exact (by decide : (1 : Fin 3) ≠ 2) hValue
