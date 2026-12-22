import OMAStatements.S_mo_362269

/-! Own proof of mo-362269 (lane D157). Functoriality turns `proj ∘ i₀ = id = proj ∘ i₁` into
`i₀^* ∘ proj^* = id = i₁^* ∘ proj^*`; since `proj^*` is an isomorphism both pullbacks equal its
inverse. Homotopy invariance follows by functoriality and induction on the chain relation. -/

namespace OMA.S_mo_362269.Proof

open OMA.S_mo_362269

theorem ghom_ext {G : GroupData} {M N : GaloisRep G} {f g : GaloisHom M N}
    (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f
  cases g
  congr
  funext v
  exact h v

theorem map_comp_apply {S : A1Site} {G : GroupData} (E : EtaleCohomologyTheory S G) (i : Nat)
    {X Y Z : S.Obj} (g : S.Hom Y Z) (f : S.Hom X Y) (v : (E.H i Z).Carrier) :
    (E.map i (S.comp g f)).toFun v = (E.map i f).toFun ((E.map i g).toFun v) := by
  rw [E.map_comp]
  rfl

theorem map_id_apply {S : A1Site} {G : GroupData} (E : EtaleCohomologyTheory S G) (i : Nat)
    (X : S.Obj) (v : (E.H i X).Carrier) : (E.map i (S.id X)).toFun v = v := by
  rw [E.map_id]
  rfl

theorem sections_eq (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G) (i : Nat)
    (X : S.Obj) : E.map i (S.i0 X) = E.map i (S.i1 X) := by
  obtain ⟨e, he⟩ := E.proj_iso i X
  apply ghom_ext
  intro w
  have k : ∀ s : S.Hom X (S.cyl X), S.comp (S.proj X) s = S.id X →
      (E.map i s).toFun w = e.invHom.toFun w := by
    intro s hs
    have h1 := e.right_inv w
    rw [he] at h1
    have h2 := map_comp_apply E i (S.proj X) s (e.invHom.toFun w)
    rw [hs, map_id_apply, h1] at h2
    exact h2.symm
  rw [k _ (S.proj_i0 X), k _ (S.proj_i1 X)]

theorem elem_eq (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G) (i : Nat)
    {X Y : S.Obj} (f g : S.Hom X Y) (hfg : A1Homotopic S f g) : E.map i f = E.map i g := by
  obtain ⟨H, h0, h1⟩ := hfg
  rw [← h0, ← h1, E.map_comp, E.map_comp, sections_eq S G E i X]

theorem chain_eq (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G) (i : Nat)
    {X Y : S.Obj} (f g : S.Hom X Y) (hfg : A1HomotopyRel S f g) : E.map i f = E.map i g := by
  induction hfg with
  | refl f => rfl
  | step h => exact elem_eq S G E i _ _ h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def equivIso (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G) (i : Nat)
    {X Y : S.Obj} (eqv : A1HomotopyEquiv S X Y) : GaloisIso (E.H i Y) (E.H i X) where
  toHom := E.map i eqv.toMor
  invHom := E.map i eqv.invMor
  left_inv := fun v => by
    have h := map_comp_apply E i eqv.toMor eqv.invMor v
    rw [chain_eq S G E i _ _ eqv.right_hom, map_id_apply] at h
    exact h.symm
  right_inv := fun w => by
    have h := map_comp_apply E i eqv.invMor eqv.toMor w
    rw [chain_eq S G E i _ _ eqv.left_hom, map_id_apply] at h
    exact h.symm

end OMA.S_mo_362269.Proof

open OMA.S_mo_362269.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_362269.main :=
  ⟨sections_eq, elem_eq, chain_eq, fun S G E i _ _ eqv => ⟨equivIso S G E i eqv, rfl, rfl⟩⟩
