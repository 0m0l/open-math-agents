import OMAStatements.S_mo_346833

namespace OMA.P_mo_346833

open OMA.S_mo_346833

private theorem castHom_comp (S : Cat) {I I' J J' K K' : S.Obj}
    (hI : I = I') (hJ : J = J') (hK : K = K') (v : S.Hom J K) (u : S.Hom I J) :
    castHom S hI hK (S.comp v u) = S.comp (castHom S hJ hK v) (castHom S hI hJ u) := by
  cases hI; cases hJ; cases hK; rfl

private theorem castHom_id (S : Cat) {I I' : S.Obj} (hI : I = I') :
    castHom S hI hI (S.id I) = S.id I' := by
  cases hI; rfl

private theorem castHom_rfl_eq_comp_id (S : Cat) {I I' J J' : S.Obj}
    (hI : I = I') (hJ : J = J') (f : S.Hom I J) (u : S.Hom I' J')
    (h : castHom S hI hJ f = u) :
    castHom S rfl hJ f = S.comp u (castHom S hI.symm rfl (S.id I')) := by
  cases hI; cases hJ; dsimp only [castHom] at h ⊢; rw [h, S.comp_id]

private theorem castHom_rfl_eq_comp (S : Cat) {I I' J K K' : S.Obj}
    (hI : I = I') (hK : K = K') (f : S.Hom I K) (v : S.Hom J K') (u : S.Hom I' J)
    (h : castHom S hI hK f = S.comp v u) :
    castHom S rfl hK f = S.comp v (castHom S hI.symm rfl u) := by
  cases hI; cases hK; exact h

private theorem castHom_rfl_eq_id (S : Cat) {I I' J : S.Obj}
    (hI : I = I') (hJ : J = I') (f : S.Hom I J) (h : castHom S hI hJ f = S.id I') :
    castHom S rfl hJ f = castHom S hI.symm rfl (S.id I') := by
  cases hI; cases hJ; exact h

private theorem castHom_eq_of_rfl_eq (S : Cat) {I I' J J' : S.Obj}
    (hI : I = I') (hJ : J = J') (f : S.Hom I J) (v : S.Hom I' J')
    (h : castHom S rfl hJ f = castHom S hI.symm rfl v) :
    castHom S hI hJ f = v := by
  cases hI; cases hJ; exact h

private theorem castHom_rfl_of_eq (S : Cat) {I I' J J' : S.Obj}
    (hI : I = I') (hJ : J = J') (f : S.Hom I J) (v : S.Hom I' J')
    (h : castHom S hI hJ f = v) :
    castHom S rfl hJ f = castHom S hI.symm rfl v := by
  cases hI; cases hJ; exact h

/-- The fiber category `E_I` of a cloven fibration `E` over `I : S.Obj`. -/
private abbrev fiberCat (S : Cat) (E : ClovenFib S) (I : S.Obj) : Cat where
  Obj := { x : E.tot.Obj // E.proj.obj x = I }
  Hom a b := { f : E.tot.Hom a.1 b.1 // castHom S a.2 b.2 (E.proj.map f) = S.id I }
  id a := ⟨E.tot.id a.1, by rw [E.proj.map_id, castHom_id]⟩
  comp {a b c} g f :=
    ⟨E.tot.comp g.1 f.1, by
      rw [E.proj.map_comp, castHom_comp S a.2 b.2 c.2, g.2, f.2, S.id_comp]⟩
  id_comp f := Subtype.ext (E.tot.id_comp f.1)
  comp_id f := Subtype.ext (E.tot.comp_id f.1)
  assoc h g f := Subtype.ext (E.tot.assoc h.1 g.1 f.1)

/-- Helper: two vertical morphisms into `E.liftObj u y hy` are equal if they agree after
composing with `E.liftHom u y hy`. -/
private theorem fiber_lift_uniq (S : Cat) (E : ClovenFib S) {I J : S.Obj}
    (u : S.Hom I J) (y : (fiberCat S E J).Obj) (a : (fiberCat S E I).Obj)
    (h₁ h₂ : (fiberCat S E I).Hom a ⟨E.liftObj u y.1 y.2, E.liftObj_proj u y.1 y.2⟩)
    (hcomm : E.tot.comp (E.liftHom u y.1 y.2) h₁.1 = E.tot.comp (E.liftHom u y.1 y.2) h₂.1) :
    h₁ = h₂ := by
  apply Subtype.ext
  exact E.lift_factor_uniq u y.1 y.2 a.1 (castHom S a.2.symm rfl (S.id I)) h₁.1 h₂.1
    (castHom_rfl_eq_id S a.2 (E.liftObj_proj u y.1 y.2) (E.proj.map h₁.1) h₁.2)
    (castHom_rfl_eq_id S a.2 (E.liftObj_proj u y.1 y.2) (E.proj.map h₂.1) h₂.2)
    hcomm

/-- Reindexing functor `u^* : E_J -> E_I` induced by the cleavage of `E`. -/
private def reindexFunc (S : Cat) (E : ClovenFib S) {I J : S.Obj} (u : S.Hom I J) :
    Func (fiberCat S E J) (fiberCat S E I) where
  obj y := ⟨E.liftObj u y.1 y.2, E.liftObj_proj u y.1 y.2⟩
  map {a b} g :=
    let ψ := E.tot.comp g.1 (E.liftHom u a.1 a.2)
    let w : S.Hom (E.proj.obj (E.liftObj u a.1 a.2)) I :=
      castHom S (E.liftObj_proj u a.1 a.2).symm rfl (S.id I)
    have hψ : castHom S rfl b.2 (E.proj.map ψ) = S.comp u w :=
      castHom_rfl_eq_comp_id S (E.liftObj_proj u a.1 a.2) b.2 (E.proj.map ψ) u (by
        dsimp only [ψ]
        rw [E.proj.map_comp, castHom_comp S (E.liftObj_proj u a.1 a.2) a.2 b.2,
            g.2, E.liftHom_proj, S.id_comp])
    ⟨E.lift_factor u b.1 b.2 (E.liftObj u a.1 a.2) w ψ hψ,
      castHom_eq_of_rfl_eq S (E.liftObj_proj u a.1 a.2) (E.liftObj_proj u b.1 b.2) _ (S.id I)
        (E.lift_factor_proj u b.1 b.2 (E.liftObj u a.1 a.2) w ψ hψ)⟩
  map_id a := by
    apply fiber_lift_uniq S E u a ⟨E.liftObj u a.1 a.2, E.liftObj_proj u a.1 a.2⟩
    dsimp only [fiberCat]
    rw [E.lift_factor_comm, E.tot.id_comp, E.tot.comp_id]
  map_comp {a b c} g f := by
    apply fiber_lift_uniq S E u c ⟨E.liftObj u a.1 a.2, E.liftObj_proj u a.1 a.2⟩
    dsimp only [fiberCat]
    rw [E.lift_factor_comm, E.tot.assoc, E.lift_factor_comm,
        ← E.tot.assoc g.1 (E.liftHom u b.1 b.2), E.lift_factor_comm, E.tot.assoc]

/-- Unit natural isomorphism `(id_I)^* ≅ Id_{E_I}`. -/
private def recoverIdIso (S : Cat) (E : ClovenFib S) (I : S.Obj) :
    NatIso (reindexFunc S E (S.id I)) (idFunc (fiberCat S E I)) where
  hom x := ⟨E.liftHom (S.id I) x.1 x.2, E.liftHom_proj (S.id I) x.1 x.2⟩
  inv x :=
    let w : S.Hom (E.proj.obj x.1) I := castHom S x.2.symm rfl (S.id I)
    have hψ : castHom S rfl x.2 (E.proj.map (E.tot.id x.1)) = S.comp (S.id I) w :=
      castHom_rfl_eq_comp_id S x.2 x.2 (E.proj.map (E.tot.id x.1)) (S.id I) (by
        rw [E.proj.map_id, castHom_id])
    ⟨E.lift_factor (S.id I) x.1 x.2 x.1 w (E.tot.id x.1) hψ,
      castHom_eq_of_rfl_eq S x.2 (E.liftObj_proj (S.id I) x.1 x.2) _ (S.id I)
        (E.lift_factor_proj (S.id I) x.1 x.2 x.1 w (E.tot.id x.1) hψ)⟩
  hom_inv x := by
    apply Subtype.ext
    exact E.lift_factor_comm _ _ _ _ _ _ _
  inv_hom x := by
    apply fiber_lift_uniq S E (S.id I) x
      ⟨E.liftObj (S.id I) x.1 x.2, E.liftObj_proj (S.id I) x.1 x.2⟩
    dsimp only [fiberCat, reindexFunc]
    rw [E.tot.assoc, E.lift_factor_comm, E.tot.id_comp, E.tot.comp_id]
  naturality f := by
    apply Subtype.ext
    exact E.lift_factor_comm _ _ _ _ _ _ _

/-- Composition natural isomorphism `(v ∘ u)^* ≅ u^* ∘ v^*`. -/
private def recoverCompIso (S : Cat) (E : ClovenFib S) {I J K : S.Obj}
    (v : S.Hom J K) (u : S.Hom I J) :
    NatIso (reindexFunc S E (S.comp v u)) (compFunc (reindexFunc S E u) (reindexFunc S E v)) where
  hom z :=
    let vz := E.liftObj v z.1 z.2
    let hvz : E.proj.obj vz = J := E.liftObj_proj v z.1 z.2
    let vuz := E.liftObj (S.comp v u) z.1 z.2
    let hvuz : E.proj.obj vuz = I := E.liftObj_proj (S.comp v u) z.1 z.2
    let w₁ : S.Hom (E.proj.obj vuz) J := castHom S hvuz.symm rfl u
    have hψ₁ : castHom S rfl z.2 (E.proj.map (E.liftHom (S.comp v u) z.1 z.2)) = S.comp v w₁ :=
      castHom_rfl_eq_comp S hvuz z.2 (E.proj.map (E.liftHom (S.comp v u) z.1 z.2)) v u
        (E.liftHom_proj (S.comp v u) z.1 z.2)
    let α : E.tot.Hom vuz vz :=
      E.lift_factor v z.1 z.2 vuz w₁ (E.liftHom (S.comp v u) z.1 z.2) hψ₁
    let w₂ : S.Hom (E.proj.obj vuz) I := castHom S hvuz.symm rfl (S.id I)
    have hψ₂ : castHom S rfl hvz (E.proj.map α) = S.comp u w₂ :=
      castHom_rfl_eq_comp_id S hvuz hvz (E.proj.map α) u
        (castHom_eq_of_rfl_eq S hvuz hvz (E.proj.map α) u
          (E.lift_factor_proj v z.1 z.2 vuz w₁ (E.liftHom (S.comp v u) z.1 z.2) hψ₁))
    ⟨E.lift_factor u vz hvz vuz w₂ α hψ₂,
      castHom_eq_of_rfl_eq S hvuz (E.liftObj_proj u vz hvz) _ (S.id I)
        (E.lift_factor_proj u vz hvz vuz w₂ α hψ₂)⟩
  inv z :=
    let vz := E.liftObj v z.1 z.2
    let hvz : E.proj.obj vz = J := E.liftObj_proj v z.1 z.2
    let uvz := E.liftObj u vz hvz
    let huvz : E.proj.obj uvz = I := E.liftObj_proj u vz hvz
    let ψ := E.tot.comp (E.liftHom v z.1 z.2) (E.liftHom u vz hvz)
    let w : S.Hom (E.proj.obj uvz) I := castHom S huvz.symm rfl (S.id I)
    have hψ : castHom S rfl z.2 (E.proj.map ψ) = S.comp (S.comp v u) w :=
      castHom_rfl_eq_comp_id S huvz z.2 (E.proj.map ψ) (S.comp v u) (by
        dsimp only [ψ]
        rw [E.proj.map_comp, castHom_comp S huvz hvz z.2, E.liftHom_proj, E.liftHom_proj])
    ⟨E.lift_factor (S.comp v u) z.1 z.2 uvz w ψ hψ,
      castHom_eq_of_rfl_eq S huvz (E.liftObj_proj (S.comp v u) z.1 z.2) _ (S.id I)
        (E.lift_factor_proj (S.comp v u) z.1 z.2 uvz w ψ hψ)⟩
  hom_inv z := by
    let vz : (fiberCat S E J).Obj := ⟨E.liftObj v z.1 z.2, E.liftObj_proj v z.1 z.2⟩
    let uvz : (fiberCat S E I).Obj := ⟨E.liftObj u vz.1 vz.2, E.liftObj_proj u vz.1 vz.2⟩
    apply fiber_lift_uniq S E u vz uvz
    dsimp only [fiberCat, reindexFunc]
    rw [E.tot.assoc, E.lift_factor_comm, E.tot.comp_id]
    refine E.lift_factor_uniq v z.1 z.2 uvz.1 (castHom S uvz.2.symm rfl u) _ _ ?_ ?_ ?_
    · refine castHom_rfl_of_eq S uvz.2 vz.2 _ u ?_
      rw [E.proj.map_comp, castHom_comp S uvz.2 (E.liftObj_proj (S.comp v u) z.1 z.2) vz.2]
      have hp1 := castHom_eq_of_rfl_eq S (E.liftObj_proj (S.comp v u) z.1 z.2) vz.2 _ u
        (E.lift_factor_proj v z.1 z.2 (E.liftObj (S.comp v u) z.1 z.2)
          (castHom S (E.liftObj_proj (S.comp v u) z.1 z.2).symm rfl u)
          (E.liftHom (S.comp v u) z.1 z.2)
          (castHom_rfl_eq_comp S (E.liftObj_proj (S.comp v u) z.1 z.2) z.2 _ v u
            (E.liftHom_proj (S.comp v u) z.1 z.2)))
      have hp2 := castHom_eq_of_rfl_eq S uvz.2 (E.liftObj_proj (S.comp v u) z.1 z.2) _ (S.id I)
        (E.lift_factor_proj (S.comp v u) z.1 z.2 uvz.1
          (castHom S uvz.2.symm rfl (S.id I))
          (E.tot.comp (E.liftHom v z.1 z.2) (E.liftHom u vz.1 vz.2))
          (castHom_rfl_eq_comp_id S uvz.2 z.2 _ (S.comp v u) (by
            rw [E.proj.map_comp, castHom_comp S uvz.2 vz.2 z.2, E.liftHom_proj, E.liftHom_proj])))
      rw [hp1, hp2, S.comp_id]
    · exact castHom_rfl_of_eq S uvz.2 vz.2 _ u (E.liftHom_proj u vz.1 vz.2)
    · rw [E.tot.assoc, E.lift_factor_comm, E.lift_factor_comm]
  inv_hom z := by
    let vuz : (fiberCat S E I).Obj :=
      ⟨E.liftObj (S.comp v u) z.1 z.2, E.liftObj_proj (S.comp v u) z.1 z.2⟩
    apply fiber_lift_uniq S E (S.comp v u) z vuz
    dsimp only [fiberCat, reindexFunc]
    rw [E.tot.assoc, E.lift_factor_comm, ← E.tot.assoc, E.lift_factor_comm,
        E.lift_factor_comm, E.tot.comp_id]
  naturality {a b} f := by
    let vb : (fiberCat S E J).Obj := ⟨E.liftObj v b.1 b.2, E.liftObj_proj v b.1 b.2⟩
    let vua : (fiberCat S E I).Obj :=
      ⟨E.liftObj (S.comp v u) a.1 a.2, E.liftObj_proj (S.comp v u) a.1 a.2⟩
    apply fiber_lift_uniq S E u vb vua
    dsimp only [fiberCat, reindexFunc]
    rw [E.tot.assoc, E.lift_factor_comm, E.tot.assoc, E.lift_factor_comm]
    refine E.lift_factor_uniq v b.1 b.2 vua.1 (castHom S vua.2.symm rfl u) _ _ ?_ ?_ ?_
    · refine castHom_rfl_of_eq S vua.2 vb.2 _ u ?_
      rw [E.proj.map_comp, castHom_comp S vua.2 (E.liftObj_proj (S.comp v u) b.1 b.2) vb.2]
      have hp1 := castHom_eq_of_rfl_eq S (E.liftObj_proj (S.comp v u) b.1 b.2) vb.2 _ u
        (E.lift_factor_proj v b.1 b.2 (E.liftObj (S.comp v u) b.1 b.2)
          (castHom S (E.liftObj_proj (S.comp v u) b.1 b.2).symm rfl u)
          (E.liftHom (S.comp v u) b.1 b.2)
          (castHom_rfl_eq_comp S (E.liftObj_proj (S.comp v u) b.1 b.2) b.2 _ v u
            (E.liftHom_proj (S.comp v u) b.1 b.2)))
      have hp2 := castHom_eq_of_rfl_eq S vua.2 (E.liftObj_proj (S.comp v u) b.1 b.2) _ (S.id I)
        (E.lift_factor_proj (S.comp v u) b.1 b.2 vua.1
          (castHom S vua.2.symm rfl (S.id I))
          (E.tot.comp f.1 (E.liftHom (S.comp v u) a.1 a.2))
          (castHom_rfl_eq_comp_id S vua.2 b.2 _ (S.comp v u) (by
            rw [E.proj.map_comp, castHom_comp S vua.2 a.2 b.2, f.2, E.liftHom_proj, S.id_comp])))
      rw [hp1, hp2, S.comp_id]
    · refine castHom_rfl_of_eq S vua.2 vb.2 _ u ?_
      have huva : E.proj.obj (E.liftObj u (E.liftObj v a.1 a.2) (E.liftObj_proj v a.1 a.2)) = I :=
        E.liftObj_proj u (E.liftObj v a.1 a.2) (E.liftObj_proj v a.1 a.2)
      rw [E.proj.map_comp, E.proj.map_comp,
          castHom_comp S vua.2 huva vb.2,
          castHom_comp S huva (E.liftObj_proj v a.1 a.2) vb.2]
      have hp1 := castHom_eq_of_rfl_eq S (E.liftObj_proj v a.1 a.2) vb.2 _ (S.id J)
        (E.lift_factor_proj v b.1 b.2 (E.liftObj v a.1 a.2)
          (castHom S (E.liftObj_proj v a.1 a.2).symm rfl (S.id J))
          (E.tot.comp f.1 (E.liftHom v a.1 a.2))
          (castHom_rfl_eq_comp_id S (E.liftObj_proj v a.1 a.2) b.2 _ v (by
            rw [E.proj.map_comp, castHom_comp S (E.liftObj_proj v a.1 a.2) a.2 b.2,
                f.2, E.liftHom_proj, S.id_comp])))
      rw [hp1, E.liftHom_proj,
          castHom_eq_of_rfl_eq S vua.2 huva _ (S.id I) (E.lift_factor_proj _ _ _ _ _ _ _),
          S.id_comp, S.comp_id]
    · rw [E.tot.assoc, E.lift_factor_comm, E.lift_factor_comm]
      rw [E.tot.assoc (E.liftHom v b.1 b.2), E.tot.assoc (E.liftHom v b.1 b.2),
          E.lift_factor_comm, ← E.tot.assoc f.1, ← E.tot.assoc f.1,
          ← E.tot.assoc (E.liftHom v a.1 a.2), E.lift_factor_comm, E.lift_factor_comm]

/-- Transport criterion for vertical morphisms into reindexed objects. -/
private theorem eq_ndrec_reindex_iff (S : Cat) (E : ClovenFib S) {I J : S.Obj}
    {u₁ u₂ : S.Hom I J} (hu : u₁ = u₂)
    (a : (fiberCat S E I).Obj) (y : (fiberCat S E J).Obj)
    (f : (fiberCat S E I).Hom a ((reindexFunc S E u₁).obj y))
    (g : (fiberCat S E I).Hom a ((reindexFunc S E u₂).obj y))
    (hcomm : E.tot.comp (E.liftHom u₁ y.1 y.2) f.1 = E.tot.comp (E.liftHom u₂ y.1 y.2) g.1) :
    Eq.ndrec (motive := fun u' => (fiberCat S E I).Hom a ((reindexFunc S E u').obj y)) f hu = g := by
  cases hu
  exact fiber_lift_uniq S E u₁ y a f g hcomm

/-- The `S`-indexed category recovered from a cloven fibration `E` over `S`. -/
private def recover (S : Cat) (E : ClovenFib S) : IndexedCat S where
  fiber := fiberCat S E
  reindex u := reindexFunc S E u
  idIso I := recoverIdIso S E I
  compIso v u := recoverCompIso S E v u
  left_unit u y := by
    apply eq_ndrec_reindex_iff S E (S.id_comp u)
    dsimp only [fiberCat, reindexFunc, recoverIdIso, recoverCompIso]
    rw [E.tot.assoc, E.lift_factor_comm, ← E.tot.assoc, E.lift_factor_comm,
        E.tot.assoc, E.lift_factor_comm, E.tot.id_comp, E.tot.comp_id]
  right_unit u y := by
    apply eq_ndrec_reindex_iff S E (S.comp_id u)
    dsimp only [fiberCat, reindexFunc, recoverIdIso, recoverCompIso]
    rw [E.tot.assoc, E.lift_factor_comm, ← E.tot.assoc, E.lift_factor_comm,
        E.tot.comp_id]
  assoc_coh w v u z := by
    apply eq_ndrec_reindex_iff S E (S.assoc w v u)
    dsimp only [fiberCat, reindexFunc, recoverCompIso]
    rw [E.tot.assoc, E.lift_factor_comm, ← E.tot.assoc, E.lift_factor_comm,
        E.tot.assoc]
    erw [E.tot.assoc (E.liftHom (S.comp (S.comp w v) u) z.1 z.2),
         E.lift_factor_comm, ← E.tot.assoc (E.liftHom (S.comp w v) z.1 z.2),
         E.lift_factor_comm, E.tot.assoc (E.liftHom (S.comp w v) z.1 z.2),
         E.lift_factor_comm]

/-- Forward functor `∫_S (recover S E) -> E`. -/
private def recoverToFun (S : Cat) (E : ClovenFib S) :
    Func (grothendieck S (recover S E)).tot E.tot where
  obj A := A.2.1
  map {A B} f := E.tot.comp (E.liftHom f.1 B.2.1 B.2.2) f.2.1
  map_id A := by
    dsimp only [grothendieck, grothendieckTot, recover, recoverIdIso]
    exact E.lift_factor_comm _ _ _ _ _ _ _
  map_comp {A B C} g f := by
    rcases A with ⟨IA, ⟨xA, hxA⟩⟩
    rcases B with ⟨IB, ⟨xB, hxB⟩⟩
    rcases C with ⟨IC, ⟨xC, hxC⟩⟩
    rcases f with ⟨uf, ⟨ff, hff⟩⟩
    rcases g with ⟨ug, ⟨fg, hfg⟩⟩
    dsimp only [grothendieck, grothendieckTot, recover, recoverCompIso, reindexFunc, fiberCat]
      at uf ff hff ug fg hfg ⊢
    rw [E.tot.assoc, E.lift_factor_comm, ← E.tot.assoc,
        E.tot.assoc (E.liftHom uf (E.liftObj ug xC hxC) (E.liftObj_proj ug xC hxC)),
        E.lift_factor_comm, ← E.tot.assoc,
        E.tot.assoc (E.liftHom ug xC hxC), E.tot.assoc]

/-- Inverse functor `E -> ∫_S (recover S E)`. -/
private def recoverInvFun (S : Cat) (E : ClovenFib S) :
    Func E.tot (grothendieck S (recover S E)).tot where
  obj x := ⟨E.proj.obj x, ⟨x, rfl⟩⟩
  map {x y} g :=
    have hψ : castHom S rfl rfl (E.proj.map g) = S.comp (E.proj.map g) (S.id (E.proj.obj x)) :=
      (S.comp_id (E.proj.map g)).symm
    ⟨E.proj.map g,
      ⟨E.lift_factor (E.proj.map g) y rfl x (S.id (E.proj.obj x)) g hψ,
        E.lift_factor_proj (E.proj.map g) y rfl x (S.id (E.proj.obj x)) g hψ⟩⟩
  map_id x := by
    dsimp only [grothendieck, grothendieckTot, recover, recoverIdIso]
    have hmk : ∀ {u₁ u₂ : S.Hom (E.proj.obj x) (E.proj.obj x)}
        {m₁ : (fiberCat S E (E.proj.obj x)).Hom ⟨x, rfl⟩ ((reindexFunc S E u₁).obj ⟨x, rfl⟩)}
        {m₂ : (fiberCat S E (E.proj.obj x)).Hom ⟨x, rfl⟩ ((reindexFunc S E u₂).obj ⟨x, rfl⟩)}
        (hu : u₁ = u₂),
        Eq.ndrec (motive := fun u' =>
          (fiberCat S E (E.proj.obj x)).Hom ⟨x, rfl⟩ ((reindexFunc S E u').obj ⟨x, rfl⟩))
          m₁ hu = m₂ →
        (⟨u₁, m₁⟩ : Σ u : S.Hom (E.proj.obj x) (E.proj.obj x),
          (fiberCat S E (E.proj.obj x)).Hom ⟨x, rfl⟩ ((reindexFunc S E u).obj ⟨x, rfl⟩)) =
        ⟨u₂, m₂⟩ := by
      intro u₁ u₂ m₁ m₂ hu hm; cases hu; cases hm; rfl
    refine hmk (E.proj.map_id x) ?_
    refine eq_ndrec_reindex_iff S E (E.proj.map_id x) ⟨x, rfl⟩ ⟨x, rfl⟩ _ _ ?_
    exact (E.lift_factor_comm _ _ _ _ _ _ _).trans (E.lift_factor_comm _ _ _ _ _ _ _).symm
  map_comp {x y z} g f := by
    dsimp only [grothendieck, grothendieckTot, recover, recoverCompIso, reindexFunc, fiberCat]
    have hmk : ∀ {u₁ u₂ : S.Hom (E.proj.obj x) (E.proj.obj z)}
        {m₁ : (fiberCat S E (E.proj.obj x)).Hom ⟨x, rfl⟩ ((reindexFunc S E u₁).obj ⟨z, rfl⟩)}
        {m₂ : (fiberCat S E (E.proj.obj x)).Hom ⟨x, rfl⟩ ((reindexFunc S E u₂).obj ⟨z, rfl⟩)}
        (hu : u₁ = u₂),
        Eq.ndrec (motive := fun u' =>
          (fiberCat S E (E.proj.obj x)).Hom ⟨x, rfl⟩ ((reindexFunc S E u').obj ⟨z, rfl⟩))
          m₁ hu = m₂ →
        (⟨u₁, m₁⟩ : Σ u : S.Hom (E.proj.obj x) (E.proj.obj z),
          (fiberCat S E (E.proj.obj x)).Hom ⟨x, rfl⟩ ((reindexFunc S E u).obj ⟨z, rfl⟩)) =
        ⟨u₂, m₂⟩ := by
      intro u₁ u₂ m₁ m₂ hu hm; cases hu; cases hm; rfl
    refine hmk (E.proj.map_comp g f) ?_
    refine eq_ndrec_reindex_iff S E (E.proj.map_comp g f) ⟨x, rfl⟩ ⟨z, rfl⟩ _ _ ?_
    dsimp only [fiberCat, reindexFunc, recoverCompIso]
    rw [E.lift_factor_comm, E.tot.assoc, E.lift_factor_comm, ← E.tot.assoc,
        E.tot.assoc (E.liftHom (E.proj.map f) (E.liftObj (E.proj.map g) z rfl)
          (E.liftObj_proj (E.proj.map g) z rfl)),
        E.lift_factor_comm, ← E.tot.assoc,
        E.tot.assoc (E.liftHom (E.proj.map g) z rfl),
        E.lift_factor_comm, E.lift_factor_comm]

/-- The canonical fibered equivalence `∫_S (recover S E) ≃ E` over `S`. -/
private def recoverEquiv (S : Cat) (E : ClovenFib S) :
    FibEquiv S (grothendieck S (recover S E)) E where
  toFun := recoverToFun S E
  invFun := recoverInvFun S E
  toFun_proj_obj A := A.2.2
  toFun_proj_map {A B} f := by
    rcases A with ⟨I, ⟨x, hx⟩⟩
    rcases B with ⟨J, ⟨y, hy⟩⟩
    cases hx
    cases hy
    rcases f with ⟨u, ⟨f', hf'⟩⟩
    dsimp only [recoverToFun, grothendieck, grothendieckTot, recover, reindexFunc, fiberCat] at u f' hf' ⊢
    rw [E.proj.map_comp, castHom_comp S rfl (E.liftObj_proj u y rfl) rfl,
        E.liftHom_proj, hf', S.comp_id]
  invFun_proj_obj _ := rfl
  invFun_proj_map _ := rfl
  unit := {
    hom := fun ⟨I, ⟨x, hx⟩⟩ => by
      cases hx
      exact (grothendieck S (recover S E)).tot.id ⟨E.proj.obj x, ⟨x, rfl⟩⟩
    inv := fun ⟨I, ⟨x, hx⟩⟩ => by
      cases hx
      exact (grothendieck S (recover S E)).tot.id ⟨E.proj.obj x, ⟨x, rfl⟩⟩
    hom_inv := fun ⟨I, ⟨x, hx⟩⟩ => by
      cases hx
      exact (grothendieck S (recover S E)).tot.id_comp _
    inv_hom := fun ⟨I, ⟨x, hx⟩⟩ => by
      cases hx
      exact (grothendieck S (recover S E)).tot.id_comp _
    naturality := fun {A B} f => by
      rcases A with ⟨I, ⟨x, hx⟩⟩
      rcases B with ⟨J, ⟨y, hy⟩⟩
      cases hx
      cases hy
      dsimp only [compFunc, idFunc]
      erw [(grothendieck S (recover S E)).tot.id_comp,
           (grothendieck S (recover S E)).tot.comp_id]
      rcases f with ⟨u, ⟨f', hf'⟩⟩
      dsimp only [recover, reindexFunc, fiberCat] at u f' hf'
      have hproj : E.proj.map (E.tot.comp (E.liftHom u y rfl) f') = u := by
        change castHom S rfl rfl (E.proj.map (E.tot.comp (E.liftHom u y rfl) f')) = u
        rw [E.proj.map_comp,
            castHom_comp S rfl (E.liftObj_proj u y rfl) rfl,
            E.liftHom_proj, hf', S.comp_id]
      have hmk : ∀ {u₁ u₂ : S.Hom (E.proj.obj x) (E.proj.obj y)}
          {m₁ : (fiberCat S E (E.proj.obj x)).Hom ⟨x, rfl⟩ ((reindexFunc S E u₁).obj ⟨y, rfl⟩)}
          {m₂ : (fiberCat S E (E.proj.obj x)).Hom ⟨x, rfl⟩ ((reindexFunc S E u₂).obj ⟨y, rfl⟩)}
          (hu : u₁ = u₂),
          Eq.ndrec (motive := fun u' =>
            (fiberCat S E (E.proj.obj x)).Hom ⟨x, rfl⟩ ((reindexFunc S E u').obj ⟨y, rfl⟩))
            m₁ hu = m₂ →
          (⟨u₁, m₁⟩ : Σ u : S.Hom (E.proj.obj x) (E.proj.obj y),
            (fiberCat S E (E.proj.obj x)).Hom ⟨x, rfl⟩ ((reindexFunc S E u).obj ⟨y, rfl⟩)) =
          ⟨u₂, m₂⟩ := by
        intro u₁ u₂ m₁ m₂ hu hm; cases hu; cases hm; rfl
      symm
      dsimp only [recoverInvFun, recoverToFun, grothendieck, grothendieckTot, recover]
      refine hmk hproj ?_
      refine eq_ndrec_reindex_iff S E hproj ⟨x, rfl⟩ ⟨y, rfl⟩ _ _ ?_
      exact E.lift_factor_comm _ _ _ _ _ _ _
  }
  counit := {
    hom := fun y => E.tot.id y
    inv := fun y => E.tot.id y
    hom_inv := fun y => E.tot.id_comp (E.tot.id y)
    inv_hom := fun y => E.tot.id_comp (E.tot.id y)
    naturality := fun {x y} g => by
      dsimp only [compFunc, idFunc, recoverToFun, recoverInvFun]
      rw [E.lift_factor_comm, E.tot.id_comp, E.tot.comp_id]
  }
  unit_vertical := fun ⟨I, ⟨x, hx⟩⟩ => by
    cases hx
    rfl
  counit_vertical := fun y => by
    dsimp only
    exact E.proj.map_id y

/-- Discrete category on a type `α`. -/
private def discreteCat (α : Type) : Cat where
  Obj := α
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  comp g f := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Walking arrow category `false -> true`. -/
private def arrowCat : Cat where
  Obj := Bool
  Hom a b := PLift (a = false ∨ b = true)
  id a := ⟨match a with | false => Or.inl rfl | true => Or.inr rfl⟩
  comp {a b c} g f :=
    ⟨match a, b, c with
     | false, _, _ => Or.inl rfl
     | _, _, true => Or.inr rfl
     | true, true, false => False.elim (by cases g.down <;> contradiction)
     | true, false, false => False.elim (by cases f.down <;> contradiction)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A concrete strict `arrowCat`-indexed category with fibers `Bool` over `false` and `Unit` over `true`. -/
private def witnessIndexed : IndexedCat arrowCat where
  fiber a := match a with
    | false => discreteCat Bool
    | true => discreteCat Unit
  reindex {a b} u :=
    match a, b with
    | false, false => idFunc (discreteCat Bool)
    | true, true => idFunc (discreteCat Unit)
    | false, true => {
        obj := fun _ => true
        map := fun _ => ⟨rfl⟩
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl
      }
    | true, false => False.elim (by cases u.down <;> contradiction)
  idIso a :=
    match a with
    | false => {
        hom := fun _ => ⟨rfl⟩
        inv := fun _ => ⟨rfl⟩
        hom_inv := fun _ => rfl
        inv_hom := fun _ => rfl
        naturality := fun _ => rfl
      }
    | true => {
        hom := fun _ => ⟨rfl⟩
        inv := fun _ => ⟨rfl⟩
        hom_inv := fun _ => rfl
        inv_hom := fun _ => rfl
        naturality := fun _ => rfl
      }
  compIso {a b c} v u :=
    match a, b, c with
    | false, false, false => {
        hom := fun _ => ⟨rfl⟩
        inv := fun _ => ⟨rfl⟩
        hom_inv := fun _ => rfl
        inv_hom := fun _ => rfl
        naturality := fun _ => rfl
      }
    | false, false, true => {
        hom := fun _ => ⟨rfl⟩
        inv := fun _ => ⟨rfl⟩
        hom_inv := fun _ => rfl
        inv_hom := fun _ => rfl
        naturality := fun _ => rfl
      }
    | false, true, true => {
        hom := fun _ => ⟨rfl⟩
        inv := fun _ => ⟨rfl⟩
        hom_inv := fun _ => rfl
        inv_hom := fun _ => rfl
        naturality := fun _ => rfl
      }
    | true, true, true => {
        hom := fun _ => ⟨rfl⟩
        inv := fun _ => ⟨rfl⟩
        hom_inv := fun _ => rfl
        inv_hom := fun _ => rfl
        naturality := fun _ => rfl
      }
    | true, false, _ => False.elim (by cases u.down <;> contradiction)
    | _, true, false => False.elim (by cases v.down <;> contradiction)
  left_unit {a b} u y := by
    cases a <;> cases b
    · rfl
    · rfl
    · cases u.down <;> contradiction
    · rfl
  right_unit {a b} u y := by
    cases a <;> cases b
    · rfl
    · rfl
    · cases u.down <;> contradiction
    · rfl
  assoc_coh {a b c d} w v u z := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Non-degenerate concrete fibration over `arrowCat`. -/
private theorem witness_nondegenerate :
    ∃ (S : Cat) (E : ClovenFib S) (I J : S.Obj),
      I ≠ J ∧ Nonempty (S.Hom I J) ∧
      (∃ x₁ x₂ : E.tot.Obj, E.proj.obj x₁ = I ∧ E.proj.obj x₂ = I ∧ x₁ ≠ x₂) ∧
      (∃ y : E.tot.Obj, E.proj.obj y = J ∧ ∀ y' : E.tot.Obj, E.proj.obj y' = J → y' = y) := by
  refine ⟨arrowCat, grothendieck arrowCat witnessIndexed, false, true, ?_, ⟨⟨Or.inl rfl⟩⟩, ?_, ?_⟩
  · intro h; cases h
  · refine ⟨⟨false, false⟩, ⟨false, true⟩, rfl, rfl, ?_⟩
    intro h
    injection h with _ h2
    cases h2
  · refine ⟨⟨true, ()⟩, rfl, ?_⟩
    rintro ⟨b, v⟩ hb
    dsimp only [grothendieck] at hb
    cases hb
    cases v
    rfl

end OMA.P_mo_346833

theorem OMA.solution : type_of% @OMA.S_mo_346833.main :=
  ⟨fun S E => ⟨OMA.P_mo_346833.recover S E, ⟨OMA.P_mo_346833.recoverEquiv S E⟩⟩,
   OMA.P_mo_346833.witness_nondegenerate⟩
