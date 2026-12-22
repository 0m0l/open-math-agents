import OMAStatements.S_mo_503378

open OMA.S_mo_503378

/-!
# Proof of MathOverflow 503378: Equivariant Barratt-Priddy-Quillen Theorem

All helper definitions and lemmas are `private` and proved constructively without
`Classical.choice`.
-/

namespace OMA.P_mo_503378

/-! ### Part 0: Basic Group and `homCast` Helpers -/

private theorem grp_inv_one (G : Grp) : G.inv G.one = G.one := by
  have h := G.mul_one (G.inv G.one)
  rw [G.inv_mul] at h
  exact h.symm

private theorem grp_inv_mul (G : Grp) (g h : G.Carrier) :
    G.inv (G.mul g h) = G.mul (G.inv h) (G.inv g) := by
  have h1 : G.mul (G.inv (G.mul g h)) (G.mul g h) = G.one := G.inv_mul (G.mul g h)
  have h2 := congrArg (fun z => G.mul z (G.mul (G.inv h) (G.inv g))) h1
  rw [G.one_mul, G.mul_assoc, G.mul_assoc g h, ← G.mul_assoc h (G.inv h) (G.inv g),
      G.mul_inv, G.one_mul, G.mul_inv, G.mul_one] at h2
  exact h2

private theorem homCast_rfl {C : Cat} {X Y : C.Obj} (f : C.Hom X Y) :
    homCast rfl rfl f = f := rfl

private theorem homCast_trans {C : Cat} {X1 X2 X3 Y1 Y2 Y3 : C.Obj}
    (hx1 : X1 = X2) (hx2 : X2 = X3) (hy1 : Y1 = Y2) (hy2 : Y2 = Y3) (f : C.Hom X1 Y1) :
    homCast hx2 hy2 (homCast hx1 hy1 f) = homCast (hx1.trans hx2) (hy1.trans hy2) f := by
  cases hx1; cases hx2; cases hy1; cases hy2; rfl

private theorem homCast_comp {C : Cat} {X X' Y Y' Z Z' : C.Obj}
    (hx : X = X') (hy : Y = Y') (hz : Z = Z') (g : C.Hom Y Z) (f : C.Hom X Y) :
    homCast hx hz (C.comp g f) = C.comp (homCast hy hz g) (homCast hx hy f) := by
  cases hx; cases hy; cases hz; rfl

private theorem homCast_id {C : Cat} {X Y : C.Obj} (h : X = Y) :
    homCast h h (C.id X) = C.id Y := by
  cases h; rfl

private theorem homCast_actHom {G : Grp} {C : GCat G} (g : G.Carrier)
    {X X' Y Y' : C.cat.Obj} (hx : X = X') (hy : Y = Y') (f : C.cat.Hom X Y) :
    C.actHom g (homCast hx hy f) =
      homCast (congrArg (C.actObj g) hx) (congrArg (C.actObj g) hy) (C.actHom g f) := by
  cases hx; cases hy; rfl

private theorem homCast_eq_iff {C : Cat} {X X' Y Y' : C.Obj}
    (hx : X = X') (hy : Y = Y') (f : C.Hom X Y) (g : C.Hom X' Y') :
    homCast hx hy f = g ↔ f = homCast hx.symm hy.symm g := by
  cases hx; cases hy; exact Iff.rfl

private theorem homCast_homCast_id_r {C : Cat} {A A1 A2 B1 B2 : C.Obj}
    (h1 : A = A1) (h2 : A = A2) (h3 : A1 = B1) (h4 : A2 = B2) (h5 : B1 = B2) :
    homCast h3 h4 (homCast h1 h2 (C.id A)) = homCast rfl h5 (C.id B1) := by
  cases h1; cases h2; cases h3; cases h4; rfl

private theorem homCast_homCast_id_l {C : Cat} {A A1 A2 B1 B2 : C.Obj}
    (h1 : A = A1) (h2 : A = A2) (h3 : A1 = B1) (h4 : A2 = B2) (h5 : B2 = B1) :
    homCast h3 h4 (homCast h1 h2 (C.id A)) = homCast h5 rfl (C.id B2) := by
  cases h1; cases h2; cases h3; cases h4; rfl

private def catEquiv_trans {C D E : Cat} (e1 : CatEquiv C D) (e2 : CatEquiv D E) :
    CatEquiv C E where
  toFun := Functor.comp e2.toFun e1.toFun
  invFun := Functor.comp e1.invFun e2.invFun
  unitIso := {
    hom := {
      app := fun X => C.comp (e1.invFun.map (e2.unitIso.hom.app (e1.toFun.obj X))) (e1.unitIso.hom.app X)
      natural := fun {X Y} f => by
        have h1 := e1.unitIso.hom.natural f
        have h2 := e2.unitIso.hom.natural (e1.toFun.map f)
        dsimp [Functor.id, Functor.comp] at h1 h2 ⊢
        rw [← C.comp_assoc, ← e1.invFun.map_comp, h2, e1.invFun.map_comp,
            C.comp_assoc, h1, ← C.comp_assoc]
    }
    inv := {
      app := fun X => C.comp (e1.unitIso.inv.app X) (e1.invFun.map (e2.unitIso.inv.app (e1.toFun.obj X)))
      natural := fun {X Y} f => by
        have h1 := e1.unitIso.inv.natural f
        have h2 := e2.unitIso.inv.natural (e1.toFun.map f)
        dsimp [Functor.id, Functor.comp] at h1 h2 ⊢
        rw [← C.comp_assoc, h1, C.comp_assoc, ← e1.invFun.map_comp,
            h2, e1.invFun.map_comp, ← C.comp_assoc]
    }
    inv_hom := fun X => by
      have h1 := e1.unitIso.inv_hom X
      have h2 := e2.unitIso.inv_hom (e1.toFun.obj X)
      dsimp [Functor.id, Functor.comp] at h1 h2 ⊢
      have ha1 := C.comp_assoc (e1.unitIso.inv.app X)
        (e1.invFun.map (e2.unitIso.inv.app (e1.toFun.obj X)))
        (C.comp (e1.invFun.map (e2.unitIso.hom.app (e1.toFun.obj X))) (e1.unitIso.hom.app X))
      have ha2 := C.comp_assoc
        (e1.invFun.map (e2.unitIso.inv.app (e1.toFun.obj X)))
        (e1.invFun.map (e2.unitIso.hom.app (e1.toFun.obj X)))
        (e1.unitIso.hom.app X)
      dsimp [Functor.id, Functor.comp] at ha1 ha2
      rw [ha1, ← ha2, ← e1.invFun.map_comp, h2, e1.invFun.map_id, C.id_comp, h1]
    hom_inv := fun X => by
      have h1 := e1.unitIso.hom_inv X
      have h2 := e2.unitIso.hom_inv (e1.toFun.obj X)
      dsimp [Functor.id, Functor.comp] at h1 h2 ⊢
      have ha1 := C.comp_assoc
        (e1.invFun.map (e2.unitIso.hom.app (e1.toFun.obj X)))
        (e1.unitIso.hom.app X)
        (C.comp (e1.unitIso.inv.app X) (e1.invFun.map (e2.unitIso.inv.app (e1.toFun.obj X))))
      have ha2 := C.comp_assoc
        (e1.unitIso.hom.app X)
        (e1.unitIso.inv.app X)
        (e1.invFun.map (e2.unitIso.inv.app (e1.toFun.obj X)))
      dsimp [Functor.id, Functor.comp] at ha1 ha2
      rw [ha1, ← ha2, h1, C.id_comp, ← e1.invFun.map_comp, h2, e1.invFun.map_id]
  }
  counitIso := {
    hom := {
      app := fun Y => E.comp (e2.counitIso.hom.app Y) (e2.toFun.map (e1.counitIso.hom.app (e2.invFun.obj Y)))
      natural := fun {X Y} f => by
        have h1 := e1.counitIso.hom.natural (e2.invFun.map f)
        have h2 := e2.counitIso.hom.natural f
        dsimp [Functor.id, Functor.comp] at h1 h2 ⊢
        rw [← E.comp_assoc, h2, E.comp_assoc, ← e2.toFun.map_comp,
            h1, e2.toFun.map_comp, ← E.comp_assoc]
    }
    inv := {
      app := fun Y => E.comp (e2.toFun.map (e1.counitIso.inv.app (e2.invFun.obj Y))) (e2.counitIso.inv.app Y)
      natural := fun {X Y} f => by
        have h1 := e1.counitIso.inv.natural (e2.invFun.map f)
        have h2 := e2.counitIso.inv.natural f
        dsimp [Functor.id, Functor.comp] at h1 h2 ⊢
        rw [← E.comp_assoc, ← e2.toFun.map_comp, h1, e2.toFun.map_comp,
            E.comp_assoc, h2, ← E.comp_assoc]
    }
    inv_hom := fun Y => by
      have h1 := e1.counitIso.inv_hom (e2.invFun.obj Y)
      have h2 := e2.counitIso.inv_hom Y
      dsimp [Functor.id, Functor.comp] at h1 h2 ⊢
      have ha1 := E.comp_assoc
        (e2.toFun.map (e1.counitIso.inv.app (e2.invFun.obj Y)))
        (e2.counitIso.inv.app Y)
        (E.comp (e2.counitIso.hom.app Y) (e2.toFun.map (e1.counitIso.hom.app (e2.invFun.obj Y))))
      have ha2 := E.comp_assoc
        (e2.counitIso.inv.app Y)
        (e2.counitIso.hom.app Y)
        (e2.toFun.map (e1.counitIso.hom.app (e2.invFun.obj Y)))
      dsimp [Functor.id, Functor.comp] at ha1 ha2
      rw [ha1, ← ha2, h2, E.id_comp, ← e2.toFun.map_comp, h1, e2.toFun.map_id]
    hom_inv := fun Y => by
      have h1 := e1.counitIso.hom_inv (e2.invFun.obj Y)
      have h2 := e2.counitIso.hom_inv Y
      dsimp [Functor.id, Functor.comp] at h1 h2 ⊢
      have ha1 := E.comp_assoc
        (e2.counitIso.hom.app Y)
        (e2.toFun.map (e1.counitIso.hom.app (e2.invFun.obj Y)))
        (E.comp (e2.toFun.map (e1.counitIso.inv.app (e2.invFun.obj Y))) (e2.counitIso.inv.app Y))
      have ha2 := E.comp_assoc
        (e2.toFun.map (e1.counitIso.hom.app (e2.invFun.obj Y)))
        (e2.toFun.map (e1.counitIso.inv.app (e2.invFun.obj Y)))
        (e2.counitIso.inv.app Y)
      dsimp [Functor.id, Functor.comp] at ha1 ha2
      rw [ha1, ← ha2, ← e2.toFun.map_comp, h1, e2.toFun.map_id, E.id_comp, h2]
  }

/-! ### Part 1: Shimakawa Fixed-Point Equivalence `Cat(EG, C)^G ≃ PseudoFixedCat G C` -/

private theorem fixedShimakawa_obj_eq {G : Grp} {C : GCat G}
    (F : (FixedCat (ShimakawaCat G C) (allSubgroup G)).Obj) (g : G.Carrier) :
    C.actObj g (F.1.obj G.one) = F.1.obj g := by
  have h := congrArg (fun (K : Functor (EG G) C.cat) => K.obj g) (F.2 g trivial)
  dsimp [ShimakawaCat] at h
  rw [G.inv_mul] at h
  exact h

private theorem fixedShimakawa_map_eq {G : Grp} {C : GCat G}
    (F : (FixedCat (ShimakawaCat G C) (allSubgroup G)).Obj) (g x y : G.Carrier) :
    homCast (by
        have h := congrArg (fun (K : Functor (EG G) C.cat) => K.obj (G.mul g x)) (F.2 g trivial)
        dsimp [ShimakawaCat] at h
        rw [← G.mul_assoc, G.inv_mul, G.one_mul] at h
        exact h)
      (by
        have h := congrArg (fun (K : Functor (EG G) C.cat) => K.obj (G.mul g y)) (F.2 g trivial)
        dsimp [ShimakawaCat] at h
        rw [← G.mul_assoc, G.inv_mul, G.one_mul] at h
        exact h)
      (C.actHom g (F.1.map (X := x) (Y := y) PUnit.unit)) =
    F.1.map (X := G.mul g x) (Y := G.mul g y) PUnit.unit := by
  have hF := F.2 g trivial
  have hgen : ∀ (A B : Functor (EG G) C.cat) (he : A = B) (u v : G.Carrier),
      homCast (congrArg (fun K => K.obj u) he) (congrArg (fun K => K.obj v) he)
        (A.map (X := u) (Y := v) PUnit.unit) = B.map (X := u) (Y := v) PUnit.unit := by
    rintro _ _ rfl _ _; rfl
  have hstep := hgen _ _ hF (G.mul g x) (G.mul g y)
  dsimp [ShimakawaCat] at hstep
  have hcast : ∀ (x' y' : G.Carrier) (_ : x' = x) (_ : y' = y)
      (h1 : C.actObj g (F.1.obj x') = F.1.obj (G.mul g x))
      (h2 : C.actObj g (F.1.obj y') = F.1.obj (G.mul g y))
      (h1' : C.actObj g (F.1.obj x) = F.1.obj (G.mul g x))
      (h2' : C.actObj g (F.1.obj y) = F.1.obj (G.mul g y)),
      homCast h1 h2 (C.actHom g (F.1.map (X := x') (Y := y') PUnit.unit)) =
      homCast h1' h2' (C.actHom g (F.1.map (X := x) (Y := y) PUnit.unit)) := by
    rintro _ _ rfl rfl _ _ _ _; rfl
  rw [← hstep]
  exact (hcast _ _ (by rw [← G.mul_assoc, G.inv_mul, G.one_mul])
    (by rw [← G.mul_assoc, G.inv_mul, G.one_mul]) _ _ _ _).symm

private theorem fixedShimakawa_hom_eq {G : Grp} {C : GCat G}
    {F1 F2 : (FixedCat (ShimakawaCat G C) (allSubgroup G)).Obj}
    (η : (FixedCat (ShimakawaCat G C) (allSubgroup G)).Hom F1 F2) (g : G.Carrier) :
    homCast (fixedShimakawa_obj_eq F1 g) (fixedShimakawa_obj_eq F2 g)
      (C.actHom g (η.1.app G.one)) = η.1.app g := by
  have hη := η.2 g trivial
  have hgen : ∀ (A1 B1 A2 B2 : Functor (EG G) C.cat) (h1 : A1 = B1) (h2 : A2 = B2)
      (α : NatTrans A1 A2) (β : NatTrans B1 B2),
      homCast (C := FunCatEG G C.cat) h1 h2 α = β →
      ∀ x, homCast (congrArg (fun K => K.obj x) h1) (congrArg (fun K => K.obj x) h2)
        (α.app x) = β.app x := by
    rintro _ _ _ _ rfl rfl _ _ rfl _; rfl
  have hstep := hgen _ _ _ _ (F1.2 g trivial) (F2.2 g trivial)
    ((ShimakawaCat G C).actHom g η.1) η.1 hη g
  dsimp [ShimakawaCat] at hstep
  have hcast : ∀ (x' : G.Carrier) (hx : x' = G.one)
      (h1 : C.actObj g (F1.1.obj x') = F1.1.obj g)
      (h2 : C.actObj g (F2.1.obj x') = F2.1.obj g),
      homCast h1 h2 (C.actHom g (η.1.app x')) =
      homCast (by rw [← hx]; exact h1) (by rw [← hx]; exact h2) (C.actHom g (η.1.app G.one)) := by
    rintro _ rfl _ _; rfl
  rw [← hstep]
  exact (hcast _ (G.inv_mul g) _ _).symm

private def shimakawaToPseudoObj {G : Grp} {C : GCat G}
    (F : (FixedCat (ShimakawaCat G C) (allSubgroup G)).Obj) : PseudoFixedObj G C where
  obj := F.1.obj G.one
  iso := fun g => {
    hom := homCast (fixedShimakawa_obj_eq F g).symm rfl
      (F.1.map (X := g) (Y := G.one) PUnit.unit)
    inv := homCast rfl (fixedShimakawa_obj_eq F g).symm
      (F.1.map (X := G.one) (Y := g) PUnit.unit)
    inv_hom := by
      rw [← homCast_comp]
      have h := F.1.map_comp (X := g) (Y := G.one) (Z := g) PUnit.unit PUnit.unit
      dsimp [EG] at h
      rw [← h]
      have hid := F.1.map_id g
      dsimp [EG] at hid
      rw [hid, homCast_id]
    hom_inv := by
      rw [← homCast_comp]
      have h := F.1.map_comp (X := G.one) (Y := g) (Z := G.one) PUnit.unit PUnit.unit
      dsimp [EG] at h
      rw [← h]
      have hid := F.1.map_id G.one
      dsimp [EG] at hid
      rw [hid]
      rfl
  }
  cocycle_one := by
    dsimp
    have hid := F.1.map_id G.one
    dsimp [EG] at hid
    rw [hid]
  cocycle_mul := fun g h => by
    dsimp
    have h1 := fixedShimakawa_map_eq F g h G.one
    have h2 : C.actHom g (homCast (fixedShimakawa_obj_eq F h).symm rfl
        (F.1.map (X := h) (Y := G.one) PUnit.unit)) =
      homCast (congrArg (C.actObj g) (fixedShimakawa_obj_eq F h).symm) rfl
        (C.actHom g (F.1.map (X := h) (Y := G.one) PUnit.unit)) :=
      homCast_actHom g (fixedShimakawa_obj_eq F h).symm rfl _
    rw [h2]
    have h3 : homCast (congrArg (C.actObj g) (fixedShimakawa_obj_eq F h).symm) rfl
        (C.actHom g (F.1.map (X := h) (Y := G.one) PUnit.unit)) =
      homCast (by rw [← fixedShimakawa_obj_eq F (G.mul g h), C.act_mul_obj])
        (fixedShimakawa_obj_eq F g).symm
        (F.1.map (X := G.mul g h) (Y := g) PUnit.unit) := by
      have hfin : ∀ (u : G.Carrier) (hu : u = g)
          (e1 : C.actObj g (F.1.obj h) = F.1.obj (G.mul g h))
          (e2 : C.actObj g (F.1.obj G.one) = F.1.obj u),
          homCast e1 e2 (C.actHom g (F.1.map (X := h) (Y := G.one) PUnit.unit)) =
            F.1.map (X := G.mul g h) (Y := u) PUnit.unit →
          homCast (congrArg (C.actObj g) (fixedShimakawa_obj_eq F h).symm) rfl
            (C.actHom g (F.1.map (X := h) (Y := G.one) PUnit.unit)) =
          homCast (by rw [← fixedShimakawa_obj_eq F (G.mul g h), C.act_mul_obj])
            (fixedShimakawa_obj_eq F g).symm
            (F.1.map (X := G.mul g h) (Y := g) PUnit.unit) := by
        intro u hu e1 e2 heq
        subst hu
        have hstep := (homCast_eq_iff e1 e2 _ _).mp heq
        rw [hstep, homCast_trans]
      exact hfin (G.mul g G.one) (G.mul_one g) _ _ h1
    rw [h3]
    have h4 : C.cat.comp
        (homCast (by rw [← fixedShimakawa_obj_eq F (G.mul g h), C.act_mul_obj])
          (fixedShimakawa_obj_eq F g).symm (F.1.map (X := G.mul g h) (Y := g) PUnit.unit))
        (homCast (C.act_mul_obj g h (F.1.obj G.one)).symm rfl
          (C.cat.id (C.actObj g (C.actObj h (F.1.obj G.one))))) =
      homCast (fixedShimakawa_obj_eq F (G.mul g h)).symm (fixedShimakawa_obj_eq F g).symm
        (F.1.map (X := G.mul g h) (Y := g) PUnit.unit) := by
      have hgen3 : ∀ {A B D E E' : C.cat.Obj} (h1 : A = B) (h2 : B = D) (h3 : E = E')
          (f : C.cat.Hom A E),
          C.cat.comp (homCast (h1.trans h2) h3 f) (homCast h2.symm rfl (C.cat.id D)) =
            homCast h1 h3 f := by
        rintro _ _ _ _ _ rfl rfl rfl f; exact C.cat.comp_id f
      exact hgen3 (fixedShimakawa_obj_eq F (G.mul g h)).symm (C.act_mul_obj g h (F.1.obj G.one))
        (fixedShimakawa_obj_eq F g).symm (F.1.map (X := G.mul g h) (Y := g) PUnit.unit)
    rw [h4, ← homCast_comp]
    have hcomp := F.1.map_comp (X := G.mul g h) (Y := g) (Z := G.one) PUnit.unit PUnit.unit
    dsimp [EG] at hcomp
    rw [← hcomp]

private def shimakawaToPseudo (G : Grp) (C : GCat G) :
    Functor (FixedCat (ShimakawaCat G C) (allSubgroup G)) (PseudoFixedCat G C) where
  obj := shimakawaToPseudoObj
  map := fun {F1 F2} η => ⟨η.1.app G.one, fun g => by
    dsimp [shimakawaToPseudoObj]
    have hnat := η.1.natural (X := g) (Y := G.one) PUnit.unit
    have hhom := fixedShimakawa_hom_eq η g
    have hstep : ∀ {A A' B B' : C.cat.Obj} (hA : A = A') (hB : B = B')
        (f1 : C.cat.Hom A' (F1.1.obj G.one)) (f2 : C.cat.Hom B' (F2.1.obj G.one))
        (k : C.cat.Hom (F1.1.obj G.one) (F2.1.obj G.one))
        (m1 : C.cat.Hom A B) (m2 : C.cat.Hom A' B'),
        homCast hA hB m1 = m2 →
        C.cat.comp k f1 = C.cat.comp f2 m2 →
        C.cat.comp k (homCast hA.symm rfl f1) = C.cat.comp (homCast hB.symm rfl f2) m1 := by
      rintro _ _ _ _ rfl rfl _ _ _ _ _ rfl heq; exact heq
    exact hstep (fixedShimakawa_obj_eq F1 g) (fixedShimakawa_obj_eq F2 g)
      (F1.1.map PUnit.unit) (F2.1.map PUnit.unit) (η.1.app G.one)
      (C.actHom g (η.1.app G.one)) (η.1.app g) hhom hnat.symm⟩
  map_id := fun _ => Subtype.ext rfl
  map_comp := fun _ _ => Subtype.ext rfl

private theorem pseudo_actHom_cocycle {G : Grp} {C : GCat G} (X : PseudoFixedObj G C)
    (g h : G.Carrier) :
    C.actHom g (X.iso h).hom =
      C.cat.comp (X.iso g).inv
        (C.cat.comp (X.iso (G.mul g h)).hom
          (homCast (C.act_mul_obj g h X.obj) rfl (C.cat.id (C.actObj (G.mul g h) X.obj)))) := by
  have h1 := congrArg (C.cat.comp (X.iso g).inv) (X.cocycle_mul g h)
  rw [← C.cat.comp_assoc (X.iso g).inv (X.iso g).hom, (X.iso g).inv_hom, C.cat.id_comp] at h1
  have h2 := congrArg (fun u => C.cat.comp u
    (homCast (C.act_mul_obj g h X.obj) rfl (C.cat.id (C.actObj (G.mul g h) X.obj)))) h1
  rw [C.cat.comp_assoc (C.actHom g (X.iso h).hom)] at h2
  have hid : C.cat.comp
      (homCast (C.act_mul_obj g h X.obj).symm rfl (C.cat.id (C.actObj g (C.actObj h X.obj))))
      (homCast (C.act_mul_obj g h X.obj) rfl (C.cat.id (C.actObj (G.mul g h) X.obj))) =
    C.cat.id (C.actObj g (C.actObj h X.obj)) := by
    have hgen : ∀ {A B : C.cat.Obj} (e : A = B),
        C.cat.comp (homCast e.symm rfl (C.cat.id B)) (homCast e rfl (C.cat.id A)) = C.cat.id B := by
      rintro _ _ rfl; exact C.cat.id_comp _
    exact hgen (C.act_mul_obj g h X.obj)
  rw [hid, C.cat.comp_id, C.cat.comp_assoc] at h2
  exact h2.symm

private theorem pseudo_actHom_cocycle_inv {G : Grp} {C : GCat G} (X : PseudoFixedObj G C)
    (g h : G.Carrier) :
    C.actHom g (X.iso h).inv =
      C.cat.comp
        (homCast rfl (C.act_mul_obj g h X.obj) (C.cat.id (C.actObj (G.mul g h) X.obj)))
        (C.cat.comp (X.iso (G.mul g h)).inv (X.iso g).hom) := by
  have hleft : C.cat.comp (C.actHom g (X.iso h).hom)
      (C.cat.comp
        (homCast rfl (C.act_mul_obj g h X.obj) (C.cat.id (C.actObj (G.mul g h) X.obj)))
        (C.cat.comp (X.iso (G.mul g h)).inv (X.iso g).hom)) =
      C.cat.id (C.actObj g X.obj) := by
    rw [pseudo_actHom_cocycle X g h, C.cat.comp_assoc (X.iso g).inv,
        C.cat.comp_assoc (X.iso (G.mul g h)).hom]
    have hid : C.cat.comp
        (homCast (C.act_mul_obj g h X.obj) rfl (C.cat.id (C.actObj (G.mul g h) X.obj)))
        (homCast rfl (C.act_mul_obj g h X.obj) (C.cat.id (C.actObj (G.mul g h) X.obj))) =
        C.cat.id (C.actObj (G.mul g h) X.obj) := by
      have hgen : ∀ {A B : C.cat.Obj} (e : A = B),
          C.cat.comp (homCast e rfl (C.cat.id A)) (homCast rfl e (C.cat.id A)) = C.cat.id A := by
        rintro _ _ rfl; exact C.cat.id_comp _
      exact hgen (C.act_mul_obj g h X.obj)
    rw [← C.cat.comp_assoc (homCast (C.act_mul_obj g h X.obj) rfl _), hid, C.cat.id_comp,
        ← C.cat.comp_assoc (X.iso (G.mul g h)).hom, (X.iso (G.mul g h)).hom_inv, C.cat.id_comp,
        (X.iso g).inv_hom]
  have hinv_cancel := congrArg (C.cat.comp (C.actHom g (X.iso h).inv)) hleft
  rw [C.cat.comp_id, ← C.cat.comp_assoc, ← C.act_comp, (X.iso h).inv_hom, C.act_id, C.cat.id_comp] at hinv_cancel
  exact hinv_cancel.symm

private def pseudoToShimakawaObj {G : Grp} {C : GCat G} (X : PseudoFixedObj G C) :
    (FixedCat (ShimakawaCat G C) (allSubgroup G)).Obj :=
  ⟨{
    obj := fun g => C.actObj g X.obj
    map := fun {x y} _ => C.cat.comp (X.iso y).inv (X.iso x).hom
    map_id := fun x => (X.iso x).inv_hom
    map_comp := fun {x y z} _ _ => by
      rw [C.cat.comp_assoc, ← C.cat.comp_assoc (X.iso y).hom (X.iso y).inv,
          (X.iso y).hom_inv, C.cat.id_comp]
  }, fun g _ => by
    have hobj : (fun x : (EG G).Obj => C.actObj g (C.actObj (G.mul (G.inv g) x) X.obj)) =
        (fun x : (EG G).Obj => C.actObj x X.obj) := by
      have h1 : ∀ z : G.Carrier, C.actObj g (C.actObj (G.mul (G.inv g) z) X.obj) = C.actObj z X.obj :=
        fun z => by rw [← C.act_mul_obj, ← G.mul_assoc, G.mul_inv, G.one_mul]
      funext x; exact h1 x
    have heq_f : ∀ (g1 g2 : Functor (EG G) C.cat) (he : g1.obj = g2.obj),
        (∀ x y u, homCast (congrFun he x) (congrFun he y) (g1.map u) = g2.map u) → g1 = g2 := by
      intro g1 g2 he hm; cases g1; cases g2; dsimp at he hm; cases he
      congr; funext x y u; exact hm x y u
    refine heq_f _ _ hobj fun x y _ => ?_
    dsimp [ShimakawaCat]
    rw [C.act_comp, pseudo_actHom_cocycle_inv, pseudo_actHom_cocycle]
    have hgx : G.mul g (G.mul (G.inv g) x) = x := by
      have : ∀ z : G.Carrier, G.mul g (G.mul (G.inv g) z) = z := fun z => by
        rw [← G.mul_assoc, G.mul_inv, G.one_mul]
      exact this x
    have hgy : G.mul g (G.mul (G.inv g) y) = y := by
      have : ∀ z : G.Carrier, G.mul g (G.mul (G.inv g) z) = z := fun z => by
        rw [← G.mul_assoc, G.mul_inv, G.one_mul]
      exact this y
    have hmid : C.cat.comp
        (C.cat.comp (homCast rfl (C.act_mul_obj g (G.mul (G.inv g) y) X.obj) (C.cat.id _))
          (C.cat.comp (X.iso (G.mul g (G.mul (G.inv g) y))).inv (X.iso g).hom))
        (C.cat.comp (X.iso g).inv
          (C.cat.comp (X.iso (G.mul g (G.mul (G.inv g) x))).hom
            (homCast (C.act_mul_obj g (G.mul (G.inv g) x) X.obj) rfl (C.cat.id _)))) =
        homCast (C.act_mul_obj g (G.mul (G.inv g) x) X.obj)
          (C.act_mul_obj g (G.mul (G.inv g) y) X.obj)
          (C.cat.comp (X.iso (G.mul g (G.mul (G.inv g) y))).inv
            (X.iso (G.mul g (G.mul (G.inv g) x))).hom) := by
      rw [C.cat.comp_assoc (homCast _ _ _), C.cat.comp_assoc (X.iso _).inv,
          ← C.cat.comp_assoc (X.iso g).hom (X.iso g).inv, (X.iso g).hom_inv, C.cat.id_comp,
          ← C.cat.comp_assoc (X.iso _).inv]
      have hgen : ∀ {A A' B B' : C.cat.Obj} (hA : A = A') (hB : B = B') (f : C.cat.Hom A B),
          C.cat.comp (homCast rfl hB (C.cat.id B))
            (C.cat.comp f (homCast hA rfl (C.cat.id A))) = homCast hA hB f := by
        rintro _ _ _ _ rfl rfl f; rw [homCast_rfl, homCast_rfl, C.cat.comp_id, C.cat.id_comp]; rfl
      exact hgen (C.act_mul_obj g (G.mul (G.inv g) x) X.obj)
        (C.act_mul_obj g (G.mul (G.inv g) y) X.obj) _
    rw [hmid]
    have hfin : ∀ (u v : G.Carrier) (hu : u = x) (hv : v = y)
        (e1 : C.actObj g (C.actObj (G.mul (G.inv g) x) X.obj) = C.actObj x X.obj)
        (e2 : C.actObj g (C.actObj (G.mul (G.inv g) y) X.obj) = C.actObj y X.obj)
        (c1 : C.actObj u X.obj = C.actObj g (C.actObj (G.mul (G.inv g) x) X.obj))
        (c2 : C.actObj v X.obj = C.actObj g (C.actObj (G.mul (G.inv g) y) X.obj)),
        homCast e1 e2 (homCast c1 c2 (C.cat.comp (X.iso v).inv (X.iso u).hom)) =
          C.cat.comp (X.iso y).inv (X.iso x).hom := by
      rintro _ _ rfl rfl e1 e2 c1 c2
      rw [homCast_trans]; rfl
    exact hfin _ _ hgx hgy _ _ _ _⟩

private def pseudoToShimakawa (G : Grp) (C : GCat G) :
    Functor (PseudoFixedCat G C) (FixedCat (ShimakawaCat G C) (allSubgroup G)) where
  obj := pseudoToShimakawaObj
  map := fun {X Y} f =>
    ⟨{
      app := fun g => C.actHom g f.1
      natural := fun {x y} _ => by
        dsimp [pseudoToShimakawaObj]
        have hf_inv : ∀ g, C.cat.comp (Y.iso g).inv f.1 = C.cat.comp (C.actHom g f.1) (X.iso g).inv := by
          intro g
          have h1 := congrArg (fun u => C.cat.comp (Y.iso g).inv (C.cat.comp u (X.iso g).inv)) (f.2 g)
          rw [C.cat.comp_assoc f.1, (X.iso g).hom_inv, C.cat.comp_id,
              C.cat.comp_assoc (Y.iso g).hom, ← C.cat.comp_assoc (Y.iso g).inv (Y.iso g).hom,
              (Y.iso g).inv_hom, C.cat.id_comp] at h1
          exact h1
        rw [C.cat.comp_assoc, ← f.2 x, ← C.cat.comp_assoc, hf_inv y, C.cat.comp_assoc]
    }, fun g _ => by
      have hnt : ∀ (A B A' B' : Functor (EG G) C.cat) (hA : A = A') (hB : B = B')
          (α : NatTrans A B) (β : NatTrans A' B'),
          (∀ x, homCast (congrArg (fun K => K.obj x) hA) (congrArg (fun K => K.obj x) hB)
            (α.app x) = β.app x) →
          homCast (C := FunCatEG G C.cat) hA hB α = β := by
        rintro _ _ _ _ rfl rfl ⟨_, _⟩ ⟨_, _⟩ happ; congr; funext x; exact happ x
      apply hnt
      intro x
      dsimp [ShimakawaCat, pseudoToShimakawaObj]
      rw [← C.act_mul_hom g (G.mul (G.inv g) x) f.1]
      have hgx : G.mul g (G.mul (G.inv g) x) = x := by
        have : ∀ z : G.Carrier, G.mul g (G.mul (G.inv g) z) = z := fun z => by
          rw [← G.mul_assoc, G.mul_inv, G.one_mul]
        exact this x
      have hfin : ∀ (u : G.Carrier) (hu : u = x)
          (e1 : C.actObj g (C.actObj (G.mul (G.inv g) x) X.obj) = C.actObj x X.obj)
          (e2 : C.actObj g (C.actObj (G.mul (G.inv g) x) Y.obj) = C.actObj x Y.obj)
          (c1 : C.actObj u X.obj = C.actObj g (C.actObj (G.mul (G.inv g) x) X.obj))
          (c2 : C.actObj u Y.obj = C.actObj g (C.actObj (G.mul (G.inv g) x) Y.obj)),
          homCast e1 e2 (homCast c1 c2 (C.actHom u f.1)) = C.actHom x f.1 := by
        rintro _ rfl e1 e2 c1 c2; rw [homCast_trans]; rfl
      exact hfin _ hgx _ _ _ _⟩
  map_id := fun X => by
    apply Subtype.ext; dsimp [FixedCat, FunCatEG, pseudoToShimakawaObj]
    congr; funext g; exact C.act_id g X.obj
  map_comp := fun {X Y Z} β α => by
    apply Subtype.ext; dsimp [FixedCat, FunCatEG, pseudoToShimakawaObj]
    congr; funext g; exact C.act_comp g β.1 α.1

private def part1_shimakawa_equiv (G : Grp) (C : GCat G) :
    CatEquiv (FixedCat (ShimakawaCat G C) (allSubgroup G)) (PseudoFixedCat G C) where
  toFun := shimakawaToPseudo G C
  invFun := pseudoToShimakawa G C
  unitIso := {
    hom := {
      app := fun F =>
        ⟨{
          app := fun g => homCast rfl (fixedShimakawa_obj_eq F g).symm (C.cat.id (F.1.obj g))
          natural := fun {x y} u => by
            cases u
            dsimp [Functor.id, Functor.comp, shimakawaToPseudo, pseudoToShimakawa,
              shimakawaToPseudoObj, pseudoToShimakawaObj]
            have hgen : ∀ {A A' B B' : C.cat.Obj} (hA : A = A') (hB : B = B')
                (f1 : C.cat.Hom A' (F.1.obj G.one)) (f2 : C.cat.Hom (F.1.obj G.one) B'),
                C.cat.comp (C.cat.comp (homCast rfl hB.symm f2) (homCast hA.symm rfl f1))
                  (homCast rfl hA.symm (C.cat.id A')) =
                C.cat.comp (homCast rfl hB.symm (C.cat.id B')) (C.cat.comp f2 f1) := by
              rintro _ _ _ _ rfl rfl f1 f2; dsimp [homCast]; rw [C.cat.comp_id, C.cat.id_comp]
            rw [hgen (fixedShimakawa_obj_eq F x) (fixedShimakawa_obj_eq F y)]
            have hcomp := F.1.map_comp (X := x) (Y := G.one) (Z := y) PUnit.unit PUnit.unit
            dsimp [EG] at hcomp
            rw [← hcomp]
        }, fun g _ => by
          have hnt : ∀ (A B A' B' : Functor (EG G) C.cat) (hA : A = A') (hB : B = B')
              (α : NatTrans A B) (β : NatTrans A' B'),
              (∀ x, homCast (congrArg (fun K => K.obj x) hA) (congrArg (fun K => K.obj x) hB)
                (α.app x) = β.app x) →
              homCast (C := FunCatEG G C.cat) hA hB α = β := by
            rintro _ _ _ _ rfl rfl ⟨_, _⟩ ⟨_, _⟩ happ; congr; funext x; exact happ x
          apply hnt
          intro x
          dsimp [ShimakawaCat, Functor.id, Functor.comp, shimakawaToPseudo, pseudoToShimakawa,
            shimakawaToPseudoObj, pseudoToShimakawaObj]
          rw [homCast_actHom (C := C) g rfl (fixedShimakawa_obj_eq F (G.mul (G.inv g) x)).symm,
              C.act_id]
          exact homCast_homCast_id_r _ _ _ _ _⟩
      natural := fun {F1 F2} η => by
        apply Subtype.ext
        have hnt : ∀ {A B : Functor (EG G) C.cat} (α β : NatTrans A B),
            (∀ g, α.app g = β.app g) → α = β := by
          rintro _ _ ⟨_, _⟩ ⟨_, _⟩ h; congr; funext g; exact h g
        apply hnt; intro g
        dsimp [FixedCat, FunCatEG, Functor.id, Functor.comp,
          shimakawaToPseudo, pseudoToShimakawa, shimakawaToPseudoObj, pseudoToShimakawaObj]
        have hhom := fixedShimakawa_hom_eq η g
        have hstep : ∀ {A A' B B' : C.cat.Obj} (hA : A = A') (hB : B = B')
            (m1 : C.cat.Hom A B) (m2 : C.cat.Hom A' B'),
            homCast hA hB m1 = m2 →
            C.cat.comp m1 (homCast rfl hA.symm (C.cat.id A')) =
              C.cat.comp (homCast rfl hB.symm (C.cat.id B')) m2 := by
          rintro _ _ _ _ rfl rfl _ _ rfl; dsimp [homCast]; rw [C.cat.comp_id, C.cat.id_comp]
        exact hstep (fixedShimakawa_obj_eq F1 g) (fixedShimakawa_obj_eq F2 g)
          (C.actHom g (η.1.app G.one)) (η.1.app g) hhom
    }
    inv := {
      app := fun F =>
        ⟨{
          app := fun g => homCast (fixedShimakawa_obj_eq F g).symm rfl (C.cat.id (F.1.obj g))
          natural := fun {x y} u => by
            cases u
            dsimp [Functor.id, Functor.comp, shimakawaToPseudo, pseudoToShimakawa,
              shimakawaToPseudoObj, pseudoToShimakawaObj]
            have hcomp := F.1.map_comp (X := x) (Y := G.one) (Z := y) PUnit.unit PUnit.unit
            dsimp [EG] at hcomp
            have hgen : ∀ {A A' B B' : C.cat.Obj} (hA : A = A') (hB : B = B')
                (f1 : C.cat.Hom A' (F.1.obj G.one)) (f2 : C.cat.Hom (F.1.obj G.one) B'),
                C.cat.comp (C.cat.comp f2 f1) (homCast hA.symm rfl (C.cat.id A')) =
                C.cat.comp (homCast hB.symm rfl (C.cat.id B'))
                  (C.cat.comp (homCast rfl hB.symm f2) (homCast hA.symm rfl f1)) := by
              rintro _ _ _ _ rfl rfl f1 f2; dsimp [homCast]; rw [C.cat.comp_id, C.cat.id_comp]
            rw [hcomp]
            exact hgen (fixedShimakawa_obj_eq F x) (fixedShimakawa_obj_eq F y) _ _
        }, fun g _ => by
          have hnt : ∀ (A B A' B' : Functor (EG G) C.cat) (hA : A = A') (hB : B = B')
              (α : NatTrans A B) (β : NatTrans A' B'),
              (∀ x, homCast (congrArg (fun K => K.obj x) hA) (congrArg (fun K => K.obj x) hB)
                (α.app x) = β.app x) →
              homCast (C := FunCatEG G C.cat) hA hB α = β := by
            rintro _ _ _ _ rfl rfl ⟨_, _⟩ ⟨_, _⟩ happ; congr; funext x; exact happ x
          apply hnt
          intro x
          dsimp [ShimakawaCat, Functor.id, Functor.comp, shimakawaToPseudo, pseudoToShimakawa,
            shimakawaToPseudoObj, pseudoToShimakawaObj]
          rw [homCast_actHom (C := C) g (fixedShimakawa_obj_eq F (G.mul (G.inv g) x)).symm rfl,
              C.act_id]
          exact homCast_homCast_id_l _ _ _ _ _⟩
      natural := fun {F1 F2} η => by
        apply Subtype.ext
        have hnt : ∀ {A B : Functor (EG G) C.cat} (α β : NatTrans A B),
            (∀ g, α.app g = β.app g) → α = β := by
          rintro _ _ ⟨_, _⟩ ⟨_, _⟩ h; congr; funext g; exact h g
        apply hnt; intro g
        dsimp [FixedCat, FunCatEG, Functor.id, Functor.comp,
          shimakawaToPseudo, pseudoToShimakawa, shimakawaToPseudoObj, pseudoToShimakawaObj]
        have hhom := fixedShimakawa_hom_eq η g
        have hstep : ∀ {A A' B B' : C.cat.Obj} (hA : A = A') (hB : B = B')
            (m1 : C.cat.Hom A B) (m2 : C.cat.Hom A' B'),
            homCast hA hB m1 = m2 →
            C.cat.comp m2 (homCast hA.symm rfl (C.cat.id A')) =
              C.cat.comp (homCast hB.symm rfl (C.cat.id B')) m1 := by
          rintro _ _ _ _ rfl rfl _ _ rfl; dsimp [homCast]; rw [C.cat.comp_id, C.cat.id_comp]
        exact hstep (fixedShimakawa_obj_eq F1 g) (fixedShimakawa_obj_eq F2 g)
          (C.actHom g (η.1.app G.one)) (η.1.app g) hhom
    }
    inv_hom := fun F => by
      apply Subtype.ext
      have hnt : ∀ {A B : Functor (EG G) C.cat} (α β : NatTrans A B),
          (∀ g, α.app g = β.app g) → α = β := by
        rintro _ _ ⟨_, _⟩ ⟨_, _⟩ h; congr; funext g; exact h g
      apply hnt; intro g
      dsimp [FixedCat, ShimakawaCat, FunCatEG]
      have hgen : ∀ {A B : C.cat.Obj} (e : A = B),
          C.cat.comp (homCast e.symm rfl (C.cat.id B)) (homCast rfl e.symm (C.cat.id B)) = C.cat.id B := by
        rintro _ _ rfl; exact C.cat.id_comp _
      exact hgen (fixedShimakawa_obj_eq F g)
    hom_inv := fun F => by
      apply Subtype.ext
      have hnt : ∀ {A B : Functor (EG G) C.cat} (α β : NatTrans A B),
          (∀ g, α.app g = β.app g) → α = β := by
        rintro _ _ ⟨_, _⟩ ⟨_, _⟩ h; congr; funext g; exact h g
      apply hnt; intro g
      dsimp [FixedCat, ShimakawaCat, FunCatEG, Functor.comp, shimakawaToPseudo,
        pseudoToShimakawa, shimakawaToPseudoObj, pseudoToShimakawaObj]
      have hgen : ∀ {A B : C.cat.Obj} (e : A = B),
          C.cat.comp (homCast rfl e.symm (C.cat.id B)) (homCast e.symm rfl (C.cat.id B)) = C.cat.id A := by
        rintro _ _ rfl; exact C.cat.id_comp _
      exact hgen (fixedShimakawa_obj_eq F g)
  }
  counitIso := {
    hom := {
      app := fun X => ⟨(X.iso G.one).hom, fun g => by
        dsimp [Functor.id, Functor.comp, shimakawaToPseudo, pseudoToShimakawa,
          shimakawaToPseudoObj, pseudoToShimakawaObj]
        have hstep : C.cat.comp (X.iso G.one).hom
            (homCast (fixedShimakawa_obj_eq (pseudoToShimakawaObj X) g).symm rfl
              (C.cat.comp (X.iso G.one).inv (X.iso g).hom)) =
            C.cat.comp (X.iso g).hom (C.actHom g (X.iso G.one).hom) := by
          rw [X.cocycle_one, homCast_actHom (C := C) g (C.act_one_obj X.obj).symm rfl, C.act_id]
          have hkey : C.cat.comp (X.iso G.one).hom (X.iso G.one).inv = C.cat.id X.obj :=
            (X.iso G.one).hom_inv
          have hfin : ∀ {A : C.cat.Obj} (e1 : A = C.actObj g X.obj)
              (f : C.cat.Hom (C.actObj g X.obj) X.obj) (u : C.cat.Hom X.obj (C.actObj G.one X.obj)),
              C.cat.comp (X.iso G.one).hom u = C.cat.id X.obj →
              C.cat.comp (X.iso G.one).hom (homCast e1.symm rfl (C.cat.comp u f)) =
                C.cat.comp f (homCast e1.symm rfl (C.cat.id (C.actObj g X.obj))) := by
            rintro _ rfl f u hu
            dsimp [homCast]; rw [C.cat.comp_id, ← C.cat.comp_assoc, hu, C.cat.id_comp]
          rw [← X.cocycle_one]
          exact hfin (congrArg (C.actObj g) (C.act_one_obj X.obj))
            (X.iso g).hom (X.iso G.one).inv hkey
        exact hstep⟩
      natural := fun {X Y} f => by
        apply Subtype.ext; dsimp [PseudoFixedCat, Functor.id, Functor.comp,
          shimakawaToPseudo, pseudoToShimakawa, shimakawaToPseudoObj, pseudoToShimakawaObj]
        exact (f.2 G.one)
    }
    inv := {
      app := fun X => ⟨(X.iso G.one).inv, fun g => by
        dsimp [Functor.id, Functor.comp, shimakawaToPseudo, pseudoToShimakawa,
          shimakawaToPseudoObj, pseudoToShimakawaObj]
        have hstep : C.cat.comp (X.iso G.one).inv (X.iso g).hom =
            C.cat.comp (homCast (fixedShimakawa_obj_eq (pseudoToShimakawaObj X) g).symm rfl
              (C.cat.comp (X.iso G.one).inv (X.iso g).hom)) (C.actHom g (X.iso G.one).inv) := by
          have h1 : (X.iso G.one).inv = homCast rfl (C.act_one_obj X.obj).symm (C.cat.id X.obj) := by
            have h := congrArg (C.cat.comp (homCast rfl (C.act_one_obj X.obj).symm (C.cat.id X.obj)))
              (X.iso G.one).hom_inv
            rw [C.cat.comp_id, ← C.cat.comp_assoc, X.cocycle_one] at h
            have hid : C.cat.comp (homCast rfl (C.act_one_obj X.obj).symm (C.cat.id X.obj))
                (homCast (C.act_one_obj X.obj).symm rfl (C.cat.id X.obj)) =
                C.cat.id (C.actObj G.one X.obj) := by
              have hgen : ∀ {A B : C.cat.Obj} (e : A = B),
                  C.cat.comp (homCast rfl e.symm (C.cat.id B)) (homCast e.symm rfl (C.cat.id B)) =
                    C.cat.id A := by
                rintro _ _ rfl; exact C.cat.id_comp _
              exact hgen (C.act_one_obj X.obj)
            rw [hid, C.cat.id_comp] at h
            exact h
          have hact : C.actHom g (X.iso G.one).inv =
              homCast rfl (congrArg (C.actObj g) (C.act_one_obj X.obj).symm)
                (C.cat.id (C.actObj g X.obj)) := by
            rw [h1, homCast_actHom (C := C) g rfl (C.act_one_obj X.obj).symm, C.act_id]
          have hfin : ∀ {A B : C.cat.Obj} (e : A = B) (u : C.cat.Hom B (C.actObj G.one X.obj)),
              u = C.cat.comp (homCast e.symm rfl u) (homCast rfl e.symm (C.cat.id B)) := by
            rintro _ _ rfl u; dsimp [homCast]; rw [C.cat.comp_id]
          exact (hfin (congrArg (C.actObj g) (C.act_one_obj X.obj))
            (C.cat.comp (X.iso G.one).inv (X.iso g).hom)).trans (congrArg (C.cat.comp _) hact.symm)
        exact hstep⟩
      natural := fun {X Y} f => by
        apply Subtype.ext; dsimp [PseudoFixedCat, Functor.id, Functor.comp,
          shimakawaToPseudo, pseudoToShimakawa, shimakawaToPseudoObj, pseudoToShimakawaObj]
        have h := congrArg (fun u => C.cat.comp (Y.iso G.one).inv (C.cat.comp u (X.iso G.one).inv))
          (f.2 G.one)
        rw [C.cat.comp_assoc f.1, (X.iso G.one).hom_inv, C.cat.comp_id,
            C.cat.comp_assoc (Y.iso G.one).hom,
            ← C.cat.comp_assoc (Y.iso G.one).inv (Y.iso G.one).hom, (Y.iso G.one).inv_hom,
            C.cat.id_comp] at h
        exact h.symm
    }
    inv_hom := fun X => Subtype.ext (X.iso G.one).inv_hom
    hom_inv := fun X => Subtype.ext (X.iso G.one).hom_inv
  }

/-! ### Part 2: Equivariant Segal Equivalence `(Map(S, D))^G ≃ Map_G(S, D)` -/

private theorem fixedMap_to_equiv_obj {G : Grp} {S : FinGSet G} {D : GCat G}
    (X : (FixedCat (MapCat S D) (allSubgroup G)).Obj) (g : G.Carrier) (i : Fin S.n) :
    D.actObj g (X.1 i) = X.1 (S.act g i) := by
  have h := congrFun (X.2 g trivial) (S.act g i)
  dsimp [MapCat] at h
  rw [← S.act_mul, G.inv_mul, S.act_one] at h
  exact h

private theorem equiv_to_fixedMap_obj {G : Grp} {S : FinGSet G} {D : GCat G}
    (X : (EquivMapCat S D).Obj) (g : G.Carrier) :
    (MapCat S D).actObj g X.1 = X.1 := by
  funext i
  dsimp [MapCat]
  rw [X.2 g (S.act (G.inv g) i), ← S.act_mul, G.mul_inv, S.act_one]

private def part2_segal_equiv (G : Grp) (S : FinGSet G) (D : GCat G) :
    CatEquiv (FixedCat (MapCat S D) (allSubgroup G)) (EquivMapCat S D) where
  toFun := {
    obj := fun X => ⟨X.1, fixedMap_to_equiv_obj X⟩
    map := fun {X Y} f => ⟨f.1, fun g i => by
      have hf := f.2 g trivial
      have hgen : ∀ (A B : Fin S.n → D.cat.Obj) (hA : A = X.1) (hB : B = Y.1)
          (α : ∀ k, D.cat.Hom (A k) (B k)),
          homCast (C := ProdCat S.n D.cat) hA hB α = f.1 →
          ∀ k, homCast (congrFun hA k) (congrFun hB k) (α k) = f.1 k := by
        rintro _ _ rfl rfl _ rfl _; rfl
      have hstep := hgen _ _ (X.2 g trivial) (Y.2 g trivial) ((MapCat S D).actHom g f.1) hf (S.act g i)
      dsimp [MapCat] at hstep
      have hcast : ∀ (j : Fin S.n) (_ : j = i)
          (e1 : D.actObj g (X.1 j) = X.1 (S.act g i))
          (e2 : D.actObj g (Y.1 j) = Y.1 (S.act g i))
          (e1' : D.actObj g (X.1 i) = X.1 (S.act g i))
          (e2' : D.actObj g (Y.1 i) = Y.1 (S.act g i)),
          homCast e1 e2 (D.actHom g (f.1 j)) =
          homCast e1' e2' (D.actHom g (f.1 i)) := by
        rintro _ rfl _ _ _ _; rfl
      rw [← hstep]
      exact (hcast _ (by rw [← S.act_mul, G.inv_mul, S.act_one]) _ _ _ _).symm⟩
    map_id := fun _ => Subtype.ext rfl
    map_comp := fun _ _ => Subtype.ext rfl
  }
  invFun := {
    obj := fun X => ⟨X.1, fun g _ => equiv_to_fixedMap_obj X g⟩
    map := fun {X Y} f => ⟨f.1, fun g _ => by
      have hCast : ∀ (A B : Fin S.n → D.cat.Obj) (hA : A = X.1) (hB : B = Y.1)
          (α : ∀ k, D.cat.Hom (A k) (B k)),
          (∀ k, homCast (congrFun hA k) (congrFun hB k) (α k) = f.1 k) →
          homCast (C := ProdCat S.n D.cat) hA hB α = f.1 := by
        rintro _ _ rfl rfl α hα; funext k; exact hα k
      apply hCast
      intro k
      dsimp [MapCat]
      have hf := f.2 g (S.act (G.inv g) k)
      have hk : S.act g (S.act (G.inv g) k) = k := by rw [← S.act_mul, G.mul_inv, S.act_one]
      have hfin : ∀ (j : Fin S.n) (_ : j = k)
          (e1 : D.actObj g (X.1 (S.act (G.inv g) k)) = X.1 j)
          (e2 : D.actObj g (Y.1 (S.act (G.inv g) k)) = Y.1 j)
          (e1' : D.actObj g (X.1 (S.act (G.inv g) k)) = X.1 k)
          (e2' : D.actObj g (Y.1 (S.act (G.inv g) k)) = Y.1 k),
          homCast e1 e2 (D.actHom g (f.1 (S.act (G.inv g) k))) = f.1 j →
          homCast e1' e2' (D.actHom g (f.1 (S.act (G.inv g) k))) = f.1 k := by
        rintro _ rfl _ _ _ _ heq; exact heq
      exact hfin _ hk _ _ _ _ hf⟩
    map_id := fun _ => Subtype.ext rfl
    map_comp := fun _ _ => Subtype.ext rfl
  }
  unitIso := {
    hom := { app := fun X => (FixedCat (MapCat S D) (allSubgroup G)).id X,
             natural := fun _ => by
               apply Subtype.ext; funext i; dsimp [FixedCat, MapCat, ProdCat, Functor.id, Functor.comp]
               rw [D.cat.id_comp, D.cat.comp_id] }
    inv := { app := fun X => (FixedCat (MapCat S D) (allSubgroup G)).id X,
             natural := fun _ => by
               apply Subtype.ext; funext i; dsimp [FixedCat, MapCat, ProdCat, Functor.id, Functor.comp]
               rw [D.cat.id_comp, D.cat.comp_id] }
    inv_hom := fun X => (FixedCat (MapCat S D) (allSubgroup G)).id_comp _
    hom_inv := fun X => (FixedCat (MapCat S D) (allSubgroup G)).id_comp _
  }
  counitIso := {
    hom := { app := fun X => (EquivMapCat S D).id X,
             natural := fun _ => by
               apply Subtype.ext; funext i; dsimp [EquivMapCat, Functor.id, Functor.comp]
               rw [D.cat.id_comp, D.cat.comp_id] }
    inv := { app := fun X => (EquivMapCat S D).id X,
             natural := fun _ => by
               apply Subtype.ext; funext i; dsimp [EquivMapCat, Functor.id, Functor.comp]
               rw [D.cat.id_comp, D.cat.comp_id] }
    inv_hom := fun X => (EquivMapCat S D).id_comp _
    hom_inv := fun X => (EquivMapCat S D).id_comp _
  }

/-! ### Part 3: Orbit Splitting `Map_G(S, D) ≃ D^K` for Transitive `S` -/

private theorem orbit_stab_mem {G : Grp} (S : FinGSet G) (s0 : Fin S.n)
    (tw : TransitiveWitness S s0) (g : G.Carrier) (i : Fin S.n) :
    (stabilizer S s0).mem (G.mul (G.inv (tw.reach (S.act g i)).1) (G.mul g (tw.reach i).1)) := by
  dsimp [stabilizer]
  rw [S.act_mul, S.act_mul, (tw.reach i).2]
  have h := congrArg (S.act (G.inv (tw.reach (S.act g i)).1)) (tw.reach (S.act g i)).2
  rw [← S.act_mul, G.inv_mul, S.act_one] at h
  exact h.symm

private theorem orbit_obj_equiv {G : Grp} (S : FinGSet G) (s0 : Fin S.n)
    (tw : TransitiveWitness S s0) (D : GCat G)
    (Y : (FixedCat D (stabilizer S s0)).Obj) (g : G.Carrier) (i : Fin S.n) :
    D.actObj g (D.actObj (tw.reach i).1 Y.1) = D.actObj (tw.reach (S.act g i)).1 Y.1 := by
  have hk := Y.2 _ (orbit_stab_mem S s0 tw g i)
  rw [← D.act_mul_obj]
  have hmul : G.mul g (tw.reach i).1 =
      G.mul (tw.reach (S.act g i)).1 (G.mul (G.inv (tw.reach (S.act g i)).1) (G.mul g (tw.reach i).1)) := by
    rw [← G.mul_assoc, G.mul_inv, G.one_mul]
  rw [hmul, D.act_mul_obj, hk]

private theorem orbit_equiv_reach {G : Grp} (S : FinGSet G) (s0 : Fin S.n)
    (tw : TransitiveWitness S s0) (D : GCat G)
    (X : (EquivMapCat S D).Obj) (i : Fin S.n) :
    D.actObj (tw.reach i).1 (X.1 s0) = X.1 i := by
  rw [X.2 (tw.reach i).1 s0, (tw.reach i).2]

private def part3_orbit_splitting (G : Grp) (S : FinGSet G) (s0 : Fin S.n)
    (tw : TransitiveWitness S s0) (D : GCat G) :
    CatEquiv (EquivMapCat S D) (FixedCat D (stabilizer S s0)) where
  toFun := {
    obj := fun X => ⟨X.1 s0, fun h hh => by rw [X.2 h s0, hh]⟩
    map := fun {X Y} f => ⟨f.1 s0, fun h hh => by
      have hf := f.2 h s0
      have hfin : ∀ (j : Fin S.n) (_ : j = s0)
          (e1 : D.actObj h (X.1 s0) = X.1 j) (e2 : D.actObj h (Y.1 s0) = Y.1 j)
          (e1' : D.actObj h (X.1 s0) = X.1 s0) (e2' : D.actObj h (Y.1 s0) = Y.1 s0),
          homCast e1 e2 (D.actHom h (f.1 s0)) = f.1 j →
          homCast e1' e2' (D.actHom h (f.1 s0)) = f.1 s0 := by
        rintro _ rfl _ _ _ _ heq; exact heq
      exact hfin (S.act h s0) hh _ _ _ _ hf⟩
    map_id := fun _ => Subtype.ext rfl
    map_comp := fun _ _ => Subtype.ext rfl
  }
  invFun := {
    obj := fun Y => ⟨fun i => D.actObj (tw.reach i).1 Y.1, orbit_obj_equiv S s0 tw D Y⟩
    map := fun {Y1 Y2} f => ⟨fun i => D.actHom (tw.reach i).1 f.1, fun g i => by
      let r1 := (tw.reach i).1
      let r2 := (tw.reach (S.act g i)).1
      let k := G.mul (G.inv r2) (G.mul g r1)
      have hk : (stabilizer S s0).mem k := orbit_stab_mem S s0 tw g i
      have hf := f.2 k hk
      have hmul : G.mul g r1 = G.mul r2 k := by
        dsimp [k]; rw [← G.mul_assoc, G.mul_inv, G.one_mul]
      have hstep1 : D.actHom g (D.actHom r1 f.1) =
          homCast (D.act_mul_obj g r1 Y1.1) (D.act_mul_obj g r1 Y2.1) (D.actHom (G.mul g r1) f.1) :=
        (D.act_mul_hom g r1 f.1).symm
      rw [hstep1, homCast_trans]
      have hstep2 : ∀ (u : G.Carrier) (_ : u = G.mul r2 k)
          (e1 : D.actObj u Y1.1 = D.actObj r2 Y1.1)
          (e2 : D.actObj u Y2.1 = D.actObj r2 Y2.1),
          homCast e1 e2 (D.actHom u f.1) = D.actHom r2 f.1 := by
        rintro _ rfl e1 e2
        have h3 := D.act_mul_hom r2 k f.1
        have h4 : D.actHom r2 (D.actHom k f.1) =
            homCast (congrArg (D.actObj r2) (Y1.2 k hk)).symm
              (congrArg (D.actObj r2) (Y2.2 k hk)).symm (D.actHom r2 f.1) := by
          have h4' := congrArg (D.actHom r2) hf
          rw [homCast_actHom (C := D) r2 (Y1.2 k hk) (Y2.2 k hk)] at h4'
          exact (homCast_eq_iff _ _ _ _).mp h4'
        have h5 := (homCast_eq_iff (D.act_mul_obj r2 k Y1.1) (D.act_mul_obj r2 k Y2.1) _ _).mp h3
        rw [h5, h4, homCast_trans, homCast_trans]
        rfl
      exact hstep2 (G.mul g r1) hmul _ _⟩
    map_id := fun Y => Subtype.ext (funext fun i => D.act_id (tw.reach i).1 Y.1)
    map_comp := fun β α => Subtype.ext (funext fun i => D.act_comp (tw.reach i).1 β.1 α.1)
  }
  unitIso := {
    hom := {
      app := fun X => ⟨fun i => homCast rfl (orbit_equiv_reach S s0 tw D X i).symm
          (D.cat.id (X.1 i)), fun g i => by
        dsimp [Functor.id, Functor.comp]
        rw [homCast_actHom (C := D) g rfl (orbit_equiv_reach S s0 tw D X i).symm, D.act_id]
        exact homCast_homCast_id_r _ _ _ _ _⟩
      natural := fun {X Y} f => by
        apply Subtype.ext; funext i
        dsimp [EquivMapCat, Functor.id, Functor.comp]
        have hfi : homCast (orbit_equiv_reach S s0 tw D X i) (orbit_equiv_reach S s0 tw D Y i)
            (D.actHom (tw.reach i).1 (f.1 s0)) = f.1 i := by
          have h0 := f.2 (tw.reach i).1 s0
          have hfin : ∀ (j : Fin S.n) (_ : j = i)
              (e1 : D.actObj (tw.reach i).1 (X.1 s0) = X.1 j)
              (e2 : D.actObj (tw.reach i).1 (Y.1 s0) = Y.1 j)
              (e1' : D.actObj (tw.reach i).1 (X.1 s0) = X.1 i)
              (e2' : D.actObj (tw.reach i).1 (Y.1 s0) = Y.1 i),
              homCast e1 e2 (D.actHom (tw.reach i).1 (f.1 s0)) = f.1 j →
              homCast e1' e2' (D.actHom (tw.reach i).1 (f.1 s0)) = f.1 i := by
            rintro _ rfl _ _ _ _ heq; exact heq
          exact hfin _ (tw.reach i).2 _ _ _ _ h0
        have hstep : ∀ {A A' B B' : D.cat.Obj} (e1 : A = A') (e2 : B = B')
            (m1 : D.cat.Hom A B) (m2 : D.cat.Hom A' B'),
            homCast e1 e2 m1 = m2 →
            D.cat.comp m1 (homCast rfl e1.symm (D.cat.id A')) =
            D.cat.comp (homCast rfl e2.symm (D.cat.id B')) m2 := by
          rintro _ _ _ _ rfl rfl _ _ rfl; dsimp [homCast]; rw [D.cat.comp_id, D.cat.id_comp]
        exact hstep (orbit_equiv_reach S s0 tw D X i) (orbit_equiv_reach S s0 tw D Y i) _ _ hfi
    }
    inv := {
      app := fun X => ⟨fun i => homCast (orbit_equiv_reach S s0 tw D X i).symm rfl
          (D.cat.id (X.1 i)), fun g i => by
        dsimp [Functor.id, Functor.comp]
        rw [homCast_actHom (C := D) g (orbit_equiv_reach S s0 tw D X i).symm rfl, D.act_id]
        exact homCast_homCast_id_l _ _ _ _ _⟩
      natural := fun {X Y} f => by
        apply Subtype.ext; funext i
        dsimp [EquivMapCat, Functor.id, Functor.comp]
        have hfi : homCast (orbit_equiv_reach S s0 tw D X i) (orbit_equiv_reach S s0 tw D Y i)
            (D.actHom (tw.reach i).1 (f.1 s0)) = f.1 i := by
          have h0 := f.2 (tw.reach i).1 s0
          have hfin : ∀ (j : Fin S.n) (_ : j = i)
              (e1 : D.actObj (tw.reach i).1 (X.1 s0) = X.1 j)
              (e2 : D.actObj (tw.reach i).1 (Y.1 s0) = Y.1 j)
              (e1' : D.actObj (tw.reach i).1 (X.1 s0) = X.1 i)
              (e2' : D.actObj (tw.reach i).1 (Y.1 s0) = Y.1 i),
              homCast e1 e2 (D.actHom (tw.reach i).1 (f.1 s0)) = f.1 j →
              homCast e1' e2' (D.actHom (tw.reach i).1 (f.1 s0)) = f.1 i := by
            rintro _ rfl _ _ _ _ heq; exact heq
          exact hfin _ (tw.reach i).2 _ _ _ _ h0
        have hstep : ∀ {A A' B B' : D.cat.Obj} (e1 : A = A') (e2 : B = B')
            (m1 : D.cat.Hom A B) (m2 : D.cat.Hom A' B'),
            homCast e1 e2 m1 = m2 →
            D.cat.comp m2 (homCast e1.symm rfl (D.cat.id A')) =
            D.cat.comp (homCast e2.symm rfl (D.cat.id B')) m1 := by
          rintro _ _ _ _ rfl rfl _ _ rfl; dsimp [homCast]; rw [D.cat.comp_id, D.cat.id_comp]
        exact hstep (orbit_equiv_reach S s0 tw D X i) (orbit_equiv_reach S s0 tw D Y i) _ _ hfi
    }
    inv_hom := fun X => by
      apply Subtype.ext; funext i; dsimp [EquivMapCat]
      have hgen : ∀ {A B : D.cat.Obj} (e : A = B),
          D.cat.comp (homCast e.symm rfl (D.cat.id B)) (homCast rfl e.symm (D.cat.id B)) = D.cat.id B := by
        rintro _ _ rfl; exact D.cat.id_comp _
      exact hgen (orbit_equiv_reach S s0 tw D X i)
    hom_inv := fun X => by
      apply Subtype.ext; funext i; dsimp [EquivMapCat, Functor.comp]
      have hgen : ∀ {A B : D.cat.Obj} (e : A = B),
          D.cat.comp (homCast rfl e.symm (D.cat.id B)) (homCast e.symm rfl (D.cat.id B)) = D.cat.id A := by
        rintro _ _ rfl; exact D.cat.id_comp _
      exact hgen (orbit_equiv_reach S s0 tw D X i)
  }
  counitIso := {
    hom := {
      app := fun Y => ⟨homCast (Y.2 (tw.reach s0).1 (tw.reach s0).2).symm rfl (D.cat.id Y.1),
        fun h _ => by
          dsimp [Functor.id, Functor.comp]
          rw [homCast_actHom (C := D) h (Y.2 (tw.reach s0).1 (tw.reach s0).2).symm rfl, D.act_id]
          exact homCast_homCast_id_l _ _ _ _ _⟩
      natural := fun {Y1 Y2} f => by
        apply Subtype.ext; dsimp [FixedCat, Functor.id, Functor.comp]
        have hf := f.2 (tw.reach s0).1 (tw.reach s0).2
        have hstep : ∀ {A B : D.cat.Obj} (e1 : A = Y1.1) (e2 : B = Y2.1)
            (m : D.cat.Hom A B),
            homCast e1 e2 m = f.1 →
            D.cat.comp f.1 (homCast e1.symm rfl (D.cat.id Y1.1)) =
            D.cat.comp (homCast e2.symm rfl (D.cat.id Y2.1)) m := by
          rintro _ _ rfl rfl _ rfl; rw [homCast_rfl, homCast_rfl, D.cat.comp_id, D.cat.id_comp]
        exact hstep (Y1.2 _ (tw.reach s0).2) (Y2.2 _ (tw.reach s0).2) _ hf
    }
    inv := {
      app := fun Y => ⟨homCast rfl (Y.2 (tw.reach s0).1 (tw.reach s0).2).symm (D.cat.id Y.1),
        fun h _ => by
          dsimp [Functor.id, Functor.comp]
          rw [homCast_actHom (C := D) h rfl (Y.2 (tw.reach s0).1 (tw.reach s0).2).symm, D.act_id]
          exact homCast_homCast_id_r _ _ _ _ _⟩
      natural := fun {Y1 Y2} f => by
        apply Subtype.ext; dsimp [FixedCat, Functor.id, Functor.comp]
        have hf := f.2 (tw.reach s0).1 (tw.reach s0).2
        have hstep : ∀ {A B : D.cat.Obj} (e1 : A = Y1.1) (e2 : B = Y2.1)
            (m : D.cat.Hom A B),
            homCast e1 e2 m = f.1 →
            D.cat.comp m (homCast rfl e1.symm (D.cat.id Y1.1)) =
            D.cat.comp (homCast rfl e2.symm (D.cat.id Y2.1)) f.1 := by
          rintro _ _ rfl rfl _ rfl; rw [homCast_rfl, homCast_rfl, D.cat.comp_id, D.cat.id_comp]
        exact hstep (Y1.2 _ (tw.reach s0).2) (Y2.2 _ (tw.reach s0).2) _ hf
    }
    inv_hom := fun Y => by
      apply Subtype.ext; dsimp [FixedCat, Functor.comp]
      have hgen : ∀ {A B : D.cat.Obj} (e : A = B),
          D.cat.comp (homCast rfl e.symm (D.cat.id B)) (homCast e.symm rfl (D.cat.id B)) = D.cat.id A := by
        rintro _ _ rfl; exact D.cat.id_comp _
      exact hgen (Y.2 (tw.reach s0).1 (tw.reach s0).2)
    hom_inv := fun Y => by
      apply Subtype.ext; dsimp [FixedCat, Functor.id]
      have hgen : ∀ {A B : D.cat.Obj} (e : A = B),
          D.cat.comp (homCast e.symm rfl (D.cat.id B)) (homCast rfl e.symm (D.cat.id B)) = D.cat.id B := by
        rintro _ _ rfl; exact D.cat.id_comp _
      exact hgen (Y.2 (tw.reach s0).1 (tw.reach s0).2)
  }

/-! ### Part 4: `Cat(EG, FinSetIso)^G ≃ FinGSetCat G` -/

private def pseudoFinToFinGSet (G : Grp) :
    CatEquiv (PseudoFixedCat G (trivialGCat G FinSetIso)) (FinGSetCat G) where
  toFun := {
    obj := fun X => {
      n := X.obj
      act := fun g i => (X.iso g).hom.toFun i
      act_one := fun i => congrFun (congrArg Bijection.toFun X.cocycle_one) i
      act_mul := fun g h i => by
        have hm := X.cocycle_mul g h
        dsimp [trivialGCat, FinSetIso, homCast] at hm
        exact congrFun (congrArg Bijection.toFun hm) i
    }
    map := fun {X Y} f => ⟨f.1, fun g i =>
      congrFun (congrArg Bijection.toFun (f.2 g)) i⟩
    map_id := fun _ => Subtype.ext rfl
    map_comp := fun _ _ => Subtype.ext rfl
  }
  invFun := {
    obj := fun X => {
      obj := X.n
      iso := fun g => {
        hom := {
          toFun := X.act g
          invFun := X.act (G.inv g)
          left_inv := fun i => by
            have h := X.act_mul (G.inv g) g i; rw [G.inv_mul] at h; exact h.symm.trans (X.act_one i)
          right_inv := fun i => by
            have h := X.act_mul g (G.inv g) i; rw [G.mul_inv] at h; exact h.symm.trans (X.act_one i)
        }
        inv := {
          toFun := X.act (G.inv g)
          invFun := X.act g
          left_inv := fun i => by
            have h := X.act_mul g (G.inv g) i; rw [G.mul_inv] at h; exact h.symm.trans (X.act_one i)
          right_inv := fun i => by
            have h := X.act_mul (G.inv g) g i; rw [G.inv_mul] at h; exact h.symm.trans (X.act_one i)
        }
        inv_hom := by
          dsimp [trivialGCat, FinSetIso]
          have h1 : ∀ a b : Bijection (Fin X.n) (Fin X.n),
              a.toFun = b.toFun → a.invFun = b.invFun → a = b := by
            rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
          apply h1
          · funext i; dsimp [id]
            have h := X.act_mul (G.inv g) g i; rw [G.inv_mul] at h; exact h.symm.trans (X.act_one i)
          · funext i; dsimp [id]
            have h := X.act_mul (G.inv g) g i; rw [G.inv_mul] at h; exact h.symm.trans (X.act_one i)
        hom_inv := by
          dsimp [trivialGCat, FinSetIso]
          have h1 : ∀ a b : Bijection (Fin X.n) (Fin X.n),
              a.toFun = b.toFun → a.invFun = b.invFun → a = b := by
            rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
          apply h1
          · funext i; dsimp [id]
            have h := X.act_mul g (G.inv g) i; rw [G.mul_inv] at h; exact h.symm.trans (X.act_one i)
          · funext i; dsimp [id]
            have h := X.act_mul g (G.inv g) i; rw [G.mul_inv] at h; exact h.symm.trans (X.act_one i)
      }
      cocycle_one := by
        dsimp [trivialGCat, FinSetIso, homCast]
        have h1 : ∀ a b : Bijection (Fin X.n) (Fin X.n),
            a.toFun = b.toFun → a.invFun = b.invFun → a = b := by
          rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
        apply h1 <;> (funext i; dsimp [id])
        · exact X.act_one i
        · rw [grp_inv_one, X.act_one]
      cocycle_mul := fun g h => by
        dsimp [trivialGCat, FinSetIso, homCast]
        have h1 : ∀ a b : Bijection (Fin X.n) (Fin X.n),
            a.toFun = b.toFun → a.invFun = b.invFun → a = b := by
          rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
        apply h1 <;> (funext i; dsimp [id])
        · exact X.act_mul g h i
        · rw [grp_inv_mul, X.act_mul]
    }
    map := fun {X Y} f => ⟨f.1, fun g => by
      dsimp [trivialGCat, FinSetIso]
      have h1 : ∀ a b : Bijection (Fin X.n) (Fin Y.n),
          a.toFun = b.toFun → a.invFun = b.invFun → a = b := by
        rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
      apply h1
      · funext i; exact f.2 g i
      · funext j
        have h := congrArg (fun u => f.1.invFun (Y.act (G.inv g) u)) (f.1.right_inv j)
        have h2 := f.2 g (X.act (G.inv g) (f.1.invFun j))
        rw [← X.act_mul, G.mul_inv, X.act_one, f.1.right_inv] at h2
        have h3 := congrArg (Y.act (G.inv g)) h2
        rw [← Y.act_mul, G.inv_mul, Y.act_one] at h3
        have h4 := congrArg f.1.invFun h3
        rw [f.1.left_inv] at h4
        exact h4.symm⟩
    map_id := fun _ => Subtype.ext rfl
    map_comp := fun _ _ => Subtype.ext rfl
  }
  unitIso := {
    hom := {
      app := fun X => ⟨FinSetIso.id X.obj, fun g => by
        dsimp [trivialGCat, FinSetIso, Functor.id, Functor.comp]
        have h1 : ∀ a b : Bijection (Fin X.obj) (Fin X.obj),
            a.toFun = b.toFun → a.invFun = b.invFun → a = b := by
          rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
        apply h1
        · funext i; rfl
        · funext i; dsimp [id]
          have hm := congrFun (congrArg Bijection.toFun (X.cocycle_mul (G.inv g) g))
            ((X.iso g).hom.invFun i)
          dsimp [trivialGCat, FinSetIso, homCast] at hm
          rw [G.inv_mul, (X.iso g).hom.right_inv] at hm
          have h1' := congrFun (congrArg Bijection.toFun X.cocycle_one) ((X.iso g).hom.invFun i)
          dsimp [trivialGCat, FinSetIso, homCast, id] at h1'
          rw [h1'] at hm
          exact hm⟩
      natural := fun _ => Subtype.ext rfl
    }
    inv := {
      app := fun X => ⟨FinSetIso.id X.obj, fun g => by
        dsimp [trivialGCat, FinSetIso, Functor.id, Functor.comp]
        have h1 : ∀ a b : Bijection (Fin X.obj) (Fin X.obj),
            a.toFun = b.toFun → a.invFun = b.invFun → a = b := by
          rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
        apply h1
        · funext i; rfl
        · funext i; dsimp [id]
          have hm := congrFun (congrArg Bijection.toFun (X.cocycle_mul (G.inv g) g))
            ((X.iso g).hom.invFun i)
          dsimp [trivialGCat, FinSetIso, homCast] at hm
          rw [G.inv_mul, (X.iso g).hom.right_inv] at hm
          have h1' := congrFun (congrArg Bijection.toFun X.cocycle_one) ((X.iso g).hom.invFun i)
          dsimp [trivialGCat, FinSetIso, homCast, id] at h1'
          rw [h1'] at hm
          exact hm.symm⟩
      natural := fun _ => Subtype.ext rfl
    }
    inv_hom := fun _ => Subtype.ext rfl
    hom_inv := fun _ => Subtype.ext rfl
  }
  counitIso := {
    hom := { app := fun X => (FinGSetCat G).id X, natural := fun _ => Subtype.ext rfl }
    inv := { app := fun X => (FinGSetCat G).id X, natural := fun _ => Subtype.ext rfl }
    inv_hom := fun _ => Subtype.ext rfl
    hom_inv := fun _ => Subtype.ext rfl
  }

private def part4_shimakawa_finset_equiv (G : Grp) :
    CatEquiv (FixedCat (ShimakawaCat G (trivialGCat G FinSetIso)) (allSubgroup G)) (FinGSetCat G) :=
  catEquiv_trans (part1_shimakawa_equiv G (trivialGCat G FinSetIso)) (pseudoFinToFinGSet G)

/-! ### Part 5: Universal Property of Grothendieck Group Completion `K_0(M)` -/

private theorem ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_neg (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add]

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.neg_add A.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_neg_add (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc (A.neg a), ← A.add_assoc (A.neg b) a b, A.add_comm (A.neg b) a,
        A.add_assoc a (A.neg b) b, A.neg_add, ab_add_zero, A.neg_add]
  have h2 := congrArg (fun z => A.add z (A.neg (A.add a b))) h
  rw [A.zero_add, A.add_assoc, ab_add_neg, ab_add_zero] at h2
  exact h2.symm

private theorem ab_hom_neg {A B : AbGrp} (g : AbGrpHom A B) (a : A.Carrier) :
    g.toFun (A.neg a) = B.neg (g.toFun a) := by
  have h : B.add (g.toFun (A.neg a)) (g.toFun a) = B.zero := by
    rw [← g.map_add, A.neg_add, g.map_zero]
  have h2 := congrArg (fun z => B.add z (B.neg (g.toFun a))) h
  rw [B.zero_add, B.add_assoc, ab_add_neg, ab_add_zero] at h2
  exact h2

private theorem ab_cancel_right (A : AbGrp) {a b c : A.Carrier}
    (h : A.add a c = A.add b c) : a = b := by
  have h2 := congrArg (fun z => A.add z (A.neg c)) h
  rw [A.add_assoc, A.add_assoc, ab_add_neg, ab_add_zero, ab_add_zero] at h2
  exact h2

private theorem part5_groth_univ (M : CommMon) (A : AbGrp) (f : MonHom M A.toCommMon) :
    ∃ g : AbGrpHom (GrothGrp M) A,
      (∀ x, g.toFun ((grothMap M).toFun x) = f.toFun x) ∧
      ∀ g' : AbGrpHom (GrothGrp M) A,
        (∀ x, g'.toFun ((grothMap M).toFun x) = f.toFun x) → g' = g := by
  let g : AbGrpHom (GrothGrp M) A := {
    toFun := Quot.lift (fun p => A.add (f.toFun p.1) (A.neg (f.toFun p.2)))
      (fun p q ⟨e, he⟩ => by
        have h1 := congrArg f.toFun he
        rw [f.map_add, f.map_add, f.map_add, f.map_add] at h1
        dsimp [AbGrp.toCommMon] at h1
        have h2 := ab_cancel_right A h1
        have h3 := congrArg (fun z => A.add z (A.add (A.neg (f.toFun p.2)) (A.neg (f.toFun q.2)))) h2
        have hcan : ∀ x y z w : A.Carrier,
            A.add (A.add x y) (A.add (A.neg z) (A.neg y)) = A.add x (A.neg z) := by
          intro x y z _
          rw [A.add_assoc x, A.add_comm (A.neg z) (A.neg y), ← A.add_assoc y, ab_add_neg, A.zero_add]
        have hcan2 : ∀ x y z : A.Carrier,
            A.add (A.add x y) (A.add (A.neg y) (A.neg z)) = A.add x (A.neg z) := by
          intro x y z
          rw [A.add_assoc x, ← A.add_assoc y, ab_add_neg, A.zero_add]
        have hl := hcan (f.toFun p.1) (f.toFun q.2) (f.toFun p.2) (f.toFun q.2)
        have hr := hcan2 (f.toFun q.1) (f.toFun p.2) (f.toFun q.2)
        rw [hl, hr] at h3
        exact h3)
    map_zero := by
      dsimp [GrothGrp]
      rw [f.map_zero]; dsimp [AbGrp.toCommMon]; rw [ab_neg_zero, A.zero_add]
    map_add := fun a b => by
      induction a using Quot.ind with | _ p =>
      induction b using Quot.ind with | _ q =>
      dsimp [GrothGrp, quotLift2]
      rw [f.map_add, f.map_add]; dsimp [AbGrp.toCommMon]; rw [ab_neg_add]
      have hrearr : ∀ a1 a2 b1 b2 : A.Carrier,
          A.add (A.add a1 a2) (A.add b1 b2) = A.add (A.add a1 b1) (A.add a2 b2) := by
        intro a1 a2 b1 b2
        rw [A.add_assoc a1, ← A.add_assoc a2 b1 b2, A.add_comm a2 b1, A.add_assoc b1 a2 b2, ← A.add_assoc a1]
      exact hrearr (f.toFun p.1) (f.toFun q.1) (A.neg (f.toFun p.2)) (A.neg (f.toFun q.2))
  }
  refine ⟨g, fun x => ?_, fun g' hg' => ?_⟩
  · dsimp [g, grothMap]
    rw [f.map_zero]; dsimp [AbGrp.toCommMon]; rw [ab_neg_zero, ab_add_zero]
  · cases g' with | mk tf mz ma =>
    dsimp at hg'
    congr
    funext a
    induction a using Quot.ind with | _ p =>
    have hsplit : Quot.mk (GrothRel M) p =
        (GrothGrp M).add ((grothMap M).toFun p.1) ((GrothGrp M).neg ((grothMap M).toFun p.2)) := by
      dsimp [GrothGrp, grothMap, quotLift2]
      rw [M.zero_add, M.add_comm p.1 M.zero, M.zero_add]
    have hma := ma ((grothMap M).toFun p.1) ((GrothGrp M).neg ((grothMap M).toFun p.2))
    have hneg := ab_hom_neg (⟨tf, mz, ma⟩ : AbGrpHom (GrothGrp M) A) ((grothMap M).toFun p.2)
    dsimp at hneg
    have hlhs : tf (Quot.mk (GrothRel M) p) = A.add (f.toFun p.1) (A.neg (f.toFun p.2)) := by
      rw [hsplit, hma, hneg, hg' p.1, hg' p.2]
    exact hlhs

/-! ### Part 6: Concrete Burnside Ring `A(C_2) ≅ Z x Z` vs Naive `K_0(FinSetIso^{C_2}) ≅ Z` -/

private theorem c2_involution (X : FinGSet c2Grp) (i : Fin X.n) :
    X.act true (X.act true i) = i := by
  have h := X.act_mul true true i
  exact h.symm.trans (X.act_one i)

private def countPred {n : Nat} (P : Fin n → Bool) : Nat :=
  (List.finRange n).countP P

private def fixedCount (X : FinGSet c2Grp) : Nat :=
  countPred (fun i : Fin X.n => decide (X.act true i = i))

private def freeCount (X : FinGSet c2Grp) : Nat :=
  countPred (fun i : Fin X.n => decide (i.val < (X.act true i).val))

private def lowerCount (X : FinGSet c2Grp) : Nat :=
  countPred (fun i : Fin X.n => decide ((X.act true i).val < i.val))

private theorem list_countP_filter_len {α : Type 0} (l : List α) (P : α → Bool) :
    l.countP P = (l.filter P).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : P x <;> simp [List.filter, h, ih]

private theorem list_filter_true {α : Type 0} (l : List α) :
    l.filter (fun _ => true) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.filter, ih]

private theorem countP_bij {a b : Nat} (e : Bijection (Fin a) (Fin b))
    (P : Fin a → Bool) (Q : Fin b → Bool) (hPQ : ∀ i, P i = Q (e.toFun i)) :
    countPred P = countPred Q := by
  have hnodup : ∀ {α : Type 0} (l : List α), l.Nodup → ∀ (p : α → Bool), (l.filter p).Nodup := by
    intro α l hl p
    induction l with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      cases hp : p x
      · simp [List.filter, hp]; exact ih hl.2
      · simp only [List.filter, hp, List.nodup_cons]
        exact ⟨fun hmem => hl.1 (List.mem_filter.mp hmem).1, ih hl.2⟩
  have hle : ∀ {α β : Type 0} (l1 : List α) (l2 : List β) (f : α → β),
      l1.Nodup → (∀ x y, f x = f y → x = y) → (∀ x ∈ l1, f x ∈ l2) → l1.length ≤ l2.length := by
    intro α β l1 l2 f hnd hinj hsub
    induction l1 generalizing l2 with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      have hx : f x ∈ l2 := hsub x (List.mem_cons_self ..)
      have hsplit : ∃ l2a l2b, l2 = l2a ++ f x :: l2b := List.append_of_mem hx
      obtain ⟨l2a, l2b, rfl⟩ := hsplit
      have hxs : ∀ y ∈ xs, f y ∈ l2a ++ l2b := by
        intro y hy
        have hmem := hsub y (List.mem_cons_of_mem x hy)
        rw [List.mem_append, List.mem_cons] at hmem
        rw [List.mem_append]
        rcases hmem with h1 | h2 | h3
        · exact Or.inl h1
        · exact absurd (hinj y x h2) (fun heq => hnd.1 (heq ▸ hy))
        · exact Or.inr h3
      have hlen := ih (l2a ++ l2b) hnd.2 hxs
      simp only [List.length_cons, List.length_append] at hlen ⊢
      omega
  dsimp [countPred]
  rw [list_countP_filter_len, list_countP_filter_len]
  apply Nat.le_antisymm
  · refine hle _ _ e.toFun (hnodup _ (List.nodup_finRange a) P)
      (fun x y h => by have := congrArg e.invFun h; rw [e.left_inv, e.left_inv] at this; exact this) ?_
    intro x hx
    rw [List.mem_filter] at hx ⊢
    exact ⟨List.mem_finRange _, by rw [← hPQ x]; exact hx.2⟩
  · refine hle _ _ e.invFun (hnodup _ (List.nodup_finRange b) Q)
      (fun x y h => by have := congrArg e.toFun h; rw [e.right_inv, e.right_inv] at this; exact this) ?_
    intro y hy
    rw [List.mem_filter] at hy ⊢
    exact ⟨List.mem_finRange _, by rw [hPQ (e.invFun y), e.right_inv]; exact hy.2⟩

private theorem c2_card_decomp (X : FinGSet c2Grp) :
    X.n = fixedCount X + 2 * freeCount X := by
  have hpart : ∀ (l : List (Fin X.n)),
      l.length =
        l.countP (fun i => decide (X.act true i = i)) +
        l.countP (fun i => decide (i.val < (X.act true i).val)) +
        l.countP (fun i => decide ((X.act true i).val < i.val)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.length_cons, List.countP_cons]
      have htri : (X.act true x).val < x.val ∨ (X.act true x).val = x.val ∨ x.val < (X.act true x).val := by omega
      rcases htri with hlt | heq | hgt
      · have h1 : decide (X.act true x = x) = false := decide_eq_false (fun h => by have := congrArg Fin.val h; omega)
        have h2 : decide (x.val < (X.act true x).val) = false := decide_eq_false (by omega)
        have h3 : decide ((X.act true x).val < x.val) = true := decide_eq_true hlt
        simp [h1, h2, h3]; omega
      · have h1 : decide (X.act true x = x) = true := decide_eq_true (Fin.ext heq)
        have h2 : decide (x.val < (X.act true x).val) = false := decide_eq_false (by omega)
        have h3 : decide ((X.act true x).val < x.val) = false := decide_eq_false (by omega)
        simp [h1, h2, h3]; omega
      · have h1 : decide (X.act true x = x) = false := decide_eq_false (fun h => by have := congrArg Fin.val h; omega)
        have h2 : decide (x.val < (X.act true x).val) = true := decide_eq_true hgt
        have h3 : decide ((X.act true x).val < x.val) = false := decide_eq_false (by omega)
        simp [h1, h2, h3]; omega
  have htot := hpart (List.finRange X.n)
  rw [List.length_finRange] at htot
  have hfree_eq : freeCount X = lowerCount X := by
    refine countP_bij ⟨X.act true, X.act true, c2_involution X, c2_involution X⟩ _ _ ?_
    intro i
    rw [c2_involution X i]
  dsimp [fixedCount, freeCount, lowerCount, countPred] at hfree_eq ⊢
  omega

private theorem fixedCount_iso {X Y : FinGSet c2Grp} (iso : CatIso (FinGSetCat c2Grp) X Y) :
    fixedCount X = fixedCount Y := by
  refine countP_bij iso.hom.1 _ _ fun i => ?_
  by_cases h : X.act true i = i
  · have hy : Y.act true (iso.hom.1.toFun i) = iso.hom.1.toFun i := by
      rw [← iso.hom.2 true i, h]
    simp [h, hy]
  · have hy : Y.act true (iso.hom.1.toFun i) ≠ iso.hom.1.toFun i := by
      intro heq
      rw [← iso.hom.2 true i] at heq
      have h2 := congrArg iso.hom.1.invFun heq
      rw [iso.hom.1.left_inv, iso.hom.1.left_inv] at h2
      exact h h2
    simp [h, hy]

private theorem freeCount_iso {X Y : FinGSet c2Grp} (iso : CatIso (FinGSetCat c2Grp) X Y) :
    freeCount X = freeCount Y := by
  have hlen : X.n = Y.n := by
    have h1 := countP_bij iso.hom.1 (fun _ => true) (fun _ => true) (fun _ => rfl)
    dsimp [countPred] at h1
    rw [list_countP_filter_len, list_countP_filter_len, list_filter_true, list_filter_true,
        List.length_finRange, List.length_finRange] at h1
    exact h1
  have hfx := fixedCount_iso iso
  have hx := c2_card_decomp X
  have hy := c2_card_decomp Y
  omega

private def canonC2Set (f p : Nat) : FinGSet c2Grp where
  n := f + 2 * p
  act := fun g i =>
    match g with
    | true =>
      if h : i.val < f then i
      else if h2 : (i.val - f) % 2 = 0 then ⟨i.val + 1, by omega⟩
      else ⟨i.val - 1, by omega⟩
    | false => i
  act_one := fun _ => rfl
  act_mul := fun g h i => by
    cases g <;> cases h
    · rfl
    · rfl
    · rfl
    · apply Fin.ext
      dsimp [c2Grp, xor]
      by_cases hf : i.val < f
      · simp [hf]
      · by_cases hp : (i.val - f) % 2 = 0
        · have h1 : ¬ (i.val + 1 < f) := by omega
          have h2 : ¬ ((i.val + 1 - f) % 2 = 0) := by omega
          simp [hf, hp, h1, h2]
        · have h1 : ¬ (i.val - 1 < f) := by omega
          have h2 : (i.val - 1 - f) % 2 = 0 := by omega
          simp [hf, hp, h1, h2]; omega

private def finFindIdx {α : Type 0} [DecidableEq α] (l : List α) (x : α) (hx : x ∈ l) :
    { k : Nat // ∃ hk : k < l.length, l[k]'hk = x } :=
  match l with
  | [] => absurd hx (List.not_mem_nil)
  | y :: ys =>
    if h : x = y then
      ⟨0, ⟨Nat.zero_lt_succ _, by simp [h]⟩⟩
    else
      let r := finFindIdx ys x (by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl h
        · exact hmem)
      ⟨r.1 + 1, ⟨Nat.succ_lt_succ r.2.1, r.2.2⟩⟩

private theorem finFindIdx_getElem {α : Type 0} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (k : Nat) (hk : k < l.length) :
    (finFindIdx l (l[k]'hk) (List.getElem_mem hk)).1 = k := by
  induction l generalizing k with
  | nil => exact absurd hk (Nat.not_lt_zero k)
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    cases k with
    | zero => simp [finFindIdx]
    | succ k' =>
      have hne : (y :: ys)[k' + 1]'hk ≠ y := by
        intro heq
        have hmem : ys[k']'(Nat.lt_of_succ_lt_succ hk) ∈ ys := List.getElem_mem _
        exact hnd.1 (heq ▸ hmem)
      simp only [finFindIdx, hne, dite_false]
      exact congrArg Nat.succ (ih hnd.2 k' (Nat.lt_of_succ_lt_succ hk))

private def c2CanonIso (X : FinGSet c2Grp) :
    CatIso (FinGSetCat c2Grp) X (canonC2Set (fixedCount X) (freeCount X)) := by
  let Lf := (List.finRange X.n).filter (fun i => decide (X.act true i = i))
  let Lp := (List.finRange X.n).filter (fun i => decide (i.val < (X.act true i).val))
  have hLf_len : Lf.length = fixedCount X := by
    dsimp [Lf, fixedCount, countPred]; rw [list_countP_filter_len]
  have hLp_len : Lp.length = freeCount X := by
    dsimp [Lp, freeCount, countPred]; rw [list_countP_filter_len]
  have hnd : ∀ (l : List (Fin X.n)) (p : Fin X.n → Bool), l.Nodup → (l.filter p).Nodup := by
    intro l p hl
    induction l with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      cases hp : p x
      · simp [List.filter, hp]; exact ih hl.2
      · simp only [List.filter, hp, List.nodup_cons]
        exact ⟨fun hm => hl.1 (List.mem_filter.mp hm).1, ih hl.2⟩
  have hLf_nd : Lf.Nodup := hnd _ _ (List.nodup_finRange X.n)
  have hLp_nd : Lp.Nodup := hnd _ _ (List.nodup_finRange X.n)
  have hLf_fix : ∀ k (hk : k < Lf.length), X.act true (Lf[k]'hk) = Lf[k]'hk := fun k hk => by
    have hm := List.mem_filter.mp (List.getElem_mem hk)
    exact of_decide_eq_true hm.2
  have hLp_lt : ∀ k (hk : k < Lp.length), (Lp[k]'hk).val < (X.act true (Lp[k]'hk)).val := fun k hk => by
    have hm := List.mem_filter.mp (List.getElem_mem hk)
    exact of_decide_eq_true hm.2
  have hcn : (canonC2Set (fixedCount X) (freeCount X)).n = fixedCount X + 2 * freeCount X := rfl
  let fwd : Fin X.n → Fin (canonC2Set (fixedCount X) (freeCount X)).n := fun i =>
    if h1 : X.act true i = i then
      let r := finFindIdx Lf i (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h1⟩)
      ⟨r.1, by have := r.2.1; omega⟩
    else if h2 : i.val < (X.act true i).val then
      let r := finFindIdx Lp i (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h2⟩)
      ⟨fixedCount X + 2 * r.1, by have := r.2.1; omega⟩
    else
      have h3 : (X.act true i).val < i.val := by
        have hne : (X.act true i).val ≠ i.val := fun hv => h1 (Fin.ext hv)
        omega
      let r := finFindIdx Lp (X.act true i) (List.mem_filter.mpr ⟨List.mem_finRange _,
        decide_eq_true (by rw [c2_involution X i]; exact h3)⟩)
      ⟨fixedCount X + 2 * r.1 + 1, by have := r.2.1; omega⟩
  let bwd : Fin (canonC2Set (fixedCount X) (freeCount X)).n → Fin X.n := fun j =>
    if h1 : j.val < fixedCount X then
      Lf[j.val]'(by omega)
    else if (j.val - fixedCount X) % 2 = 0 then
      Lp[(j.val - fixedCount X) / 2]'(by have := j.isLt; omega)
    else
      X.act true (Lp[(j.val - fixedCount X) / 2]'(by have := j.isLt; omega))
  have hli : ∀ i, bwd (fwd i) = i := fun i => by
    by_cases h1 : X.act true i = i
    · let r := finFindIdx Lf i (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h1⟩)
      have hfi : fwd i = ⟨r.1, by have := r.2.1; omega⟩ := by dsimp [fwd]; rw [dif_pos h1]
      rw [hfi]; dsimp [bwd]
      have hr : r.1 < fixedCount X := by have := r.2.1; omega
      rw [dif_pos hr]
      exact r.2.2
    · by_cases h2 : i.val < (X.act true i).val
      · let r := finFindIdx Lp i (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h2⟩)
        have hfi : fwd i = ⟨fixedCount X + 2 * r.1, by have := r.2.1; omega⟩ := by
          dsimp [fwd]; rw [dif_neg h1, dif_pos h2]
        rw [hfi]; dsimp [bwd]
        have hlt : ¬ (fixedCount X + 2 * r.1 < fixedCount X) := by omega
        have hmod : (fixedCount X + 2 * r.1 - fixedCount X) % 2 = 0 := by omega
        rw [dif_neg hlt, if_pos hmod]
        have hdiv : (fixedCount X + 2 * r.1 - fixedCount X) / 2 = r.1 := by omega
        simp only [hdiv]
        exact r.2.2
      · have h3 : (X.act true i).val < i.val := by
          have hne : (X.act true i).val ≠ i.val := fun hv => h1 (Fin.ext hv)
          omega
        let r := finFindIdx Lp (X.act true i) (List.mem_filter.mpr ⟨List.mem_finRange _,
          decide_eq_true (by rw [c2_involution X i]; exact h3)⟩)
        have hfi : fwd i = ⟨fixedCount X + 2 * r.1 + 1, by have := r.2.1; omega⟩ := by
          dsimp [fwd]; rw [dif_neg h1, dif_neg h2]
        rw [hfi]; dsimp [bwd]
        have hlt : ¬ (fixedCount X + 2 * r.1 + 1 < fixedCount X) := by omega
        have hmod : ¬ ((fixedCount X + 2 * r.1 + 1 - fixedCount X) % 2 = 0) := by omega
        rw [dif_neg hlt, if_neg hmod]
        have hdiv : (fixedCount X + 2 * r.1 + 1 - fixedCount X) / 2 = r.1 := by omega
        simp only [hdiv]
        rw [r.2.2, c2_involution X i]
  have hri : ∀ j, fwd (bwd j) = j := fun j => by
    have hjlt : j.val < fixedCount X + 2 * freeCount X := by have := j.isLt; omega
    by_cases h1 : j.val < fixedCount X
    · have hbj : bwd j = Lf[j.val]'(by omega) := by dsimp [bwd]; rw [dif_pos h1]
      rw [hbj]; dsimp [fwd]
      have hfix := hLf_fix j.val (by omega)
      rw [dif_pos hfix]
      apply Fin.ext
      exact finFindIdx_getElem Lf hLf_nd j.val (by omega)
    · by_cases h2 : (j.val - fixedCount X) % 2 = 0
      · have hbj : bwd j = Lp[(j.val - fixedCount X) / 2]'(by omega) := by
          dsimp [bwd]; rw [dif_neg h1, if_pos h2]
        rw [hbj]; dsimp [fwd]
        have hlt := hLp_lt ((j.val - fixedCount X) / 2) (by omega)
        have hne : X.act true (Lp[(j.val - fixedCount X) / 2]'(by omega)) ≠
            Lp[(j.val - fixedCount X) / 2]'(by omega) := fun heq => by
          have := congrArg Fin.val heq; omega
        rw [dif_neg hne, dif_pos hlt]
        apply Fin.ext; dsimp
        have hidx := finFindIdx_getElem Lp hLp_nd ((j.val - fixedCount X) / 2) (by omega)
        rw [hidx]; omega
      · have hbj : bwd j = X.act true (Lp[(j.val - fixedCount X) / 2]'(by omega)) := by
          dsimp [bwd]; rw [dif_neg h1, if_neg h2]
        rw [hbj]; dsimp [fwd]
        have hlt := hLp_lt ((j.val - fixedCount X) / 2) (by omega)
        have hinv := c2_involution X (Lp[(j.val - fixedCount X) / 2]'(by omega))
        have hne : X.act true (X.act true (Lp[(j.val - fixedCount X) / 2]'(by omega))) ≠
            X.act true (Lp[(j.val - fixedCount X) / 2]'(by omega)) := by
          rw [hinv]; intro heq; have := congrArg Fin.val heq; omega
        have hnlt : ¬ ((X.act true (Lp[(j.val - fixedCount X) / 2]'(by omega))).val <
            (X.act true (X.act true (Lp[(j.val - fixedCount X) / 2]'(by omega)))).val) := by
          rw [hinv]; omega
        rw [dif_neg hne, dif_neg hnlt]
        apply Fin.ext; dsimp
        have hidx : ∀ (hmem : X.act true (X.act true (Lp[(j.val - fixedCount X) / 2]'(by omega))) ∈ Lp),
            (finFindIdx Lp (X.act true (X.act true (Lp[(j.val - fixedCount X) / 2]'(by omega)))) hmem).1 =
            (j.val - fixedCount X) / 2 := fun hmem => by
          have hgen : ∀ (x : Fin X.n) (_ : x = Lp[(j.val - fixedCount X) / 2]'(by omega))
              (hm : x ∈ Lp), (finFindIdx Lp x hm).1 = (j.val - fixedCount X) / 2 := by
            rintro _ rfl _; exact finFindIdx_getElem Lp hLp_nd ((j.val - fixedCount X) / 2) (by omega)
          exact hgen _ hinv hmem
        rw [hidx]; omega
  have hequiv : ∀ g i, fwd (X.act g i) = (canonC2Set (fixedCount X) (freeCount X)).act g (fwd i) := by
    intro g i
    cases g
    · exact congrArg fwd (X.act_one i)
    · by_cases h1 : X.act true i = i
      · let r := finFindIdx Lf i (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h1⟩)
        have hfi : fwd i = ⟨r.1, by have := r.2.1; omega⟩ := by dsimp [fwd]; rw [dif_pos h1]
        rw [h1, hfi]; dsimp [canonC2Set]
        have hr : r.1 < fixedCount X := by have := r.2.1; omega
        rw [dif_pos hr]
      · have h1' : X.act true (X.act true i) ≠ X.act true i := by
          rw [c2_involution X i]; exact fun h => h1 h.symm
        by_cases h2 : i.val < (X.act true i).val
        · have h2' : ¬ ((X.act true i).val < (X.act true (X.act true i)).val) := by
            rw [c2_involution X i]; omega
          let r := finFindIdx Lp i (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h2⟩)
          have hfi : fwd i = ⟨fixedCount X + 2 * r.1, by have := r.2.1; omega⟩ := by
            dsimp [fwd]; rw [dif_neg h1, dif_pos h2]
          rw [hfi]; dsimp [fwd, canonC2Set]
          rw [dif_neg h1', dif_neg h2']
          have hlt : ¬ (fixedCount X + 2 * r.1 < fixedCount X) := by omega
          have hmod : (fixedCount X + 2 * r.1 - fixedCount X) % 2 = 0 := by omega
          rw [dif_neg hlt, dif_pos hmod]
          apply Fin.ext; dsimp
          have hgen : ∀ (x : Fin X.n) (_ : x = i) (hm1 : x ∈ Lp) (hm2 : i ∈ Lp),
              (finFindIdx Lp x hm1).1 = (finFindIdx Lp i hm2).1 := by
            rintro _ rfl _ _; rfl
          rw [hgen _ (c2_involution X i)]
        · have h3 : (X.act true i).val < i.val := by
            have hne : (X.act true i).val ≠ i.val := fun hv => h1 (Fin.ext hv)
            omega
          have h2' : (X.act true i).val < (X.act true (X.act true i)).val := by
            rw [c2_involution X i]; exact h3
          let r := finFindIdx Lp (X.act true i) (List.mem_filter.mpr ⟨List.mem_finRange _,
            decide_eq_true (by rw [c2_involution X i]; exact h3)⟩)
          have hfi : fwd i = ⟨fixedCount X + 2 * r.1 + 1, by have := r.2.1; omega⟩ := by
            dsimp [fwd]; rw [dif_neg h1, dif_neg h2]
          rw [hfi]; dsimp [fwd, canonC2Set]
          rw [dif_neg h1', dif_pos h2']
          have hlt : ¬ (fixedCount X + 2 * r.1 + 1 < fixedCount X) := by omega
          have hmod : ¬ ((fixedCount X + 2 * r.1 + 1 - fixedCount X) % 2 = 0) := by omega
          rw [dif_neg hlt, dif_neg hmod]
  have hequiv_inv : ∀ g j, bwd ((canonC2Set (fixedCount X) (freeCount X)).act g j) = X.act g (bwd j) := by
    intro g j
    have h := congrArg bwd (hequiv g (bwd j))
    rw [hli, hri] at h
    exact h.symm
  exact {
    hom := ⟨⟨fwd, bwd, hli, hri⟩, hequiv⟩
    inv := ⟨⟨bwd, fwd, hri, hli⟩, hequiv_inv⟩
    inv_hom := by
      apply Subtype.ext
      have h1 : ∀ a b : Bijection (Fin X.n) (Fin X.n),
          a.toFun = b.toFun → a.invFun = b.invFun → a = b := by
        rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
      apply h1 <;> (funext i; exact hli i)
    hom_inv := by
      apply Subtype.ext
      have h1 : ∀ a b : Bijection (Fin (canonC2Set (fixedCount X) (freeCount X)).n) (Fin (canonC2Set (fixedCount X) (freeCount X)).n),
          a.toFun = b.toFun → a.invFun = b.invFun → a = b := by
        rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
      apply h1 <;> (funext j; exact hri j)
  }

private theorem fixedCount_sum (X Y : FinGSet c2Grp) :
    fixedCount (finGSetSum X Y) = fixedCount X + fixedCount Y := by
  have hsum : ∀ (a b : Nat) (P : Fin (a + b) → Bool),
      countPred P =
        countPred (fun i : Fin a => P ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) +
        countPred (fun j : Fin b => P ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
    intro a b P
    dsimp [countPred]
    have hsplit : List.finRange (a + b) =
        (List.finRange a).map (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) ++
        (List.finRange b).map (fun j => ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        apply Fin.ext
        by_cases hk : k < a
        · rw [List.getElem_append_left (by simp; exact hk)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp; omega
    rw [hsplit, List.countP_append, List.countP_map, List.countP_map]
    rfl
  let actS : Fin (X.n + Y.n) → Fin (X.n + Y.n) := (finGSetSum X Y).act true
  have h0 := hsum X.n Y.n (fun i : Fin (X.n + Y.n) => decide (actS i = i))
  change countPred (fun i : Fin (X.n + Y.n) => decide (actS i = i)) =
    countPred (fun i : Fin X.n => decide (X.act true i = i)) +
    countPred (fun j : Fin Y.n => decide (Y.act true j = j))
  rw [h0]
  congr 1
  · congr 1; funext i
    have hact : actS ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ =
        ⟨(X.act true i).val, Nat.lt_of_lt_of_le (X.act true i).isLt (Nat.le_add_right _ _)⟩ := by
      dsimp [actS, finGSetSum]; rw [dif_pos i.isLt]
    by_cases h : X.act true i = i
    · have h1 : actS ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ =
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ := by
        rw [hact]; exact Fin.ext (congrArg (Fin.val (n := X.n)) h)
      simp [h, h1]
    · have h1 : actS ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ ≠
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ := by
        rw [hact]; intro heq; exact h (Fin.ext (congrArg (Fin.val (n := X.n + Y.n)) heq))
      simp [h, h1]
  · congr 1; funext j
    have hact : actS ⟨X.n + j.val, Nat.add_lt_add_left j.isLt X.n⟩ =
        ⟨X.n + (Y.act true j).val, Nat.add_lt_add_left (Y.act true j).isLt X.n⟩ := by
      apply Fin.ext
      dsimp [actS, finGSetSum]
      have hj : ¬ (X.n + j.val < X.n) := by omega
      rw [dif_neg hj]; dsimp
      have hsub : (⟨X.n + j.val - X.n, by omega⟩ : Fin Y.n) = j := Fin.ext (by dsimp; omega)
      exact congrArg (fun v : Fin Y.n => X.n + (Y.act true v).val) hsub
    by_cases h : Y.act true j = j
    · have h1 : actS ⟨X.n + j.val, Nat.add_lt_add_left j.isLt X.n⟩ =
          ⟨X.n + j.val, Nat.add_lt_add_left j.isLt X.n⟩ := by
        rw [hact]; exact Fin.ext (congrArg (fun v : Fin Y.n => X.n + v.val) h)
      simp [h, h1]
    · have h1 : actS ⟨X.n + j.val, Nat.add_lt_add_left j.isLt X.n⟩ ≠
          ⟨X.n + j.val, Nat.add_lt_add_left j.isLt X.n⟩ := by
        rw [hact]; intro heq
        have hv := congrArg (Fin.val (n := X.n + Y.n)) heq
        dsimp at hv
        exact h (Fin.ext (by omega))
      simp [h, h1]

private theorem freeCount_sum (X Y : FinGSet c2Grp) :
    freeCount (finGSetSum X Y) = freeCount X + freeCount Y := by
  have h1 := c2_card_decomp (finGSetSum X Y)
  have hn : (finGSetSum X Y).n = X.n + Y.n := rfl
  rw [hn] at h1
  have h2 := c2_card_decomp X
  have h3 := c2_card_decomp Y
  have hfx := fixedCount_sum X Y
  omega

private theorem fixedCount_canon (f p : Nat) : fixedCount (canonC2Set f p) = f := by
  dsimp [fixedCount, countPred, canonC2Set]
  rw [list_countP_filter_len]
  have hfilt : (List.finRange (f + 2 * p)).filter (fun i =>
      decide ((if h : i.val < f then i
        else if h2 : (i.val - f) % 2 = 0 then ⟨i.val + 1, by omega⟩
        else ⟨i.val - 1, by omega⟩) = i)) =
      (List.finRange f).map (fun i => ⟨i.val, by omega⟩) := by
    have hsplit : List.finRange (f + 2 * p) =
        (List.finRange f).map (fun i => ⟨i.val, by omega⟩) ++
        (List.finRange (2 * p)).map (fun j => ⟨f + j.val, by omega⟩) := by
      apply List.ext_getElem
      · simp
      · intro k h1 h2; apply Fin.ext
        by_cases hk : k < f
        · rw [List.getElem_append_left (by simp; exact hk)]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    rw [hsplit, List.filter_append]
    have hleft : ((List.finRange f).map (fun i => (⟨i.val, by omega⟩ : Fin (f + 2 * p)))).filter
        (fun i => decide ((if h : i.val < f then i
          else if h2 : (i.val - f) % 2 = 0 then ⟨i.val + 1, by omega⟩
          else ⟨i.val - 1, by omega⟩) = i)) =
        (List.finRange f).map (fun i => ⟨i.val, by omega⟩) := by
      rw [List.filter_eq_self]
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      simp [i.isLt]
    have hright : ((List.finRange (2 * p)).map (fun j => (⟨f + j.val, by omega⟩ : Fin (f + 2 * p)))).filter
        (fun i => decide ((if h : i.val < f then i
          else if h2 : (i.val - f) % 2 = 0 then ⟨i.val + 1, by omega⟩
          else ⟨i.val - 1, by omega⟩) = i)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      have hnf : ¬ (f + j.val < f) := by omega
      by_cases hp : (f + j.val - f) % 2 = 0
      · simp only [hnf, dite_false, hp, dite_true, decide_eq_true_eq]
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      · simp only [hnf, dite_false, hp, dite_false, decide_eq_true_eq]
        intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [hleft, hright, List.append_nil]
  rw [hfilt, List.length_map, List.length_finRange]

private theorem freeCount_canon (f p : Nat) : freeCount (canonC2Set f p) = p := by
  have h1 := c2_card_decomp (canonC2Set f p)
  have hn : (canonC2Set f p).n = f + 2 * p := rfl
  rw [hn] at h1
  have h2 := fixedCount_canon f p
  omega

private def burnside_c2_iso : AbGrpIso (GrothGrp (burnsideMon c2Grp)) intProdAbGrp := by
  let fMon : MonHom (burnsideMon c2Grp) intProdAbGrp.toCommMon := {
    toFun := Quot.lift (fun X => (Int.ofNat (fixedCount X), Int.ofNat (freeCount X)))
      (fun _ _ ⟨iso⟩ => Prod.ext (congrArg Int.ofNat (fixedCount_iso iso))
        (congrArg Int.ofNat (freeCount_iso iso)))
    map_zero := by
      dsimp [burnsideMon, finGSetEmpty, fixedCount, freeCount, countPred, intProdAbGrp, AbGrp.toCommMon]
      rfl
    map_add := fun a b => by
      induction a using Quot.ind with | _ X =>
      induction b using Quot.ind with | _ Y =>
      dsimp [burnsideMon, quotLift2, intProdAbGrp, AbGrp.toCommMon]
      have hfx := fixedCount_sum X Y
      have hfr := freeCount_sum X Y
      rw [hfx, hfr]
      apply Prod.ext <;> omega
  }
  let hom : AbGrpHom (GrothGrp (burnsideMon c2Grp)) intProdAbGrp := {
    toFun := Quot.lift (fun p => intProdAbGrp.add (fMon.toFun p.1) (intProdAbGrp.neg (fMon.toFun p.2)))
      (fun p q ⟨e, he⟩ => by
        have h1 := congrArg fMon.toFun he
        rw [fMon.map_add, fMon.map_add, fMon.map_add, fMon.map_add] at h1
        have h2 := ab_cancel_right intProdAbGrp h1
        dsimp [intProdAbGrp, AbGrp.toCommMon] at h2 ⊢
        have hx := congrArg Prod.fst h2
        have hy := congrArg Prod.snd h2
        apply Prod.ext <;> omega)
    map_zero := by
      dsimp [GrothGrp, intProdAbGrp]; rw [fMon.map_zero]; rfl
    map_add := fun a b => by
      induction a using Quot.ind with | _ p =>
      induction b using Quot.ind with | _ q =>
      dsimp [GrothGrp, quotLift2, intProdAbGrp]
      rw [fMon.map_add, fMon.map_add]
      dsimp [AbGrp.toCommMon, intProdAbGrp]
      apply Prod.ext <;> omega
  }
  let invElem : Int × Int → (GrothGrp (burnsideMon c2Grp)).Carrier := fun z =>
    let pf := match z.1 with | Int.ofNat k => (k, 0) | Int.negSucc k => (0, k + 1)
    let pp := match z.2 with | Int.ofNat k => (k, 0) | Int.negSucc k => (0, k + 1)
    Quot.mk (GrothRel (burnsideMon c2Grp))
      (Quot.mk _ (canonC2Set pf.1 pp.1), Quot.mk _ (canonC2Set pf.2 pp.2))
  have hcanon_eq : ∀ (X : FinGSet c2Grp),
      Quot.mk (fun A B => Nonempty (CatIso (FinGSetCat c2Grp) A B)) X =
      Quot.mk _ (canonC2Set (fixedCount X) (freeCount X)) :=
    fun X => Quot.sound ⟨c2CanonIso X⟩
  have hcanon_add : ∀ f1 p1 f2 p2,
      (burnsideMon c2Grp).add (Quot.mk _ (canonC2Set f1 p1)) (Quot.mk _ (canonC2Set f2 p2)) =
      Quot.mk _ (canonC2Set (f1 + f2) (p1 + p2)) := by
    intro f1 p1 f2 p2
    dsimp [burnsideMon, quotLift2]
    rw [hcanon_eq (finGSetSum (canonC2Set f1 p1) (canonC2Set f2 p2)),
        fixedCount_sum, freeCount_sum, fixedCount_canon, fixedCount_canon,
        freeCount_canon, freeCount_canon]
  have hinv_hom : ∀ a, invElem (hom.toFun a) = a := by
    intro a
    induction a using Quot.ind with | _ p =>
    obtain ⟨q1, q2⟩ := p
    induction q1 using Quot.ind with | _ X =>
    induction q2 using Quot.ind with | _ Y =>
    dsimp [hom, fMon, invElem, intProdAbGrp]
    have hX : Quot.mk (fun A B => Nonempty (CatIso (FinGSetCat c2Grp) A B)) X =
        Quot.mk _ (canonC2Set (fixedCount X) (freeCount X)) := hcanon_eq X
    have hY : Quot.mk (fun A B => Nonempty (CatIso (FinGSetCat c2Grp) A B)) Y =
        Quot.mk _ (canonC2Set (fixedCount Y) (freeCount Y)) := hcanon_eq Y
    let fx := fixedCount X
    let px := freeCount X
    let fy := fixedCount Y
    let py := freeCount Y
    rw [hX, hY]
    apply Quot.sound
    refine ⟨(burnsideMon c2Grp).zero, ?_⟩
    rw [(burnsideMon c2Grp).add_comm _ (burnsideMon c2Grp).zero, (burnsideMon c2Grp).zero_add,
        (burnsideMon c2Grp).add_comm _ (burnsideMon c2Grp).zero, (burnsideMon c2Grp).zero_add]
    have hsplit_int : ∀ (a b : Nat),
        (match (Int.ofNat a + -Int.ofNat b) with | Int.ofNat k => (k, 0) | Int.negSucc k => (0, k + 1)).1 + b =
        a + (match (Int.ofNat a + -Int.ofNat b) with | Int.ofNat k => (k, 0) | Int.negSucc k => (0, k + 1)).2 := by
      intro a b
      cases h : (Int.ofNat a + -Int.ofNat b) with
      | ofNat k =>
        have heq : (a : Int) + -(b : Int) = (k : Int) := h
        dsimp; omega
      | negSucc k =>
        have heq : (a : Int) + -(b : Int) = -((k : Int) + 1) := by rw [← Int.negSucc_eq]; exact h
        dsimp; omega
    have h1 := hsplit_int fx fy
    have h2 := hsplit_int px py
    have hadd1 := hcanon_add
      (match Int.ofNat fx + -Int.ofNat fy with | Int.ofNat k => (k, 0) | Int.negSucc k => (0, k + 1)).1
      (match Int.ofNat px + -Int.ofNat py with | Int.ofNat k => (k, 0) | Int.negSucc k => (0, k + 1)).1
      fy py
    have hadd2 := hcanon_add fx px
      (match Int.ofNat fx + -Int.ofNat fy with | Int.ofNat k => (k, 0) | Int.negSucc k => (0, k + 1)).2
      (match Int.ofNat px + -Int.ofNat py with | Int.ofNat k => (k, 0) | Int.negSucc k => (0, k + 1)).2
    dsimp only [fx, px, fy, py] at h1 h2 hadd1 hadd2
    have hmid : Quot.mk (fun A B => Nonempty (CatIso (FinGSetCat c2Grp) A B))
        (canonC2Set
          ((match Int.ofNat (fixedCount X) + -Int.ofNat (fixedCount Y) with | Int.ofNat k => (k, 0) | Int.negSucc k => (0, k + 1)).1 + fixedCount Y)
          ((match Int.ofNat (freeCount X) + -Int.ofNat (freeCount Y) with | Int.ofNat k => (k, 0) | Int.negSucc k => (0, k + 1)).1 + freeCount Y)) =
      Quot.mk (fun A B => Nonempty (CatIso (FinGSetCat c2Grp) A B))
        (canonC2Set
          (fixedCount X + (match Int.ofNat (fixedCount X) + -Int.ofNat (fixedCount Y) with | Int.ofNat k => (k, 0) | Int.negSucc k => (0, k + 1)).2)
          (freeCount X + (match Int.ofNat (freeCount X) + -Int.ofNat (freeCount Y) with | Int.ofNat k => (k, 0) | Int.negSucc k => (0, k + 1)).2)) := by
      rw [h1, h2]
    exact hadd1.trans (hmid.trans hadd2.symm)
  have hhom_inv : ∀ z, hom.toFun (invElem z) = z := by
    intro ⟨z1, z2⟩
    dsimp [hom, fMon, invElem, intProdAbGrp]
    rw [fixedCount_canon, freeCount_canon, fixedCount_canon, freeCount_canon]
    cases z1 <;> cases z2 <;> (apply Prod.ext <;> dsimp <;> omega)
  let inv : AbGrpHom intProdAbGrp (GrothGrp (burnsideMon c2Grp)) := {
    toFun := invElem
    map_zero := by
      have h := congrArg invElem hom.map_zero
      rw [hinv_hom] at h; exact h.symm
    map_add := fun x y => by
      have h : hom.toFun (invElem (intProdAbGrp.add x y)) =
          hom.toFun ((GrothGrp (burnsideMon c2Grp)).add (invElem x) (invElem y)) := by
        have h1 := hhom_inv (intProdAbGrp.add x y)
        have h2 := hhom_inv x
        have h3 := hhom_inv y
        rw [h1, hom.map_add, h2, h3]
      have h2 := congrArg invElem h
      rw [hinv_hom, hinv_hom] at h2
      exact h2
  }
  exact ⟨hom, inv, hinv_hom, hhom_inv⟩

private def naive_c2_iso : AbGrpIso (GrothGrp (naiveFinMon c2Grp)) intAbGrp := by
  have finCardEq : ∀ {a b : Nat}, Bijection (Fin a) (Fin b) → a = b := fun {a b} e => by
    have h1 := countP_bij e (fun _ => true) (fun _ => true) (fun _ => rfl)
    dsimp [countPred] at h1
    rw [list_countP_filter_len, list_countP_filter_len, list_filter_true, list_filter_true,
        List.length_finRange, List.length_finRange] at h1
    exact h1
  let fMon : MonHom (naiveFinMon c2Grp) intAbGrp.toCommMon := {
    toFun := Quot.lift (fun X => Int.ofNat X.1)
      (fun _ _ ⟨iso⟩ => congrArg Int.ofNat (finCardEq iso.hom.1))
    map_zero := rfl
    map_add := fun a b => by
      induction a using Quot.ind with | _ X =>
      induction b using Quot.ind with | _ Y =>
      dsimp [naiveFinMon, quotLift2, intAbGrp, AbGrp.toCommMon]
      rfl
  }
  let toI : intAbGrp.toCommMon.Carrier → Int := fun x => x
  let hom : AbGrpHom (GrothGrp (naiveFinMon c2Grp)) intAbGrp := {
    toFun := Quot.lift (fun p => toI (fMon.toFun p.1) + -toI (fMon.toFun p.2))
      (fun p q ⟨e, he⟩ => by
        have h1 := congrArg fMon.toFun he
        rw [fMon.map_add, fMon.map_add, fMon.map_add, fMon.map_add] at h1
        dsimp [toI, intAbGrp, AbGrp.toCommMon] at h1 ⊢
        omega)
    map_zero := by dsimp [GrothGrp, intAbGrp]; rw [fMon.map_zero]; rfl
    map_add := fun a b => by
      induction a using Quot.ind with | _ p =>
      induction b using Quot.ind with | _ q =>
      dsimp [GrothGrp, quotLift2, intAbGrp]
      rw [fMon.map_add, fMon.map_add]
      dsimp [toI, AbGrp.toCommMon, intAbGrp]
      omega
  }
  let mkNat : Nat → (naiveFinMon c2Grp).Carrier := fun n => Quot.mk _ ⟨n, fun _ _ => rfl⟩
  let invElem : Int → (GrothGrp (naiveFinMon c2Grp)).Carrier := fun z =>
    match z with
    | Int.ofNat k => Quot.mk (GrothRel (naiveFinMon c2Grp)) (mkNat k, mkNat 0)
    | Int.negSucc k => Quot.mk (GrothRel (naiveFinMon c2Grp)) (mkNat 0, mkNat (k + 1))
  have hinv_hom : ∀ a, invElem (hom.toFun a) = a := by
    intro a
    induction a using Quot.ind with | _ p =>
    obtain ⟨q1, q2⟩ := p
    induction q1 using Quot.ind with | _ X =>
    induction q2 using Quot.ind with | _ Y =>
    dsimp [hom, fMon, toI, invElem, intAbGrp]
    let nx : Nat := X.1
    let ny : Nat := Y.1
    change (match Int.ofNat nx + -Int.ofNat ny with
      | Int.ofNat k => Quot.mk (GrothRel (naiveFinMon c2Grp)) (mkNat k, mkNat 0)
      | Int.negSucc k => Quot.mk (GrothRel (naiveFinMon c2Grp)) (mkNat 0, mkNat (k + 1))) = _
    cases h : (Int.ofNat nx + -Int.ofNat ny) with
    | ofNat k =>
      have heq : (nx : Int) + -(ny : Int) = (k : Int) := h
      apply Quot.sound
      refine ⟨mkNat 0, ?_⟩
      dsimp [naiveFinMon, quotLift2, mkNat]
      congr 1; apply Subtype.ext; change k + ny + 0 = nx + 0 + 0; omega
    | negSucc k =>
      have heq : (nx : Int) + -(ny : Int) = -((k : Int) + 1) := by
        rw [← Int.negSucc_eq]; exact h
      apply Quot.sound
      refine ⟨mkNat 0, ?_⟩
      dsimp [naiveFinMon, quotLift2, mkNat]
      congr 1; apply Subtype.ext; change 0 + ny + 0 = nx + (k + 1) + 0; omega
  have hhom_inv : ∀ z, hom.toFun (invElem z) = z := by
    intro z; cases z <;> (dsimp [hom, fMon, toI, invElem, mkNat, intAbGrp]; omega)
  let inv : AbGrpHom intAbGrp (GrothGrp (naiveFinMon c2Grp)) := {
    toFun := invElem
    map_zero := by
      have h := congrArg invElem hom.map_zero
      rw [hinv_hom] at h; exact h.symm
    map_add := fun x y => by
      have h : hom.toFun (invElem (intAbGrp.add x y)) =
          hom.toFun ((GrothGrp (naiveFinMon c2Grp)).add (invElem x) (invElem y)) := by
        have h1 := hhom_inv (intAbGrp.add x y)
        have h2 := hhom_inv x
        have h3 := hhom_inv y
        rw [h1, hom.map_add, h2, h3]
      have h2 := congrArg invElem h
      rw [hinv_hom, hinv_hom] at h2
      exact h2
  }
  exact ⟨hom, inv, hinv_hom, hhom_inv⟩

private def asInt (x : intAbGrp.Carrier) : Int := x

private theorem abGrpHom_smul_nat (f : AbGrpHom intProdAbGrp intAbGrp) (v : Int × Int) (n : Nat) :
    asInt (f.toFun (Int.ofNat n * v.1, Int.ofNat n * v.2)) = Int.ofNat n * asInt (f.toFun v) := by
  induction n with
  | zero =>
    have h0 : (Int.ofNat 0 * v.1, Int.ofNat 0 * v.2) = intProdAbGrp.zero := by
      apply Prod.ext <;> dsimp [intProdAbGrp] <;> omega
    rw [h0, f.map_zero]; dsimp [asInt, intAbGrp]; omega
  | succ k ih =>
    have hstep : (Int.ofNat (k + 1) * v.1, Int.ofNat (k + 1) * v.2) =
        intProdAbGrp.add (Int.ofNat k * v.1, Int.ofNat k * v.2) v := by
      apply Prod.ext <;> dsimp [intProdAbGrp] <;>
        rw [Int.add_mul, Int.one_mul]
    have hadd := f.map_add (Int.ofNat k * v.1, Int.ofNat k * v.2) v
    rw [hstep, hadd]
    dsimp [asInt, intAbGrp] at ih ⊢
    rw [ih, Int.add_mul, Int.one_mul]

private theorem abGrpHom_smul_int (f : AbGrpHom intProdAbGrp intAbGrp) (v : Int × Int) (c : Int) :
    asInt (f.toFun (c * v.1, c * v.2)) = c * asInt (f.toFun v) := by
  cases c with
  | ofNat k => exact abGrpHom_smul_nat f v k
  | negSucc k =>
    have hneg : (Int.negSucc k * v.1, Int.negSucc k * v.2) =
        intProdAbGrp.neg (Int.ofNat (k + 1) * v.1, Int.ofNat (k + 1) * v.2) := by
      apply Prod.ext <;> dsimp [intProdAbGrp]
      · rw [Int.negSucc_eq, Int.neg_mul]
      · rw [Int.negSucc_eq, Int.neg_mul]
    have hnegf := ab_hom_neg f (Int.ofNat (k + 1) * v.1, Int.ofNat (k + 1) * v.2)
    rw [hneg, hnegf]
    have h1 := abGrpHom_smul_nat f v (k + 1)
    dsimp [asInt, intAbGrp] at h1 ⊢
    rw [h1, Int.negSucc_eq, Int.neg_mul]
    rfl

private theorem not_iso_z2_z :
    ¬ Nonempty (AbGrpIso (GrothGrp (burnsideMon c2Grp)) (GrothGrp (naiveFinMon c2Grp))) := by
  rintro ⟨e⟩
  let f : AbGrpHom intProdAbGrp intAbGrp := {
    toFun := fun x => naive_c2_iso.hom.toFun (e.hom.toFun (burnside_c2_iso.inv.toFun x))
    map_zero := by rw [burnside_c2_iso.inv.map_zero, e.hom.map_zero, naive_c2_iso.hom.map_zero]
    map_add := fun x y => by rw [burnside_c2_iso.inv.map_add, e.hom.map_add, naive_c2_iso.hom.map_add]
  }
  have hinj : ∀ x y : Int × Int, f.toFun x = f.toFun y → x = y := by
    intro x y h
    have h1 := congrArg naive_c2_iso.inv.toFun h
    rw [naive_c2_iso.left_inv, naive_c2_iso.left_inv] at h1
    have h2 := congrArg e.inv.toFun h1
    rw [e.left_inv, e.left_inv] at h2
    have h3 := congrArg burnside_c2_iso.hom.toFun h2
    have hr1 := burnside_c2_iso.right_inv x
    have hr2 := burnside_c2_iso.right_inv y
    rw [hr1, hr2] at h3
    exact h3
  let a : Int := asInt (f.toFun (1, 0))
  let b : Int := asInt (f.toFun (0, 1))
  have hf0 : asInt (f.toFun (0, 0)) = 0 := f.map_zero
  have hzero : f.toFun (b, -a) = f.toFun (0, 0) := by
    have hsplit : (b, -a) = intProdAbGrp.add (b * 1, b * 0) ((-a) * 0, (-a) * 1) := by
      apply Prod.ext <;> dsimp [intProdAbGrp] <;> omega
    have hadd := f.map_add (b * 1, b * 0) ((-a) * 0, (-a) * 1)
    change asInt (f.toFun (b, -a)) = asInt (f.toFun (0, 0))
    rw [hsplit, hadd]
    have h1 := abGrpHom_smul_int f (1, 0) b
    have h2 := abGrpHom_smul_int f (0, 1) (-a)
    dsimp [asInt, intAbGrp] at h1 h2 hf0 ⊢
    rw [h1, h2, hf0]
    change b * a + (-a) * b = 0
    rw [Int.neg_mul, Int.mul_comm b a, Int.add_right_neg]
  have hab := hinj (b, -a) (0, 0) hzero
  have ha0 : a = 0 := by have := congrArg Prod.snd hab; omega
  have h10 : f.toFun (1, 0) = f.toFun (0, 0) := by
    change asInt (f.toFun (1, 0)) = asInt (f.toFun (0, 0))
    rw [hf0]; exact ha0
  have hcontr := congrArg Prod.fst (hinj (1, 0) (0, 0) h10)
  exact absurd hcontr (by decide)

end OMA.P_mo_503378

open OMA.S_mo_503378 OMA.P_mo_503378 in
theorem OMA.solution : type_of% @OMA.S_mo_503378.main :=
  ⟨fun G C => ⟨part1_shimakawa_equiv G C⟩,
   fun G S D => ⟨part2_segal_equiv G S D⟩,
   fun G S s0 tw D => ⟨part3_orbit_splitting G S s0 tw D⟩,
   fun G => ⟨part4_shimakawa_finset_equiv G⟩,
   part5_groth_univ,
   ⟨⟨burnside_c2_iso⟩, ⟨naive_c2_iso⟩, not_iso_z2_z⟩⟩
