import OMAStatements.S_mo_440037

open OMA.S_mo_440037

namespace OMA.S_mo_440037.Proof

/-!
## Section 1: Groupoid Algebra, Adjointification, and 2-out-of-3 for Groupoid Equivalences
-/

private theorem grpd_cancel_left {G : Grpd} {x y z : G.Obj}
    (h : G.Hom y z) {f g : G.Hom x y} (heq : G.comp h f = G.comp h g) : f = g := by
  calc f = G.comp (G.id y) f := (G.id_comp f).symm
    _ = G.comp (G.comp (G.inv h) h) f := by rw [G.inv_comp]
    _ = G.comp (G.inv h) (G.comp h f) := G.assoc _ _ _
    _ = G.comp (G.inv h) (G.comp h g) := by rw [heq]
    _ = G.comp (G.comp (G.inv h) h) g := (G.assoc _ _ _).symm
    _ = G.comp (G.id y) g := by rw [G.inv_comp]
    _ = g := G.id_comp g

private theorem grpd_cancel_right {G : Grpd} {x y z : G.Obj}
    {f g : G.Hom y z} (h : G.Hom x y) (heq : G.comp f h = G.comp g h) : f = g := by
  calc f = G.comp f (G.id y) := (G.comp_id f).symm
    _ = G.comp f (G.comp h (G.inv h)) := by rw [G.comp_inv]
    _ = G.comp (G.comp f h) (G.inv h) := (G.assoc _ _ _).symm
    _ = G.comp (G.comp g h) (G.inv h) := by rw [heq]
    _ = G.comp g (G.comp h (G.inv h)) := G.assoc _ _ _
    _ = G.comp g (G.id y) := by rw [G.comp_inv]
    _ = g := G.comp_id g

private theorem grpd_inv_unique {G : Grpd} {x y : G.Obj}
    (f : G.Hom x y) (g : G.Hom y x) (hgf : G.comp g f = G.id x) : g = G.inv f :=
  grpd_cancel_right f (hgf.trans (G.inv_comp f).symm)

private theorem grpd_inv_comp_eq {G : Grpd} {x y z : G.Obj}
    (g : G.Hom y z) (f : G.Hom x y) :
    G.inv (G.comp g f) = G.comp (G.inv f) (G.inv g) :=
  (grpd_inv_unique (G.comp g f) (G.comp (G.inv f) (G.inv g)) (by
    rw [G.assoc, ← G.assoc (G.inv g), G.inv_comp, G.id_comp, G.inv_comp])).symm

private theorem grpd_map_inv {G H : Grpd} (F : GrpdFunctor G H) {x y : G.Obj} (f : G.Hom x y) :
    F.map (G.inv f) = H.inv (F.map f) :=
  grpd_inv_unique (F.map f) (F.map (G.inv f)) (by rw [← F.map_comp, G.inv_comp, F.map_id])

private theorem eqToHom_refl {G : Grpd} (x : G.Obj) :
    eqToHom (rfl : x = x) = G.id x := rfl

private theorem eqToHom_trans {G : Grpd} {x y z : G.Obj} (h1 : x = y) (h2 : y = z) :
    G.comp (eqToHom h2) (eqToHom h1) = eqToHom (h1.trans h2) := by
  cases h1; cases h2; exact G.id_comp _

private theorem eqToHom_map {G H : Grpd} (F : GrpdFunctor G H) {x y : G.Obj} (h : x = y) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  cases h; exact F.map_id x

private theorem eqToHom_naturality {G H : Grpd} {F K : GrpdFunctor G H} (h : F = K)
    {x y : G.Obj} (f : G.Hom x y) :
    H.comp (eqToHom (congrArg (fun E => E.obj y) h)) (F.map f) =
    H.comp (K.map f) (eqToHom (congrArg (fun E => E.obj x) h)) := by
  cases h; simp only [eqToHom_refl, H.id_comp, H.comp_id]

private def natIsoRefl {G H : Grpd} (F : GrpdFunctor G H) : GrpdNatIso F F where
  app x := H.id (F.obj x)
  naturality f := by rw [H.id_comp, H.comp_id]

private def natIsoSymm {G H : Grpd} {F K : GrpdFunctor G H} (α : GrpdNatIso F K) :
    GrpdNatIso K F where
  app x := H.inv (α.app x)
  naturality {x y} f := by
    apply grpd_cancel_left (α.app y)
    rw [← H.assoc, H.comp_inv, H.id_comp]
    apply grpd_cancel_right (α.app x)
    rw [H.assoc, H.assoc, H.inv_comp, H.comp_id]
    exact (α.naturality f).symm

private def natIsoTrans {G H : Grpd} {F K M : GrpdFunctor G H}
    (α : GrpdNatIso F K) (β : GrpdNatIso K M) : GrpdNatIso F M where
  app x := H.comp (β.app x) (α.app x)
  naturality {x y} f := by
    rw [H.assoc, α.naturality f, ← H.assoc, β.naturality f, H.assoc]

private def natIsoWhiskerLeft {G H K : Grpd} (E : GrpdFunctor H K)
    {F1 F2 : GrpdFunctor G H} (α : GrpdNatIso F1 F2) :
    GrpdNatIso (compGrpdFunctor E F1) (compGrpdFunctor E F2) where
  app x := E.map (α.app x)
  naturality {x y} f := by
    dsimp only [compGrpdFunctor]
    rw [← E.map_comp, α.naturality f, E.map_comp]

private def natIsoWhiskerRight {G H K : Grpd} {E1 E2 : GrpdFunctor H K}
    (α : GrpdNatIso E1 E2) (F : GrpdFunctor G H) :
    GrpdNatIso (compGrpdFunctor E1 F) (compGrpdFunctor E2 F) where
  app x := α.app (F.obj x)
  naturality f := α.naturality (F.map f)

private def natIsoOfEq {G H : Grpd} {F K : GrpdFunctor G H} (h : F = K) :
    GrpdNatIso F K where
  app x := eqToHom (congrArg (fun E => E.obj x) h)
  naturality f := eqToHom_naturality h f

private def grpdEquivTrans {A B C : Grpd} (e1 : GrpdEquiv A B) (e2 : GrpdEquiv B C) :
    GrpdEquiv A C where
  toFun := compGrpdFunctor e2.toFun e1.toFun
  invFun := compGrpdFunctor e1.invFun e2.invFun
  unitIso :=
    { app := fun x => A.comp (e1.invFun.map (e2.unitIso.app (e1.toFun.obj x))) (e1.unitIso.app x)
      naturality := fun {x y} f => by
        let η1x : A.Hom x (e1.invFun.obj (e1.toFun.obj x)) := e1.unitIso.app x
        let η1y : A.Hom y (e1.invFun.obj (e1.toFun.obj y)) := e1.unitIso.app y
        let η2x : B.Hom (e1.toFun.obj x) (e2.invFun.obj (e2.toFun.obj (e1.toFun.obj x))) :=
          e2.unitIso.app (e1.toFun.obj x)
        let η2y : B.Hom (e1.toFun.obj y) (e2.invFun.obj (e2.toFun.obj (e1.toFun.obj y))) :=
          e2.unitIso.app (e1.toFun.obj y)
        have h1 : A.comp η1y f = A.comp (e1.invFun.map (e1.toFun.map f)) η1x :=
          e1.unitIso.naturality f
        have h2 : B.comp η2y (e1.toFun.map f) =
            B.comp (e2.invFun.map (e2.toFun.map (e1.toFun.map f))) η2x :=
          e2.unitIso.naturality (e1.toFun.map f)
        change A.comp (A.comp (e1.invFun.map η2y) η1y) f =
          A.comp (e1.invFun.map (e2.invFun.map (e2.toFun.map (e1.toFun.map f))))
            (A.comp (e1.invFun.map η2x) η1x)
        rw [A.assoc, h1, ← A.assoc, ← e1.invFun.map_comp, h2, e1.invFun.map_comp, A.assoc] }
  counitIso :=
    { app := fun z => C.comp (e2.counitIso.app z) (e2.toFun.map (e1.counitIso.app (e2.invFun.obj z)))
      naturality := fun {x y} f => by
        let ε1x : B.Hom (e1.toFun.obj (e1.invFun.obj (e2.invFun.obj x))) (e2.invFun.obj x) :=
          e1.counitIso.app (e2.invFun.obj x)
        let ε1y : B.Hom (e1.toFun.obj (e1.invFun.obj (e2.invFun.obj y))) (e2.invFun.obj y) :=
          e1.counitIso.app (e2.invFun.obj y)
        let ε2x : C.Hom (e2.toFun.obj (e2.invFun.obj x)) x := e2.counitIso.app x
        let ε2y : C.Hom (e2.toFun.obj (e2.invFun.obj y)) y := e2.counitIso.app y
        have h1 : B.comp ε1y (e1.toFun.map (e1.invFun.map (e2.invFun.map f))) =
            B.comp (e2.invFun.map f) ε1x :=
          e1.counitIso.naturality (e2.invFun.map f)
        have h2 : C.comp ε2y (e2.toFun.map (e2.invFun.map f)) = C.comp f ε2x :=
          e2.counitIso.naturality f
        change C.comp (C.comp ε2y (e2.toFun.map ε1y))
            (e2.toFun.map (e1.toFun.map (e1.invFun.map (e2.invFun.map f)))) =
          C.comp f (C.comp ε2x (e2.toFun.map ε1x))
        rw [C.assoc, ← e2.toFun.map_comp, h1, e2.toFun.map_comp, ← C.assoc, h2, C.assoc] }

/-- Hom-set inverse induced by a groupoid equivalence. -/
private def grpdEquivHomInv {G H : Grpd} (e : GrpdEquiv G H) {x y : G.Obj}
    (g : H.Hom (e.toFun.obj x) (e.toFun.obj y)) : G.Hom x y :=
  G.comp (G.inv (e.unitIso.app y)) (G.comp (e.invFun.map g) (e.unitIso.app x))

private theorem grpdEquiv_homInv_map {G H : Grpd} (e : GrpdEquiv G H) {x y : G.Obj}
    (f : G.Hom x y) : grpdEquivHomInv e (e.toFun.map f) = f := by
  let ηx : G.Hom x (e.invFun.obj (e.toFun.obj x)) := e.unitIso.app x
  let ηy : G.Hom y (e.invFun.obj (e.toFun.obj y)) := e.unitIso.app y
  have hn : G.comp ηy f = G.comp (e.invFun.map (e.toFun.map f)) ηx :=
    e.unitIso.naturality f
  change G.comp (G.inv ηy) (G.comp (e.invFun.map (e.toFun.map f)) ηx) = f
  rw [← hn, ← G.assoc, G.inv_comp, G.id_comp]

private theorem grpdEquiv_toFun_map_inj {G H : Grpd} (e : GrpdEquiv G H) {x y : G.Obj}
    {f1 f2 : G.Hom x y} (h : e.toFun.map f1 = e.toFun.map f2) : f1 = f2 := by
  rw [← grpdEquiv_homInv_map e f1, ← grpdEquiv_homInv_map e f2, h]

private theorem grpdEquiv_invFun_map_inj {G H : Grpd} (e : GrpdEquiv G H) {x y : H.Obj}
    {g1 g2 : H.Hom x y} (h : e.invFun.map g1 = e.invFun.map g2) : g1 = g2 := by
  let εx : H.Hom (e.toFun.obj (e.invFun.obj x)) x := e.counitIso.app x
  let εy : H.Hom (e.toFun.obj (e.invFun.obj y)) y := e.counitIso.app y
  have h1 : H.comp εy (e.toFun.map (e.invFun.map g1)) = H.comp g1 εx :=
    e.counitIso.naturality g1
  have h2 : H.comp εy (e.toFun.map (e.invFun.map g2)) = H.comp g2 εx :=
    e.counitIso.naturality g2
  apply grpd_cancel_right εx
  exact h1.symm.trans ((congrArg (fun k => H.comp εy (e.toFun.map k)) h).trans h2)

private theorem grpdEquiv_map_homInv {G H : Grpd} (e : GrpdEquiv G H) {x y : G.Obj}
    (g : H.Hom (e.toFun.obj x) (e.toFun.obj y)) :
    e.toFun.map (grpdEquivHomInv e g) = g := by
  apply grpdEquiv_invFun_map_inj e
  let ηx : G.Hom x (e.invFun.obj (e.toFun.obj x)) := e.unitIso.app x
  let ηy : G.Hom y (e.invFun.obj (e.toFun.obj y)) := e.unitIso.app y
  have hn : G.comp ηy (grpdEquivHomInv e g) =
      G.comp (e.invFun.map (e.toFun.map (grpdEquivHomInv e g))) ηx :=
    e.unitIso.naturality (grpdEquivHomInv e g)
  apply grpd_cancel_right ηx
  have hdef : grpdEquivHomInv e g = G.comp (G.inv ηy) (G.comp (e.invFun.map g) ηx) := rfl
  rw [← hn, hdef, ← G.assoc, G.comp_inv, G.id_comp]

/-- Adjointification: upgrades any `GrpdEquiv` to satisfy the triangle identity
`counit.app (toFun.obj x) ∘ toFun.map (unit.app x) = id`. -/
private def grpdEquivAdjointify {G H : Grpd} (e : GrpdEquiv G H) :
    { e' : GrpdEquiv G H //
      e'.toFun = e.toFun ∧ e'.invFun = e.invFun ∧
      ∀ x : G.Obj, H.comp (e'.counitIso.app (e'.toFun.obj x)) (e'.toFun.map (e'.unitIso.app x)) =
        H.id (e'.toFun.obj x) } := by
  let η : (x : G.Obj) → G.Hom x (e.invFun.obj (e.toFun.obj x)) := fun x => e.unitIso.app x
  let ε : (y : H.Obj) → H.Hom (e.toFun.obj (e.invFun.obj y)) y := fun y => e.counitIso.app y
  let ε' : (y : H.Obj) → H.Hom (e.toFun.obj (e.invFun.obj y)) y := fun y =>
    H.comp (ε y)
      (H.comp (H.inv (e.toFun.map (η (e.invFun.obj y))))
        (e.toFun.map (e.invFun.map (H.inv (ε y)))))
  have hε'_nat : ∀ {y z : H.Obj} (g : H.Hom y z),
      H.comp (ε' z) (e.toFun.map (e.invFun.map g)) = H.comp g (ε' y) := by
    intro y z g
    dsimp only [ε']
    have h1 : H.comp (H.inv (ε z)) g =
              H.comp (e.toFun.map (e.invFun.map g)) (H.inv (ε y)) := by
      have hn : H.comp (ε z) (e.toFun.map (e.invFun.map g)) = H.comp g (ε y) :=
        e.counitIso.naturality g
      apply grpd_cancel_left (ε z)
      rw [← H.assoc, H.comp_inv, H.id_comp]
      apply grpd_cancel_right (ε y)
      rw [H.assoc, H.assoc, H.inv_comp, H.comp_id]
      exact hn.symm
    have h2 : H.comp (H.inv (e.toFun.map (η (e.invFun.obj z))))
                (e.toFun.map (e.invFun.map (e.toFun.map (e.invFun.map g)))) =
              H.comp (e.toFun.map (e.invFun.map g))
                (H.inv (e.toFun.map (η (e.invFun.obj y)))) := by
      have hn : G.comp (η (e.invFun.obj z)) (e.invFun.map g) =
          G.comp (e.invFun.map (e.toFun.map (e.invFun.map g))) (η (e.invFun.obj y)) :=
        e.unitIso.naturality (e.invFun.map g)
      have hn' : H.comp (e.toFun.map (η (e.invFun.obj z))) (e.toFun.map (e.invFun.map g)) =
          H.comp (e.toFun.map (e.invFun.map (e.toFun.map (e.invFun.map g))))
            (e.toFun.map (η (e.invFun.obj y))) := by
        rw [← e.toFun.map_comp, ← e.toFun.map_comp, hn]
      apply grpd_cancel_left (e.toFun.map (η (e.invFun.obj z)))
      rw [← H.assoc, H.comp_inv, H.id_comp]
      apply grpd_cancel_right (e.toFun.map (η (e.invFun.obj y)))
      rw [H.assoc, H.assoc, H.inv_comp, H.comp_id]
      exact hn'.symm
    have h3 : H.comp (ε z) (e.toFun.map (e.invFun.map g)) = H.comp g (ε y) :=
      e.counitIso.naturality g
    calc H.comp (H.comp (ε z)
            (H.comp (H.inv (e.toFun.map (η (e.invFun.obj z))))
              (e.toFun.map (e.invFun.map (H.inv (ε z))))))
            (e.toFun.map (e.invFun.map g))
        = H.comp (ε z)
            (H.comp (H.inv (e.toFun.map (η (e.invFun.obj z))))
              (e.toFun.map (e.invFun.map (H.comp (H.inv (ε z)) g)))) := by
            rw [H.assoc, H.assoc, ← e.toFun.map_comp, ← e.invFun.map_comp]
      _ = H.comp (ε z)
            (H.comp (H.inv (e.toFun.map (η (e.invFun.obj z))))
              (H.comp (e.toFun.map (e.invFun.map (e.toFun.map (e.invFun.map g))))
                (e.toFun.map (e.invFun.map (H.inv (ε y)))))) := by
            rw [h1, e.invFun.map_comp, e.toFun.map_comp]
      _ = H.comp (ε z)
            (H.comp (e.toFun.map (e.invFun.map g))
              (H.comp (H.inv (e.toFun.map (η (e.invFun.obj y))))
                (e.toFun.map (e.invFun.map (H.inv (ε y)))))) := by
            rw [← H.assoc (H.inv _), h2, H.assoc]
      _ = H.comp g (H.comp (ε y)
            (H.comp (H.inv (e.toFun.map (η (e.invFun.obj y))))
              (e.toFun.map (e.invFun.map (H.inv (ε y)))))) := by
            rw [← H.assoc, h3, H.assoc]
  have htri : ∀ x : G.Obj,
      H.comp (ε' (e.toFun.obj x)) (e.toFun.map (η x)) = H.id (e.toFun.obj x) := by
    intro x
    dsimp only [ε']
    have hη : e.invFun.map (e.toFun.map (η x)) = η (e.invFun.obj (e.toFun.obj x)) := by
      have hn : G.comp (η (e.invFun.obj (e.toFun.obj x))) (η x) =
          G.comp (e.invFun.map (e.toFun.map (η x))) (η x) :=
        e.unitIso.naturality (η x)
      exact grpd_cancel_right (η x) hn.symm
    have hη' : H.inv (e.toFun.map (η (e.invFun.obj (e.toFun.obj x)))) =
               e.toFun.map (e.invFun.map (H.inv (e.toFun.map (η x)))) := by
      rw [← hη, grpd_map_inv e.invFun, grpd_map_inv e.toFun]
    rw [hη', H.assoc, ← e.toFun.map_comp, ← e.invFun.map_comp,
        ← grpd_inv_comp_eq, ← H.assoc]
    have hn : H.comp (ε (e.toFun.obj x))
        (e.toFun.map (e.invFun.map (H.inv (H.comp (ε (e.toFun.obj x)) (e.toFun.map (η x)))))) =
      H.comp (H.inv (H.comp (ε (e.toFun.obj x)) (e.toFun.map (η x))))
        (ε (e.toFun.obj x)) :=
      e.counitIso.naturality (H.inv (H.comp (ε (e.toFun.obj x)) (e.toFun.map (η x))))
    rw [hn, H.assoc, H.inv_comp]
  exact ⟨{ toFun := e.toFun
           invFun := e.invFun
           unitIso := e.unitIso
           counitIso := { app := ε', naturality := hε'_nat } }, rfl, rfl, htri⟩

/-- 2-out-of-3 for groupoid equivalences: if `G` is an equivalence and `G ∘ F` is naturally
isomorphic to an equivalence `eGF`, then `F` is an equivalence. -/
private def grpdEquivOfCompLeft {A B C : Grpd}
    (F : GrpdFunctor A B) (G : GrpdFunctor B C)
    (eG : GrpdEquiv B C) (heG : eG.toFun = G)
    (eGF : GrpdEquiv A C) (α : GrpdNatIso (compGrpdFunctor G F) eGF.toFun) :
    { eF : GrpdEquiv A B // eF.toFun = F } := by
  let invF : GrpdFunctor B A := compGrpdFunctor eGF.invFun G
  let unitF : GrpdNatIso (idGrpdFunctor A) (compGrpdFunctor invF F) :=
    natIsoTrans eGF.unitIso (natIsoWhiskerLeft eGF.invFun (natIsoSymm α))
  let hG_counit : GrpdNatIso (compGrpdFunctor G (compGrpdFunctor F invF)) (compGrpdFunctor G (idGrpdFunctor B)) :=
    natIsoTrans (natIsoWhiskerRight α invF) (natIsoWhiskerRight eGF.counitIso G)
  let eG_unit : GrpdNatIso (idGrpdFunctor B) (compGrpdFunctor eG.invFun G) :=
    heG ▸ eG.unitIso
  let counitF : GrpdNatIso (compGrpdFunctor F invF) (idGrpdFunctor B) :=
    natIsoTrans (natIsoWhiskerRight eG_unit (compGrpdFunctor F invF))
      (natIsoTrans (natIsoWhiskerLeft eG.invFun hG_counit) (natIsoSymm eG_unit))
  exact ⟨{ toFun := F, invFun := invF, unitIso := unitF, counitIso := counitF }, rfl⟩

/-!
## Section 2: Part A1 — Universal 2-out-of-3 Reflection Theorem
-/

/-- A levelwise equivalence of simplicial groupoids is fully faithful on mapping groupoids. -/
private theorem isFullyFaithful_of_levelwiseEquiv {W V : SimplicialGrpd}
    (F : SimplicialGrpdMap W V) (hL : IsLevelwiseEquiv F) : IsFullyFaithful F := by
  rcases hL with ⟨⟨e0, he0⟩, ⟨e1_raw, he1_raw⟩, _⟩
  obtain ⟨e1, he1_to, _, htri1⟩ := grpdEquivAdjointify e1_raw
  have he1 : e1.toFun = F.f1 := he1_to.trans he1_raw
  cases e0 with
  | mk to0 inv0 u0 c0 =>
    dsimp only at he0
    subst he0
    cases e1 with
    | mk to1 inv1 u1 c1 =>
      dsimp only at he1 htri1
      subst he1
      let e0 : GrpdEquiv W.G0 V.G0 := ⟨F.f0, inv0, u0, c0⟩
      let map0 : ∀ {a b : W.G0.Obj}, V.G0.Hom (F.f0.obj a) (F.f0.obj b) → W.G0.Hom a b :=
        fun g => grpdEquivHomInv e0 g
      have hmap0_apply : ∀ {a b : W.G0.Obj} (g : V.G0.Hom (F.f0.obj a) (F.f0.obj b)),
          F.f0.map (map0 g) = g :=
        fun g => grpdEquiv_map_homInv e0 g
      have hmap0_inj : ∀ {a b : W.G0.Obj} {g1 g2 : W.G0.Hom a b},
          F.f0.map g1 = F.f0.map g2 → g1 = g2 :=
        fun h => grpdEquiv_toFun_map_inj e0 h
      let counit1 : ∀ (v : V.G1.Obj), V.G1.Hom (F.f1.obj (inv1.obj v)) v :=
        fun v => c1.app v
      have hcounit1_nat : ∀ {u v : V.G1.Obj} (β : V.G1.Hom u v),
          V.G1.comp (counit1 v) (F.f1.map (inv1.map β)) = V.G1.comp β (counit1 u) :=
        fun β => c1.naturality β
      let unit1 : ∀ (u : W.G1.Obj), W.G1.Hom u (inv1.obj (F.f1.obj u)) :=
        fun u => u1.app u
      have hunit1_nat : ∀ {u v : W.G1.Obj} (α : W.G1.Hom u v),
          W.G1.comp (unit1 v) α = W.G1.comp (inv1.map (F.f1.map α)) (unit1 u) :=
        fun α => u1.naturality α
      have htri1' : ∀ (u : W.G1.Obj),
          V.G1.comp (counit1 (F.f1.obj u)) (F.f1.map (unit1 u)) = V.G1.id (F.f1.obj u) :=
        fun u => htri1 u
      intro x y
      let invMap : GrpdFunctor (MapGrpd V (F.f0.obj x) (F.f0.obj y)) (MapGrpd W x y) :=
        { obj := fun v =>
            { e := inv1.obj v.e
              iso :=
                (map0 (V.G0.comp v.iso.1 (V.G0.comp (V.d1.map (counit1 v.e))
                  (eqToHom (congrArg (fun K => K.obj (inv1.obj v.e)) F.comm_d1).symm))),
                 map0 (V.G0.comp v.iso.2 (V.G0.comp (V.d0.map (counit1 v.e))
                  (eqToHom (congrArg (fun K => K.obj (inv1.obj v.e)) F.comm_d0).symm)))) }
          map := fun {u v} β =>
            { fe := inv1.map β.fe
              comm := by
                have hc1 : V.G0.comp v.iso.1 (V.d1.map β.fe) = u.iso.1 := congrArg Prod.fst β.comm
                have hc0 : V.G0.comp v.iso.2 (V.d0.map β.fe) = u.iso.2 := congrArg Prod.snd β.comm
                apply Prod.ext
                · apply hmap0_inj
                  change F.f0.map (W.G0.comp (map0 _) (W.d1.map (inv1.map β.fe))) = F.f0.map (map0 _)
                  erw [F.f0.map_comp, hmap0_apply, hmap0_apply]
                  have hnat1 := eqToHom_naturality F.comm_d1.symm (inv1.map β.fe)
                  dsimp only [compGrpdFunctor] at hnat1
                  erw [V.G0.assoc, V.G0.assoc, hnat1, ← V.G0.assoc (V.d1.map _), ← V.d1.map_comp,
                       hcounit1_nat β.fe, V.d1.map_comp, ← V.G0.assoc v.iso.1, ← V.G0.assoc v.iso.1, hc1, V.G0.assoc]; rfl
                · apply hmap0_inj
                  change F.f0.map (W.G0.comp (map0 _) (W.d0.map (inv1.map β.fe))) = F.f0.map (map0 _)
                  erw [F.f0.map_comp, hmap0_apply, hmap0_apply]
                  have hnat0 := eqToHom_naturality F.comm_d0.symm (inv1.map β.fe)
                  dsimp only [compGrpdFunctor] at hnat0
                  erw [V.G0.assoc, V.G0.assoc, hnat0, ← V.G0.assoc (V.d0.map _), ← V.d0.map_comp,
                       hcounit1_nat β.fe, V.d0.map_comp, ← V.G0.assoc v.iso.2, ← V.G0.assoc v.iso.2, hc0, V.G0.assoc]; rfl }
          map_id := fun u => by simp only [MapGrpd, HomotopyFiber, inv1.map_id]
          map_comp := fun β α => by simp only [MapGrpd, HomotopyFiber, inv1.map_comp] }
      let unitIso : GrpdNatIso (idGrpdFunctor (MapGrpd W x y))
          (compGrpdFunctor invMap (mapOnMapGrpd F x y)) :=
        { app := fun u =>
            { fe := unit1 u.e
              comm := by
                apply Prod.ext
                · apply hmap0_inj
                  change F.f0.map (W.G0.comp (map0 _) (W.d1.map (unit1 u.e))) = F.f0.map u.iso.1
                  erw [F.f0.map_comp, hmap0_apply]
                  have hnat1 := eqToHom_naturality F.comm_d1.symm (unit1 u.e)
                  dsimp only [compGrpdFunctor] at hnat1
                  erw [V.G0.assoc, V.G0.assoc, V.G0.assoc, hnat1, ← V.G0.assoc (V.d1.map _), ← V.d1.map_comp,
                       htri1' u.e, V.d1.map_id, V.G0.id_comp, eqToHom_trans,
                       eqToHom_refl, V.G0.comp_id]
                · apply hmap0_inj
                  change F.f0.map (W.G0.comp (map0 _) (W.d0.map (unit1 u.e))) = F.f0.map u.iso.2
                  erw [F.f0.map_comp, hmap0_apply]
                  have hnat0 := eqToHom_naturality F.comm_d0.symm (unit1 u.e)
                  dsimp only [compGrpdFunctor] at hnat0
                  erw [V.G0.assoc, V.G0.assoc, V.G0.assoc, hnat0, ← V.G0.assoc (V.d0.map _), ← V.d0.map_comp,
                       htri1' u.e, V.d0.map_id, V.G0.id_comp, eqToHom_trans,
                       eqToHom_refl, V.G0.comp_id] }
          naturality := fun {u v} α => by
            dsimp only [MapGrpd, HomotopyFiber, idGrpdFunctor, compGrpdFunctor, invMap, mapOnMapGrpd]
            congr 1
            exact hunit1_nat α.fe }
      let counitIso : GrpdNatIso (compGrpdFunctor (mapOnMapGrpd F x y) invMap)
          (idGrpdFunctor (MapGrpd V (F.f0.obj x) (F.f0.obj y))) :=
        { app := fun v =>
            { fe := counit1 v.e
              comm := by
                apply Prod.ext
                · change V.G0.comp v.iso.1 (V.d1.map (counit1 v.e)) =
                    V.G0.comp (F.f0.map (map0 _)) (eqToHom _)
                  erw [hmap0_apply, V.G0.assoc, V.G0.assoc, eqToHom_trans, eqToHom_refl, V.G0.comp_id]
                · change V.G0.comp v.iso.2 (V.d0.map (counit1 v.e)) =
                    V.G0.comp (F.f0.map (map0 _)) (eqToHom _)
                  erw [hmap0_apply, V.G0.assoc, V.G0.assoc, eqToHom_trans, eqToHom_refl, V.G0.comp_id] }
          naturality := fun {u v} β => by
            dsimp only [MapGrpd, HomotopyFiber, idGrpdFunctor, compGrpdFunctor, invMap, mapOnMapGrpd]
            congr 1
            exact hcounit1_nat β.fe }
      exact ⟨{ toFun := mapOnMapGrpd F x y, invFun := invMap, unitIso := unitIso, counitIso := counitIso }, rfl⟩

/-- Transport equivalence of mapping groupoids along equalities of endpoints. -/
private def mapGrpdTransport {Z : SimplicialGrpd} {x1 x2 y1 y2 : Z.G0.Obj}
    (hx : x1 = x2) (hy : y1 = y2) : GrpdEquiv (MapGrpd Z x1 y1) (MapGrpd Z x2 y2) where
  toFun :=
    { obj := fun u => { e := u.e, iso := (Z.G0.comp (eqToHom hx) u.iso.1, Z.G0.comp (eqToHom hy) u.iso.2) }
      map := fun α =>
        { fe := α.fe
          comm := Prod.ext
            (by have hc : Z.G0.comp _ (Z.d1.map α.fe) = _ := congrArg Prod.fst α.comm
                change Z.G0.comp (Z.G0.comp (eqToHom _) _) (Z.d1.map α.fe) = Z.G0.comp (eqToHom _) _
                exact (Z.G0.assoc _ _ _).trans (congrArg (Z.G0.comp _) hc))
            (by have hc : Z.G0.comp _ (Z.d0.map α.fe) = _ := congrArg Prod.snd α.comm
                change Z.G0.comp (Z.G0.comp (eqToHom _) _) (Z.d0.map α.fe) = Z.G0.comp (eqToHom _) _
                exact (Z.G0.assoc _ _ _).trans (congrArg (Z.G0.comp _) hc)) }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  invFun :=
    { obj := fun u => { e := u.e, iso := (Z.G0.comp (eqToHom hx.symm) u.iso.1, Z.G0.comp (eqToHom hy.symm) u.iso.2) }
      map := fun α =>
        { fe := α.fe
          comm := Prod.ext
            (by have hc : Z.G0.comp _ (Z.d1.map α.fe) = _ := congrArg Prod.fst α.comm
                change Z.G0.comp (Z.G0.comp (eqToHom _) _) (Z.d1.map α.fe) = Z.G0.comp (eqToHom _) _
                exact (Z.G0.assoc _ _ _).trans (congrArg (Z.G0.comp _) hc))
            (by have hc : Z.G0.comp _ (Z.d0.map α.fe) = _ := congrArg Prod.snd α.comm
                change Z.G0.comp (Z.G0.comp (eqToHom _) _) (Z.d0.map α.fe) = Z.G0.comp (eqToHom _) _
                exact (Z.G0.assoc _ _ _).trans (congrArg (Z.G0.comp _) hc)) }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  unitIso :=
    { app := fun u =>
        { fe := Z.G1.id u.e
          comm := Prod.ext
            (by change Z.G0.comp (Z.G0.comp (eqToHom hx.symm) (Z.G0.comp (eqToHom hx) u.iso.1)) (Z.d1.map (Z.G1.id u.e)) = u.iso.1
                erw [Z.d1.map_id, Z.G0.comp_id, ← Z.G0.assoc, eqToHom_trans, eqToHom_refl, Z.G0.id_comp])
            (by change Z.G0.comp (Z.G0.comp (eqToHom hy.symm) (Z.G0.comp (eqToHom hy) u.iso.2)) (Z.d0.map (Z.G1.id u.e)) = u.iso.2
                erw [Z.d0.map_id, Z.G0.comp_id, ← Z.G0.assoc, eqToHom_trans, eqToHom_refl, Z.G0.id_comp]) }
      naturality := fun α => by
        dsimp only [MapGrpd, HomotopyFiber, idGrpdFunctor, compGrpdFunctor]
        congr 1
        exact (Z.G1.id_comp α.fe).trans (Z.G1.comp_id α.fe).symm }
  counitIso :=
    { app := fun u =>
        { fe := Z.G1.id u.e
          comm := Prod.ext
            (by change Z.G0.comp u.iso.1 (Z.d1.map (Z.G1.id u.e)) = Z.G0.comp (eqToHom hx) (Z.G0.comp (eqToHom hx.symm) u.iso.1)
                erw [Z.d1.map_id, Z.G0.comp_id, ← Z.G0.assoc, eqToHom_trans, eqToHom_refl, Z.G0.id_comp])
            (by change Z.G0.comp u.iso.2 (Z.d0.map (Z.G1.id u.e)) = Z.G0.comp (eqToHom hy) (Z.G0.comp (eqToHom hy.symm) u.iso.2)
                erw [Z.d0.map_id, Z.G0.comp_id, ← Z.G0.assoc, eqToHom_trans, eqToHom_refl, Z.G0.id_comp]) }
      naturality := fun α => by
        dsimp only [MapGrpd, HomotopyFiber, idGrpdFunctor, compGrpdFunctor]
        congr 1
        exact (Z.G1.id_comp α.fe).trans (Z.G1.comp_id α.fe).symm }

/-- Commutativity of induced mapping-groupoid functors for a commuting square of simplicial
groupoid maps. -/
private def mapOnMapGrpd_square_natIso {W U V Z : SimplicialGrpd}
    (F1 : SimplicialGrpdMap W U) (F2 : SimplicialGrpdMap U Z)
    (G1 : SimplicialGrpdMap W V) (G2 : SimplicialGrpdMap V Z)
    (h0 : compGrpdFunctor F2.f0 F1.f0 = compGrpdFunctor G2.f0 G1.f0)
    (h1 : compGrpdFunctor F2.f1 F1.f1 = compGrpdFunctor G2.f1 G1.f1)
    (x y : W.G0.Obj) :
    GrpdNatIso
      (compGrpdFunctor (mapGrpdTransport (congrArg (fun K => K.obj x) h0) (congrArg (fun K => K.obj y) h0)).toFun
        (compGrpdFunctor (mapOnMapGrpd F2 (F1.f0.obj x) (F1.f0.obj y)) (mapOnMapGrpd F1 x y)))
      (compGrpdFunctor (mapOnMapGrpd G2 (G1.f0.obj x) (G1.f0.obj y)) (mapOnMapGrpd G1 x y)) where
  app u :=
    { fe := eqToHom (congrArg (fun K => K.obj u.e) h1)
      comm := by
        have hnat0_1 := eqToHom_naturality h0 u.iso.1
        have hnat0_0 := eqToHom_naturality h0 u.iso.2
        dsimp only [compGrpdFunctor] at hnat0_1 hnat0_0
        apply Prod.ext
        · change Z.G0.comp (Z.G0.comp (G2.f0.map (V.G0.comp (G1.f0.map u.iso.1) (eqToHom _))) (eqToHom _))
              (Z.d1.map (eqToHom _)) =
            Z.G0.comp (eqToHom _) (Z.G0.comp (F2.f0.map (U.G0.comp (F1.f0.map u.iso.1) (eqToHom _))) (eqToHom _))
          erw [G2.f0.map_comp, F2.f0.map_comp, eqToHom_map G2.f0, eqToHom_map F2.f0,
               eqToHom_map Z.d1, Z.G0.assoc, Z.G0.assoc, eqToHom_trans, eqToHom_trans,
               Z.G0.assoc (F2.f0.map _), eqToHom_trans, ← Z.G0.assoc, hnat0_1, Z.G0.assoc, eqToHom_trans]
        · change Z.G0.comp (Z.G0.comp (G2.f0.map (V.G0.comp (G1.f0.map u.iso.2) (eqToHom _))) (eqToHom _))
              (Z.d0.map (eqToHom _)) =
            Z.G0.comp (eqToHom _) (Z.G0.comp (F2.f0.map (U.G0.comp (F1.f0.map u.iso.2) (eqToHom _))) (eqToHom _))
          erw [G2.f0.map_comp, F2.f0.map_comp, eqToHom_map G2.f0, eqToHom_map F2.f0,
               eqToHom_map Z.d0, Z.G0.assoc, Z.G0.assoc, eqToHom_trans, eqToHom_trans,
               Z.G0.assoc (F2.f0.map _), eqToHom_trans, ← Z.G0.assoc, hnat0_0, Z.G0.assoc, eqToHom_trans] }
  naturality {u v} α := by
    dsimp only [MapGrpd, HomotopyFiber, compGrpdFunctor, mapGrpdTransport, mapOnMapGrpd]
    congr 1
    exact eqToHom_naturality h1 α.fe

private theorem part_A1
    (L : CSSReflection) (W W_hat : SimplicialGrpd) (j : SimplicialGrpdMap W W_hat)
    (hW : IsSegal W) (hWhat : IsSegal W_hat) (hComp : IsComplete W_hat) (hDK : IsDKEquiv j) :
    IsFullyFaithful (L.unit W) := by
  have hUnitWhat : IsFullyFaithful (L.unit W_hat) :=
    isFullyFaithful_of_levelwiseEquiv (L.unit W_hat) (L.unit_equiv_of_complete W_hat hWhat hComp)
  have hMapJ : IsFullyFaithful (L.map j) :=
    isFullyFaithful_of_levelwiseEquiv (L.map j) (L.map_equiv_of_dk j hW hWhat hDK)
  intro x y
  obtain ⟨ej, hej⟩ := hDK.1 x y
  obtain ⟨eu, heu⟩ := hUnitWhat (j.f0.obj x) (j.f0.obj y)
  obtain ⟨em, hem⟩ := hMapJ ((L.unit W).f0.obj x) ((L.unit W).f0.obj y)
  let h0 := L.unit_nat_f0 j
  let h1 := L.unit_nat_f1 j
  let eTr := mapGrpdTransport (congrArg (fun K => K.obj x) h0) (congrArg (fun K => K.obj y) h0)
  let eG : GrpdEquiv (MapGrpd (L.R W) ((L.unit W).f0.obj x) ((L.unit W).f0.obj y))
      (MapGrpd (L.R W_hat) ((L.unit W_hat).f0.obj (j.f0.obj x)) ((L.unit W_hat).f0.obj (j.f0.obj y))) :=
    grpdEquivTrans em eTr
  have heG : eG.toFun = compGrpdFunctor eTr.toFun (mapOnMapGrpd (L.map j) ((L.unit W).f0.obj x) ((L.unit W).f0.obj y)) :=
    congrArg (compGrpdFunctor eTr.toFun) hem
  let eGF : GrpdEquiv (MapGrpd W x y)
      (MapGrpd (L.R W_hat) ((L.unit W_hat).f0.obj (j.f0.obj x)) ((L.unit W_hat).f0.obj (j.f0.obj y))) :=
    grpdEquivTrans ej eu
  have heGF : eGF.toFun = compGrpdFunctor (mapOnMapGrpd (L.unit W_hat) (j.f0.obj x) (j.f0.obj y))
      (mapOnMapGrpd j x y) := by
    dsimp only [eGF, grpdEquivTrans]; rw [hej, heu]
  let α : GrpdNatIso
      (compGrpdFunctor (compGrpdFunctor eTr.toFun (mapOnMapGrpd (L.map j) _ _))
        (mapOnMapGrpd (L.unit W) x y))
      eGF.toFun :=
    natIsoTrans (mapOnMapGrpd_square_natIso (L.unit W) (L.map j) j (L.unit W_hat) h0 h1 x y)
      (natIsoOfEq heGF.symm)
  obtain ⟨eF, heF⟩ := grpdEquivOfCompLeft
    (mapOnMapGrpd (L.unit W) x y)
    (compGrpdFunctor eTr.toFun (mapOnMapGrpd (L.map j) ((L.unit W).f0.obj x) ((L.unit W).f0.obj y)))
    eG heG eGF α
  exact ⟨eF, heF⟩

/-!
## Section 3: Part A2 — Explicit First-Principles Rezk Completion for Every Small Category
-/

private theorem catIso_ext {C : SmallCat} {x y : C.Obj} {i j : CatIso C x y}
    (h : i.hom = j.hom) : i = j := by
  cases i with
  | mk h1 inv1 hi1 ih1 =>
    cases j with
    | mk h2 inv2 hi2 ih2 =>
      dsimp only at h
      subst h
      have hinv : inv1 = inv2 := by
        calc inv1 = C.comp inv1 (C.id y) := (C.comp_id inv1).symm
          _ = C.comp inv1 (C.comp h1 inv2) := by rw [ih2]
          _ = C.comp (C.comp inv1 h1) inv2 := (C.assoc _ _ _).symm
          _ = C.comp (C.id x) inv2 := by rw [hi1]
          _ = inv2 := C.id_comp inv2
      subst hinv
      rfl

private theorem discreteNerve_isSegal (C : SmallCat) : IsSegal (DiscreteNerve C) := by
  let invF : GrpdFunctor (HomotopyPullback (DiscreteNerve C).d0 (DiscreteNerve C).d1)
      (DiscreteNerve C).G2 :=
    { obj := fun p =>
        match p with
        | ⟨⟨sa, ta, ha⟩, ⟨sb, tb, hb⟩, ⟨h⟩⟩ =>
          have h' : ta = sb := h
          ⟨sa, ta, tb, ha, h'.symm ▸ hb⟩
      map := fun {p q} m =>
        ⟨by
          cases p with
          | mk pa pb piso =>
            cases q with
            | mk qa qb qiso =>
              cases m with
              | mk fa fb _ =>
                cases fa with
                | up hfa =>
                  cases fb with
                  | up hfb =>
                    dsimp only at hfa hfb
                    subst hfa; subst hfb; rfl⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let unitIso : GrpdNatIso (idGrpdFunctor (DiscreteNerve C).G2)
      (compGrpdFunctor invF (segalMap (DiscreteNerve C))) :=
    { app := fun c => ⟨by cases c; rfl⟩
      naturality := fun _ => rfl }
  let counitIso : GrpdNatIso (compGrpdFunctor (segalMap (DiscreteNerve C)) invF)
      (idGrpdFunctor (HomotopyPullback (DiscreteNerve C).d0 (DiscreteNerve C).d1)) :=
    { app := fun p =>
        { fa := ⟨by
            cases p with | mk a b iso =>
            cases a with | mk sa ta ha =>
            cases b with | mk sb tb hb =>
            cases iso with | up h =>
            have h' : ta = sb := h
            subst h'; rfl⟩
          fb := ⟨by
            cases p with | mk a b iso =>
            cases a with | mk sa ta ha =>
            cases b with | mk sb tb hb =>
            cases iso with | up h =>
            have h' : ta = sb := h
            subst h'; rfl⟩
          comm := rfl }
      naturality := fun {p q} m => by
        cases p; cases q; cases m; rfl }
  exact ⟨{ toFun := segalMap (DiscreteNerve C), invFun := invF,
           unitIso := unitIso, counitIso := counitIso }, rfl⟩

private theorem rezkNerve_isSegal (C : SmallCat) : IsSegal (RezkNerve C) := by
  let invF : GrpdFunctor (HomotopyPullback (RezkNerve C).d0 (RezkNerve C).d1)
      (RezkNerve C).G2 :=
    { obj := fun p => ⟨p.a.src, p.a.tgt, p.b.tgt, p.a.hom, C.comp p.b.hom p.iso.hom⟩
      map := fun {p q} m =>
        { i0 := m.fa.srcIso
          i1 := m.fa.tgtIso
          i2 := m.fb.tgtIso
          comm01 := m.fa.comm
          comm12 := by
            let pa : CatArr C := p.a
            let pb : CatArr C := p.b
            let qa : CatArr C := q.a
            let qb : CatArr C := q.b
            let pi : CatIso C pa.tgt pb.src := p.iso
            let qi : CatIso C qa.tgt qb.src := q.iso
            let fa : CoreArrHom C pa qa := m.fa
            let fb : CoreArrHom C pb qb := m.fb
            have hcm : C.comp fb.srcIso.hom pi.hom = C.comp qi.hom fa.tgtIso.hom :=
              congrArg CatIso.hom m.comm
            change C.comp fb.tgtIso.hom (C.comp pb.hom pi.hom) =
              C.comp (C.comp qb.hom qi.hom) fa.tgtIso.hom
            rw [← C.assoc, fb.comm, C.assoc, hcm, ← C.assoc] }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let unitIso : GrpdNatIso (idGrpdFunctor (RezkNerve C).G2)
      (compGrpdFunctor invF (segalMap (RezkNerve C))) :=
    { app := fun c =>
        { i0 := (CoreGrpd C).id c.x0
          i1 := (CoreGrpd C).id c.x1
          i2 := (CoreGrpd C).id c.x2
          comm01 := by
            change C.comp (C.id c.x1) c.f01 = C.comp c.f01 (C.id c.x0)
            rw [C.id_comp, C.comp_id]
          comm12 := by
            change C.comp (C.id c.x2) c.f12 = C.comp (C.comp c.f12 (C.id c.x1)) (C.id c.x1)
            rw [C.id_comp, C.comp_id, C.comp_id] }
      naturality := fun {c d} α => by
        dsimp only [RezkNerve, CoreComp2Grpd, idGrpdFunctor, compGrpdFunctor, invF, segalMap]
        congr 1
        · exact ((CoreGrpd C).id_comp α.i0).trans ((CoreGrpd C).comp_id α.i0).symm
        · exact ((CoreGrpd C).id_comp α.i1).trans ((CoreGrpd C).comp_id α.i1).symm
        · exact ((CoreGrpd C).id_comp α.i2).trans ((CoreGrpd C).comp_id α.i2).symm }
  let counitIso : GrpdNatIso (compGrpdFunctor (segalMap (RezkNerve C)) invF)
      (idGrpdFunctor (HomotopyPullback (RezkNerve C).d0 (RezkNerve C).d1)) :=
    { app := fun p =>
        { fa := (CoreArrGrpd C).id p.a
          fb := { srcIso := p.iso
                  tgtIso := (CoreGrpd C).id p.b.tgt
                  comm := by
                    change C.comp (C.id p.b.tgt) (C.comp p.b.hom p.iso.hom) = C.comp p.b.hom p.iso.hom
                    exact C.id_comp _ }
          comm := by
            dsimp only [RezkNerve, segalMap, invF, idGrpdFunctor, CoreArrGrpd, eqToHom]
            rfl }
      naturality := fun {p q} m => by
        dsimp only [HomotopyPullback, RezkNerve, CoreArrGrpd, idGrpdFunctor, compGrpdFunctor, invF, segalMap]
        congr 1
        · congr 1
          · exact ((CoreGrpd C).id_comp m.fa.srcIso).trans ((CoreGrpd C).comp_id m.fa.srcIso).symm
          · exact ((CoreGrpd C).id_comp m.fa.tgtIso).trans ((CoreGrpd C).comp_id m.fa.tgtIso).symm
        · congr 1
          · exact m.comm.symm
          · exact ((CoreGrpd C).id_comp m.fb.tgtIso).trans ((CoreGrpd C).comp_id m.fb.tgtIso).symm }
  exact ⟨{ toFun := segalMap (RezkNerve C), invFun := invF,
           unitIso := unitIso, counitIso := counitIso }, rfl⟩

/-- Constructive extraction of a categorical isomorphism from a homotopy-equivalence witness
in `RezkNerve C`. -/
private def rezkHoEquivToIso (C : SmallCat) (a : (RezkNerve C).G1.Obj)
    (w : HoEquivWitness (RezkNerve C) a) :
    { i : CatIso C a.src a.tgt // i.hom = a.hom } := by
  let a' : CatArr C := a
  let σL : CatComp2 C := w.σL
  let hL22 : CoreArrHom C ⟨σL.x0, σL.x1, σL.f01⟩ a' := w.hL22
  let hL21 : CoreArrHom C ⟨σL.x0, σL.x2, C.comp σL.f12 σL.f01⟩ ⟨a'.src, a'.src, C.id a'.src⟩ := w.hL21
  let σR : CatComp2 C := w.σR
  let hR20 : CoreArrHom C ⟨σR.x1, σR.x2, σR.f12⟩ a' := w.hR20
  let hR21 : CoreArrHom C ⟨σR.x0, σR.x2, C.comp σR.f12 σR.f01⟩ ⟨a'.tgt, a'.tgt, C.id a'.tgt⟩ := w.hR21
  let invL : C.Hom a'.tgt a'.src :=
    C.comp hL22.srcIso.hom
      (C.comp hL21.srcIso.inv
        (C.comp hL21.tgtIso.hom
          (C.comp σL.f12 hL22.tgtIso.inv)))
  have hinvL : C.comp invL a'.hom = C.id a'.src := by
    have hL22c : C.comp hL22.tgtIso.hom σL.f01 = C.comp a'.hom hL22.srcIso.hom := hL22.comm
    have h1 : C.comp hL22.tgtIso.inv (C.comp a'.hom hL22.srcIso.hom) = σL.f01 := by
      rw [← hL22c, ← C.assoc, hL22.tgtIso.inv_hom, C.id_comp]
    have h2 : C.comp hL21.tgtIso.hom (C.comp σL.f12 σL.f01) = hL21.srcIso.hom := by
      have hc : C.comp hL21.tgtIso.hom (C.comp σL.f12 σL.f01) =
          C.comp (C.id a'.src) hL21.srcIso.hom := hL21.comm
      rw [C.id_comp] at hc
      exact hc
    calc C.comp invL a'.hom
        = C.comp (C.comp invL a'.hom) (C.id a'.src) := (C.comp_id _).symm
      _ = C.comp (C.comp invL a'.hom) (C.comp hL22.srcIso.hom hL22.srcIso.inv) := by
            rw [hL22.srcIso.hom_inv]
      _ = C.comp hL22.srcIso.hom
            (C.comp hL21.srcIso.inv
              (C.comp (C.comp hL21.tgtIso.hom
                (C.comp σL.f12 (C.comp hL22.tgtIso.inv (C.comp a'.hom hL22.srcIso.hom))))
                hL22.srcIso.inv)) := by
            dsimp only [invL]; simp only [C.assoc]
      _ = C.comp hL22.srcIso.hom
            (C.comp (C.comp hL21.srcIso.inv hL21.srcIso.hom) hL22.srcIso.inv) := by
            rw [h1, h2, C.assoc]
      _ = C.id a'.src := by
            rw [hL21.srcIso.inv_hom, C.id_comp, hL22.srcIso.hom_inv]
  let invR : C.Hom a'.tgt a'.src :=
    C.comp hR20.srcIso.hom
      (C.comp σR.f01
        (C.comp hR21.srcIso.inv
          (C.comp hR21.tgtIso.hom hR20.tgtIso.inv)))
  have hinvR : C.comp a'.hom invR = C.id a'.tgt := by
    have h1 : C.comp a'.hom hR20.srcIso.hom = C.comp hR20.tgtIso.hom σR.f12 :=
      hR20.comm.symm
    have h2 : C.comp hR21.tgtIso.hom (C.comp σR.f12 σR.f01) = hR21.srcIso.hom := by
      have hc : C.comp hR21.tgtIso.hom (C.comp σR.f12 σR.f01) =
          C.comp (C.id a'.tgt) hR21.srcIso.hom := hR21.comm
      rw [C.id_comp] at hc
      exact hc
    calc C.comp a'.hom invR
        = C.comp (C.comp a'.hom hR20.srcIso.hom)
            (C.comp σR.f01 (C.comp hR21.srcIso.inv
              (C.comp hR21.tgtIso.hom hR20.tgtIso.inv))) := by
            dsimp only [invR]; simp only [C.assoc]
      _ = C.comp hR20.tgtIso.hom
            (C.comp (C.comp σR.f12 σR.f01)
              (C.comp hR21.srcIso.inv
                (C.comp hR21.tgtIso.hom hR20.tgtIso.inv))) := by
            rw [h1]; simp only [C.assoc]
      _ = C.comp hR20.tgtIso.hom
            (C.comp (C.comp hR21.tgtIso.inv (C.comp hR21.tgtIso.hom (C.comp σR.f12 σR.f01)))
              (C.comp hR21.srcIso.inv
                (C.comp hR21.tgtIso.hom hR20.tgtIso.inv))) := by
            rw [← C.assoc hR21.tgtIso.inv, hR21.tgtIso.inv_hom, C.id_comp]
      _ = C.comp hR20.tgtIso.hom
            (C.comp hR21.tgtIso.inv
              (C.comp (C.comp hR21.srcIso.hom hR21.srcIso.inv)
                (C.comp hR21.tgtIso.hom hR20.tgtIso.inv))) := by
            rw [h2]; simp only [C.assoc]
      _ = C.id a'.tgt := by
            rw [hR21.srcIso.hom_inv, C.id_comp, ← C.assoc hR21.tgtIso.inv,
                hR21.tgtIso.inv_hom, C.id_comp, hR20.tgtIso.hom_inv]
  have hLR : invL = invR := by
    calc invL = C.comp invL (C.id a'.tgt) := (C.comp_id _).symm
      _ = C.comp invL (C.comp a'.hom invR) := by rw [hinvR]
      _ = C.comp (C.comp invL a'.hom) invR := (C.assoc _ _ _).symm
      _ = C.comp (C.id a'.src) invR := by rw [hinvL]
      _ = invR := C.id_comp _
  exact ⟨{ hom := a'.hom, inv := invL, inv_hom := hinvL, hom_inv := hLR ▸ hinvR }, rfl⟩

private theorem rezkNerve_isComplete (C : SmallCat) : IsComplete (RezkNerve C) := by
  let invF : GrpdFunctor (HoEquivGrpd (RezkNerve C)) (CoreGrpd C) :=
    { obj := fun u => u.1.src
      map := fun α => α.srcIso
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let unitIso : GrpdNatIso (idGrpdFunctor (CoreGrpd C))
      (compGrpdFunctor invF (s0ToHoEquiv (RezkNerve C))) :=
    natIsoRefl (idGrpdFunctor (CoreGrpd C))
  let counitIso : GrpdNatIso (compGrpdFunctor (s0ToHoEquiv (RezkNerve C)) invF)
      (idGrpdFunctor (HoEquivGrpd (RezkNerve C))) :=
    { app := fun u =>
        { srcIso := (CoreGrpd C).id u.1.src
          tgtIso := (rezkHoEquivToIso C u.1 u.2).1
          comm := by
            change C.comp (rezkHoEquivToIso C u.1 u.2).1.hom (C.id u.1.src) =
              C.comp u.1.hom (C.id u.1.src)
            rw [(rezkHoEquivToIso C u.1 u.2).2] }
      naturality := fun {u v} α => by
        dsimp only [HoEquivGrpd, RezkNerve, CoreArrGrpd, idGrpdFunctor, compGrpdFunctor,
                    s0ToHoEquiv, invF]
        congr 1
        · exact ((CoreGrpd C).id_comp α.srcIso).trans ((CoreGrpd C).comp_id α.srcIso).symm
        · apply catIso_ext
          change C.comp (rezkHoEquivToIso C v.1 v.2).1.hom α.srcIso.hom =
                 C.comp α.tgtIso.hom (rezkHoEquivToIso C u.1 u.2).1.hom
          rw [(rezkHoEquivToIso C u.1 u.2).2, (rezkHoEquivToIso C v.1 v.2).2]
          exact α.comm.symm }
  exact ⟨{ toFun := s0ToHoEquiv (RezkNerve C), invFun := invF,
           unitIso := unitIso, counitIso := counitIso }, rfl⟩

private theorem rezkMap_hom_eq {C : SmallCat} {x y : C.Obj}
    {u v : (MapGrpd (RezkNerve C) x y).Obj} (α : (MapGrpd (RezkNerve C) x y).Hom u v) :
    C.comp u.iso.2.hom (C.comp u.e.hom u.iso.1.inv) =
    C.comp v.iso.2.hom (C.comp v.e.hom v.iso.1.inv) := by
  let u1 : CatIso C u.e.src x := u.iso.1
  let u2 : CatIso C u.e.tgt y := u.iso.2
  let v1 : CatIso C v.e.src x := v.iso.1
  let v2 : CatIso C v.e.tgt y := v.iso.2
  let fs : CatIso C u.e.src v.e.src := α.fe.srcIso
  let ft : CatIso C u.e.tgt v.e.tgt := α.fe.tgtIso
  have hfe : C.comp ft.hom u.e.hom = C.comp v.e.hom fs.hom := α.fe.comm
  have h1 : C.comp v1.hom fs.hom = u1.hom := congrArg (fun p => p.1.hom) α.comm
  have h2 : C.comp v2.hom ft.hom = u2.hom := congrArg (fun p => p.2.hom) α.comm
  have h1' : C.comp fs.hom u1.inv = v1.inv := by
    calc C.comp fs.hom u1.inv
        = C.comp (C.id v.e.src) (C.comp fs.hom u1.inv) := (C.id_comp _).symm
      _ = C.comp (C.comp v1.inv v1.hom) (C.comp fs.hom u1.inv) := by rw [v1.inv_hom]
      _ = C.comp v1.inv (C.comp (C.comp v1.hom fs.hom) u1.inv) := by rw [C.assoc, C.assoc]
      _ = C.comp v1.inv (C.comp u1.hom u1.inv) := by rw [h1]
      _ = v1.inv := by rw [u1.hom_inv, C.comp_id]
  change C.comp u2.hom (C.comp u.e.hom u1.inv) = C.comp v2.hom (C.comp v.e.hom v1.inv)
  calc C.comp u2.hom (C.comp u.e.hom u1.inv)
      = C.comp (C.comp v2.hom ft.hom) (C.comp u.e.hom u1.inv) := by rw [h2]
    _ = C.comp v2.hom (C.comp (C.comp ft.hom u.e.hom) u1.inv) := by rw [C.assoc, C.assoc]
    _ = C.comp v2.hom (C.comp (C.comp v.e.hom fs.hom) u1.inv) := by rw [hfe]
    _ = C.comp v2.hom (C.comp v.e.hom (C.comp fs.hom u1.inv)) := by rw [C.assoc]
    _ = C.comp v2.hom (C.comp v.e.hom v1.inv) := by rw [h1']

private def rezkMapEquivDisc (C : SmallCat) (x y : C.Obj) :
    GrpdEquiv (MapGrpd (RezkNerve C) x y) (DiscreteGrpd (C.Hom x y)) where
  toFun :=
    { obj := fun u => C.comp u.iso.2.hom (C.comp u.e.hom u.iso.1.inv)
      map := fun α => ⟨rezkMap_hom_eq α⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  invFun :=
    { obj := fun f =>
        { e := ⟨x, y, f⟩
          iso := ((CoreGrpd C).id x, (CoreGrpd C).id y) }
      map := fun {f g} h =>
        eqToHom (by cases h.down; rfl)
      map_id := fun _ => rfl
      map_comp := fun {f g k} h2 h1 => by
        cases h1.down; cases h2.down
        exact ((MapGrpd (RezkNerve C) x y).id_comp _).symm }
  unitIso :=
    { app := fun u =>
        { fe :=
            { srcIso := u.iso.1
              tgtIso := u.iso.2
              comm := by
                let u1 : CatIso C u.e.src x := u.iso.1
                let u2 : CatIso C u.e.tgt y := u.iso.2
                change C.comp u2.hom u.e.hom =
                  C.comp (C.comp u2.hom (C.comp u.e.hom u1.inv)) u1.hom
                rw [C.assoc, C.assoc, u1.inv_hom, C.comp_id] }
          comm := by
            apply Prod.ext
            · exact (CoreGrpd C).id_comp u.iso.1
            · exact (CoreGrpd C).id_comp u.iso.2 }
      naturality := fun {u v} α => by
        dsimp only [MapGrpd, HomotopyFiber, RezkNerve, CoreArrGrpd, idGrpdFunctor, compGrpdFunctor]
        congr 1
        have heq := rezkMap_hom_eq α
        have hsrc : ∀ (f1 f2 : C.Hom x y) (h : f1 = f2),
            (@eqToHom (MapGrpd (RezkNerve C) x y)
              ⟨⟨x, y, f1⟩, ((CoreGrpd C).id x, (CoreGrpd C).id y)⟩
              ⟨⟨x, y, f2⟩, ((CoreGrpd C).id x, (CoreGrpd C).id y)⟩
              (by cases h; rfl)).fe.srcIso = (CoreGrpd C).id x := by
          intro f1 f2 h; cases h; rfl
        have htgt : ∀ (f1 f2 : C.Hom x y) (h : f1 = f2),
            (@eqToHom (MapGrpd (RezkNerve C) x y)
              ⟨⟨x, y, f1⟩, ((CoreGrpd C).id x, (CoreGrpd C).id y)⟩
              ⟨⟨x, y, f2⟩, ((CoreGrpd C).id x, (CoreGrpd C).id y)⟩
              (by cases h; rfl)).fe.tgtIso = (CoreGrpd C).id y := by
          intro f1 f2 h; cases h; rfl
        congr 1
        · erw [hsrc _ _ heq, (CoreGrpd C).id_comp]
          exact congrArg Prod.fst α.comm
        · erw [htgt _ _ heq, (CoreGrpd C).id_comp]
          exact congrArg Prod.snd α.comm }
  counitIso :=
    { app := fun f =>
        ⟨by
          let f' : C.Hom x y := f
          change C.comp (C.id y) (C.comp f' (C.id x)) = f'
          rw [C.comp_id, C.id_comp]⟩
      naturality := fun _ => rfl }

private def discMapEquivDisc (C : SmallCat) (x y : C.Obj) :
    GrpdEquiv (MapGrpd (DiscreteNerve C) x y) (DiscreteGrpd (C.Hom x y)) where
  toFun :=
    { obj := fun u =>
        match u with
        | ⟨⟨s, t, f⟩, (⟨h1⟩, ⟨h0⟩)⟩ =>
          have h1' : s = x := h1
          have h0' : t = y := h0
          h0' ▸ h1' ▸ f
      map := fun {u v} α =>
        ⟨by
          cases u with | mk eu iu =>
          cases v with | mk ev iv =>
          cases α with | mk fe _ =>
          cases fe with | up hfe =>
          dsimp only at hfe; subst hfe; rfl⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  invFun :=
    { obj := fun f => ⟨⟨x, y, f⟩, (⟨rfl⟩, ⟨rfl⟩)⟩
      map := fun {f g} h =>
        { fe := ⟨by cases h.down; rfl⟩
          comm := rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  unitIso :=
    { app := fun u =>
        { fe := ⟨by
            cases u with | mk eu iu =>
            cases eu with | mk s t f =>
            cases iu with | mk i1 i0 =>
            cases i1 with | up h1 =>
            cases i0 with | up h0 =>
            have h1' : s = x := h1
            have h0' : t = y := h0
            subst h1'; subst h0'; rfl⟩
          comm := rfl }
      naturality := fun _ => rfl }
  counitIso :=
    { app := fun _ => ⟨rfl⟩
      naturality := fun _ => rfl }

private theorem nerveToRezk_isDKEquiv (C : SmallCat) : IsDKEquiv (nerveToRezk C) := by
  constructor
  · intro x y
    let eR := rezkMapEquivDisc C x y
    let eD := discMapEquivDisc C x y
    let α : GrpdNatIso (compGrpdFunctor eR.toFun (mapOnMapGrpd (nerveToRezk C) x y)) eD.toFun :=
      { app := fun u =>
          ⟨by
            cases u with | mk eu iu =>
            cases eu with | mk s t f =>
            cases iu with | mk i1 i0 =>
            cases i1 with | up h1 =>
            cases i0 with | up h0 =>
            have h1' : s = x := h1
            have h0' : t = y := h0
            subst h1'; subst h0'
            change C.comp (C.comp (C.id t) (C.id t)) (C.comp f (C.comp (C.id s) (C.id s))) = f
            rw [C.id_comp, C.id_comp, C.id_comp, C.comp_id]⟩
        naturality := fun _ => rfl }
    obtain ⟨eF, heF⟩ := grpdEquivOfCompLeft
      (mapOnMapGrpd (nerveToRezk C) x y) eR.toFun eR rfl eD α
    exact ⟨eF, heF⟩
  · intro v
    refine ⟨v, (RezkNerve C).s0.obj v, ⟨((s0ToHoEquiv (RezkNerve C)).obj v).2⟩,
            ⟨(CoreGrpd C).id v⟩, ⟨(CoreGrpd C).id v⟩⟩

private theorem part_A2 (C : SmallCat) :
    IsSegal (DiscreteNerve C) ∧
    IsSegal (RezkNerve C) ∧
    IsComplete (RezkNerve C) ∧
    IsDKEquiv (nerveToRezk C) ∧
    (∀ x y : C.Obj, Nonempty (GrpdEquiv (MapGrpd (RezkNerve C) x y) (DiscreteGrpd (C.Hom x y)))) :=
  ⟨discreteNerve_isSegal C, rezkNerve_isSegal C, rezkNerve_isComplete C,
   nerveToRezk_isDKEquiv C, fun x y => ⟨rezkMapEquivDisc C x y⟩⟩

/-!
## Section 4: Part B — Strict Non-Completeness Separation on the Walking Isomorphism `I`
-/

private theorem walkingIso_discrete_not_complete : ¬ IsComplete (DiscreteNerve WalkingIsoCat) := by
  intro ⟨e, he⟩
  let f : CatArr WalkingIsoCat := ⟨false, true, PUnit.unit⟩
  let g : CatArr WalkingIsoCat := ⟨true, false, PUnit.unit⟩
  let w : HoEquivWitness (DiscreteNerve WalkingIsoCat) f :=
    { gL := g
      σL := ⟨false, true, false, PUnit.unit, PUnit.unit⟩
      hL22 := ⟨rfl⟩
      hL20 := ⟨rfl⟩
      hL21 := ⟨rfl⟩
      gR := g
      σR := ⟨true, false, true, PUnit.unit, PUnit.unit⟩
      hR22 := ⟨rfl⟩
      hR20 := ⟨rfl⟩
      hR21 := ⟨rfl⟩ }
  let u : (HoEquivGrpd (DiscreteNerve WalkingIsoCat)).Obj := ⟨f, w⟩
  have hcou : (DiscreteNerve WalkingIsoCat).G1.Hom
      ((s0ToHoEquiv (DiscreteNerve WalkingIsoCat)).obj (e.invFun.obj u)).1 u.1 :=
    he ▸ e.counitIso.app u
  have heq : CatArr.mk (e.invFun.obj u) (e.invFun.obj u) PUnit.unit = f := hcou.down
  have hsrc : e.invFun.obj u = false := congrArg CatArr.src heq
  have htgt : e.invFun.obj u = true := congrArg CatArr.tgt heq
  have hft : false = true := hsrc.symm.trans htgt
  cases hft

private theorem walkingIso_f0_not_equiv :
    ¬ (∃ e : GrpdEquiv (DiscreteNerve WalkingIsoCat).G0 (RezkNerve WalkingIsoCat).G0,
        e.toFun = (nerveToRezk WalkingIsoCat).f0) := by
  intro ⟨e, he⟩
  let iso : CatIso WalkingIsoCat false true := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  have hhom : (DiscreteNerve WalkingIsoCat).G0.Hom false true :=
    grpdEquivHomInv e (he.symm ▸ iso)
  cases hhom.down

private theorem part_B :
    IsSegal (DiscreteNerve WalkingIsoCat) ∧
    ¬ IsComplete (DiscreteNerve WalkingIsoCat) ∧
    IsComplete (RezkNerve WalkingIsoCat) ∧
    ¬ (∃ e : GrpdEquiv (DiscreteNerve WalkingIsoCat).G0 (RezkNerve WalkingIsoCat).G0,
         e.toFun = (nerveToRezk WalkingIsoCat).f0) ∧
    IsDKEquiv (nerveToRezk WalkingIsoCat) :=
  ⟨discreteNerve_isSegal WalkingIsoCat,
   walkingIso_discrete_not_complete,
   rezkNerve_isComplete WalkingIsoCat,
   walkingIso_f0_not_equiv,
   nerveToRezk_isDKEquiv WalkingIsoCat⟩

/-!
## Section 5: Part C — Sharpness (Necessity of the Segal Condition on the 2-Spine `Λ²₁`)
-/

private theorem spine2_not_segal : ¬ IsSegal Spine2 := by
  intro ⟨e, he⟩
  let e01 : Spine2Edge := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide⟩
  let e12 : Spine2Edge := ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide⟩
  let p : HomotopyPullbackObj Spine2.d0 Spine2.d1 := ⟨e01, e12, ⟨rfl⟩⟩
  let t : Spine2Tri := e.invFun.obj p
  have hcou : HomotopyPullbackHom ((segalMap Spine2).obj t) p :=
    he ▸ e.counitIso.app p
  have hfa : Spine2.d22.obj t = e01 := hcou.fa.down
  have hfb : Spine2.d20.obj t = e12 := hcou.fb.down
  have hx0 : t.x0.val = 0 := congrArg (fun e => e.src.val) hfa
  have hx2 : t.x2.val = 2 := congrArg (fun e => e.tgt.val) hfb
  have hstep := t.step02
  omega

private theorem spine2_map_not_equiv :
    ¬ Nonempty (GrpdEquiv
      (MapGrpd Spine2 ⟨0, by omega⟩ ⟨2, by omega⟩)
      (MapGrpd (RezkNerve Ordinal2Cat) ⟨0, by omega⟩ ⟨2, by omega⟩)) := by
  intro ⟨e⟩
  let u : (MapGrpd (RezkNerve Ordinal2Cat) ⟨0, by omega⟩ ⟨2, by omega⟩).Obj :=
    { e := ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ⟨by decide⟩⟩
      iso := ((CoreGrpd Ordinal2Cat).id ⟨0, by omega⟩, (CoreGrpd Ordinal2Cat).id ⟨2, by omega⟩) }
  let v := e.invFun.obj u
  have hsrc : v.e.src = ⟨0, by omega⟩ := v.iso.1.down
  have htgt : v.e.tgt = ⟨2, by omega⟩ := v.iso.2.down
  have hstep := v.e.step
  rw [hsrc, htgt] at hstep
  exact Nat.not_succ_le_self 1 hstep

private theorem part_C :
    ¬ IsSegal Spine2 ∧
    ¬ Nonempty (GrpdEquiv
      (MapGrpd Spine2 ⟨0, by omega⟩ ⟨2, by omega⟩)
      (MapGrpd (RezkNerve Ordinal2Cat) ⟨0, by omega⟩ ⟨2, by omega⟩)) :=
  ⟨spine2_not_segal, spine2_map_not_equiv⟩

end OMA.S_mo_440037.Proof

theorem OMA.solution : type_of% @OMA.S_mo_440037.main :=
  ⟨OMA.S_mo_440037.Proof.part_A1,
   OMA.S_mo_440037.Proof.part_A2,
   OMA.S_mo_440037.Proof.part_B,
   OMA.S_mo_440037.Proof.part_C⟩
