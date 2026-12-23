import OMAStatements.S_mo_438484

namespace OMA.S_mo_438484

/-! ### Helper lemmas for `SimpCat`, `SimpNatIso`, and transport -/

private theorem deg0_id (S : SimpCat) (n : Nat) (a : S.Obj) :
    S.deg0 n (S.id 0 a) = S.id n a := by
  unfold SimpCat.deg0
  exact S.sMap_id_hom (SimplexMap.constDeg n) a

private theorem deg0_comp (S : SimpCat) (n : Nat) {a b c : S.Obj}
    (g : S.Hom 0 b c) (f : S.Hom 0 a b) :
    S.deg0 n (S.comp 0 g f) = S.comp n (S.deg0 n g) (S.deg0 n f) := by
  unfold SimpCat.deg0
  exact S.sMap_comp_hom (SimplexMap.constDeg n) g f

private theorem sMap_deg0 (S : SimpCat) {m n : Nat} (θ : SimplexMap m n) {a b : S.Obj}
    (f : S.Hom 0 a b) :
    S.sMap θ (S.deg0 n f) = S.deg0 m f := by
  unfold SimpCat.deg0
  rw [← S.sMap_comp]
  have h : SimplexMap.comp (SimplexMap.constDeg n) θ = SimplexMap.constDeg m := by
    cases θ; rfl
  rw [h]

private theorem functor_onHom_deg0 {A B : SimpCat} (F : SimpFunctor A B) (n : Nat)
    {a b : A.Obj} (f : A.Hom 0 a b) :
    F.onHom n (A.deg0 n f) = B.deg0 n (F.onHom 0 f) := by
  unfold SimpCat.deg0
  exact F.map_sMap (SimplexMap.constDeg n) f

private theorem iso_bwd_fwd_deg0 {A B : SimpCat} {F G : SimpFunctor A B}
    (e : SimpNatIso F G) (n : Nat) (a : A.Obj) :
    B.comp n (B.deg0 n (e.bwd.comp0 a)) (B.deg0 n (e.fwd.comp0 a)) = B.id n (F.onObj a) := by
  rw [← deg0_comp, e.bwd_fwd a, deg0_id]

private theorem iso_fwd_bwd_deg0 {A B : SimpCat} {F G : SimpFunctor A B}
    (e : SimpNatIso F G) (n : Nat) (a : A.Obj) :
    B.comp n (B.deg0 n (e.fwd.comp0 a)) (B.deg0 n (e.bwd.comp0 a)) = B.id n (G.onObj a) := by
  rw [← deg0_comp, e.fwd_bwd a, deg0_id]

private theorem simpFunctor_ext {A B : SimpCat} {F G : SimpFunctor A B}
    (hObj : F.onObj = G.onObj)
    (hHom : ∀ (n : Nat) (a b : A.Obj) (σ : A.Hom n a b),
      (hObj ▸ F.onHom n σ : B.Hom n (G.onObj a) (G.onObj b)) = G.onHom n σ) :
    F = G := by
  cases F with
  | mk onObj1 onHom1 _ _ _ =>
    cases G with
    | mk onObj2 onHom2 _ _ _ =>
      dsimp only at hObj hHom
      cases hObj
      have hHomEq : onHom1 = onHom2 := by
        funext n a b σ
        exact hHom n a b σ
      cases hHomEq
      rfl

/-! ### Rectification construction `rectStrict2Functor` -/

/-- Objects of the rectified simplicial category `G(x)`: triples `(w, f : w → x, a ∈ F(w))`. -/
private structure RectObj {C : Strict2Cat} (F : PseudoFunctorSCat C) (x : C.Obj) where
  src : C.Obj
  mor : C.Hom1 src x
  obj : (F.obj src).Obj

/-- Evaluation map `RectObj F x → (F.obj x).Obj`. -/
private abbrev RectObj.eval {C : Strict2Cat} {F : PseudoFunctorSCat C} {x : C.Obj}
    (u : RectObj F x) : (F.obj x).Obj :=
  (F.on1 u.mor).onObj u.obj

/-- The rectified simplicial category `G(x)` for each `x : C.Obj`. -/
private abbrev rectObjCat {C : Strict2Cat} (F : PseudoFunctorSCat C) (x : C.Obj) : SimpCat where
  Obj := RectObj F x
  Hom := fun n u v => (F.obj x).Hom n u.eval v.eval
  sMap := fun {_ _ _ _} θ σ => (F.obj x).sMap θ σ
  sMap_id := fun {_ _ _} σ => (F.obj x).sMap_id σ
  sMap_comp := fun {_ _ _ _ _} g f σ => (F.obj x).sMap_comp g f σ
  id := fun n u => (F.obj x).id n u.eval
  comp := fun n {_ _ _} τ σ => (F.obj x).comp n τ σ
  sMap_id_hom := fun {_ _} θ u => (F.obj x).sMap_id_hom θ u.eval
  sMap_comp_hom := fun {_ _ _ _ _} θ τ σ => (F.obj x).sMap_comp_hom θ τ σ
  id_comp := fun n {_ _} σ => (F.obj x).id_comp n σ
  comp_id := fun n {_ _} σ => (F.obj x).comp_id n σ
  comp_assoc := fun n {_ _ _ _} υ τ σ => (F.obj x).comp_assoc n υ τ σ

/-- Action of a 1-morphism `g : x → y` on `rectObjCat F x → rectObjCat F y`. -/
private def rectOn1 {C : Strict2Cat} (F : PseudoFunctorSCat C) {x y : C.Obj} (g : C.Hom1 x y) :
    SimpFunctor (rectObjCat F x) (rectObjCat F y) where
  onObj := fun u => ⟨u.src, C.comp1 g u.mor, u.obj⟩
  onHom := fun n {u v} σ =>
    (F.obj y).comp n
      ((F.obj y).deg0 n ((F.compositor g v.mor).fwd.comp0 v.obj))
      ((F.obj y).comp n
        ((F.on1 g).onHom n σ)
        ((F.obj y).deg0 n ((F.compositor g u.mor).bwd.comp0 u.obj)))
  map_sMap := fun {_ _ u v} θ σ => by
    dsimp only [rectObjCat]
    rw [(F.obj y).sMap_comp_hom, (F.obj y).sMap_comp_hom, sMap_deg0, sMap_deg0, (F.on1 g).map_sMap]
  map_id := fun n u => by
    dsimp only [rectObjCat]
    rw [(F.on1 g).map_id, (F.obj y).id_comp, iso_fwd_bwd_deg0]
  map_comp := fun n {u v w} τ σ => by
    dsimp only [rectObjCat]
    rw [(F.on1 g).map_comp]
    rw [(F.obj y).comp_assoc, (F.obj y).comp_assoc]
    congr 1
    rw [(F.obj y).comp_assoc n ((F.on1 g).onHom n τ),
        ← (F.obj y).comp_assoc n ((F.obj y).deg0 n ((F.compositor g v.mor).bwd.comp0 v.obj)),
        iso_bwd_fwd_deg0, (F.obj y).id_comp]

/-- Action of a 2-morphism `α : f ⇒ f'` on `rectOn1 F f ⇒ rectOn1 F f'`. -/
private def rectOn2 {C : Strict2Cat} (F : PseudoFunctorSCat C) {x y : C.Obj}
    {f f' : C.Hom1 x y} (α : C.Hom2 f f') :
    SimpNatTrans (rectOn1 F f) (rectOn1 F f') where
  comp0 := fun u => (F.on2 (C.hComp α (C.id2 u.mor))).comp0 u.obj
  naturality := fun n {u v} σ => by
    dsimp only [rectObjCat, rectOn1]
    have hnat : ∀ (w : RectObj F x),
        (F.obj y).comp n
          ((F.obj y).deg0 n ((F.on2 (C.hComp α (C.id2 w.mor))).comp0 w.obj))
          ((F.obj y).deg0 n ((F.compositor f w.mor).fwd.comp0 w.obj)) =
        (F.obj y).comp n
          ((F.obj y).deg0 n ((F.compositor f' w.mor).fwd.comp0 w.obj))
          ((F.obj y).deg0 n ((F.on2 α).comp0 w.eval)) := by
      intro w
      rw [← deg0_comp, ← deg0_comp]
      congr 1
      have hc := F.compositor_nat α (C.id2 w.mor) w.obj
      rw [hc]
      simp only [SimpNatTrans.hComp, F.on2_id, (F.on1 f).map_id, (F.obj y).comp_id, RectObj.eval]
    have hnat_bwd : ∀ (w : RectObj F x),
        (F.obj y).comp n
          ((F.obj y).deg0 n ((F.on2 α).comp0 w.eval))
          ((F.obj y).deg0 n ((F.compositor f w.mor).bwd.comp0 w.obj)) =
        (F.obj y).comp n
          ((F.obj y).deg0 n ((F.compositor f' w.mor).bwd.comp0 w.obj))
          ((F.obj y).deg0 n ((F.on2 (C.hComp α (C.id2 w.mor))).comp0 w.obj)) := by
      intro w
      have h1 := hnat w
      -- Multiply on left by (compositor f' w.mor).bwd and on right by (compositor f w.mor).bwd
      have h2 := congrArg (fun t => (F.obj y).comp n ((F.obj y).deg0 n ((F.compositor f' w.mor).bwd.comp0 w.obj))
        ((F.obj y).comp n t ((F.obj y).deg0 n ((F.compositor f w.mor).bwd.comp0 w.obj)))) h1
      dsimp only at h2
      rw [(F.obj y).comp_assoc, iso_fwd_bwd_deg0, (F.obj y).comp_id] at h2
      rw [← (F.obj y).comp_assoc n ((F.obj y).deg0 n ((F.compositor f' w.mor).bwd.comp0 w.obj)),
          ← (F.obj y).comp_assoc n ((F.obj y).deg0 n ((F.compositor f' w.mor).bwd.comp0 w.obj)),
          iso_bwd_fwd_deg0, (F.obj y).id_comp] at h2
      exact h2.symm
    change (F.obj y).comp n ((F.obj y).deg0 n ((F.on2 (C.hComp α (C.id2 v.mor))).comp0 v.obj))
        ((F.obj y).comp n ((F.obj y).deg0 n ((F.compositor f v.mor).fwd.comp0 v.obj))
          ((F.obj y).comp n ((F.on1 f).onHom n σ) ((F.obj y).deg0 n ((F.compositor f u.mor).bwd.comp0 u.obj)))) =
      (F.obj y).comp n
        ((F.obj y).comp n ((F.obj y).deg0 n ((F.compositor f' v.mor).fwd.comp0 v.obj))
          ((F.obj y).comp n ((F.on1 f').onHom n σ) ((F.obj y).deg0 n ((F.compositor f' u.mor).bwd.comp0 u.obj))))
        ((F.obj y).deg0 n ((F.on2 (C.hComp α (C.id2 u.mor))).comp0 u.obj))
    rw [← (F.obj y).comp_assoc, hnat v, (F.obj y).comp_assoc,
        ← (F.obj y).comp_assoc n ((F.obj y).deg0 n ((F.on2 α).comp0 v.eval)),
        (F.on2 α).naturality n σ, (F.obj y).comp_assoc, hnat_bwd u,
        ← (F.obj y).comp_assoc, ← (F.obj y).comp_assoc,
        (F.obj y).comp_assoc n ((F.obj y).deg0 n ((F.compositor f' v.mor).fwd.comp0 v.obj))]

/-- Strict identity law for `rectOn1`. -/
private theorem rectOn1_strict_id {C : Strict2Cat} (F : PseudoFunctorSCat C) (x : C.Obj) :
    rectOn1 F (C.id1 x) = SimpFunctor.id (rectObjCat F x) := by
  have hObj : (rectOn1 F (C.id1 x)).onObj = (SimpFunctor.id (rectObjCat F x)).onObj := by
    funext u
    cases u with
    | mk src mor obj =>
      dsimp only [rectOn1, SimpFunctor.id]
      rw [C.id1_comp1]
  apply simpFunctor_ext hObj
  intro n u v σ
  cases u with
  | mk srcu moru obju =>
  cases v with
  | mk srcv morv objv =>
  let u : RectObj F x := ⟨srcu, moru, obju⟩
  let v : RectObj F x := ⟨srcv, morv, objv⟩
  -- Helper with equalities generalized
  have aux : ∀ {u' v' : RectObj F x} (hu : u' = u) (hv : v' = v)
      (fwd_v : (F.obj x).Hom 0 ((F.on1 (C.id1 x)).onObj v.eval) v'.eval)
      (bwd_u : (F.obj x).Hom 0 u'.eval ((F.on1 (C.id1 x)).onObj u.eval)),
      eqHom0R (congrArg RectObj.eval hv) fwd_v = (F.unitor x).bwd.comp0 v.eval →
      (F.obj x).comp 0 (eqHom0R (congrArg RectObj.eval hu.symm) ((F.unitor x).bwd.comp0 u.eval)) bwd_u = (F.obj x).id 0 u'.eval →
      (hu ▸ hv ▸ (F.obj x).comp n ((F.obj x).deg0 n fwd_v)
        ((F.obj x).comp n ((F.on1 (C.id1 x)).onHom n σ) ((F.obj x).deg0 n bwd_u)) :
        (F.obj x).Hom n u.eval v.eval) = σ := by
    intro u' v' hu hv fwd_v bwd_u hfv hbu
    cases hu; cases hv
    simp only [eqHom0R] at hfv hbu ⊢
    rw [hfv]
    have hbwd_eq : bwd_u = (F.unitor x).fwd.comp0 u.eval := by
      have h1 := congrArg (fun t => (F.obj x).comp 0 ((F.unitor x).fwd.comp0 u.eval) t) hbu
      dsimp only at h1
      rw [← (F.obj x).comp_assoc, (F.unitor x).fwd_bwd, (F.obj x).id_comp, (F.obj x).comp_id] at h1
      exact h1
    rw [hbwd_eq, ← (F.obj x).comp_assoc, (F.unitor x).bwd.naturality n σ,
        (F.obj x).comp_assoc, iso_bwd_fwd_deg0, (F.obj x).comp_id]
  have hu : (rectOn1 F (C.id1 x)).onObj u = u := congrFun hObj u
  have hv : (rectOn1 F (C.id1 x)).onObj v = v := congrFun hObj v
  have htr : ∀ {fn1 fn2 : RectObj F x → RectObj F x} (h : fn1 = fn2)
      (t : (F.obj x).Hom n (fn1 u).eval (fn1 v).eval),
      (h ▸ t : (F.obj x).Hom n (fn2 u).eval (fn2 v).eval) =
      (congrFun h u ▸ congrFun h v ▸ t) := by
    intro fn1 fn2 h t; cases h; rfl
  rw [htr hObj]
  apply aux hu hv
  · exact F.left_unit v.mor v.obj
  · have haux2 : ∀ {a : (F.obj x).Obj} (h : a = u.eval)
        (f : (F.obj x).Hom 0 ((F.on1 (C.id1 x)).onObj u.eval) a)
        (b : (F.obj x).Hom 0 a ((F.on1 (C.id1 x)).onObj u.eval)),
        eqHom0R h f = (F.unitor x).bwd.comp0 u.eval →
        (F.obj x).comp 0 f b = (F.obj x).id 0 a →
        (F.obj x).comp 0 (eqHom0R h.symm ((F.unitor x).bwd.comp0 u.eval)) b = (F.obj x).id 0 a := by
      intro a h f b hf hfb
      cases h
      simp only [eqHom0R] at hf ⊢
      rw [← hf]
      exact hfb
    exact haux2 (congrArg RectObj.eval hu)
      ((F.compositor (C.id1 x) u.mor).fwd.comp0 u.obj)
      ((F.compositor (C.id1 x) u.mor).bwd.comp0 u.obj)
      (F.left_unit u.mor u.obj)
      ((F.compositor (C.id1 x) u.mor).fwd_bwd u.obj)

/-- Strict composition law for `rectOn1`. -/
private theorem rectOn1_strict_comp {C : Strict2Cat} (F : PseudoFunctorSCat C)
    {x y z : C.Obj} (h : C.Hom1 y z) (g : C.Hom1 x y) :
    rectOn1 F (C.comp1 h g) = SimpFunctor.comp (rectOn1 F h) (rectOn1 F g) := by
  have hObj : (rectOn1 F (C.comp1 h g)).onObj = (SimpFunctor.comp (rectOn1 F h) (rectOn1 F g)).onObj := by
    funext u
    cases u with
    | mk src mor obj =>
      dsimp only [rectOn1, SimpFunctor.comp]
      rw [C.comp1_assoc]
  apply simpFunctor_ext hObj
  intro n u v σ
  cases u with
  | mk srcu moru obju =>
  cases v with
  | mk srcv morv objv =>
  let u : RectObj F x := ⟨srcu, moru, obju⟩
  let v : RectObj F x := ⟨srcv, morv, objv⟩
  have hu : (rectOn1 F (C.comp1 h g)).onObj u = (SimpFunctor.comp (rectOn1 F h) (rectOn1 F g)).onObj u :=
    congrFun hObj u
  have hv : (rectOn1 F (C.comp1 h g)).onObj v = (SimpFunctor.comp (rectOn1 F h) (rectOn1 F g)).onObj v :=
    congrFun hObj v
  have htr : ∀ {fn1 fn2 : RectObj F x → RectObj F z} (heq : fn1 = fn2)
      (t : (F.obj z).Hom n (fn1 u).eval (fn1 v).eval),
      (heq ▸ t : (F.obj z).Hom n (fn2 u).eval (fn2 v).eval) =
      (congrFun heq u ▸ congrFun heq v ▸ t) := by
    intro fn1 fn2 heq t; cases heq; rfl
  rw [htr hObj]
  -- Abstract over the two equalities hu, hv
  have aux : ∀ {u1 u2 v1 v2 : RectObj F z} (hu' : u1 = u2) (hv' : v1 = v2)
      (cfv : (F.obj z).Hom 0 ((F.on1 (C.comp1 h g)).onObj v.eval) v1.eval)
      (cbu : (F.obj z).Hom 0 u1.eval ((F.on1 (C.comp1 h g)).onObj u.eval))
      (cfu : (F.obj z).Hom 0 ((F.on1 (C.comp1 h g)).onObj u.eval) u1.eval)
      (rfv : (F.obj z).Hom 0 ((F.on1 h).onObj ((F.on1 g).onObj v.eval)) v2.eval)
      (rfu : (F.obj z).Hom 0 ((F.on1 h).onObj ((F.on1 g).onObj u.eval)) u2.eval)
      (rbu : (F.obj z).Hom 0 u2.eval ((F.on1 h).onObj ((F.on1 g).onObj u.eval))),
      eqHom0R (congrArg RectObj.eval hv') ((F.obj z).comp 0 cfv ((F.compositor h g).fwd.comp0 v.eval)) = rfv →
      eqHom0R (congrArg RectObj.eval hu') ((F.obj z).comp 0 cfu ((F.compositor h g).fwd.comp0 u.eval)) = rfu →
      (F.obj z).comp 0 cbu cfu = (F.obj z).id 0 ((F.on1 (C.comp1 h g)).onObj u.eval) →
      (F.obj z).comp 0 rfu rbu = (F.obj z).id 0 u2.eval →
      (hu' ▸ hv' ▸ (F.obj z).comp n ((F.obj z).deg0 n cfv)
        ((F.obj z).comp n ((F.on1 (C.comp1 h g)).onHom n σ) ((F.obj z).deg0 n cbu)) :
        (F.obj z).Hom n u2.eval v2.eval) =
      (F.obj z).comp n ((F.obj z).deg0 n rfv)
        ((F.obj z).comp n ((F.on1 h).onHom n ((F.on1 g).onHom n σ)) ((F.obj z).deg0 n rbu)) := by
    intro u1 u2 v1 v2 hu' hv' cfv cbu cfu rfv rfu rbu hpv hpu hcu hru
    cases hu'; cases hv'
    simp only [eqHom0R] at hpv hpu ⊢
    have hcfv : cfv = (F.obj z).comp 0 rfv ((F.compositor h g).bwd.comp0 v.eval) := by
      rw [← hpv, (F.obj z).comp_assoc, (F.compositor h g).fwd_bwd, (F.obj z).comp_id]
    have hcbu : cbu = (F.obj z).comp 0 ((F.compositor h g).fwd.comp0 u.eval) rbu := by
      have h1 : (F.obj z).comp 0 cbu ((F.obj z).comp 0 rfu rbu) = cbu := by
        rw [hru, (F.obj z).comp_id]
      rw [← h1, ← hpu, ← (F.obj z).comp_assoc, ← (F.obj z).comp_assoc, hcu, (F.obj z).id_comp]
    rw [hcfv, hcbu, deg0_comp, deg0_comp, (F.obj z).comp_assoc,
        ← (F.obj z).comp_assoc n ((F.obj z).deg0 n ((F.compositor h g).bwd.comp0 v.eval)),
        (F.compositor h g).bwd.naturality n σ,
        (F.obj z).comp_assoc, ← (F.obj z).comp_assoc n ((F.obj z).deg0 n ((F.compositor h g).bwd.comp0 u.eval)),
        iso_bwd_fwd_deg0, (F.obj z).id_comp]
  let rfv := (F.obj z).comp 0 ((F.compositor h (C.comp1 g v.mor)).fwd.comp0 v.obj)
    ((F.on1 h).onHom 0 ((F.compositor g v.mor).fwd.comp0 v.obj))
  let rfu := (F.obj z).comp 0 ((F.compositor h (C.comp1 g u.mor)).fwd.comp0 u.obj)
    ((F.on1 h).onHom 0 ((F.compositor g u.mor).fwd.comp0 u.obj))
  let rbu := (F.obj z).comp 0 ((F.on1 h).onHom 0 ((F.compositor g u.mor).bwd.comp0 u.obj))
    ((F.compositor h (C.comp1 g u.mor)).bwd.comp0 u.obj)
  have hru : (F.obj z).comp 0 rfu rbu = (F.obj z).id 0 ((SimpFunctor.comp (rectOn1 F h) (rectOn1 F g)).onObj u).eval := by
    dsimp only [rfu, rbu]
    rw [(F.obj z).comp_assoc, ← (F.obj z).comp_assoc 0 ((F.on1 h).onHom 0 _),
        ← (F.on1 h).map_comp, (F.compositor g u.mor).fwd_bwd, (F.on1 h).map_id,
        (F.obj z).id_comp, (F.compositor h (C.comp1 g u.mor)).fwd_bwd]
    rfl
  have hmain := aux hu hv
    ((F.compositor (C.comp1 h g) v.mor).fwd.comp0 v.obj)
    ((F.compositor (C.comp1 h g) u.mor).bwd.comp0 u.obj)
    ((F.compositor (C.comp1 h g) u.mor).fwd.comp0 u.obj)
    rfv rfu rbu
    (F.pentagon h g v.mor v.obj)
    (F.pentagon h g u.mor u.obj)
    ((F.compositor (C.comp1 h g) u.mor).bwd_fwd u.obj)
    hru
  refine Eq.trans hmain ?_
  dsimp only [rfv, rbu, SimpFunctor.comp, rectOn1]
  rw [deg0_comp, deg0_comp, ← functor_onHom_deg0, ← functor_onHom_deg0,
      (F.on1 h).map_comp, (F.on1 h).map_comp, (F.obj z).comp_assoc, (F.obj z).comp_assoc,
      (F.obj z).comp_assoc]

/-- The rectified strict 2-functor `G : C → sCat`. -/
private def rectStrict2Functor {C : Strict2Cat} (F : PseudoFunctorSCat C) :
    Strict2FunctorSCat C where
  obj := rectObjCat F
  on1 := fun g => rectOn1 F g
  on2 := fun α => rectOn2 F α
  strict_id := rectOn1_strict_id F
  strict_comp := fun g f => rectOn1_strict_comp F g f
  strict_vId := fun f u => by
    dsimp only [rectOn2, rectObjCat]
    rw [C.hComp_id2, F.on2_id]
    rfl
  strict_vComp := fun {_ y _ _ _} β α u => by
    change (F.on2 (C.hComp (C.vComp β α) (C.id2 u.mor))).comp0 u.obj =
      (F.obj y).comp 0 ((F.on2 (C.hComp β (C.id2 u.mor))).comp0 u.obj)
        ((F.on2 (C.hComp α (C.id2 u.mor))).comp0 u.obj)
    rw [← F.on2_vComp, C.interchange, C.id2_vComp]
  strict_hComp := fun {x y z f f' g g'} β α u => by
    cases u with
    | mk src mor obj =>
    let u : RectObj F x := ⟨src, mor, obj⟩
    have heq_rect : ∀ {a b c d : RectObj F z} (ha : a = b) (hc : c = d)
        (t : (rectObjCat F z).Hom 0 a c),
        (eqHom0L (S := rectObjCat F z) ha (eqHom0R (S := rectObjCat F z) hc t) : (F.obj z).Hom 0 b.eval d.eval) =
        eqHom0L (S := F.obj z) (congrArg RectObj.eval ha) (eqHom0R (S := F.obj z) (congrArg RectObj.eval hc) t) := by
      intro a b c d ha hc t; cases ha; cases hc; rfl
    refine Eq.trans (heq_rect _ _ _) ?_
    dsimp only [SimpNatTrans.hComp, rectOn2, rectOn1, rectObjCat]
    have hassoc := C.hComp_assoc β α (C.id2 u.mor)
    -- Transport F.on2 along C.comp1_assoc
    have htr : ∀ {k1 k2 k1' k2' : C.Hom1 u.src z} (h1 : k1 = k2) (h2 : k1' = k2')
        (γ : C.Hom2 k1 k1'),
        eqHom0L (congrArg (fun k => (F.on1 k).onObj u.obj) h1)
          (eqHom0R (congrArg (fun k => (F.on1 k).onObj u.obj) h2)
            ((F.on2 γ).comp0 u.obj)) =
        (F.on2 (eqHom2 h1 h2 γ)).comp0 u.obj := by
      intro k1 k2 k1' k2' h1 h2 γ
      cases h1; cases h2; rfl
    have h1 := htr (C.comp1_assoc g f u.mor) (C.comp1_assoc g' f' u.mor) (C.hComp (C.hComp β α) (C.id2 u.mor))
    rw [hassoc] at h1
    refine Eq.trans h1 ?_
    have hdeg0 : ∀ {a b : (F.obj z).Obj} (t : (F.obj z).Hom 0 a b), (F.obj z).deg0 0 t = t := by
      intro a b t
      unfold SimpCat.deg0
      have : SimplexMap.constDeg 0 = SimplexMap.id 0 := by
        cases h : SimplexMap.constDeg 0 with
        | mk fn mono =>
          have hfn : fn = fun i => i := by
            funext i
            have hi : i.val = 0 := by have := i.isLt; omega
            have h0 : fn i = ⟨0, Nat.zero_lt_one⟩ := by
              have := congrArg SimplexMap.fn h
              exact congrFun this.symm i
            exact h0.trans (Fin.ext hi.symm)
          subst hfn
          rfl
      rw [this, (F.obj z).sMap_id]
    rw [hdeg0, hdeg0]
    have hnat := F.compositor_nat β (C.hComp α (C.id2 u.mor)) u.obj
    have h2 := congrArg (fun t => (F.obj z).comp 0 t ((F.compositor g (C.comp1 f u.mor)).bwd.comp0 u.obj)) hnat
    dsimp only at h2
    rw [(F.obj z).comp_assoc, (F.compositor g (C.comp1 f u.mor)).fwd_bwd, (F.obj z).comp_id] at h2
    rw [h2]
    have hnat2 := F.compositor_nat β (C.id2 (C.comp1 f' u.mor)) u.obj
    simp only [SimpNatTrans.hComp, F.on2_id, (F.on1 g).map_id, (F.obj z).comp_id] at hnat2 ⊢
    rw [← (F.obj z).comp_assoc 0 ((F.on2 (C.hComp β (C.id2 (C.comp1 f' u.mor)))).comp0 u.obj),
        hnat2, (F.obj z).comp_assoc, (F.obj z).comp_assoc, (F.obj z).comp_assoc]

/-! ### Pseudonatural equivalence `PseudoNatEquiv (rectStrict2Functor F).toPseudo F` -/

private theorem conj_cancel_left {S : SimpCat} {n : Nat} {a b c d : S.Obj}
    (f : S.Hom 0 b c) (g : S.Hom 0 c b) (h : S.comp 0 g f = S.id 0 b)
    (σ : S.Hom n a b) (k : S.Hom 0 d a) :
    S.comp n (S.deg0 n g) (S.comp n (S.deg0 n f) (S.comp n σ (S.deg0 n k))) =
    S.comp n σ (S.deg0 n k) := by
  rw [← S.comp_assoc, ← deg0_comp, h, deg0_id, S.id_comp]

private theorem conj_cancel_right {S : SimpCat} {n : Nat} {a b c d : S.Obj}
    (f : S.Hom 0 b c) (g : S.Hom 0 c b) (h : S.comp 0 g f = S.id 0 b)
    (σ : S.Hom n b d) (k : S.Hom 0 d a) :
    S.comp n (S.deg0 n k) σ =
    S.comp n (S.comp n (S.deg0 n k) (S.comp n σ (S.deg0 n g))) (S.deg0 n f) := by
  rw [S.comp_assoc, S.comp_assoc, ← deg0_comp, h, deg0_id, S.comp_id]

private def rectCompEquiv {C : Strict2Cat} (F : PseudoFunctorSCat C) (x : C.Obj) :
    SimpEquiv (rectObjCat F x) (F.obj x) where
  toFun :=
    { onObj := fun u => u.eval
      onHom := fun _ {_ _} σ => σ
      map_sMap := fun {_ _ _ _} _ _ => rfl
      map_id := fun _ _ => rfl
      map_comp := fun _ {_ _ _} _ _ => rfl }
  invFun :=
    { onObj := fun a => ⟨x, C.id1 x, a⟩
      onHom := fun n {a b} σ =>
        (F.obj x).comp n
          ((F.obj x).deg0 n ((F.unitor x).fwd.comp0 b))
          ((F.obj x).comp n σ ((F.obj x).deg0 n ((F.unitor x).bwd.comp0 a)))
      map_sMap := fun {_ _ a b} θ σ => by
        dsimp only [rectObjCat, RectObj.eval]
        rw [(F.obj x).sMap_comp_hom, (F.obj x).sMap_comp_hom, sMap_deg0, sMap_deg0]
      map_id := fun n a => by
        dsimp only [rectObjCat, RectObj.eval]
        rw [(F.obj x).id_comp, iso_fwd_bwd_deg0]
      map_comp := fun n {a b c} τ σ => by
        dsimp only [rectObjCat, RectObj.eval]
        rw [(F.obj x).comp_assoc, (F.obj x).comp_assoc]
        congr 1
        rw [(F.obj x).comp_assoc n τ, ← (F.obj x).comp_assoc n ((F.obj x).deg0 n ((F.unitor x).bwd.comp0 b)),
            iso_bwd_fwd_deg0, (F.obj x).id_comp] }
  rightIso :=
    { fwd :=
        { comp0 := fun a => (F.unitor x).bwd.comp0 a
          naturality := fun _ {_ b} σ =>
            conj_cancel_left ((F.unitor x).fwd.comp0 b) ((F.unitor x).bwd.comp0 b) ((F.unitor x).bwd_fwd b) σ _ }
      bwd :=
        { comp0 := fun a => (F.unitor x).fwd.comp0 a
          naturality := fun _ {a _} σ =>
            conj_cancel_right ((F.unitor x).fwd.comp0 a) ((F.unitor x).bwd.comp0 a) ((F.unitor x).bwd_fwd a) σ _ }
      bwd_fwd := fun a => (F.unitor x).fwd_bwd a
      fwd_bwd := fun a => (F.unitor x).bwd_fwd a }
  leftIso :=
    { fwd :=
        { comp0 := fun u => (F.unitor x).bwd.comp0 u.eval
          naturality := fun _ {_ v} σ =>
            conj_cancel_left ((F.unitor x).fwd.comp0 v.eval) ((F.unitor x).bwd.comp0 v.eval) ((F.unitor x).bwd_fwd v.eval) σ _ }
      bwd :=
        { comp0 := fun u => (F.unitor x).fwd.comp0 u.eval
          naturality := fun _ {u _} σ =>
            conj_cancel_right ((F.unitor x).fwd.comp0 u.eval) ((F.unitor x).bwd.comp0 u.eval) ((F.unitor x).bwd_fwd u.eval) σ _ }
      bwd_fwd := fun u => (F.unitor x).fwd_bwd u.eval
      fwd_bwd := fun u => (F.unitor x).bwd_fwd u.eval }
  fullyFaithful := fun _ _ _ => ⟨fun _ _ h => h, fun τ => ⟨τ, rfl⟩⟩

private def rectPseudoNatEquiv {C : Strict2Cat} (F : PseudoFunctorSCat C) :
    PseudoNatEquiv (rectStrict2Functor F).toPseudo F where
  comp := rectCompEquiv F
  natIso := fun {x y} g =>
    { fwd :=
        { comp0 := fun u => (F.compositor g u.mor).fwd.comp0 u.obj
          naturality := fun n {u _} σ =>
            conj_cancel_right ((F.compositor g u.mor).fwd.comp0 u.obj) ((F.compositor g u.mor).bwd.comp0 u.obj)
              ((F.compositor g u.mor).bwd_fwd u.obj) ((F.on1 g).onHom n σ) _ }
      bwd :=
        { comp0 := fun u => (F.compositor g u.mor).bwd.comp0 u.obj
          naturality := fun n {_ v} σ =>
            conj_cancel_left ((F.compositor g v.mor).fwd.comp0 v.obj) ((F.compositor g v.mor).bwd.comp0 v.obj)
              ((F.compositor g v.mor).bwd_fwd v.obj) ((F.on1 g).onHom n σ) _ }
      bwd_fwd := fun u => (F.compositor g u.mor).bwd_fwd u.obj
      fwd_bwd := fun u => (F.compositor g u.mor).fwd_bwd u.obj }
  nat_unit := fun x u => by
    cases u with
    | mk src mor obj =>
    let u : RectObj F x := ⟨src, mor, obj⟩
    have heq_r : ∀ {a b c : RectObj F x} (h : b = c) (t : (rectObjCat F x).Hom 0 a b),
        (eqHom0R (S := rectObjCat F x) h t : (F.obj x).Hom 0 a.eval c.eval) =
        eqHom0R (S := F.obj x) (congrArg RectObj.eval h) t := by
      intro a b c h t; cases h; rfl
    dsimp only [rectCompEquiv, rectStrict2Functor, Strict2FunctorSCat.toPseudo, SimpNatIso.ofEq]
    refine Eq.trans ?_ (heq_r _ _).symm
    have hlu := F.left_unit u.mor u.obj
    have haux : ∀ {a : (F.obj x).Obj} (h : a = u.eval) (φ : (F.obj x).Hom 0 ((F.on1 (C.id1 x)).onObj u.eval) a),
        eqHom0R h φ = (F.unitor x).bwd.comp0 u.eval →
        (F.obj x).comp 0 φ ((F.unitor x).fwd.comp0 u.eval) = eqHom0R h.symm ((F.obj x).id 0 u.eval) := by
      intro a h φ hφ
      cases h
      simp only [eqHom0R] at hφ ⊢
      rw [hφ, (F.unitor x).bwd_fwd]
    exact haux (congrArg (fun k => (F.on1 k).onObj u.obj) (C.id1_comp1 u.mor))
      ((F.compositor (C.id1 x) u.mor).fwd.comp0 u.obj) hlu
  nat_comp := fun {x y z} g f u => by
    cases u with
    | mk src mor obj =>
    let u : RectObj F x := ⟨src, mor, obj⟩
    have heq_r : ∀ {a b c : RectObj F z} (h : b = c) (t : (rectObjCat F z).Hom 0 a b),
        (eqHom0R (S := rectObjCat F z) h t : (F.obj z).Hom 0 a.eval c.eval) =
        eqHom0R (S := F.obj z) (congrArg RectObj.eval h) t := by
      intro a b c h t; cases h; rfl
    dsimp only [rectCompEquiv, rectStrict2Functor, Strict2FunctorSCat.toPseudo, SimpNatIso.ofEq]
    rw [heq_r]
    have hp := F.pentagon g f u.mor u.obj
    have haux : ∀ {a b : (F.obj z).Obj} (h : a = b)
        (lhs : (F.obj z).Hom 0 ((F.on1 g).onObj ((F.on1 f).onObj u.eval)) a)
        (rhs : (F.obj z).Hom 0 ((F.on1 g).onObj ((F.on1 f).onObj u.eval)) b),
        eqHom0R h lhs = rhs →
        lhs = (F.obj z).comp 0 (eqHom0R h.symm ((F.obj z).id 0 b)) rhs := by
      intro a b h lhs rhs heq
      cases h
      simp only [eqHom0R] at heq ⊢
      rw [heq, (F.obj z).id_comp]
    exact haux (congrArg (fun k => (F.on1 k).onObj u.obj) (C.comp1_assoc g f u.mor)) _ _ hp
  nat_hom2 := fun {x y f f'} α u => by
    dsimp only [rectCompEquiv, rectStrict2Functor, Strict2FunctorSCat.toPseudo, rectOn2]
    have hnat := F.compositor_nat α (C.id2 u.mor) u.obj
    simp only [SimpNatTrans.hComp, F.on2_id, (F.on1 f).map_id, (F.obj y).comp_id] at hnat
    exact hnat

private theorem pillar1 (C : Strict2Cat) (F : PseudoFunctorSCat C) :
    ∃ G : Strict2FunctorSCat C, Nonempty (PseudoNatEquiv G.toPseudo F) :=
  ⟨rectStrict2Functor F, ⟨rectPseudoNatEquiv F⟩⟩

private theorem pillar2 (C : Strict2Cat) (P : Inf2DiagramPresentation C) (Φ : P.Inf2Fun) :
    ∃ G : Strict2FunctorSCat C, P.represents G Φ :=
  let ⟨G, hG⟩ := pillar1 C (P.toPseudo Φ)
  ⟨G, P.represents_of_equiv G Φ hG⟩

private theorem pillar3 :
    (nonStrictZ2Pseudo.on1 (x := ()) (y := ()) (z2Strict2Cat.comp1 (x := ()) (y := ()) (z := ()) true true)).onObj false ≠
      (SimpFunctor.comp (nonStrictZ2Pseudo.on1 (x := ()) (y := ()) true)
        (nonStrictZ2Pseudo.on1 (x := ()) (y := ()) true)).onObj false ∧
    ∃ G : Strict2FunctorSCat z2Strict2Cat,
      Nonempty (PseudoNatEquiv G.toPseudo nonStrictZ2Pseudo) :=
  ⟨Bool.false_ne_true, pillar1 z2Strict2Cat nonStrictZ2Pseudo⟩

end OMA.S_mo_438484

theorem OMA.solution : type_of% @OMA.S_mo_438484.main :=
  ⟨OMA.S_mo_438484.pillar1, OMA.S_mo_438484.pillar2, OMA.S_mo_438484.pillar3⟩

