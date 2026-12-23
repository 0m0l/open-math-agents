import OMAStatements.S_mo_177663

open OMA.S_mo_177663

namespace OMA.P_mo_177663

variable {C : SmallCat} {F G H : Endofunctor C}

theorem nt_ext (a b : NatTrans F G) (h : ∀ X, a.app X = b.app X) : a = b := by
  cases a; cases b; congr; exact funext h

def ntId (F : Endofunctor C) : NatTrans F F :=
  ⟨fun X => C.id (F.obj X), fun f => by rw [C.comp_id, C.id_comp]⟩

def ntComp (b : NatTrans G H) (a : NatTrans F G) : NatTrans F H :=
  ⟨fun X => C.comp (b.app X) (a.app X), fun f => by
    rw [← C.comp_assoc, b.naturality, C.comp_assoc, a.naturality, ← C.comp_assoc]⟩

def pointCat (A : Type) (J : A → Endofunctor C) : SmallCat where
  Obj := A
  Hom a b := NatTrans (J a) (J b)
  id a := ntId (J a)
  comp := ntComp
  id_comp a := nt_ext _ _ (fun X => C.id_comp _)
  comp_id a := nt_ext _ _ (fun X => C.comp_id _)
  comp_assoc a b c := nt_ext _ _ (fun X => C.comp_assoc _ _ _)

def ntIso (i : ∀ X, Iso C (F.obj X) (G.obj X))
    (n : ∀ {X Y} (f : C.Hom X Y), C.comp (G.map f) (i X).hom = C.comp (i Y).hom (F.map f)) :
    Iso (pointCat (Endofunctor C) id) F G where
  hom := ⟨fun X => (i X).hom, n⟩
  inv := ⟨fun X => (i X).inv, fun {X Y} f => by
    calc
      C.comp (F.map f) (i X).inv =
          C.comp (C.comp (i Y).inv (i Y).hom) (C.comp (F.map f) (i X).inv) := by
            rw [(i Y).inv_hom, C.id_comp]
      _ = C.comp (i Y).inv (C.comp (C.comp (i Y).hom (F.map f)) (i X).inv) := by
            rw [C.comp_assoc, C.comp_assoc (i Y).hom]
      _ = C.comp (i Y).inv (G.map f) := by
            rw [← n f, C.comp_assoc, (i X).hom_inv, C.comp_id]⟩
  hom_inv := nt_ext _ _ (fun X => (i X).hom_inv)
  inv_hom := nt_ext _ _ (fun X => (i X).inv_hom)

def liftIso (A : Type) (J : A → Endofunctor C) {a b : A}
    (i : Iso (pointCat (Endofunctor C) id) (J a) (J b)) : Iso (pointCat A J) a b :=
  ⟨i.hom, i.inv, i.hom_inv, i.inv_hom⟩

variable (S : SymMonCat)

def tensorNT {F G H K : Endofunctor S.toSmallCat}
    (a : NatTrans F G) (b : NatTrans H K) : NatTrans (ptTensorEndo S F H) (ptTensorEndo S G K) :=
  ⟨fun X => S.tensorHom (a.app X) (b.app X), fun f => by
    change S.comp (S.tensorHom (G.map f) (K.map f)) _ = S.comp _ (S.tensorHom (F.map f) (H.map f))
    rw [← S.tensor_comp, a.naturality, b.naturality, S.tensor_comp]⟩

def assocI (F G H : Endofunctor S.toSmallCat) :
    Iso (pointCat (Endofunctor S.toSmallCat) id) (ptTensorEndo S (ptTensorEndo S F G) H)
      (ptTensorEndo S F (ptTensorEndo S G H)) :=
  ntIso (fun X => S.assoc (F.obj X) (G.obj X) (H.obj X)) (fun f => S.assoc_nat (F.map f) (G.map f) (H.map f))

def leftI (F : Endofunctor S.toSmallCat) :
    Iso (pointCat (Endofunctor S.toSmallCat) id) (ptTensorEndo S (constEndo S.toSmallCat S.unit) F) F :=
  ntIso (fun X => S.leftUnitor (F.obj X)) (fun f => S.leftUnitor_nat (F.map f))

def rightI (F : Endofunctor S.toSmallCat) :
    Iso (pointCat (Endofunctor S.toSmallCat) id) (ptTensorEndo S F (constEndo S.toSmallCat S.unit)) F :=
  ntIso (fun X => S.rightUnitor (F.obj X)) (fun f => S.rightUnitor_nat (F.map f))

def braidI (F G : Endofunctor S.toSmallCat) :
    Iso (pointCat (Endofunctor S.toSmallCat) id) (ptTensorEndo S F G) (ptTensorEndo S G F) :=
  ntIso (fun X => S.braiding (F.obj X) (G.obj X)) (fun f => S.braiding_nat (F.map f) (G.map f))

def symEnd : SymMonCat where
  toSmallCat := pointCat (Endofunctor S.toSmallCat) id
  tensorObj := ptTensorEndo S
  tensorHom := tensorNT S
  tensor_id _ _ := nt_ext _ _ (fun X => S.tensor_id _ _)
  tensor_comp g f k h := nt_ext _ _ (fun X => S.tensor_comp _ _ _ _)
  unit := constEndo S.toSmallCat S.unit
  assoc := assocI S
  assoc_nat f g h := nt_ext _ _ (fun X => S.assoc_nat _ _ _)
  leftUnitor := leftI S
  leftUnitor_nat f := nt_ext _ _ (fun X => S.leftUnitor_nat _)
  rightUnitor := rightI S
  rightUnitor_nat f := nt_ext _ _ (fun X => S.rightUnitor_nat _)
  braiding := braidI S
  braiding_nat f g := nt_ext _ _ (fun X => S.braiding_nat _ _)
  braiding_symm _ _ := nt_ext _ _ (fun X => S.braiding_symm _ _)
  pentagon _ _ _ _ := nt_ext _ _ (fun X => S.pentagon _ _ _ _)
  triangle _ _ := nt_ext _ _ (fun X => S.triangle _ _)
  hexagon _ _ _ := nt_ext _ _ (fun X => S.hexagon _ _ _)

variable (D : DaggerSymMonCat)

def dSymEnd : SymMonCat where
  toSmallCat := pointCat (DaggerEndofunctor D.toDaggerCat) DaggerEndofunctor.toEndofunctor
  tensorObj := ptTensorDaggerEndo D
  tensorHom := tensorNT D.toSymMonCat
  tensor_id _ _ := nt_ext _ _ (fun X => D.tensor_id _ _)
  tensor_comp g f k h := nt_ext _ _ (fun X => D.tensor_comp _ _ _ _)
  unit := constUnitDaggerEndo D
  assoc F G H := liftIso _ _ (assocI D.toSymMonCat F.toEndofunctor G.toEndofunctor H.toEndofunctor)
  assoc_nat f g h := nt_ext _ _ (fun X => D.assoc_nat _ _ _)
  leftUnitor F := liftIso _ _ (leftI D.toSymMonCat F.toEndofunctor)
  leftUnitor_nat f := nt_ext _ _ (fun X => D.leftUnitor_nat _)
  rightUnitor F := liftIso _ _ (rightI D.toSymMonCat F.toEndofunctor)
  rightUnitor_nat f := nt_ext _ _ (fun X => D.rightUnitor_nat _)
  braiding F G := liftIso _ _ (braidI D.toSymMonCat F.toEndofunctor G.toEndofunctor)
  braiding_nat f g := nt_ext _ _ (fun X => D.braiding_nat _ _)
  braiding_symm _ _ := nt_ext _ _ (fun X => D.braiding_symm _ _)
  pentagon _ _ _ _ := nt_ext _ _ (fun X => D.pentagon _ _ _ _)
  triangle _ _ := nt_ext _ _ (fun X => D.triangle _ _)
  hexagon _ _ _ := nt_ext _ _ (fun X => D.hexagon _ _ _)

def dagNT {F G : DaggerEndofunctor D.toDaggerCat} (a : NatTrans F.toEndofunctor G.toEndofunctor) :
    NatTrans G.toEndofunctor F.toEndofunctor :=
  ⟨fun X => D.dag (a.app X), fun {X Y} f => by
    have h := congrArg (D.dag) (a.naturality (D.dag f))
    change D.dag (D.comp (G.map (D.dag f)) (a.app Y)) =
      D.dag (D.comp (a.app X) (F.map (D.dag f))) at h
    erw [D.dag_comp, D.dag_comp, F.map_dag, G.map_dag] at h
    erw [D.dag_dag, D.dag_dag] at h
    exact h.symm⟩

def dagEnd : DaggerSymMonCat where
  toSymMonCat := dSymEnd D
  dag := dagNT D
  dag_id _ := nt_ext _ _ (fun X => D.dag_id _)
  dag_comp _ _ := nt_ext _ _ (fun X => D.dag_comp _ _)
  dag_dag _ := nt_ext _ _ (fun X => D.dag_dag _)
  dag_tensor _ _ := nt_ext _ _ (fun X => D.dag_tensor _ _)
  assoc_unitary _ _ _ := nt_ext _ _ (fun X => D.assoc_unitary _ _ _)
  leftUnitor_unitary _ := nt_ext _ _ (fun X => D.leftUnitor_unitary _)
  rightUnitor_unitary _ := nt_ext _ _ (fun X => D.rightUnitor_unitary _)
  braiding_unitary _ _ := nt_ext _ _ (fun X => D.braiding_unitary _ _)

variable (K : DaggerCompactCat)

def dualE (F : DaggerEndofunctor K.toDaggerSymMonCat.toDaggerCat) :
    DaggerEndofunctor K.toDaggerSymMonCat.toDaggerCat where
  obj X := K.dual (F.obj X)
  map f := K.dualHom (K.dag (F.map f))
  map_id X := by
    erw [F.map_id, K.dag_id, K.dualHom_id] <;> rfl
  map_comp g f := by
    change K.dualHom (K.dag (F.map (K.comp g f))) = _
    erw [F.map_comp, K.dag_comp, K.dualHom_comp] <;> rfl
  map_dag f := by
    change K.dualHom (K.dag (F.map (K.dag f))) = K.dag (K.dualHom (K.dag (F.map f)))
    erw [K.dualHom_dag, F.map_dag] <;> rfl

def dualNT {F G : DaggerEndofunctor K.toDaggerSymMonCat.toDaggerCat}
    (a : NatTrans F.toEndofunctor G.toEndofunctor) :
    NatTrans (dualE K G).toEndofunctor (dualE K F).toEndofunctor :=
  ⟨fun X => K.dualHom (a.app X), fun {X Y} f => by
    change K.comp (K.dualHom (K.dag (F.map f))) (K.dualHom (a.app X)) =
      K.comp (K.dualHom (a.app Y)) (K.dualHom (K.dag (G.map f)))
    erw [← K.dualHom_comp, ← K.dualHom_comp]
    congr 1
    have h := a.naturality (K.dag f)
    change K.comp (G.map (K.dag f)) (a.app Y) = K.comp (a.app X) (F.map (K.dag f)) at h
    erw [G.map_dag, F.map_dag] at h
    exact h.symm⟩

theorem etaN (u : IsUnitaryDaggerCat K.toDaggerSymMonCat.toDaggerCat)
    {X Y : K.Obj} (p : K.Hom X Y) :
    K.comp (K.tensorHom (K.dualHom (K.dag p)) p) (K.eta X) = K.eta Y := by
  have h := K.sliding_eta (K.dag p)
  have hu : K.comp p (K.dag p) = K.id Y := (u p).2
  calc
    _ = K.comp (K.tensorHom (K.id (K.dual Y)) p)
          (K.comp (K.tensorHom (K.dualHom (K.dag p)) (K.id X)) (K.eta X)) := by
            rw [← K.comp_assoc, ← K.tensor_comp, K.id_comp, K.comp_id]
    _ = _ := by rw [h, ← K.comp_assoc, ← K.tensor_comp, K.id_comp, hu, K.tensor_id, K.id_comp]

theorem epsN (u : IsUnitaryDaggerCat K.toDaggerSymMonCat.toDaggerCat)
    {X Y : K.Obj} (p : K.Hom X Y) :
    K.comp (K.eps Y) (K.tensorHom p (K.dualHom (K.dag p))) = K.eps X := by
  have hu : K.comp (K.dag p) p = K.id X := (u p).1
  calc
    _ = K.comp (K.comp (K.eps Y) (K.tensorHom p (K.id (K.dual Y))))
          (K.tensorHom (K.id X) (K.dualHom (K.dag p))) := by
            rw [K.comp_assoc, ← K.tensor_comp, K.comp_id, K.id_comp]
    _ = _ := by
      rw [K.sliding_eps, K.comp_assoc, ← K.tensor_comp, K.id_comp, ← K.dualHom_comp, hu, K.dualHom_id, K.tensor_id, K.comp_id]

def compactEnd (u : IsUnitaryDaggerCat K.toDaggerSymMonCat.toDaggerCat) : DaggerCompactCat where
  toDaggerSymMonCat := dagEnd K.toDaggerSymMonCat
  dual := dualE K
  dualHom := dualNT K
  dualHom_id _ := nt_ext _ _ (fun X => K.dualHom_id _)
  dualHom_comp _ _ := nt_ext _ _ (fun X => K.dualHom_comp _ _)
  dualHom_dag _ := nt_ext _ _ (fun X => K.dualHom_dag _)
  eta F := ⟨fun X => K.eta (F.obj X), fun f => by
    change K.comp (K.tensorHom (K.dualHom (K.dag (F.map f))) (F.map f)) _ = K.comp _ (K.id K.unit)
    rw [K.comp_id]; exact etaN K u (F.map f)⟩
  eps F := ⟨fun X => K.eps (F.obj X), fun f => by
    change K.comp (K.id K.unit) _ = K.comp _ (K.tensorHom (F.map f) (K.dualHom (K.dag (F.map f))))
    rw [K.id_comp]; exact (epsN K u (F.map f)).symm⟩
  snake_left _ := nt_ext _ _ (fun X => K.snake_left _)
  snake_right _ := nt_ext _ _ (fun X => K.snake_right _)
  eps_dag_compat _ := nt_ext _ _ (fun X => K.eps_dag_compat _)
  sliding_eta _ := nt_ext _ _ (fun X => K.sliding_eta _)
  sliding_eps _ := nt_ext _ _ (fun X => K.sliding_eps _)

def composeIso {C : SmallCat} {X Y Z : C.Obj} (b : Iso C Y Z) (a : Iso C X Y) : Iso C X Z where
  hom := C.comp b.hom a.hom
  inv := C.comp a.inv b.inv
  hom_inv := by rw [C.comp_assoc, ← C.comp_assoc a.hom, a.hom_inv, C.id_comp, b.hom_inv]
  inv_hom := by rw [C.comp_assoc, ← C.comp_assoc b.inv, b.inv_hom, C.id_comp, a.inv_hom]

def inverseIso {C : SmallCat} {X Y : C.Obj} (a : Iso C X Y) : Iso C Y X :=
  ⟨a.inv, a.hom, a.inv_hom, a.hom_inv⟩

def tensorI {F G H J : Endofunctor S.toSmallCat}
    (a : Iso (pointCat (Endofunctor S.toSmallCat) id) F G)
    (b : Iso (pointCat (Endofunctor S.toSmallCat) id) H J) :
    Iso (pointCat (Endofunctor S.toSmallCat) id) (ptTensorEndo S F H) (ptTensorEndo S G J) where
  hom := tensorNT S a.hom b.hom
  inv := tensorNT S a.inv b.inv
  hom_inv := nt_ext _ _ (fun X => by
    change S.comp (S.tensorHom (a.hom.app X) (b.hom.app X)) (S.tensorHom (a.inv.app X) (b.inv.app X)) = _
    rw [← S.tensor_comp]
    exact Eq.trans (congrArg₂ (S.tensorHom) (congrArg (fun n => n.app X) a.hom_inv)
      (congrArg (fun n => n.app X) b.hom_inv)) (S.tensor_id _ _))
  inv_hom := nt_ext _ _ (fun X => by
    change S.comp (S.tensorHom (a.inv.app X) (b.inv.app X)) (S.tensorHom (a.hom.app X) (b.hom.app X)) = _
    rw [← S.tensor_comp]
    exact Eq.trans (congrArg₂ (S.tensorHom) (congrArg (fun n => n.app X) a.inv_hom)
      (congrArg (fun n => n.app X) b.inv_hom)) (S.tensor_id _ _))

def transI (A B : S.Obj) :
    NatIso (compEndo (leftTensorEndo S A) (leftTensorEndo S B))
      (compEndo (leftTensorEndo S B) (leftTensorEndo S A)) := by
  let F := constEndo S.toSmallCat A
  let G := constEndo S.toSmallCat B
  let H := idEndo S.toSmallCat
  let j : Iso (pointCat (Endofunctor S.toSmallCat) id) H H := ⟨ntId H, ntId H, nt_ext _ _ (fun X => S.id_comp _), nt_ext _ _ (fun X => S.id_comp _)⟩
  let h := composeIso (assocI S G F H) (composeIso (tensorI S (braidI S F G) j) (inverseIso (assocI S F G H)))
  exact ⟨h.hom, h.inv, fun X => congrArg (fun a => a.app X) h.hom_inv, fun X => congrArg (fun a => a.app X) h.inv_hom⟩

def pairF : Endofunctor BoolPairDagCat.toSmallCat where
  obj := id
  map f := (f.1, f.1)
  map_id _ := rfl
  map_comp _ _ := rfl

end OMA.P_mo_177663

open OMA.P_mo_177663

theorem OMA.solution : type_of% @OMA.S_mo_177663.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C
    exact ⟨symEnd C, Equiv.refl _, fun _ _ => rfl, rfl, fun _ _ => ⟨Equiv.refl _⟩⟩
  · intro C A B
    exact ⟨transI C A B, fun X => ⟨(transI C A B).hom_inv X, fun Y f => (transI C A B).hom.naturality f⟩⟩
  · refine ⟨constEndo BoolDiscCat true, constEndo BoolDiscCat false, ⟨fun n => ?_⟩⟩
    exact Bool.noConfusion (n.app true).down
  · refine ⟨idEndo _, pairF, ⟨fun _ => (true,false), ?_⟩, ?_⟩
    · intro X Y f
      cases f with | mk a b => cases a <;> cases b <;> rfl
    · intro h
      have e := h (X := ()) (Y := ()) (true,false)
      exact Bool.noConfusion (congrArg Prod.snd e)
  · intro C
    exact ⟨dagEnd C, Equiv.refl _, fun _ _ => Equiv.refl _, fun _ _ => rfl, rfl, fun _ _ _ _ => rfl⟩
  · intro C u
    exact ⟨compactEnd C u, Equiv.refl _, fun _ _ => Equiv.refl _, fun _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  · intro G a
    have h := a.naturality (X := ()) (Y := ()) false
    change ((G.map (X := ()) (Y := ()) false && false) && a.app ()) = (a.app () && true) at h
    have h0 : a.app () = false := by
      cases e : a.app () <;> cases g : G.map (X := ()) (Y := ()) false <;> simp_all <;> rfl
    refine ⟨h0, ?_⟩
    rintro ⟨b,hb⟩
    change ((b.app () && true) && (true && a.app ())) = true at hb
    rw [h0] at hb
    exact Bool.noConfusion ((Bool.and_false (b.app () && true)).symm.trans hb)
  · refine ⟨?_, ⟨false,true,Bool.noConfusion⟩, ?_⟩
    · intro X Y f
      cases f <;> exact ⟨rfl,rfl⟩
    · refine ⟨idDaggerEndo _, constUnitDaggerEndo _, true, ?_⟩
      exact Bool.noConfusion
