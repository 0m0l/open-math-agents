import OMAStatements.S_mo_290023
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_290023

namespace OMA.P290023

theorem leq_self {C : LargeCat} {a : C.Obj} (h : a = a) : LargeCat.eqToHom h = C.id a := rfl

theorem leq_trans {C : LargeCat} {a b c : C.Obj} (h1 : a = b) (h2 : b = c) :
    C.comp (LargeCat.eqToHom h2) (LargeCat.eqToHom h1) = LargeCat.eqToHom (h1.trans h2) := by
  subst h1; subst h2; exact C.id_comp _

theorem leq_trans' {C : LargeCat} {a b c d : C.Obj} (h1 : a = b) (h2 : b = c) (f : C.Hom d a) :
    C.comp (LargeCat.eqToHom h2) (C.comp (LargeCat.eqToHom h1) f) =
      C.comp (LargeCat.eqToHom (h1.trans h2)) f := by
  rw [← C.comp_assoc, leq_trans]

theorem leq_functor {C D : LargeCat} (F : LargeFunctor C D) {a b : C.Obj} (h : a = b) :
    F.map (LargeCat.eqToHom h) = LargeCat.eqToHom (congrArg F.obj h) := by
  subst h; exact F.map_id a

theorem leq_sfunctor {C : SmallCat} {D : LargeCat} (F : SmallToLargeFunctor C D) {a b : C.Obj}
    (h : a = b) : F.map (SmallCat.eqToHom h) = LargeCat.eqToHom (congrArg F.obj h) := by
  subst h; exact F.map_id a

theorem leq_tensor {C : LargeCat} (M : MonStructureOn C) {a b c d : C.Obj} (h1 : a = b)
    (h2 : c = d) : M.tensorHom (LargeCat.eqToHom h1) (LargeCat.eqToHom h2) =
      LargeCat.eqToHom (congrArg₂ M.tensorObj h1 h2) := by
  subst h1; subst h2; exact M.tensor_id _ _

theorem mod_ext {X : SmallPrederivator} {W : LargePrederivator} {P Q : PsdNat X W}
    {θ φ : Modification P Q} (h : ∀ I x, θ.app I x = φ.app I x) : θ = φ := by
  cases θ; cases φ; congr 1; funext I x; exact h I x

/-- inverse of a pointwise invertible modification -/
def modInv {X : SmallPrederivator} {W : LargePrederivator} {P Q : PsdNat X W}
    (θ : Modification P Q) (ι : ∀ (I : SmallCat) (x : (X.cat I).Obj),
      (W.cat I).Hom ((Q.comp I).obj x) ((P.comp I).obj x))
    (h1 : ∀ I x, (W.cat I).comp (ι I x) (θ.app I x) = (W.cat I).id _)
    (h2 : ∀ I x, (W.cat I).comp (θ.app I x) (ι I x) = (W.cat I).id _) :
    Modification Q P where
  app := ι
  naturality := fun I {x y} f => by
    have hn := θ.naturality I f
    calc (W.cat I).comp ((P.comp I).map f) (ι I x)
        = (W.cat I).comp (ι I y) ((W.cat I).comp ((W.cat I).comp (θ.app I y)
            ((P.comp I).map f)) (ι I x)) := by
          rw [(W.cat I).comp_assoc, ← (W.cat I).comp_assoc (ι I y), h1, (W.cat I).id_comp]
      _ = (W.cat I).comp (ι I y) ((Q.comp I).map f) := by
          rw [← hn, (W.cat I).comp_assoc, h2, (W.cat I).comp_id]
  ps_compat := fun {I K} u x => by
    have hn := θ.ps_compat u x
    calc (W.cat I).comp (ι I ((X.pb u).obj x)) (Q.psIso u x).hom
        = (W.cat I).comp (ι I ((X.pb u).obj x)) ((W.cat I).comp (Q.psIso u x).hom
            ((W.pb u).map ((W.cat K).comp (θ.app K x) (ι K x)))) := by
          rw [h2, (W.pb u).map_id, (W.cat I).comp_id]
      _ = (W.cat I).comp (ι I ((X.pb u).obj x)) ((W.cat I).comp ((W.cat I).comp
            (Q.psIso u x).hom ((W.pb u).map (θ.app K x))) ((W.pb u).map (ι K x))) := by
          rw [(W.pb u).map_comp, (W.cat I).comp_assoc]
      _ = (W.cat I).comp (P.psIso u x).hom ((W.pb u).map (ι K x)) := by
          rw [← hn, (W.cat I).comp_assoc, ← (W.cat I).comp_assoc (ι I _), h1, (W.cat I).id_comp]

section pt
variable {X : SmallPrederivator} {W : LargePrederivator} (MW : MonPrederivStructureOn W)

def ptTensor (P Q : PsdNat X W) : PsdNat X W where
  comp := fun I =>
    { obj := fun x => (MW.mon I).tensorObj ((P.comp I).obj x) ((Q.comp I).obj x)
      map := fun f => (MW.mon I).tensorHom ((P.comp I).map f) ((Q.comp I).map f)
      map_id := fun x => by rw [(P.comp I).map_id, (Q.comp I).map_id, (MW.mon I).tensor_id]
      map_comp := fun g f => by
        rw [(P.comp I).map_comp, (Q.comp I).map_comp, (MW.mon I).tensor_comp] }
  psIso := fun {I K} u x =>
    { hom := (W.cat I).comp ((MW.mon I).tensorHom (P.psIso u x).hom (Q.psIso u x).hom)
        (LargeCat.eqToHom (MW.pb_tensor_obj u ((P.comp K).obj x) ((Q.comp K).obj x)))
      inv := (W.cat I).comp
        (LargeCat.eqToHom (MW.pb_tensor_obj u ((P.comp K).obj x) ((Q.comp K).obj x)).symm)
        ((MW.mon I).tensorHom (P.psIso u x).inv (Q.psIso u x).inv)
      hom_inv := by
        rw [(W.cat I).comp_assoc, ← (W.cat I).comp_assoc ((MW.mon I).tensorHom _ _),
          ← (MW.mon I).tensor_comp, (P.psIso u x).hom_inv, (Q.psIso u x).hom_inv,
          (MW.mon I).tensor_id, (W.cat I).id_comp, leq_trans]; rfl
      inv_hom := by
        rw [(W.cat I).comp_assoc, ← (W.cat I).comp_assoc (LargeCat.eqToHom _),
          leq_trans, leq_self, (W.cat I).id_comp,
          ← (MW.mon I).tensor_comp, (P.psIso u x).inv_hom, (Q.psIso u x).inv_hom,
          (MW.mon I).tensor_id] }
  psIso_nat := fun {I K} u {x y} f => by
    show (W.cat I).comp ((MW.mon I).tensorHom ((P.comp I).map ((X.pb u).map f))
        ((Q.comp I).map ((X.pb u).map f))) ((W.cat I).comp ((MW.mon I).tensorHom
          (P.psIso u x).hom (Q.psIso u x).hom) (LargeCat.eqToHom _)) =
      (W.cat I).comp ((W.cat I).comp ((MW.mon I).tensorHom (P.psIso u y).hom
          (Q.psIso u y).hom) (LargeCat.eqToHom _))
        ((W.pb u).map ((MW.mon K).tensorHom ((P.comp K).map f) ((Q.comp K).map f)))
    rw [MW.pb_tensor_map, (W.cat I).comp_assoc, leq_trans', leq_self, (W.cat I).id_comp,
      ← (W.cat I).comp_assoc, ← (W.cat I).comp_assoc, ← (MW.mon I).tensor_comp,
      ← (MW.mon I).tensor_comp, P.psIso_nat, Q.psIso_nat]
  psIso_id := fun I x => by
    show (W.cat I).comp ((MW.mon I).tensorHom ((P.comp I).map (SmallCat.eqToHom _))
        ((Q.comp I).map (SmallCat.eqToHom _))) ((W.cat I).comp ((MW.mon I).tensorHom
          (P.psIso (CatFunctor.id I) x).hom (Q.psIso (CatFunctor.id I) x).hom)
          (LargeCat.eqToHom _)) = _
    rw [← (W.cat I).comp_assoc, ← (MW.mon I).tensor_comp, P.psIso_id, Q.psIso_id,
      leq_tensor, leq_trans]
  psIso_comp := fun {I K L} v u x => by
    show (W.cat I).comp ((MW.mon I).tensorHom ((P.comp I).map (SmallCat.eqToHom _))
        ((Q.comp I).map (SmallCat.eqToHom _))) ((W.cat I).comp ((MW.mon I).tensorHom
          (P.psIso (CatFunctor.comp v u) x).hom (Q.psIso (CatFunctor.comp v u) x).hom)
          (LargeCat.eqToHom _)) =
      (W.cat I).comp ((W.cat I).comp ((MW.mon I).tensorHom (P.psIso u ((X.pb v).obj x)).hom
          (Q.psIso u ((X.pb v).obj x)).hom) (LargeCat.eqToHom _))
        ((W.cat I).comp ((W.pb u).map ((W.cat K).comp ((MW.mon K).tensorHom (P.psIso v x).hom
          (Q.psIso v x).hom) (LargeCat.eqToHom _))) (LargeCat.eqToHom _))
    rw [← (W.cat I).comp_assoc, ← (MW.mon I).tensor_comp, P.psIso_comp, Q.psIso_comp,
      (W.pb u).map_comp, MW.pb_tensor_map, leq_functor]
    rw [(MW.mon I).tensor_comp, (MW.mon I).tensor_comp, leq_tensor]
    simp only [(W.cat I).comp_assoc]
    rw [leq_trans', leq_self, (W.cat I).id_comp, leq_trans']
    simp only [leq_trans]
  psIso_2cell := fun {I K} {u v} α x => by
    show (W.cat I).comp ((MW.mon I).tensorHom ((P.comp I).map ((X.pb2 α).app x))
        ((Q.comp I).map ((X.pb2 α).app x))) ((W.cat I).comp ((MW.mon I).tensorHom
          (P.psIso u x).hom (Q.psIso u x).hom) (LargeCat.eqToHom _)) =
      (W.cat I).comp ((W.cat I).comp ((MW.mon I).tensorHom (P.psIso v x).hom
          (Q.psIso v x).hom) (LargeCat.eqToHom _))
        (W.pb2 α ((MW.mon K).tensorObj ((P.comp K).obj x) ((Q.comp K).obj x)))
    rw [MW.pb2_tensor, (W.cat I).comp_assoc, leq_trans', leq_self, (W.cat I).id_comp,
      ← (W.cat I).comp_assoc, ← (W.cat I).comp_assoc, ← (MW.mon I).tensor_comp,
      ← (MW.mon I).tensor_comp, P.psIso_2cell, Q.psIso_2cell]

def ptUnit : PsdNat X W where
  comp := fun I =>
    { obj := fun _ => (MW.mon I).unitObj
      map := fun _ => (W.cat I).id _
      map_id := fun _ => rfl
      map_comp := fun _ _ => ((W.cat I).id_comp _).symm }
  psIso := fun {I K} u x =>
    { hom := LargeCat.eqToHom (MW.pb_unit_obj u)
      inv := LargeCat.eqToHom (MW.pb_unit_obj u).symm
      hom_inv := by rw [leq_trans]; rfl
      inv_hom := by rw [leq_trans]; rfl }
  psIso_nat := fun {I K} u {x y} f => by
    show (W.cat I).comp ((W.cat I).id _) _ = (W.cat I).comp _ ((W.pb u).map ((W.cat K).id _))
    rw [(W.pb u).map_id]
    exact ((W.cat I).id_comp _).trans ((W.cat I).comp_id _).symm
  psIso_id := fun I x => by
    show (W.cat I).comp ((W.cat I).id _) _ = _
    exact (W.cat I).id_comp _
  psIso_comp := fun {I K L} v u x => by
    show (W.cat I).comp ((W.cat I).id _) (LargeCat.eqToHom _) = (W.cat I).comp
      (LargeCat.eqToHom _) ((W.cat I).comp ((W.pb u).map (LargeCat.eqToHom _)) (LargeCat.eqToHom _))
    refine ((W.cat I).id_comp _).trans ?_
    rw [leq_functor, leq_trans, leq_trans]
  psIso_2cell := fun {I K} {u v} α x => by
    show (W.cat I).comp ((W.cat I).id _) (LargeCat.eqToHom _) = (W.cat I).comp
      (LargeCat.eqToHom _) (W.pb2 α _)
    refine ((W.cat I).id_comp _).trans ?_
    rw [MW.pb2_unit, leq_trans, leq_trans]

def ptTensorHom {P₁ Q₁ P₂ Q₂ : PsdNat X W} (θ : Modification P₁ Q₁) (φ : Modification P₂ Q₂) :
    Modification (ptTensor MW P₁ P₂) (ptTensor MW Q₁ Q₂) where
  app := fun I x => (MW.mon I).tensorHom (θ.app I x) (φ.app I x)
  naturality := fun I {x y} f => by
    show (W.cat I).comp ((MW.mon I).tensorHom _ _) _ = (W.cat I).comp _ ((MW.mon I).tensorHom _ _)
    rw [← (MW.mon I).tensor_comp, ← (MW.mon I).tensor_comp, θ.naturality, φ.naturality]
  ps_compat := fun {I K} u x => by
    show (W.cat I).comp ((MW.mon I).tensorHom _ _) ((W.cat I).comp ((MW.mon I).tensorHom _ _)
        (LargeCat.eqToHom _)) = (W.cat I).comp ((W.cat I).comp ((MW.mon I).tensorHom _ _)
        (LargeCat.eqToHom _)) ((W.pb u).map ((MW.mon K).tensorHom _ _))
    rw [MW.pb_tensor_map, (W.cat I).comp_assoc, leq_trans', leq_self, (W.cat I).id_comp,
      ← (W.cat I).comp_assoc, ← (W.cat I).comp_assoc, ← (MW.mon I).tensor_comp,
      ← (MW.mon I).tensor_comp, θ.ps_compat, φ.ps_compat]

theorem assoc_ps_aux {C : LargeCat} (M : MonStructureOn C)
    {pa pb pc a' b' c' tab tbc t1 t2 : C.Obj} (p : C.Hom pa a') (q : C.Hom pb b') (r : C.Hom pc c')
    (e1 : tab = M.tensorObj pa pb) (e2 : tbc = M.tensorObj pb pc)
    (e3 : t1 = M.tensorObj tab pc) (e4 : t2 = M.tensorObj pa tbc) (m : C.Hom t1 t2)
    (hA : C.comp (LargeCat.eqToHom e4) (C.comp m (LargeCat.eqToHom e3.symm)) =
      C.comp (M.tensorHom (C.id pa) (LargeCat.eqToHom e2.symm))
        (C.comp (M.assoc pa pb pc).hom (M.tensorHom (LargeCat.eqToHom e1) (C.id pc)))) :
    C.comp (M.assoc a' b' c').hom (C.comp (M.tensorHom
        (C.comp (M.tensorHom p q) (LargeCat.eqToHom e1)) r) (LargeCat.eqToHom e3)) =
      C.comp (C.comp (M.tensorHom p (C.comp (M.tensorHom q r) (LargeCat.eqToHom e2)))
        (LargeCat.eqToHom e4)) m := by
  subst e1 e2 e3 e4
  simp only [leq_self, C.comp_id, C.id_comp, M.tensor_id] at hA ⊢
  rw [hA, M.assoc_nat]

def ptAssocHom (P Q R : PsdNat X W) :
    Modification (ptTensor MW (ptTensor MW P Q) R) (ptTensor MW P (ptTensor MW Q R)) where
  app := fun I x => ((MW.mon I).assoc ((P.comp I).obj x) ((Q.comp I).obj x) ((R.comp I).obj x)).hom
  naturality := fun I {x y} f => (MW.mon I).assoc_nat _ _ _
  ps_compat := fun {I K} u x =>
    assoc_ps_aux (MW.mon I) (P.psIso u x).hom (Q.psIso u x).hom (R.psIso u x).hom _ _ _ _ _
      (MW.pb_assoc u ((P.comp K).obj x) ((Q.comp K).obj x) ((R.comp K).obj x))

theorem lunit_ps_aux {C : LargeCat} (M : MonStructureOn C)
    {pu pa a' t : C.Obj} (h : C.Hom pa a') (eU : pu = M.unitObj)
    (eT : t = M.tensorObj pu pa) (m : C.Hom t pa)
    (hA : C.comp m (LargeCat.eqToHom eT.symm) =
      C.comp (M.leftUnitor pa).hom (M.tensorHom (LargeCat.eqToHom eU) (C.id pa))) :
    C.comp (M.leftUnitor a').hom (C.comp (M.tensorHom (LargeCat.eqToHom eU) h)
      (LargeCat.eqToHom eT)) = C.comp h m := by
  subst eU eT
  simp only [leq_self, C.comp_id, C.id_comp, M.tensor_id] at hA ⊢
  rw [hA, M.leftUnitor_nat]

theorem runit_ps_aux {C : LargeCat} (M : MonStructureOn C)
    {pu pa a' t : C.Obj} (h : C.Hom pa a') (eU : pu = M.unitObj)
    (eT : t = M.tensorObj pa pu) (m : C.Hom t pa)
    (hA : C.comp m (LargeCat.eqToHom eT.symm) =
      C.comp (M.rightUnitor pa).hom (M.tensorHom (C.id pa) (LargeCat.eqToHom eU))) :
    C.comp (M.rightUnitor a').hom (C.comp (M.tensorHom h (LargeCat.eqToHom eU))
      (LargeCat.eqToHom eT)) = C.comp h m := by
  subst eU eT
  simp only [leq_self, C.comp_id, C.id_comp, M.tensor_id] at hA ⊢
  rw [hA, M.rightUnitor_nat]

def ptLeftHom (P : PsdNat X W) : Modification (ptTensor MW (ptUnit MW) P) P where
  app := fun I x => ((MW.mon I).leftUnitor ((P.comp I).obj x)).hom
  naturality := fun I {x y} f => (MW.mon I).leftUnitor_nat _
  ps_compat := fun {I K} u x =>
    lunit_ps_aux (MW.mon I) (P.psIso u x).hom _ _ _ (MW.pb_leftUnitor u ((P.comp K).obj x))

def ptRightHom (P : PsdNat X W) : Modification (ptTensor MW P (ptUnit MW)) P where
  app := fun I x => ((MW.mon I).rightUnitor ((P.comp I).obj x)).hom
  naturality := fun I {x y} f => (MW.mon I).rightUnitor_nat _
  ps_compat := fun {I K} u x =>
    runit_ps_aux (MW.mon I) (P.psIso u x).hom _ _ _ (MW.pb_rightUnitor u ((P.comp K).obj x))

def ptMon : MonStructureOn (internalHomCat X W) where
  tensorObj := ptTensor MW
  tensorHom := ptTensorHom MW
  tensor_id := fun P Q => mod_ext fun I x => (MW.mon I).tensor_id _ _
  tensor_comp := fun g₁ f₁ g₂ f₂ => mod_ext fun I x => (MW.mon I).tensor_comp _ _ _ _
  unitObj := ptUnit MW
  assoc := fun P Q R =>
    { hom := ptAssocHom MW P Q R
      inv := modInv (ptAssocHom MW P Q R) (fun I x => ((MW.mon I).assoc _ _ _).inv)
        (fun I x => ((MW.mon I).assoc _ _ _).hom_inv) (fun I x => ((MW.mon I).assoc _ _ _).inv_hom)
      hom_inv := mod_ext fun I x => ((MW.mon I).assoc _ _ _).hom_inv
      inv_hom := mod_ext fun I x => ((MW.mon I).assoc _ _ _).inv_hom }
  assoc_nat := fun f g h => mod_ext fun I x => (MW.mon I).assoc_nat _ _ _
  leftUnitor := fun P =>
    { hom := ptLeftHom MW P
      inv := modInv (ptLeftHom MW P) (fun I x => ((MW.mon I).leftUnitor _).inv)
        (fun I x => ((MW.mon I).leftUnitor _).hom_inv) (fun I x => ((MW.mon I).leftUnitor _).inv_hom)
      hom_inv := mod_ext fun I x => ((MW.mon I).leftUnitor _).hom_inv
      inv_hom := mod_ext fun I x => ((MW.mon I).leftUnitor _).inv_hom }
  leftUnitor_nat := fun f => mod_ext fun I x => (MW.mon I).leftUnitor_nat _
  rightUnitor := fun P =>
    { hom := ptRightHom MW P
      inv := modInv (ptRightHom MW P) (fun I x => ((MW.mon I).rightUnitor _).inv)
        (fun I x => ((MW.mon I).rightUnitor _).hom_inv)
        (fun I x => ((MW.mon I).rightUnitor _).inv_hom)
      hom_inv := mod_ext fun I x => ((MW.mon I).rightUnitor _).hom_inv
      inv_hom := mod_ext fun I x => ((MW.mon I).rightUnitor _).inv_hom }
  rightUnitor_nat := fun f => mod_ext fun I x => (MW.mon I).rightUnitor_nat _
  pentagon := fun P Q R S => mod_ext fun I x => (MW.mon I).pentagon _ _ _ _
  triangle := fun P Q => mod_ext fun I x => (MW.mon I).triangle _ _

end pt

def shiftMon (V : LargePrederivator) (MV : MonPrederivStructureOn V) (J : SmallCat) :
    MonPrederivStructureOn (shiftPrederiv V J) where
  mon := fun I => MV.mon (prodCat I J)
  pb_tensor_obj := fun u => MV.pb_tensor_obj (prodFunctor u (CatFunctor.id J))
  pb_tensor_map := fun u => MV.pb_tensor_map (prodFunctor u (CatFunctor.id J))
  pb_unit_obj := fun u => MV.pb_unit_obj (prodFunctor u (CatFunctor.id J))
  pb2_tensor := fun α => MV.pb2_tensor (prodNatTrans α (CatNatTrans.id (CatFunctor.id J)))
  pb2_unit := fun α => MV.pb2_unit (prodNatTrans α (CatNatTrans.id (CatFunctor.id J)))
  pb_assoc := fun u => MV.pb_assoc (prodFunctor u (CatFunctor.id J))
  pb_leftUnitor := fun u => MV.pb_leftUnitor (prodFunctor u (CatFunctor.id J))
  pb_rightUnitor := fun u => MV.pb_rightUnitor (prodFunctor u (CatFunctor.id J))

theorem part1 :
    (∀ (X : SmallPrederivator) (V : LargePrederivator) (MV : MonPrederivStructureOn V)
        (J : SmallCat),
      Nonempty { M : MonStructureOn (internalHomCat X (shiftPrederiv V J)) //
        (∀ (P Q : PsdNat X (shiftPrederiv V J)) (I : SmallCat) (x : (X.cat I).Obj),
          ((M.tensorObj P Q).comp I).obj x =
            (MV.mon (prodCat I J)).tensorObj ((P.comp I).obj x) ((Q.comp I).obj x)) ∧
        (∀ (I : SmallCat) (x : (X.cat I).Obj),
          (M.unitObj.comp I).obj x = (MV.mon (prodCat I J)).unitObj) }) :=
  fun X V MV J => ⟨⟨ptMon (X := X) (shiftMon V MV J), fun _ _ _ _ => rfl, fun _ _ => rfl⟩⟩

end OMA.P290023

namespace OMA.P290023
def natMon : MonSmallCat where
  Obj := ℕ
  Hom := fun a b => PLift (a = b)
  id := fun _ => ⟨rfl⟩
  comp := fun g f => ⟨f.down.trans g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  tensorObj := fun a b => a + b
  tensorHom := fun f g => ⟨by rw [f.down, g.down]⟩
  tensor_id := fun _ _ => rfl
  tensor_comp := fun _ _ _ _ => rfl
  unitObj := 0
  assoc := fun a b c => ⟨⟨Nat.add_assoc a b c⟩, ⟨(Nat.add_assoc a b c).symm⟩, rfl, rfl⟩
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun a => ⟨⟨Nat.zero_add a⟩, ⟨(Nat.zero_add a).symm⟩, rfl, rfl⟩
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun a => ⟨⟨Nat.add_zero a⟩, ⟨(Nat.add_zero a).symm⟩, rfl, rfl⟩
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

def natPD : SmallMonPrederivator where
  mcat := fun _ => natMon
  pb := fun _ => CatFunctor.id natMon.toSmallCat
  pb_id_obj := by intros; rfl
  pb_id_map := by intros; rfl
  pb_comp_obj := by intros; rfl
  pb_comp_map := by intros; rfl
  pb2 := fun _ => CatNatTrans.id _
  pb2_id := by intros; rfl
  pb2_vcomp := by intros; rfl
  pb2_whiskerL := by intros; rfl
  pb2_whiskerR := by intros; rfl
  pb_tensor_obj := by intros; rfl
  pb_tensor_map := by intros; rfl
  pb_unit_obj := by intros; rfl
  pb_assoc := by intros; rfl
  pb_leftUnitor := by intros; rfl
  pb_rightUnitor := by intros; rfl
  pb2_tensor := by intros; rfl

def natR : PsdNat natPD.toSmallPrederivator (shiftPrederiv vSetLargePrederiv unitCat) where
  comp := fun _ =>
    { obj := fun x =>
        { obj := fun _ => PLift ((show ℕ from x) ≠ 2)
          map := fun _ h => h
          map_id := by intros; rfl
          map_comp := by intros; rfl }
      map := fun f =>
        { app := fun _ h => ⟨fun e => h.down (f.down.trans e)⟩
          naturality := by intros; rfl }
      map_id := by intros; rfl
      map_comp := by intros; rfl }
  psIso := fun _ _ =>
    { hom := { app := fun _ h => h, naturality := by intros; rfl }
      inv := { app := fun _ h => h, naturality := by intros; rfl }
      hom_inv := rfl
      inv_hom := rfl }
  psIso_nat := by intros; rfl
  psIso_id := by intros; rfl
  psIso_comp := by intros; rfl
  psIso_2cell := by intros; rfl

theorem part3 :
    (∃ (X : SmallMonPrederivator) (a b c : (X.mcat unitCat.op).Obj),
      (∀ (D : MonPrederivStructureOn (internalHomVSetPrederiv X.toSmallPrederivator)),
        (∀ P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv unitCat),
          Nonempty (Equiv1
            (Modification ((D.mon unitCat).tensorObj P Q) R)
            (Modification (extProd X unitCat P Q) (precompTensor X unitCat R)))) →
        Nonempty ((((D.mon unitCat).tensorObj (yonedaObj X unitCat a) (yonedaObj X unitCat b)).comp
          unitCat).obj c |>.obj (PUnit.unit, PUnit.unit))) ∧
      ((((vSetMon (prodCat unitCat unitCat)).tensorObj
          (((yonedaObj X unitCat a).comp unitCat).obj c)
          (((yonedaObj X unitCat b).comp unitCat).obj c))).obj (PUnit.unit, PUnit.unit) → False)) := by
  refine ⟨natPD, (1 : ℕ), (1 : ℕ), (2 : ℕ), ?_, ?_⟩
  · intro D hD
    by_contra hne
    obtain ⟨e⟩ := hD (yonedaObj natPD unitCat (1 : ℕ)) (yonedaObj natPD unitCat (1 : ℕ)) natR
    let T := (D.mon unitCat).tensorObj (yonedaObj natPD unitCat (1 : ℕ))
      (yonedaObj natPD unitCat (1 : ℕ))
    let θ : Modification T natR :=
      { app := fun I x =>
          { app := fun ij t => ⟨fun hx => by
              apply hne
              have t' := ((T.psIso (pointFunctor ij.1) x).hom.app (PUnit.unit, ij.2) t)
              subst hx
              exact ⟨t'⟩⟩
            naturality := by intros; rfl }
        naturality := by intros; rfl
        ps_compat := by intros; rfl }
    have hm := ((e.toFun θ).app unitCat ((1 : ℕ), (1 : ℕ))).app (PUnit.unit, PUnit.unit)
      (⟨rfl⟩, ⟨rfl⟩)
    exact hm.down rfl
  · intro p
    exact absurd (show (1 : ℕ) = 2 from p.1.down) (by decide)

end OMA.P290023

namespace OMA.P290023
theorem ptUnit_eq : pointFunctor (I := unitCat) PUnit.unit = CatFunctor.id unitCat := rfl

theorem seq_trans {C : SmallCat} {a b c : C.Obj} (h1 : a = b) (h2 : b = c) :
    C.comp (SmallCat.eqToHom h2) (SmallCat.eqToHom h1) = SmallCat.eqToHom (h1.trans h2) := by
  subst h1; subst h2; exact C.id_comp _

theorem seq_self {C : SmallCat} {a : C.Obj} (h : a = a) : SmallCat.eqToHom h = C.id a := rfl

theorem viso_hom_inv {J I : SmallCat} {F G : ((shiftPrederiv vSetLargePrederiv J).cat I).Obj}
    (e : @LargeIso ((shiftPrederiv vSetLargePrederiv J).cat I) F G)
    (a : (prodCat I J).Obj) (x : F.obj a) : e.inv.app a (e.hom.app a x) = x :=
  congrArg (fun m => SetDiagramHom.app m a x) e.hom_inv

theorem viso_inv_hom {J I : SmallCat} {F G : ((shiftPrederiv vSetLargePrederiv J).cat I).Obj}
    (e : @LargeIso ((shiftPrederiv vSetLargePrederiv J).cat I) F G)
    (a : (prodCat I J).Obj) (x : G.obj a) : e.hom.app a (e.inv.app a x) = x :=
  congrArg (fun m => SetDiagramHom.app m a x) e.inv_hom

theorem sdh_ext {K : SmallCat} {F G : SetDiagram K} {m₁ m₂ : SetDiagramHom F G}
    (h : ∀ a x, m₁.app a x = m₂.app a x) : m₁ = m₂ := by
  cases m₁; cases m₂; congr 1; funext a x; exact h a x

section yon
variable (X : SmallMonPrederivator) (J : SmallCat) (a : (X.mcat J.op).Obj)
  (R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))

/-- the eqToHom `z ⟶ pt⋆^* z` -/
def eU (z : (X.mcat unitCat).Obj) :
    (X.mcat unitCat).Hom z ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj z) :=
  SmallCat.eqToHom (X.pb_id_obj unitCat z).symm

theorem eU_nat {z z' : (X.mcat unitCat).Obj} (f : (X.mcat unitCat).Hom z z') :
    (X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map f) (eU X z) =
      (X.mcat unitCat).comp (eU X z') f := by
  have h := X.pb_id_map f
  unfold eU
  rw [ptUnit_eq, h]
  simp only [(X.mcat unitCat).comp_assoc]
  rw [seq_trans, seq_self, (X.mcat unitCat).comp_id]

def toEnd (θ : Modification (yonedaObj X J a) R) : YonedaEnd X J a R where
  val := fun j => (θ.app unitCat ((X.pb (pointFunctor (I := J.op) j)).obj a)).app
    (PUnit.unit, j) (eU X _)
  dinat := fun {j₁ j₂} g => by
    have h1 := (θ.app unitCat ((X.pb (pointFunctor (I := J.op) j₁)).obj a)).naturality
      (a := (PUnit.unit, j₁)) (b := (PUnit.unit, j₂)) (PUnit.unit, g) (eU X _)
    have h2 := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j₂) (eU X _))
      (θ.naturality unitCat ((X.pb2 (pointNatTrans (I := J.op) g)).app a))
    refine h1.trans (Eq.trans ?_ h2.symm)
    show (θ.app unitCat _).app (PUnit.unit, j₂) _ = (θ.app unitCat _).app (PUnit.unit, j₂) _
    congr 1
    show (X.mcat unitCat).comp ((X.pb2 (pointNatTrans (I := unitCat) PUnit.unit)).app _)
      ((X.mcat unitCat).comp (eU X _) ((X.pb2 (pointNatTrans (I := J.op) g)).app a)) =
      (X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map
        ((X.pb2 (pointNatTrans (I := J.op) g)).app a)) (eU X _)
    rw [eU_nat]
    have : pointNatTrans (I := unitCat) (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit =
      CatNatTrans.id (pointFunctor (I := unitCat) PUnit.unit) := rfl
    erw [this, X.pb2_id, (X.mcat unitCat).id_comp]

theorem psi_2cell {I : SmallCat} (x : (X.mcat I).Obj) {i₁ i₂ : I.Obj} (f : I.Hom i₁ i₂) (j : J.Obj)
    (z : ((R.comp unitCat).obj ((X.pb (pointFunctor i₁)).obj x)).obj (PUnit.unit, j)) :
    (R.psIso (pointFunctor i₂) x).inv.app (PUnit.unit, j)
      (((R.comp unitCat).map ((X.pb2 (pointNatTrans f)).app x)).app (PUnit.unit, j) z) =
    ((R.comp I).obj x).map (f, J.id j) ((R.psIso (pointFunctor i₁) x).inv.app (PUnit.unit, j) z) := by
  have h2 := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j)
    ((R.psIso (pointFunctor i₁) x).inv.app (PUnit.unit, j) z)) (R.psIso_2cell (pointNatTrans f) x)
  simp only at h2
  have h3 : ((R.comp unitCat).map ((X.pb2 (pointNatTrans f)).app x)).app (PUnit.unit, j) z =
      (R.psIso (pointFunctor i₂) x).hom.app (PUnit.unit, j)
        (((R.comp I).obj x).map (f, J.id j) ((R.psIso (pointFunctor i₁) x).inv.app (PUnit.unit, j) z)) := by
    refine Eq.trans ?_ h2
    show _ = ((R.comp unitCat).map ((X.pb2 (pointNatTrans f)).app x)).app (PUnit.unit, j)
      ((R.psIso (pointFunctor i₁) x).hom.app (PUnit.unit, j)
        ((R.psIso (pointFunctor i₁) x).inv.app (PUnit.unit, j) z))
    exact (congrArg _ (viso_inv_hom _ _ _)).symm
  rw [h3]
  exact viso_hom_inv _ _ _

def fromEndApp (v : YonedaEnd X J a R) (I : SmallCat) (x : (X.mcat I).Obj) :
    SetDiagramHom ((yonedaComp X J a I).obj x) ((R.comp I).obj x) where
  app := fun ij h => (R.psIso (pointFunctor ij.1) x).inv.app (PUnit.unit, ij.2)
    (((R.comp unitCat).map h).app (PUnit.unit, ij.2) (v.val ij.2))
  naturality := fun {ij₁ ij₂} fg h => by
    rcases ij₁ with ⟨i₁, j₁⟩; rcases ij₂ with ⟨i₂, j₂⟩; rcases fg with ⟨f, g⟩
    let A := (X.pb2 (pointNatTrans f)).app x
    let B := (X.pb2 (pointNatTrans (I := J.op) g)).app a
    let w := ((R.comp unitCat).map h).app (PUnit.unit, j₁) (v.val j₁)
    have hR : ((R.comp unitCat).map ((X.mcat unitCat).comp A ((X.mcat unitCat).comp h B))).app
        (PUnit.unit, j₂) (v.val j₂) = ((R.comp unitCat).map A).app (PUnit.unit, j₂)
          (((R.comp unitCat).obj ((X.pb (pointFunctor i₁)).obj x)).map (PUnit.unit, g) w) := by
      have m1 := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j₂) (v.val j₂))
        ((R.comp unitCat).map_comp A ((X.mcat unitCat).comp h B))
      have m2 := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j₂) (v.val j₂))
        ((R.comp unitCat).map_comp h B)
      refine m1.trans ?_
      show ((R.comp unitCat).map A).app (PUnit.unit, j₂) (((R.comp unitCat).map
        ((X.mcat unitCat).comp h B)).app (PUnit.unit, j₂) (v.val j₂)) = _
      refine (congrArg (fun t => ((R.comp unitCat).map A).app (PUnit.unit, j₂) t) m2).trans ?_
      show ((R.comp unitCat).map A).app (PUnit.unit, j₂) (((R.comp unitCat).map h).app
        (PUnit.unit, j₂) (((R.comp unitCat).map B).app (PUnit.unit, j₂) (v.val j₂))) = _
      refine (congrArg (fun t => ((R.comp unitCat).map A).app (PUnit.unit, j₂)
        (((R.comp unitCat).map h).app (PUnit.unit, j₂) t)) (v.dinat g).symm).trans ?_
      exact congrArg _ (((R.comp unitCat).map h).naturality (a := (PUnit.unit, j₁))
        (b := (PUnit.unit, j₂)) (PUnit.unit, g) (v.val j₁)).symm
    show ((R.comp I).obj x).map (f, g) ((R.psIso (pointFunctor i₁) x).inv.app (PUnit.unit, j₁) w) =
      (R.psIso (pointFunctor i₂) x).inv.app (PUnit.unit, j₂)
        (((R.comp unitCat).map ((X.mcat unitCat).comp A ((X.mcat unitCat).comp h B))).app
        (PUnit.unit, j₂) (v.val j₂))
    rw [hR, psi_2cell]
    have hn := (R.psIso (pointFunctor i₁) x).inv.naturality (a := (PUnit.unit, j₁))
      (b := (PUnit.unit, j₂)) (PUnit.unit, g) w
    refine Eq.trans ?_ (congrArg (((R.comp I).obj x).map (a := (i₁, j₂)) (b := (i₂, j₂))
      (f, J.id j₂)) hn)
    refine Eq.trans ?_ (((R.comp I).obj x).map_comp (a := (i₁, j₁)) (b := (i₁, j₂)) (c := (i₂, j₂))
      (f, J.id j₂) (I.id i₁, g) _)
    show _ = ((R.comp I).obj x).map (I.comp f (I.id i₁), J.comp (J.id j₂) g) _
    rw [I.comp_id, J.id_comp]

theorem psi_nat {I : SmallCat} {x x' : (X.mcat I).Obj} (f : (X.mcat I).Hom x x') (i : I.Obj)
    (j : J.Obj) (z : ((R.comp unitCat).obj ((X.pb (pointFunctor i)).obj x)).obj (PUnit.unit, j)) :
    (R.psIso (pointFunctor i) x').inv.app (PUnit.unit, j)
      (((R.comp unitCat).map ((X.pb (pointFunctor i)).map f)).app (PUnit.unit, j) z) =
    ((R.comp I).map f).app (i, j) ((R.psIso (pointFunctor i) x).inv.app (PUnit.unit, j) z) := by
  have h2 := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j)
    ((R.psIso (pointFunctor i) x).inv.app (PUnit.unit, j) z)) (R.psIso_nat (pointFunctor i) f)
  simp only at h2
  have h3 : ((R.comp unitCat).map ((X.pb (pointFunctor i)).map f)).app (PUnit.unit, j) z =
      (R.psIso (pointFunctor i) x').hom.app (PUnit.unit, j)
        (((R.comp I).map f).app (i, j) ((R.psIso (pointFunctor i) x).inv.app (PUnit.unit, j) z)) := by
    refine Eq.trans ?_ h2
    exact (congrArg _ (viso_inv_hom _ _ _)).symm
  rw [h3]
  exact viso_hom_inv _ _ _

def ptF {I K : SmallCat} (u : CatFunctor I K) (i : I.Obj) (m : PUnit → K.Hom (u.obj i) (u.obj i))
    (h1 : m PUnit.unit = K.id _) : CatFunctor unitCat K where
  obj := fun _ => u.obj i
  map := fun f => m f
  map_id := fun _ => h1
  map_comp := fun _ _ => by
    show m PUnit.unit = K.comp (m PUnit.unit) (m PUnit.unit)
    rw [h1, K.id_comp]

theorem ptF_psIso {I K : SmallCat} (u : CatFunctor I K) (i : I.Obj) (x : (X.mcat K).Obj) (j : J.Obj)
    (m₁ m₂ : PUnit → K.Hom (u.obj i) (u.obj i)) (hm : m₁ = m₂) (h1 : m₁ PUnit.unit = K.id _)
    (h2 : m₂ PUnit.unit = K.id _) (e : (X.pb (ptF u i m₂ h2)).obj x = (X.pb (ptF u i m₁ h1)).obj x)
    (y : ((R.comp K).obj x).obj (u.obj i, j)) :
    ((R.comp unitCat).map (SmallCat.eqToHom e)).app (PUnit.unit, j)
      ((R.psIso (ptF u i m₂ h2) x).hom.app (PUnit.unit, j) y) =
    (R.psIso (ptF u i m₁ h1) x).hom.app (PUnit.unit, j) y := by
  subst hm
  rw [seq_self, (R.comp unitCat).map_id]
  rfl

theorem comp_pt {I K : SmallCat} (u : CatFunctor I K) (i : I.Obj) :
    CatFunctor.comp u (pointFunctor i) = pointFunctor (u.obj i) := by
  cases u with
  | mk _ _ mid _ => dsimp only [CatFunctor.comp, pointFunctor]; congr 1; funext _ _ _; exact mid _

theorem psi_comp {I K : SmallCat} (u : CatFunctor I K) (i : I.Obj) (x : (X.mcat K).Obj) (j : J.Obj)
    (z : ((R.comp unitCat).obj ((X.pb (pointFunctor (u.obj i))).obj x)).obj (PUnit.unit, j)) :
    (R.psIso (pointFunctor i) ((X.pb u).obj x)).inv.app (PUnit.unit, j)
      (((R.comp unitCat).map (pbPointIso X u i x).hom).app (PUnit.unit, j) z) =
    (R.psIso u x).hom.app (i, j) ((R.psIso (pointFunctor (u.obj i)) x).inv.app (PUnit.unit, j) z) := by
  have hc := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j)
    ((R.psIso (pointFunctor (u.obj i)) x).inv.app (PUnit.unit, j) z))
    (R.psIso_comp u (pointFunctor i) x)
  simp only at hc
  have e0 : (X.pb (pointFunctor (u.obj i))).obj x =
      (X.pb (CatFunctor.comp u (pointFunctor i))).obj x :=
    congrArg (fun F => (X.pb F).obj x) (comp_pt u i).symm
  have hF := ptF_psIso X J R u i x j (fun _ => u.map (I.id i)) (fun _ => K.id (u.obj i))
    (funext fun _ => u.map_id i) (u.map_id i) rfl e0
    ((R.psIso (pointFunctor (u.obj i)) x).inv.app (PUnit.unit, j) z)
  have hz : (R.psIso (pointFunctor (u.obj i)) x).hom.app (PUnit.unit, j)
      ((R.psIso (pointFunctor (u.obj i)) x).inv.app (PUnit.unit, j) z) = z := viso_inv_hom _ _ _
  have hpp : (pbPointIso X u i x).hom = (X.mcat unitCat).comp
      (SmallCat.eqToHom (X.pb_comp_obj u (pointFunctor i) x)) (SmallCat.eqToHom e0) :=
    (seq_trans _ _).symm
  have s1 : ((R.comp unitCat).map (pbPointIso X u i x).hom).app (PUnit.unit, j) z =
      ((R.comp unitCat).map (SmallCat.eqToHom (X.pb_comp_obj u (pointFunctor i) x))).app
        (PUnit.unit, j) (((R.comp unitCat).map (SmallCat.eqToHom e0)).app (PUnit.unit, j) z) := by
    have := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) z)
      ((R.comp unitCat).map_comp (SmallCat.eqToHom (X.pb_comp_obj u (pointFunctor i) x))
        (SmallCat.eqToHom e0))
    exact (congrArg (fun m => SetDiagramHom.app ((R.comp unitCat).map m) (PUnit.unit, j) z) hpp).trans this
  have s2 : ((R.comp unitCat).map (SmallCat.eqToHom e0)).app (PUnit.unit, j) z =
      (R.psIso (CatFunctor.comp u (pointFunctor i)) x).hom.app (PUnit.unit, j)
        ((R.psIso (pointFunctor (u.obj i)) x).inv.app (PUnit.unit, j) z) := by
    refine Eq.trans ?_ hF
    exact (congrArg _ hz).symm
  have s3 : ((R.comp unitCat).map (pbPointIso X u i x).hom).app (PUnit.unit, j) z =
      (R.psIso (pointFunctor i) ((X.pb u).obj x)).hom.app (PUnit.unit, j)
        ((R.psIso u x).hom.app (i, j)
          ((R.psIso (pointFunctor (u.obj i)) x).inv.app (PUnit.unit, j) z)) :=
    s1.trans ((congrArg _ s2).trans hc)
  rw [s3]
  exact viso_hom_inv _ _ _

def fromEnd (v : YonedaEnd X J a R) : Modification (yonedaObj X J a) R where
  app := fromEndApp X J a R v
  naturality := fun I {x x'} f => sdh_ext fun ij h => by
    rcases ij with ⟨i, j⟩
    have m := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) (v.val j))
      ((R.comp unitCat).map_comp ((X.pb (pointFunctor i)).map f) h)
    refine Eq.trans ?_ (congrArg ((R.psIso (pointFunctor i) x').inv.app (PUnit.unit, j)) m).symm
    exact (psi_nat X J R f i j _).symm
  ps_compat := fun {I K} u x => sdh_ext fun ij h => by
    rcases ij with ⟨i, j⟩
    have m := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) (v.val j))
      ((R.comp unitCat).map_comp (pbPointIso X u i x).hom h)
    refine (congrArg ((R.psIso (pointFunctor i) ((X.pb u).obj x)).inv.app (PUnit.unit, j)) m).trans ?_
    exact psi_comp X J R u i x j _

theorem yend_ext {v w : YonedaEnd X J a R} (h : ∀ j, v.val j = w.val j) : v = w := by
  cases v; cases w; congr 1; funext j; exact h j

theorem toEnd_fromEnd (v : YonedaEnd X J a R) : toEnd X J a R (fromEnd X J a R v) = v := by
  apply yend_ext; intro j
  let z := (X.pb (pointFunctor (I := J.op) j)).obj a
  let ψ := R.psIso (pointFunctor (I := unitCat) PUnit.unit) z
  let w := ψ.inv.app (PUnit.unit, j) (((R.comp unitCat).map (eU X z)).app (PUnit.unit, j) (v.val j))
  show w = v.val j
  have hid := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) w) (R.psIso_id unitCat z)
  have hw : ψ.hom.app (PUnit.unit, j) w =
      ((R.comp unitCat).map (eU X z)).app (PUnit.unit, j) (v.val j) := viso_inv_hom _ _ _
  refine (hid.symm.trans ?_)
  show ((R.comp unitCat).map (SmallCat.eqToHom (X.pb_id_obj unitCat z))).app (PUnit.unit, j)
    (ψ.hom.app (PUnit.unit, j) w) = v.val j
  rw [hw]
  have hm := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) (v.val j))
    ((R.comp unitCat).map_comp (SmallCat.eqToHom (X.pb_id_obj unitCat z)) (eU X z))
  refine hm.symm.trans ?_
  show ((R.comp unitCat).map ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat z))
    (SmallCat.eqToHom (X.pb_id_obj unitCat z).symm))).app (PUnit.unit, j) (v.val j) = v.val j
  rw [seq_trans, seq_self, (R.comp unitCat).map_id]
  rfl

theorem fromEnd_toEnd (θ : Modification (yonedaObj X J a) R) :
    fromEnd X J a R (toEnd X J a R θ) = θ := by
  apply mod_ext; intro I x
  apply sdh_ext; intro ij h
  rcases ij with ⟨i, j⟩
  have hn := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) (eU X _))
    (θ.naturality unitCat h)
  have hp := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) h)
    (θ.ps_compat (pointFunctor i) x)
  show (R.psIso (pointFunctor i) x).inv.app (PUnit.unit, j)
    (((R.comp unitCat).map h).app (PUnit.unit, j)
      ((θ.app unitCat ((X.pb (pointFunctor (I := J.op) j)).obj a)).app (PUnit.unit, j) (eU X _))) =
    (θ.app I x).app (i, j) h
  have e1 : ((R.comp unitCat).map h).app (PUnit.unit, j)
      ((θ.app unitCat ((X.pb (pointFunctor (I := J.op) j)).obj a)).app (PUnit.unit, j) (eU X _)) =
      (R.psIso (pointFunctor i) x).hom.app (PUnit.unit, j) ((θ.app I x).app (i, j) h) := by
    refine hn.trans (Eq.trans ?_ hp)
    show (θ.app unitCat _).app (PUnit.unit, j)
        ((X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map h) (eU X _)) =
      (θ.app unitCat _).app (PUnit.unit, j) ((X.mcat unitCat).comp
        (pbPointIso X (pointFunctor i) PUnit.unit x).hom h)
    exact congrArg ((θ.app unitCat _).app (PUnit.unit, j)) (eU_nat X h)
  rw [e1]
  exact viso_hom_inv _ _ _

def yonedaEquiv : Equiv1 (Modification (yonedaObj X J a) R) (YonedaEnd X J a R) where
  toFun := toEnd X J a R
  invFun := fromEnd X J a R
  left_inv := fromEnd_toEnd X J a R
  right_inv := toEnd_fromEnd X J a R

end yon


section day
variable (X : SmallMonPrederivator) (J : SmallCat)

/-- representable `y(a)` at level `I`, object `x`, point `i` -/
abbrev Yv (a : (X.mcat unitCat).Obj) (I : SmallCat) (x : (X.mcat I).Obj) (i : I.Obj) : Type :=
  (((yonedaObj X unitCat a).comp I).obj x).obj (i, PUnit.unit)

/-- precomposition `y(b) → y(a)` for `g : a ⟶ b` -/
def Ymap {a b : (X.mcat unitCat).Obj} (g : (X.mcat unitCat).Hom a b) :
    Modification (yonedaObj X unitCat b) (yonedaObj X unitCat a) :=
  (yonedaFunctor X unitCat).map (a := b) (b := a) g

variable {X J}
variable (P Q : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))

abbrev PF (j : J.Obj) : (X.mcat unitCat).Obj → Type :=
  fun y => ((P.comp unitCat).obj y).obj (PUnit.unit, j)

abbrev PM (j : J.Obj) {y y' : (X.mcat unitCat).Obj} (f : (X.mcat unitCat).Hom y y') :
    PF P j y → PF P j y' :=
  fun p => ((P.comp unitCat).map f).app (PUnit.unit, j) p

variable (X) in
structure DE (I : SmallCat) (x : (X.mcat I).Obj) (i : I.Obj)
    (Fp Fq : (X.mcat unitCat).Obj → Type) : Type where
  y : (X.mcat unitCat).Obj
  w : (X.mcat unitCat).Obj
  h : Yv X ((X.mcat unitCat).tensorObj y w) I x i
  p : Fp y
  q : Fq w

variable (X) in
inductive DRel (I : SmallCat) (x : (X.mcat I).Obj) (i : I.Obj)
    (Fp Fq : (X.mcat unitCat).Obj → Type)
    (mp : ∀ {y y' : (X.mcat unitCat).Obj}, (X.mcat unitCat).Hom y y' → Fp y → Fp y')
    (mq : ∀ {y y' : (X.mcat unitCat).Obj}, (X.mcat unitCat).Hom y y' → Fq y → Fq y') :
    DE X I x i Fp Fq → DE X I x i Fp Fq → Prop
  | left {y y' w : (X.mcat unitCat).Obj} (f : (X.mcat unitCat).Hom y y')
      (h : Yv X ((X.mcat unitCat).tensorObj y' w) I x i) (p : Fp y) (q : Fq w) :
      DRel I x i Fp Fq mp mq ⟨y, w, ((Ymap X ((X.mcat unitCat).tensorHom f ((X.mcat unitCat).id w))).app I x).app
        (i, PUnit.unit) h, p, q⟩ ⟨y', w, h, mp f p, q⟩
  | right {y w w' : (X.mcat unitCat).Obj} (g : (X.mcat unitCat).Hom w w')
      (h : Yv X ((X.mcat unitCat).tensorObj y w') I x i) (p : Fp y) (q : Fq w) :
      DRel I x i Fp Fq mp mq ⟨y, w, ((Ymap X ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id y) g)).app I x).app
        (i, PUnit.unit) h, p, q⟩ ⟨y, w', h, p, mq g q⟩

def DayT (I : SmallCat) (x : (X.mcat I).Obj) (i : I.Obj) (j : J.Obj) : Type :=
  Quot (DRel X I x i (PF P j) (PF Q j) (PM P j) (PM Q j))

variable {P Q}
variable {P' Q' : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)}

/-- generic map of coends -/
def dlift {I I' : SmallCat} {x : (X.mcat I).Obj} {x' : (X.mcat I').Obj} {i : I.Obj} {i' : I'.Obj}
    {j j' : J.Obj}
    (φ : ∀ a, Yv X a I x i → Yv X a I' x' i')
    (hφ : ∀ {a b} (g : (X.mcat unitCat).Hom a b) (h : Yv X b I x i),
      φ a (((Ymap X g).app I x).app (i, PUnit.unit) h) = ((Ymap X g).app I' x').app (i', PUnit.unit) (φ b h))
    (ρ : ∀ y, ((P.comp unitCat).obj y).obj (PUnit.unit, j) → ((P'.comp unitCat).obj y).obj (PUnit.unit, j'))
    (hρ : ∀ {y y'} (f : (X.mcat unitCat).Hom y y') p,
      ρ y' (((P.comp unitCat).map f).app (PUnit.unit, j) p) = ((P'.comp unitCat).map f).app (PUnit.unit, j') (ρ y p))
    (σ : ∀ w, ((Q.comp unitCat).obj w).obj (PUnit.unit, j) → ((Q'.comp unitCat).obj w).obj (PUnit.unit, j'))
    (hσ : ∀ {w w'} (g : (X.mcat unitCat).Hom w w') q,
      σ w' (((Q.comp unitCat).map g).app (PUnit.unit, j) q) = ((Q'.comp unitCat).map g).app (PUnit.unit, j') (σ w q)) :
    DayT P Q I x i j → DayT P' Q' I' x' i' j' :=
  Quot.lift (fun e => Quot.mk _ ⟨e.y, e.w, φ _ e.h, ρ e.y e.p, σ e.w e.q⟩) (by
    intro e₁ e₂ r
    cases r with
    | left f h p q =>
      apply Quot.sound
      dsimp only
      rw [hφ, hρ]
      exact DRel.left f _ _ _
    | right g h p q =>
      apply Quot.sound
      dsimp only
      rw [hφ, hσ]
      exact DRel.right g _ _ _)

theorem dlift_mk {I I' : SmallCat} {x : (X.mcat I).Obj} {x' : (X.mcat I').Obj} {i : I.Obj} {i' : I'.Obj}
    {j j' : J.Obj} (φ hφ ρ hρ σ hσ) (e : DE X I x i (PF P j) (PF Q j)) :
    dlift (P' := P') (Q' := Q') (x' := x') (i' := i') (j' := j') φ hφ ρ hρ σ hσ (Quot.mk _ e) =
      Quot.mk _ ⟨e.y, e.w, φ _ e.h, ρ e.y e.p, σ e.w e.q⟩ := rfl

theorem sdh_ext_d {K : SmallCat} {F G : SetDiagram K} {m₁ m₂ : SetDiagramHom F G}
    (h : ∀ a x, m₁.app a x = m₂.app a x) : m₁ = m₂ := by
  cases m₁; cases m₂; congr 1; funext a x; exact h a x

theorem dmk_congr {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {j : J.Obj}
    {y w : (X.mcat unitCat).Obj} {h h' : Yv X ((X.mcat unitCat).tensorObj y w) I x i}
    {p p' : ((P.comp unitCat).obj y).obj (PUnit.unit, j)}
    {q q' : ((Q.comp unitCat).obj w).obj (PUnit.unit, j)}
    (e1 : h = h') (e2 : p = p') (e3 : q = q') :
    (Quot.mk (DRel X I x i (PF P j) (PF Q j) (PM P j) (PM Q j)) ⟨y, w, h, p, q⟩ : DayT P Q I x i j) = Quot.mk _ ⟨y, w, h', p', q'⟩ := by
  subst e1 e2 e3; rfl

/-- the diagram `(i,j) ↦ (P*Q)_I(x)(i,j)` -/
def dayDiag (I : SmallCat) (x : (X.mcat I).Obj) : SetDiagram (prodCat I J) where
  obj := fun ij => DayT P Q I x ij.1 ij.2
  map := fun {ij₁ ij₂} fg => dlift (P' := P) (Q' := Q) (x' := x) (i' := ij₂.1) (j' := ij₂.2)
    (fun a h => (((yonedaObj X unitCat a).comp I).obj x).map (a := (ij₁.1, PUnit.unit))
      (b := (ij₂.1, PUnit.unit)) (fg.1, PUnit.unit) h)
    (fun {a b} g h => (((Ymap X g).app I x).naturality (a := (ij₁.1, PUnit.unit))
      (b := (ij₂.1, PUnit.unit)) (fg.1, PUnit.unit) h))
    (fun y p => ((P.comp unitCat).obj y).map (a := (PUnit.unit, ij₁.2)) (b := (PUnit.unit, ij₂.2))
      (PUnit.unit, fg.2) p)
    (fun {y y'} f p => ((P.comp unitCat).map f).naturality (a := (PUnit.unit, ij₁.2))
      (b := (PUnit.unit, ij₂.2)) (PUnit.unit, fg.2) p)
    (fun w q => ((Q.comp unitCat).obj w).map (a := (PUnit.unit, ij₁.2)) (b := (PUnit.unit, ij₂.2))
      (PUnit.unit, fg.2) q)
    (fun {w w'} g q => ((Q.comp unitCat).map g).naturality (a := (PUnit.unit, ij₁.2))
      (b := (PUnit.unit, ij₂.2)) (PUnit.unit, fg.2) q)
  map_id := fun ij t => by
    induction t using Quot.ind with
    | mk e =>
      exact dmk_congr ((((yonedaObj X unitCat _).comp I).obj x).map_id (ij.1, PUnit.unit) e.h)
        (((P.comp unitCat).obj e.y).map_id (PUnit.unit, ij.2) e.p)
        (((Q.comp unitCat).obj e.w).map_id (PUnit.unit, ij.2) e.q)
  map_comp := fun {ij₁ ij₂ ij₃} g f t => by
    induction t using Quot.ind with
    | mk e =>
      exact dmk_congr ((((yonedaObj X unitCat _).comp I).obj x).map_comp
          (a := (ij₁.1, PUnit.unit)) (b := (ij₂.1, PUnit.unit)) (c := (ij₃.1, PUnit.unit))
          (g.1, PUnit.unit) (f.1, PUnit.unit) e.h)
        (((P.comp unitCat).obj e.y).map_comp (a := (PUnit.unit, ij₁.2)) (b := (PUnit.unit, ij₂.2))
          (c := (PUnit.unit, ij₃.2)) (PUnit.unit, g.2) (PUnit.unit, f.2) e.p)
        (((Q.comp unitCat).obj e.w).map_comp (a := (PUnit.unit, ij₁.2)) (b := (PUnit.unit, ij₂.2))
          (c := (PUnit.unit, ij₃.2)) (PUnit.unit, g.2) (PUnit.unit, f.2) e.q)

def dayMapX (I : SmallCat) {x x' : (X.mcat I).Obj} (f : (X.mcat I).Hom x x') :
    SetDiagramHom (dayDiag (P := P) (Q := Q) I x) (dayDiag (P := P) (Q := Q) I x') where
  app := fun ij => dlift (P' := P) (Q' := Q) (x' := x') (i' := ij.1) (j' := ij.2)
    (fun a h => (((yonedaObj X unitCat a).comp I).map f).app (ij.1, PUnit.unit) h)
    (fun {a b} g h => congrArg (fun m => SetDiagramHom.app m (ij.1, PUnit.unit) h)
      ((Ymap X g).naturality I f))
    (fun _ p => p) (fun _ _ => rfl) (fun _ q => q) (fun _ _ => rfl)
  naturality := fun {ij₁ ij₂} fg t => by
    induction t using Quot.ind with
    | mk e =>
      exact dmk_congr ((((yonedaObj X unitCat _).comp I).map f).naturality
        (a := (ij₁.1, PUnit.unit)) (b := (ij₂.1, PUnit.unit)) (fg.1, PUnit.unit) e.h) rfl rfl

def dayComp (I : SmallCat) :
    SmallToLargeFunctor (X.toSmallPrederivator.cat I) ((shiftPrederiv vSetLargePrederiv J).cat I) where
  obj := fun x => dayDiag (P := P) (Q := Q) I x
  map := fun f => dayMapX (P := P) (Q := Q) I f
  map_id := fun x => sdh_ext_d fun ij t => by
    induction t using Quot.ind with
    | mk e =>
      exact dmk_congr (congrArg (fun m => SetDiagramHom.app m (ij.1, PUnit.unit) e.h)
        (((yonedaObj X unitCat _).comp I).map_id x)) rfl rfl
  map_comp := fun g f => sdh_ext_d fun ij t => by
    induction t using Quot.ind with
    | mk e =>
      exact dmk_congr (congrArg (fun m => SetDiagramHom.app m (ij.1, PUnit.unit) e.h)
        (((yonedaObj X unitCat _).comp I).map_comp g f)) rfl rfl

theorem viso_hom_inv_d {J I : SmallCat} {F G : ((shiftPrederiv vSetLargePrederiv J).cat I).Obj}
    (e : @LargeIso ((shiftPrederiv vSetLargePrederiv J).cat I) F G)
    (a : (prodCat I J).Obj) (x : F.obj a) : e.inv.app a (e.hom.app a x) = x :=
  congrArg (fun m => SetDiagramHom.app m a x) e.hom_inv

theorem viso_inv_hom_d {J I : SmallCat} {F G : ((shiftPrederiv vSetLargePrederiv J).cat I).Obj}
    (e : @LargeIso ((shiftPrederiv vSetLargePrederiv J).cat I) F G)
    (a : (prodCat I J).Obj) (x : G.obj a) : e.hom.app a (e.inv.app a x) = x :=
  congrArg (fun m => SetDiagramHom.app m a x) e.inv_hom

theorem ymap_ps {I K : SmallCat} (u : CatFunctor I K) (x : (X.mcat K).Obj) (i : I.Obj)
    {a b : (X.mcat unitCat).Obj} (g : (X.mcat unitCat).Hom a b) (h : Yv X b K x (u.obj i)) :
    ((yonedaObj X unitCat a).psIso u x).hom.app (i, PUnit.unit)
      (((Ymap X g).app K x).app (u.obj i, PUnit.unit) h) =
    ((Ymap X g).app I ((X.pb u).obj x)).app (i, PUnit.unit)
      (((yonedaObj X unitCat b).psIso u x).hom.app (i, PUnit.unit) h) :=
  (congrArg (fun m => SetDiagramHom.app m (i, PUnit.unit) h) ((Ymap X g).ps_compat u x)).symm

theorem ymap_ps_inv {I K : SmallCat} (u : CatFunctor I K) (x : (X.mcat K).Obj) (i : I.Obj)
    {a b : (X.mcat unitCat).Obj} (g : (X.mcat unitCat).Hom a b)
    (h : Yv X b I ((X.pb u).obj x) i) :
    ((yonedaObj X unitCat a).psIso u x).inv.app (i, PUnit.unit)
      (((Ymap X g).app I ((X.pb u).obj x)).app (i, PUnit.unit) h) =
    ((Ymap X g).app K x).app (u.obj i, PUnit.unit)
      (((yonedaObj X unitCat b).psIso u x).inv.app (i, PUnit.unit) h) := by
  have e := ymap_ps u x i g (((yonedaObj X unitCat b).psIso u x).inv.app (i, PUnit.unit) h)
  rw [viso_inv_hom_d] at e
  rw [← e]
  exact viso_hom_inv_d _ _ _

def dayPsIsoHom {I K : SmallCat} (u : CatFunctor I K) (x : (X.mcat K).Obj) :
    SetDiagramHom (((shiftPrederiv vSetLargePrederiv J).pb u).obj (dayDiag (P := P) (Q := Q) K x))
      (dayDiag (P := P) (Q := Q) I ((X.pb u).obj x)) where
  app := fun ij => dlift (P' := P) (Q' := Q) (x' := (X.pb u).obj x) (i' := ij.1) (j' := ij.2)
    (fun a h => ((yonedaObj X unitCat a).psIso u x).hom.app (ij.1, PUnit.unit) h)
    (fun {a b} g h => ymap_ps u x ij.1 g h)
    (fun _ p => p) (fun _ _ => rfl) (fun _ q => q) (fun _ _ => rfl)
  naturality := fun {ij₁ ij₂} fg t => by
    induction t using Quot.ind with
    | mk e =>
      exact dmk_congr (((yonedaObj X unitCat _).psIso u x).hom.naturality
        (a := (ij₁.1, PUnit.unit)) (b := (ij₂.1, PUnit.unit)) (fg.1, PUnit.unit) e.h) rfl rfl

def dayPsIsoInv {I K : SmallCat} (u : CatFunctor I K) (x : (X.mcat K).Obj) :
    SetDiagramHom (dayDiag (P := P) (Q := Q) I ((X.pb u).obj x))
      (((shiftPrederiv vSetLargePrederiv J).pb u).obj (dayDiag (P := P) (Q := Q) K x)) where
  app := fun ij => dlift (P' := P) (Q' := Q) (x' := x) (i' := u.obj ij.1) (j' := ij.2)
    (fun a h => ((yonedaObj X unitCat a).psIso u x).inv.app (ij.1, PUnit.unit) h)
    (fun {a b} g h => ymap_ps_inv u x ij.1 g h)
    (fun _ p => p) (fun _ _ => rfl) (fun _ q => q) (fun _ _ => rfl)
  naturality := fun {ij₁ ij₂} fg t => by
    induction t using Quot.ind with
    | mk e =>
      exact dmk_congr (((yonedaObj X unitCat _).psIso u x).inv.naturality
        (a := (ij₁.1, PUnit.unit)) (b := (ij₂.1, PUnit.unit)) (fg.1, PUnit.unit) e.h) rfl rfl

variable (P Q) in
def dayObj : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J) where
  comp := dayComp (P := P) (Q := Q)
  psIso := fun {I K} u x =>
    { hom := dayPsIsoHom u x
      inv := dayPsIsoInv u x
      hom_inv := sdh_ext_d fun ij t => by
        induction t using Quot.ind with
        | mk e => exact dmk_congr (viso_hom_inv_d _ _ _) rfl rfl
      inv_hom := sdh_ext_d fun ij t => by
        induction t using Quot.ind with
        | mk e => exact dmk_congr (viso_inv_hom_d _ _ _) rfl rfl }
  psIso_nat := fun {I K} u {x y} f => sdh_ext_d fun ij t => by
    induction t using Quot.ind with
    | mk e =>
      exact dmk_congr (congrArg (fun m => SetDiagramHom.app m (ij.1, PUnit.unit) e.h)
        ((yonedaObj X unitCat _).psIso_nat u f)) rfl rfl
  psIso_id := fun I x => sdh_ext_d fun ij t => by
    induction t using Quot.ind with
    | mk e =>
      exact dmk_congr (congrArg (fun m => SetDiagramHom.app m (ij.1, PUnit.unit) e.h)
        ((yonedaObj X unitCat _).psIso_id I x)) rfl rfl
  psIso_comp := fun {I K L} v u x => sdh_ext_d fun ij t => by
    induction t using Quot.ind with
    | mk e =>
      exact dmk_congr (congrArg (fun m => SetDiagramHom.app m (ij.1, PUnit.unit) e.h)
        ((yonedaObj X unitCat _).psIso_comp v u x)) rfl rfl
  psIso_2cell := fun {I K} {u v} α x => sdh_ext_d fun ij t => by
    induction t using Quot.ind with
    | mk e =>
      exact dmk_congr (congrArg (fun m => SetDiagramHom.app m (ij.1, PUnit.unit) e.h)
        ((yonedaObj X unitCat _).psIso_2cell α x))
        (((P.comp unitCat).obj e.y).map_id (PUnit.unit, ij.2) e.p).symm
        (((Q.comp unitCat).obj e.w).map_id (PUnit.unit, ij.2) e.q).symm

def dayHom (θ : Modification P P') (φ : Modification Q Q') :
    Modification (dayObj P Q) (dayObj P' Q') where
  app := fun I x =>
    { app := fun ij => dlift (P' := P') (Q' := Q') (x' := x) (i' := ij.1) (j' := ij.2)
        (fun _ h => h) (fun _ _ => rfl)
        (fun y p => (θ.app unitCat y).app (PUnit.unit, ij.2) p)
        (fun {y y'} f p => congrArg (fun m => SetDiagramHom.app m (PUnit.unit, ij.2) p)
          (θ.naturality unitCat f).symm)
        (fun w q => (φ.app unitCat w).app (PUnit.unit, ij.2) q)
        (fun {w w'} g q => congrArg (fun m => SetDiagramHom.app m (PUnit.unit, ij.2) q)
          (φ.naturality unitCat g).symm)
      naturality := fun {ij₁ ij₂} fg t => by
        induction t using Quot.ind with
        | mk e =>
          exact dmk_congr rfl ((θ.app unitCat e.y).naturality (a := (PUnit.unit, ij₁.2))
              (b := (PUnit.unit, ij₂.2)) (PUnit.unit, fg.2) e.p)
            ((φ.app unitCat e.w).naturality (a := (PUnit.unit, ij₁.2))
              (b := (PUnit.unit, ij₂.2)) (PUnit.unit, fg.2) e.q) }
  naturality := fun I {x x'} f => sdh_ext_d fun ij t => by
    induction t using Quot.ind with
    | mk e => rfl
  ps_compat := fun {I K} u x => sdh_ext_d fun ij t => by
    induction t using Quot.ind with
    | mk e => rfl

theorem mod_ext_d {Y : SmallPrederivator} {W : LargePrederivator} {A B : PsdNat Y W}
    {θ φ : Modification A B} (h : ∀ I x, θ.app I x = φ.app I x) : θ = φ := by
  cases θ; cases φ; congr 1; funext I x; exact h I x

theorem dayHom_id : dayHom ((internalHomCat _ _).id P) ((internalHomCat _ _).id Q) =
    (internalHomCat _ _).id (dayObj P Q) :=
  mod_ext_d fun I x => sdh_ext_d fun ij t => by
    induction t using Quot.ind with
    | mk e => rfl

theorem dayHom_comp {P'' Q'' : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)}
    (g₁ : Modification P' P'') (f₁ : Modification P P') (g₂ : Modification Q' Q'')
    (f₂ : Modification Q Q') :
    dayHom ((internalHomCat _ _).comp g₁ f₁) ((internalHomCat _ _).comp g₂ f₂) =
      (internalHomCat _ _).comp (dayHom g₁ g₂) (dayHom f₁ f₂) :=
  mod_ext_d fun I x => sdh_ext_d fun ij t => by
    induction t using Quot.ind with
    | mk e => rfl

theorem day_pb_obj {J₁ : SmallCat} (v : CatFunctor J₁ J) :
    internalHomVSetPbObj v (dayObj P Q) =
      dayObj (internalHomVSetPbObj v P) (internalHomVSetPbObj v Q) := rfl

end day

section kelly
variable {X : SmallMonPrederivator} {J : SmallCat}
variable {P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)}

def kbVal (φ : Modification (extProd X J P Q) (precompTensor X J R)) (I : SmallCat)
    (x : (X.mcat I).Obj) (i : I.Obj) (j : J.Obj) (e : DE X I x i (PF P j) (PF Q j)) :
    ((R.comp I).obj x).obj (i, j) :=
  (R.psIso (pointFunctor i) x).inv.app (PUnit.unit, j)
    (((R.comp unitCat).map ((X.mcat unitCat).comp e.h (eU X _))).app (PUnit.unit, j)
      ((φ.app unitCat (e.y, e.w)).app (PUnit.unit, j) (e.p, e.q)))

theorem kb_resp (φ : Modification (extProd X J P Q) (precompTensor X J R)) (I : SmallCat)
    (x : (X.mcat I).Obj) (i : I.Obj) (j : J.Obj) (e₁ e₂ : DE X I x i (PF P j) (PF Q j))
    (r : DRel X I x i (PF P j) (PF Q j) (PM P j) (PM Q j) e₁ e₂) :
    kbVal φ I x i j e₁ = kbVal φ I x i j e₂ := by
  cases r with
  | @left y y' w f h p q =>
    unfold kbVal
    refine congrArg ((R.psIso (pointFunctor i) x).inv.app (PUnit.unit, j)) ?_
    have k1 : (X.mcat unitCat).comp (((Ymap X ((X.mcat unitCat).tensorHom f
        ((X.mcat unitCat).id _))).app I x).app (i, PUnit.unit) h) (eU X _) =
        (X.mcat unitCat).comp ((X.mcat unitCat).comp h (eU X _))
          ((X.mcat unitCat).tensorHom f ((X.mcat unitCat).id _)) := by
      show (X.mcat unitCat).comp ((X.mcat unitCat).comp h
        ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map _)) (eU X _) = _
      exact ((X.mcat unitCat).comp_assoc _ _ _).trans ((congrArg ((X.mcat unitCat).comp h)
        (eU_nat X _)).trans ((X.mcat unitCat).comp_assoc _ _ _).symm)
    have m := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j)
      ((φ.app unitCat (_, _)).app (PUnit.unit, j) (p, q)))
      ((R.comp unitCat).map_comp ((X.mcat unitCat).comp h (eU X _))
        ((X.mcat unitCat).tensorHom f ((X.mcat unitCat).id _)))
    have n := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) (p, q))
      (φ.naturality unitCat (x := (y, w)) (y := (y', w)) (f, (X.mcat unitCat).id w))
    refine (congrArg (fun k => SetDiagramHom.app ((R.comp unitCat).map k) (PUnit.unit, j)
      ((φ.app unitCat (_, _)).app (PUnit.unit, j) (p, q))) k1).trans (m.trans ?_)
    refine congrArg (SetDiagramHom.app ((R.comp unitCat).map
      ((X.mcat unitCat).comp h (eU X _))) (PUnit.unit, j)) (n.trans ?_)
    show (φ.app unitCat (_, _)).app (PUnit.unit, j) (_, ((Q.comp unitCat).map
      ((X.mcat unitCat).id _)).app (PUnit.unit, j) q) = _
    rw [(Q.comp unitCat).map_id]
    rfl
  | @right y w w' g h p q =>
    unfold kbVal
    refine congrArg ((R.psIso (pointFunctor i) x).inv.app (PUnit.unit, j)) ?_
    have k1 : (X.mcat unitCat).comp (((Ymap X ((X.mcat unitCat).tensorHom
        ((X.mcat unitCat).id _) g)).app I x).app (i, PUnit.unit) h) (eU X _) =
        (X.mcat unitCat).comp ((X.mcat unitCat).comp h (eU X _))
          ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id _) g) := by
      show (X.mcat unitCat).comp ((X.mcat unitCat).comp h
        ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map _)) (eU X _) = _
      exact ((X.mcat unitCat).comp_assoc _ _ _).trans ((congrArg ((X.mcat unitCat).comp h)
        (eU_nat X _)).trans ((X.mcat unitCat).comp_assoc _ _ _).symm)
    have m := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j)
      ((φ.app unitCat (_, _)).app (PUnit.unit, j) (p, q)))
      ((R.comp unitCat).map_comp ((X.mcat unitCat).comp h (eU X _))
        ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id _) g))
    have n := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) (p, q))
      (φ.naturality unitCat (x := (y, w)) (y := (y, w')) ((X.mcat unitCat).id y, g))
    refine (congrArg (fun k => SetDiagramHom.app ((R.comp unitCat).map k) (PUnit.unit, j)
      ((φ.app unitCat (_, _)).app (PUnit.unit, j) (p, q))) k1).trans (m.trans ?_)
    refine congrArg (SetDiagramHom.app ((R.comp unitCat).map
      ((X.mcat unitCat).comp h (eU X _))) (PUnit.unit, j)) (n.trans ?_)
    show (φ.app unitCat (_, _)).app (PUnit.unit, j) (((P.comp unitCat).map
      ((X.mcat unitCat).id _)).app (PUnit.unit, j) p, _) = _
    rw [(P.comp unitCat).map_id]
    rfl

def kbApp (φ : Modification (extProd X J P Q) (precompTensor X J R)) (I : SmallCat)
    (x : (X.mcat I).Obj) : SetDiagramHom ((dayObj P Q).comp I |>.obj x) ((R.comp I).obj x) where
  app := fun ij => Quot.lift (kbVal φ I x ij.1 ij.2) (kb_resp φ I x ij.1 ij.2)
  naturality := fun {ij₁ ij₂} fg t => by
    induction t using Quot.ind with
    | mk e =>
    rcases ij₁ with ⟨i₁, j₁⟩; rcases ij₂ with ⟨i₂, j₂⟩; rcases fg with ⟨f, g⟩
    rcases e with ⟨y, w, h, p, q⟩
    let A := (X.pb2 (pointNatTrans f)).app x
    let k := (X.mcat unitCat).comp h (eU X ((X.mcat unitCat).tensorObj y w))
    let v := (φ.app unitCat (y, w)).app (PUnit.unit, j₁) (p, q)
    have hB : (X.pb2 (pointNatTrans (I := unitCat.op) (i₁ := PUnit.unit) (i₂ := PUnit.unit)
        PUnit.unit)).app ((X.mcat unitCat).tensorObj y w) = (X.mcat unitCat).id _ :=
      X.pb2_id _ _
    have hk : (X.mcat unitCat).comp ((X.mcat unitCat).comp A ((X.mcat unitCat).comp h
        ((X.pb2 (pointNatTrans (I := unitCat.op) (i₁ := PUnit.unit) (i₂ := PUnit.unit)
          PUnit.unit)).app ((X.mcat unitCat).tensorObj y w)))) (eU X _) =
        (X.mcat unitCat).comp A k := by
      rw [hB]
      exact (congrArg (fun t => (X.mcat unitCat).comp ((X.mcat unitCat).comp A t) (eU X _))
        ((X.mcat unitCat).comp_id h)).trans ((X.mcat unitCat).comp_assoc _ _ _)
    have hv : (φ.app unitCat (y, w)).app (PUnit.unit, j₂)
        (((P.comp unitCat).obj y).map (a := (PUnit.unit, j₁)) (b := (PUnit.unit, j₂)) (PUnit.unit, g) p,
         ((Q.comp unitCat).obj w).map (a := (PUnit.unit, j₁)) (b := (PUnit.unit, j₂)) (PUnit.unit, g) q) =
        ((R.comp unitCat).obj ((X.mcat unitCat).tensorObj y w)).map (a := (PUnit.unit, j₁))
          (b := (PUnit.unit, j₂)) (PUnit.unit, g) v :=
      ((φ.app unitCat (y, w)).naturality (a := (PUnit.unit, j₁)) (b := (PUnit.unit, j₂))
        (PUnit.unit, g) (p, q)).symm
    show ((R.comp I).obj x).map (f, g) (kbVal φ I x i₁ j₁ ⟨y, w, h, p, q⟩) =
      kbVal φ I x i₂ j₂ ⟨y, w, _, _, _⟩
    unfold kbVal
    have hR : ((R.comp unitCat).map ((X.mcat unitCat).comp ((X.mcat unitCat).comp A
        ((X.mcat unitCat).comp h ((X.pb2 (pointNatTrans (I := unitCat.op) (i₁ := PUnit.unit)
          (i₂ := PUnit.unit) PUnit.unit)).app ((X.mcat unitCat).tensorObj y w)))) (eU X _))).app
          (PUnit.unit, j₂) ((φ.app unitCat (y, w)).app (PUnit.unit, j₂)
        (((P.comp unitCat).obj y).map (a := (PUnit.unit, j₁)) (b := (PUnit.unit, j₂)) (PUnit.unit, g) p,
         ((Q.comp unitCat).obj w).map (a := (PUnit.unit, j₁)) (b := (PUnit.unit, j₂)) (PUnit.unit, g) q)) =
        ((R.comp unitCat).map A).app (PUnit.unit, j₂)
          (((R.comp unitCat).obj ((X.pb (pointFunctor i₁)).obj x)).map (a := (PUnit.unit, j₁))
            (b := (PUnit.unit, j₂)) (PUnit.unit, g) (((R.comp unitCat).map k).app (PUnit.unit, j₁) v)) := by
      refine (congrArg (fun m => SetDiagramHom.app ((R.comp unitCat).map m) (PUnit.unit, j₂) _) hk).trans ?_
      refine (congrArg (fun t => SetDiagramHom.app ((R.comp unitCat).map ((X.mcat unitCat).comp A k))
        (PUnit.unit, j₂) t) hv).trans ?_
      have m1 := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j₂)
        (((R.comp unitCat).obj ((X.mcat unitCat).tensorObj y w)).map (a := (PUnit.unit, j₁))
          (b := (PUnit.unit, j₂)) (PUnit.unit, g) v)) ((R.comp unitCat).map_comp A k)
      refine m1.trans ?_
      exact congrArg (((R.comp unitCat).map A).app (PUnit.unit, j₂))
        (((R.comp unitCat).map k).naturality (a := (PUnit.unit, j₁)) (b := (PUnit.unit, j₂))
          (PUnit.unit, g) v).symm
    refine Eq.trans ?_ (congrArg ((R.psIso (pointFunctor i₂) x).inv.app (PUnit.unit, j₂)) hR).symm
    rw [psi_2cell]
    have hn := (R.psIso (pointFunctor i₁) x).inv.naturality (a := (PUnit.unit, j₁))
      (b := (PUnit.unit, j₂)) (PUnit.unit, g) (((R.comp unitCat).map k).app (PUnit.unit, j₁) v)
    refine Eq.trans ?_ (congrArg (((R.comp I).obj x).map (a := (i₁, j₂)) (b := (i₂, j₂))
      (f, J.id j₂)) hn)
    refine Eq.trans ?_ (((R.comp I).obj x).map_comp (a := (i₁, j₁)) (b := (i₁, j₂)) (c := (i₂, j₂))
      (f, J.id j₂) (I.id i₁, g) _)
    show _ = ((R.comp I).obj x).map (I.comp f (I.id i₁), J.comp (J.id j₂) g) _
    rw [I.comp_id, J.id_comp]

def kellyBack (φ : Modification (extProd X J P Q) (precompTensor X J R)) :
    Modification (dayObj P Q) R where
  app := kbApp φ
  naturality := fun I {x x'} f => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e =>
    rcases ij with ⟨i, j⟩
    rcases e with ⟨y, w, h, p, q⟩
    let v := (φ.app unitCat (y, w)).app (PUnit.unit, j) (p, q)
    have m := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) v)
      ((R.comp unitCat).map_comp ((X.pb (pointFunctor i)).map f)
        ((X.mcat unitCat).comp h (eU X ((X.mcat unitCat).tensorObj y w))))
    have hc : (X.mcat unitCat).comp ((X.mcat unitCat).comp ((X.pb (pointFunctor i)).map f) h)
        (eU X ((X.mcat unitCat).tensorObj y w)) = (X.mcat unitCat).comp
          ((X.pb (pointFunctor i)).map f) ((X.mcat unitCat).comp h (eU X _)) :=
      (X.mcat unitCat).comp_assoc _ _ _
    show _ = (R.psIso (pointFunctor i) x').inv.app (PUnit.unit, j)
      (((R.comp unitCat).map ((X.mcat unitCat).comp ((X.mcat unitCat).comp
        ((X.pb (pointFunctor i)).map f) h) (eU X _))).app (PUnit.unit, j) v)
    refine Eq.trans ?_ (congrArg (fun m => (R.psIso (pointFunctor i) x').inv.app (PUnit.unit, j)
      (SetDiagramHom.app ((R.comp unitCat).map m) (PUnit.unit, j) v)) hc).symm
    refine Eq.trans ?_ (congrArg ((R.psIso (pointFunctor i) x').inv.app (PUnit.unit, j)) m).symm
    exact (psi_nat X J R f i j _).symm
  ps_compat := fun {I K} u x => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e =>
    rcases ij with ⟨i, j⟩
    rcases e with ⟨y, w, h, p, q⟩
    let v := (φ.app unitCat (y, w)).app (PUnit.unit, j) (p, q)
    have m := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) v)
      ((R.comp unitCat).map_comp (pbPointIso X u i x).hom
        ((X.mcat unitCat).comp h (eU X ((X.mcat unitCat).tensorObj y w))))
    have hc : (X.mcat unitCat).comp ((X.mcat unitCat).comp (pbPointIso X u i x).hom h)
        (eU X ((X.mcat unitCat).tensorObj y w)) = (X.mcat unitCat).comp
          (pbPointIso X u i x).hom ((X.mcat unitCat).comp h (eU X _)) :=
      (X.mcat unitCat).comp_assoc _ _ _
    show (R.psIso (pointFunctor i) ((X.pb u).obj x)).inv.app (PUnit.unit, j)
      (((R.comp unitCat).map ((X.mcat unitCat).comp ((X.mcat unitCat).comp
        (pbPointIso X u i x).hom h) (eU X _))).app (PUnit.unit, j) v) = _
    refine (congrArg (fun m => (R.psIso (pointFunctor i) ((X.pb u).obj x)).inv.app (PUnit.unit, j)
      (SetDiagramHom.app ((R.comp unitCat).map m) (PUnit.unit, j) v)) hc).trans ?_
    refine (congrArg ((R.psIso (pointFunctor i) ((X.pb u).obj x)).inv.app (PUnit.unit, j)) m).trans ?_
    exact psi_comp X J R u i x j _

end kelly

end OMA.P290023


open OMA.S_mo_290023

namespace OMA.P290023

theorem seq_trans' {C : SmallCat} {a b c d : C.Obj} (h1 : a = b) (h2 : b = c) (f : C.Hom d a) :
    C.comp (SmallCat.eqToHom h2) (C.comp (SmallCat.eqToHom h1) f) =
      C.comp (SmallCat.eqToHom (h1.trans h2)) f := by
  rw [← C.comp_assoc, seq_trans]

theorem seq_functor {C D : SmallCat} (F : CatFunctor C D) {a b : C.Obj} (h : a = b) :
    F.map (SmallCat.eqToHom h) = SmallCat.eqToHom (congrArg F.obj h) := by
  subst h; exact F.map_id a

theorem seq_tensor (C : MonSmallCat) {a b c d : C.Obj} (h1 : a = b) (h2 : c = d) :
    C.tensorHom (SmallCat.eqToHom h1) (SmallCat.eqToHom h2) =
      SmallCat.eqToHom (congrArg₂ C.tensorObj h1 h2) := by
  subst h1; subst h2; exact C.tensor_id _ _

section kf
variable {X : SmallMonPrederivator} {J : SmallCat}
variable {P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)}

/-- the canonical `s(x_i ⊗ y_i) ⟶ (x ⊗ y)_i` -/
def kh {I : SmallCat} (x y : (X.mcat I).Obj) (i : I.Obj) :
    Yv X ((X.mcat unitCat).tensorObj ((X.pb (pointFunctor i)).obj x) ((X.pb (pointFunctor i)).obj y))
      I ((X.mcat I).tensorObj x y) i :=
  SmallCat.eqToHom ((X.pb_id_obj unitCat _).trans (X.pb_tensor_obj (pointFunctor i) x y).symm)

def kfVal (ψ : Modification (dayObj P Q) R) (I : SmallCat) (x y : (X.mcat I).Obj) (i : I.Obj)
    (j : J.Obj) (p : ((P.comp I).obj x).obj (i, j)) (q : ((Q.comp I).obj y).obj (i, j)) :
    ((R.comp I).obj ((X.mcat I).tensorObj x y)).obj (i, j) :=
  (ψ.app I ((X.mcat I).tensorObj x y)).app (i, j)
    (Quot.mk _ ⟨(X.pb (pointFunctor i)).obj x, (X.pb (pointFunctor i)).obj y, kh x y i,
      (P.psIso (pointFunctor i) x).hom.app (PUnit.unit, j) p,
      (Q.psIso (pointFunctor i) y).hom.app (PUnit.unit, j) q⟩)


variable (X) in
theorem sp_map {a b : (X.mcat unitCat).Obj} (f : (X.mcat unitCat).Hom a b) :
    (X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map f =
      (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat b).symm)
        ((X.mcat unitCat).comp f (SmallCat.eqToHom (X.pb_id_obj unitCat a))) :=
  X.pb_id_map f

variable (X) in
theorem s_map {a b : (X.mcat unitCat).Obj} (f : (X.mcat unitCat).Hom a b) :
    (X.pb (pointFunctor (I := unitCat) PUnit.unit)).map f =
      (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat b).symm)
        ((X.mcat unitCat).comp f (SmallCat.eqToHom (X.pb_id_obj unitCat a))) :=
  X.pb_id_map f

variable (P Q) in
/-- the basic coend relation, two-sided -/
theorem dsound2 {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {j : J.Obj}
    {y y' w w' : (X.mcat unitCat).Obj} (a : (X.mcat unitCat).Hom y y')
    (b : (X.mcat unitCat).Hom w w') (h : Yv X ((X.mcat unitCat).tensorObj y' w') I x i)
    (p : ((P.comp unitCat).obj y).obj (PUnit.unit, j))
    (q : ((Q.comp unitCat).obj w).obj (PUnit.unit, j)) :
    (Quot.mk (DRel X I x i (PF P j) (PF Q j) (PM P j) (PM Q j))
      ⟨y, w, (X.mcat unitCat).comp h ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map
        ((X.mcat unitCat).tensorHom a b)), p, q⟩ : DayT P Q I x i j) =
    Quot.mk _ ⟨y', w', h, PM P j a p, PM Q j b q⟩ := by
  have e : (X.mcat unitCat).comp h ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map
        ((X.mcat unitCat).tensorHom a b)) =
      ((Ymap X ((X.mcat unitCat).tensorHom a ((X.mcat unitCat).id w))).app I x).app (i, PUnit.unit)
        (((Ymap X ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id y') b)).app I x).app
          (i, PUnit.unit) h) := by
    have tc : (X.mcat unitCat).tensorHom a b = (X.mcat unitCat).comp
        ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id y') b)
        ((X.mcat unitCat).tensorHom a ((X.mcat unitCat).id w)) := by
      rw [← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).id_comp, (X.mcat unitCat).comp_id]
    exact (congrArg ((X.mcat unitCat).comp h) ((congrArg
      (X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map tc).trans
      ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map_comp _ _))).trans
      ((X.mcat unitCat).comp_assoc _ _ _).symm
  rw [e]
  refine (Quot.sound (DRel.left (Fp := PF P j) (Fq := PF Q j) (mp := PM P j) (mq := PM Q j)
    a _ p q)).trans ?_
  exact Quot.sound (DRel.right (Fp := PF P j) (Fq := PF Q j) (mp := PM P j) (mq := PM Q j) b h _ q)


variable (T : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) in
theorem ps_hom_fg {I : SmallCat} (x : (X.mcat I).Obj) {i₁ i₂ : I.Obj} {j₁ j₂ : J.Obj}
    (f : I.Hom i₁ i₂) (g : J.Hom j₁ j₂) (z : ((T.comp I).obj x).obj (i₁, j₁)) :
    (T.psIso (pointFunctor i₂) x).hom.app (PUnit.unit, j₂) (((T.comp I).obj x).map (f, g) z) =
      ((T.comp unitCat).map ((X.pb2 (pointNatTrans f)).app x)).app (PUnit.unit, j₂)
        (((T.comp unitCat).obj ((X.pb (pointFunctor i₁)).obj x)).map (a := (PUnit.unit, j₁))
          (b := (PUnit.unit, j₂)) (PUnit.unit, g)
          ((T.psIso (pointFunctor i₁) x).hom.app (PUnit.unit, j₁) z)) := by
  have h1 := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j₂)
    (((T.comp I).obj x).map (a := (i₁, j₁)) (b := (i₁, j₂)) (I.id i₁, g) z))
    (T.psIso_2cell (pointNatTrans f) x)
  have h2 := (T.psIso (pointFunctor i₁) x).hom.naturality (a := (PUnit.unit, j₁))
    (b := (PUnit.unit, j₂)) (PUnit.unit, g) z
  have h3 := ((T.comp I).obj x).map_comp (a := (i₁, j₁)) (b := (i₁, j₂)) (c := (i₂, j₂))
    (f, J.id j₂) (I.id i₁, g) z
  have h4 : (prodCat I J).comp (a := (i₁, j₁)) (b := (i₁, j₂)) (c := (i₂, j₂)) (f, J.id j₂)
      (I.id i₁, g) = (f, g) := by
    show (I.comp f (I.id i₁), J.comp (J.id j₂) g) = (f, g)
    rw [I.comp_id, J.id_comp]
  rw [h4] at h3
  exact (congrArg _ h3).trans (h1.symm.trans (congrArg _ h2.symm))

theorem kf_nat_core {I : SmallCat} (x y : (X.mcat I).Obj) {i₁ i₂ : I.Obj} {j₁ j₂ : J.Obj}
    (f : I.Hom i₁ i₂) (g : J.Hom j₁ j₂) (p : ((P.comp I).obj x).obj (i₁, j₁))
    (q : ((Q.comp I).obj y).obj (i₁, j₁)) :
    (dayDiag (P := P) (Q := Q) I ((X.mcat I).tensorObj x y)).map (a := (i₁, j₁)) (b := (i₂, j₂))
      (f, g) (Quot.mk (DRel X I _ i₁ (PF P j₁) (PF Q j₁) (PM P j₁) (PM Q j₁))
        ⟨(X.pb (pointFunctor i₁)).obj x, (X.pb (pointFunctor i₁)).obj y, kh x y i₁,
          (P.psIso (pointFunctor i₁) x).hom.app (PUnit.unit, j₁) p,
          (Q.psIso (pointFunctor i₁) y).hom.app (PUnit.unit, j₁) q⟩) =
    Quot.mk (DRel X I _ i₂ (PF P j₂) (PF Q j₂) (PM P j₂) (PM Q j₂))
        ⟨(X.pb (pointFunctor i₂)).obj x, (X.pb (pointFunctor i₂)).obj y, kh x y i₂,
          (P.psIso (pointFunctor i₂) x).hom.app (PUnit.unit, j₂) (((P.comp I).obj x).map (f, g) p),
          (Q.psIso (pointFunctor i₂) y).hom.app (PUnit.unit, j₂) (((Q.comp I).obj y).map (f, g) q)⟩ := by
  rw [ps_hom_fg P x f g p, ps_hom_fg Q y f g q]
  refine Eq.trans ?_ (dsound2 P Q _ _ _ _ _)
  refine dmk_congr ?_ rfl rfl
  have hB : (X.pb2 (pointNatTrans (I := unitCat.op) (i₁ := PUnit.unit) (i₂ := PUnit.unit)
      PUnit.unit)).app ((X.mcat unitCat).tensorObj ((X.pb (pointFunctor i₁)).obj x)
        ((X.pb (pointFunctor i₁)).obj y)) = (X.mcat unitCat).id _ := X.pb2_id _ _
  show (X.mcat unitCat).comp ((X.pb2 (pointNatTrans f)).app ((X.mcat I).tensorObj x y))
    ((X.mcat unitCat).comp (kh x y i₁) ((X.pb2 (pointNatTrans (I := unitCat.op)
      (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit)).app _)) = _
  simp only [hB, (X.mcat unitCat).comp_id, X.pb2_tensor, sp_map, kh, (X.mcat unitCat).comp_assoc]
  erw [seq_trans, seq_trans']
  rfl

def kfApp (ψ : Modification (dayObj P Q) R) (I : SmallCat) (xy : (X.mcat I).Obj × (X.mcat I).Obj) :
    SetDiagramHom (((extProd X J P Q).comp I).obj xy) (((precompTensor X J R).comp I).obj xy) where
  app := fun ij pq => kfVal ψ I xy.1 xy.2 ij.1 ij.2 pq.1 pq.2
  naturality := fun {ij₁ ij₂} fg pq => by
    rcases ij₁ with ⟨i₁, j₁⟩; rcases ij₂ with ⟨i₂, j₂⟩; rcases fg with ⟨f, g⟩
    rcases xy with ⟨x, y⟩; rcases pq with ⟨p, q⟩
    unfold kfVal
    refine ((ψ.app I ((X.mcat I).tensorObj x y)).naturality (a := (i₁, j₁)) (b := (i₂, j₂))
      (f, g) _).trans ?_
    exact congrArg ((ψ.app I ((X.mcat I).tensorObj x y)).app (i₂, j₂)) (kf_nat_core x y f g p q)


variable (T : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) in
theorem ps_hom_nat {I : SmallCat} {x x' : (X.mcat I).Obj} (f : (X.mcat I).Hom x x') (i : I.Obj)
    (j : J.Obj) (z : ((T.comp I).obj x).obj (i, j)) :
    (T.psIso (pointFunctor i) x').hom.app (PUnit.unit, j) (((T.comp I).map f).app (i, j) z) =
      ((T.comp unitCat).map ((X.pb (pointFunctor i)).map f)).app (PUnit.unit, j)
        ((T.psIso (pointFunctor i) x).hom.app (PUnit.unit, j) z) :=
  (congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) z) (T.psIso_nat (pointFunctor i) f)).symm

theorem kf_mnat_core {I : SmallCat} {x y x' y' : (X.mcat I).Obj} (f : (X.mcat I).Hom x x')
    (g : (X.mcat I).Hom y y') (i : I.Obj) (j : J.Obj) (p : ((P.comp I).obj x).obj (i, j))
    (q : ((Q.comp I).obj y).obj (i, j)) :
    (dayMapX (P := P) (Q := Q) I ((X.mcat I).tensorHom f g)).app (i, j)
      (Quot.mk (DRel X I _ i (PF P j) (PF Q j) (PM P j) (PM Q j))
        ⟨(X.pb (pointFunctor i)).obj x, (X.pb (pointFunctor i)).obj y, kh x y i,
          (P.psIso (pointFunctor i) x).hom.app (PUnit.unit, j) p,
          (Q.psIso (pointFunctor i) y).hom.app (PUnit.unit, j) q⟩) =
    Quot.mk (DRel X I _ i (PF P j) (PF Q j) (PM P j) (PM Q j))
        ⟨(X.pb (pointFunctor i)).obj x', (X.pb (pointFunctor i)).obj y', kh x' y' i,
          (P.psIso (pointFunctor i) x').hom.app (PUnit.unit, j) (((P.comp I).map f).app (i, j) p),
          (Q.psIso (pointFunctor i) y').hom.app (PUnit.unit, j) (((Q.comp I).map g).app (i, j) q)⟩ := by
  rw [ps_hom_nat P f i j p, ps_hom_nat Q g i j q]
  refine Eq.trans ?_ (dsound2 P Q _ _ _ _ _)
  refine dmk_congr ?_ rfl rfl
  show (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map ((X.mcat I).tensorHom f g)) (kh x y i) = _
  simp only [X.pb_tensor_map, sp_map, kh, (X.mcat unitCat).comp_assoc]
  erw [seq_trans, seq_trans']
  rfl


variable (T : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) in
theorem ps_comp_hom {I K : SmallCat} (u : CatFunctor I K) (i : I.Obj) (x : (X.mcat K).Obj)
    (j : J.Obj) (z : ((T.comp K).obj x).obj (u.obj i, j)) :
    (T.psIso (pointFunctor i) ((X.pb u).obj x)).hom.app (PUnit.unit, j)
      ((T.psIso u x).hom.app (i, j) z) =
    ((T.comp unitCat).map (pbPointIso X u i x).hom).app (PUnit.unit, j)
      ((T.psIso (pointFunctor (u.obj i)) x).hom.app (PUnit.unit, j) z) := by
  have h := psi_comp X J T u i x j ((T.psIso (pointFunctor (u.obj i)) x).hom.app (PUnit.unit, j) z)
  have h2 : (T.psIso (pointFunctor (u.obj i)) x).inv.app (PUnit.unit, j)
      ((T.psIso (pointFunctor (u.obj i)) x).hom.app (PUnit.unit, j) z) = z := viso_hom_inv _ _ _
  refine (congrArg (fun t => (T.psIso (pointFunctor i) ((X.pb u).obj x)).hom.app (PUnit.unit, j)
    ((T.psIso u x).hom.app (i, j) t)) h2.symm).trans ?_
  refine (congrArg ((T.psIso (pointFunctor i) ((X.pb u).obj x)).hom.app (PUnit.unit, j)) h.symm).trans ?_
  exact viso_inv_hom _ _ _

theorem kf_ps_core {I K : SmallCat} (u : CatFunctor I K) (x y : (X.mcat K).Obj) (i : I.Obj)
    (j : J.Obj) (p : ((P.comp K).obj x).obj (u.obj i, j)) (q : ((Q.comp K).obj y).obj (u.obj i, j)) :
    (dayMapX (P := P) (Q := Q) I (SmallCat.eqToHom (X.pb_tensor_obj u x y))).app (i, j)
      ((dayPsIsoHom (P := P) (Q := Q) u ((X.mcat K).tensorObj x y)).app (i, j)
        (Quot.mk (DRel X K _ (u.obj i) (PF P j) (PF Q j) (PM P j) (PM Q j))
        ⟨(X.pb (pointFunctor (u.obj i))).obj x, (X.pb (pointFunctor (u.obj i))).obj y,
          kh x y (u.obj i),
          (P.psIso (pointFunctor (u.obj i)) x).hom.app (PUnit.unit, j) p,
          (Q.psIso (pointFunctor (u.obj i)) y).hom.app (PUnit.unit, j) q⟩)) =
    Quot.mk (DRel X I _ i (PF P j) (PF Q j) (PM P j) (PM Q j))
        ⟨(X.pb (pointFunctor i)).obj ((X.pb u).obj x), (X.pb (pointFunctor i)).obj ((X.pb u).obj y),
          kh ((X.pb u).obj x) ((X.pb u).obj y) i,
          (P.psIso (pointFunctor i) ((X.pb u).obj x)).hom.app (PUnit.unit, j)
            ((P.psIso u x).hom.app (i, j) p),
          (Q.psIso (pointFunctor i) ((X.pb u).obj y)).hom.app (PUnit.unit, j)
            ((Q.psIso u y).hom.app (i, j) q)⟩ := by
  rw [ps_comp_hom P u i x j p, ps_comp_hom Q u i y j q]
  refine Eq.trans ?_ (dsound2 P Q _ _ _ _ _)
  refine dmk_congr ?_ rfl rfl
  show (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map
    (SmallCat.eqToHom (X.pb_tensor_obj u x y)))
    ((X.mcat unitCat).comp (pbPointIso X u i ((X.mcat K).tensorObj x y)).hom (kh x y (u.obj i))) = _
  simp only [pbPointIso, sp_map, kh, seq_functor, seq_tensor]
  erw [seq_trans, seq_trans, seq_trans, seq_trans, seq_trans]


theorem kf_nat_full (ψ : Modification (dayObj P Q) R) {I : SmallCat} {x y x' y' : (X.mcat I).Obj}
    (f : (X.mcat I).Hom x x') (g : (X.mcat I).Hom y y') (i : I.Obj) (j : J.Obj)
    (p : ((P.comp I).obj x).obj (i, j)) (q : ((Q.comp I).obj y).obj (i, j)) :
    ((R.comp I).map ((X.mcat I).tensorHom f g)).app (i, j) (kfVal ψ I x y i j p q) =
      kfVal ψ I x' y' i j (((P.comp I).map f).app (i, j) p) (((Q.comp I).map g).app (i, j) q) := by
  have e1 := congrArg (fun m => SetDiagramHom.app m (i, j)
    (Quot.mk (DRel X I _ i (PF P j) (PF Q j) (PM P j) (PM Q j))
        ⟨(X.pb (pointFunctor i)).obj x, (X.pb (pointFunctor i)).obj y, kh x y i,
          (P.psIso (pointFunctor i) x).hom.app (PUnit.unit, j) p,
          (Q.psIso (pointFunctor i) y).hom.app (PUnit.unit, j) q⟩))
    (ψ.naturality I ((X.mcat I).tensorHom f g))
  exact e1.trans (congrArg ((ψ.app I ((X.mcat I).tensorObj x' y')).app (i, j))
    (kf_mnat_core f g i j p q))

theorem kf_ps_full (ψ : Modification (dayObj P Q) R) {I K : SmallCat} (u : CatFunctor I K)
    (x y : (X.mcat K).Obj) (i : I.Obj) (j : J.Obj) (p : ((P.comp K).obj x).obj (u.obj i, j))
    (q : ((Q.comp K).obj y).obj (u.obj i, j)) :
    kfVal ψ I ((X.pb u).obj x) ((X.pb u).obj y) i j ((P.psIso u x).hom.app (i, j) p)
      ((Q.psIso u y).hom.app (i, j) q) =
    ((R.comp I).map (SmallCat.eqToHom (X.pb_tensor_obj u x y))).app (i, j)
      ((R.psIso u ((X.mcat K).tensorObj x y)).hom.app (i, j) (kfVal ψ K x y (u.obj i) j p q)) := by
  let tK := (Quot.mk (DRel X K _ (u.obj i) (PF P j) (PF Q j) (PM P j) (PM Q j))
        ⟨(X.pb (pointFunctor (u.obj i))).obj x, (X.pb (pointFunctor (u.obj i))).obj y,
          kh x y (u.obj i),
          (P.psIso (pointFunctor (u.obj i)) x).hom.app (PUnit.unit, j) p,
          (Q.psIso (pointFunctor (u.obj i)) y).hom.app (PUnit.unit, j) q⟩)
  have e1 := congrArg (fun m => SetDiagramHom.app m (i, j) tK)
    (ψ.ps_compat u ((X.mcat K).tensorObj x y))
  have e2 := congrArg (fun m => SetDiagramHom.app m (i, j)
    ((dayPsIsoHom (P := P) (Q := Q) u ((X.mcat K).tensorObj x y)).app (i, j) tK))
    (ψ.naturality I (SmallCat.eqToHom (X.pb_tensor_obj u x y)))
  exact ((congrArg ((ψ.app I ((X.mcat I).tensorObj ((X.pb u).obj x) ((X.pb u).obj y))).app (i, j))
    (kf_ps_core u x y i j p q)).symm.trans e2.symm).trans
    (congrArg (((R.comp I).map (SmallCat.eqToHom (X.pb_tensor_obj u x y))).app (i, j)) e1)

def kellyFwd (ψ : Modification (dayObj P Q) R) :
    Modification (extProd X J P Q) (precompTensor X J R) where
  app := kfApp ψ
  naturality := fun I {xy xy'} fg => sdh_ext fun ij pq => by
    rcases ij with ⟨i, j⟩; rcases xy with ⟨x, y⟩; rcases xy' with ⟨x', y'⟩
    rcases fg with ⟨f, g⟩; rcases pq with ⟨p, q⟩
    exact kf_nat_full ψ f g i j p q
  ps_compat := fun {I K} u xy => sdh_ext fun ij pq => by
    rcases ij with ⟨i, j⟩; rcases xy with ⟨x, y⟩; rcases pq with ⟨p, q⟩
    exact kf_ps_full ψ u x y i j p q


variable (T : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) in
theorem ps_hom_id (y : (X.mcat unitCat).Obj) (j : J.Obj)
    (z : ((T.comp unitCat).obj y).obj (PUnit.unit, j)) :
    (T.psIso (pointFunctor (I := unitCat) PUnit.unit) y).hom.app (PUnit.unit, j) z =
      ((T.comp unitCat).map (eU X y)).app (PUnit.unit, j) z := by
  have h := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) z) (T.psIso_id unitCat y)
  have h2 := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j)
    ((T.psIso (pointFunctor (I := unitCat) PUnit.unit) y).hom.app (PUnit.unit, j) z))
    ((T.comp unitCat).map_comp (eU X y) (SmallCat.eqToHom (X.pb_id_obj unitCat y)))
  have h3 : (X.mcat unitCat).comp (eU X y) (SmallCat.eqToHom (X.pb_id_obj unitCat y)) =
      (X.mcat unitCat).id _ := by
    unfold eU; erw [seq_trans]; rfl
  have h4 := (congrArg (fun k => ((T.comp unitCat).map k).app (PUnit.unit, j)
    ((T.psIso (pointFunctor (I := unitCat) PUnit.unit) y).hom.app (PUnit.unit, j) z)) h3).trans
    (congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j)
      ((T.psIso (pointFunctor (I := unitCat) PUnit.unit) y).hom.app (PUnit.unit, j) z))
      ((T.comp unitCat).map_id _))
  exact h4.symm.trans (h2.trans (congrArg (((T.comp unitCat).map (eU X y)).app (PUnit.unit, j)) h))

theorem kb_kf (ψ : Modification (dayObj P Q) R) : kellyBack (kellyFwd ψ) = ψ := by
  apply mod_ext; intro I x
  apply sdh_ext; intro ij t
  induction t using Quot.ind with
  | mk e =>
  rcases ij with ⟨i, j⟩
  rcases e with ⟨y, w, h, p, q⟩
  show (R.psIso (pointFunctor i) x).inv.app (PUnit.unit, j)
    (((R.comp unitCat).map ((X.mcat unitCat).comp h (eU X _))).app (PUnit.unit, j)
      (kfVal ψ unitCat y w PUnit.unit j p q)) = _
  unfold kfVal
  rw [ps_hom_id P y j p, ps_hom_id Q w j q]
  have e1 := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j)
    (Quot.mk (DRel X unitCat _ PUnit.unit (PF P j) (PF Q j) (PM P j) (PM Q j))
        ⟨(X.pb (pointFunctor PUnit.unit)).obj y, (X.pb (pointFunctor PUnit.unit)).obj w,
          kh y w PUnit.unit, PM P j (eU X y) p, PM Q j (eU X w) q⟩))
    (ψ.naturality unitCat ((X.mcat unitCat).comp h (eU X _)))
  let e0 : DE X I x i (PF P j) (PF Q j) := ⟨y, w, h, p, q⟩
  have e2 := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j)
    (Quot.mk (DRel X I x i (PF P j) (PF Q j) (PM P j) (PM Q j)) e0))
    (ψ.ps_compat (pointFunctor i) x)
  have core : (dayMapX (P := P) (Q := Q) unitCat ((X.mcat unitCat).comp h (eU X _))).app
      (PUnit.unit, j) (Quot.mk (DRel X unitCat _ PUnit.unit (PF P j) (PF Q j) (PM P j) (PM Q j))
        ⟨(X.pb (pointFunctor PUnit.unit)).obj y, (X.pb (pointFunctor PUnit.unit)).obj w,
          kh y w PUnit.unit, PM P j (eU X y) p, PM Q j (eU X w) q⟩) =
      (dayPsIsoHom (P := P) (Q := Q) (pointFunctor i) x).app (PUnit.unit, j)
        (Quot.mk (DRel X I x i (PF P j) (PF Q j) (PM P j) (PM Q j)) e0) := by
    refine (dsound2 P Q (eU X y) (eU X w) _ p q).symm.trans ?_
    refine dmk_congr ?_ rfl rfl
    show (X.mcat unitCat).comp ((X.mcat unitCat).comp
      ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map ((X.mcat unitCat).comp h (eU X _)))
      (kh y w PUnit.unit)) ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map
        ((X.mcat unitCat).tensorHom (eU X y) (eU X w))) =
      (X.mcat unitCat).comp (pbPointIso X (pointFunctor i) PUnit.unit x).hom h
    simp only [pbPointIso, sp_map, s_map, kh, eU]
    repeat erw [(X.mcat unitCat).comp_assoc]
    repeat erw [seq_tensor]
    repeat erw [seq_trans']
    repeat erw [seq_trans]
    erw [seq_self, (X.mcat unitCat).comp_id]
    rfl
  exact (congrArg ((R.psIso (pointFunctor i) x).inv.app (PUnit.unit, j))
    (e1.trans ((congrArg ((ψ.app unitCat ((X.pb (pointFunctor i)).obj x)).app (PUnit.unit, j))
      core).trans e2))).trans (viso_hom_inv _ _ _)


theorem kf_kb (φ : Modification (extProd X J P Q) (precompTensor X J R)) :
    kellyFwd (kellyBack φ) = φ := by
  apply mod_ext; intro I xy
  apply sdh_ext; intro ij pq
  rcases ij with ⟨i, j⟩; rcases xy with ⟨x, y⟩; rcases pq with ⟨p, q⟩
  show kbVal φ I ((X.mcat I).tensorObj x y) i j ⟨_, _, kh x y i,
    (P.psIso (pointFunctor i) x).hom.app (PUnit.unit, j) p,
    (Q.psIso (pointFunctor i) y).hom.app (PUnit.unit, j) q⟩ = _
  unfold kbVal
  let v := (φ.app I (x, y)).app (i, j) (p, q)
  let z := (R.psIso (pointFunctor i) ((X.mcat I).tensorObj x y)).hom.app (PUnit.unit, j) v
  have e2 := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) (p, q))
    (φ.ps_compat (pointFunctor i) (x, y))
  have m := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) z)
    ((R.comp unitCat).map_comp ((X.mcat unitCat).comp (kh x y i) (eU X _))
      (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i) x y)))
  have hid : (X.mcat unitCat).comp ((X.mcat unitCat).comp (kh x y i) (eU X _))
      (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor i) x y)) = (X.mcat unitCat).id _ := by
    simp only [kh, eU]
    repeat erw [(X.mcat unitCat).comp_assoc]
    repeat erw [seq_trans']
    repeat erw [seq_trans]
    rfl
  have m2 := (congrArg (fun k => SetDiagramHom.app ((R.comp unitCat).map k) (PUnit.unit, j) z)
    hid).trans (congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) z)
      ((R.comp unitCat).map_id _))
  refine (congrArg ((R.psIso (pointFunctor i) ((X.mcat I).tensorObj x y)).inv.app (PUnit.unit, j))
    ((congrArg (((R.comp unitCat).map ((X.mcat unitCat).comp (kh x y i) (eU X _))).app
      (PUnit.unit, j)) e2).trans (m.symm.trans m2))).trans ?_
  exact viso_hom_inv _ _ _

def kellyEquiv : Equiv1 (Modification (dayObj P Q) R)
    (Modification (extProd X J P Q) (precompTensor X J R)) where
  toFun := kellyFwd
  invFun := kellyBack
  left_inv := kb_kf
  right_inv := kf_kb

end kf
end OMA.P290023


open OMA.S_mo_290023

namespace OMA.P290023

section asc
variable {X : SmallMonPrederivator} {J : SmallCat}
variable (P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))

variable (X) in
/-- strip the `pt⋆^*` from a morphism of level one -/
def unS {a b : (X.mcat unitCat).Obj}
    (k : (X.mcat unitCat).Hom ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj a)
      ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj b)) : (X.mcat unitCat).Hom a b :=
  (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat b))
    ((X.mcat unitCat).comp k (SmallCat.eqToHom (X.pb_id_obj unitCat a).symm))

theorem unS_compS {a a' b : (X.mcat unitCat).Obj}
    (k : (X.mcat unitCat).Hom ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj a)
      ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj b)) (g : (X.mcat unitCat).Hom a' a) :
    unS X ((X.mcat unitCat).comp k ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map g)) =
      (X.mcat unitCat).comp (unS X k) g := by
  simp only [unS, sp_map]
  repeat erw [(X.mcat unitCat).comp_assoc]
  repeat erw [seq_trans]
  erw [seq_self, (X.mcat unitCat).comp_id]
  rfl

theorem unS_S1comp {a b b' : (X.mcat unitCat).Obj}
    (k : (X.mcat unitCat).Hom ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj a)
      ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj b)) (f : (X.mcat unitCat).Hom b b') :
    unS X ((X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map f) k) =
      (X.mcat unitCat).comp f (unS X k) := by
  simp only [unS, s_map]
  repeat erw [(X.mcat unitCat).comp_assoc]
  repeat erw [seq_trans']
  erw [seq_self, (X.mcat unitCat).id_comp]
  rfl

theorem unS_id (a : (X.mcat unitCat).Obj) :
    unS X ((X.mcat unitCat).id ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj a)) =
      (X.mcat unitCat).id a := by
  simp only [unS]
  erw [(X.mcat unitCat).id_comp, seq_trans]
  rfl

variable {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {j : J.Obj}

/-- `h ∘ ((k ⊗ 1) ∘ α⁻¹)` -/
def assocH {y₁ y₂ v w : (X.mcat unitCat).Obj}
    (k : (X.mcat unitCat).Hom ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj
      ((X.mcat unitCat).tensorObj y₁ y₂)) ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj v))
    (h : Yv X ((X.mcat unitCat).tensorObj v w) I x i) :
    Yv X ((X.mcat unitCat).tensorObj y₁ ((X.mcat unitCat).tensorObj y₂ w)) I x i :=
  (X.mcat unitCat).comp h ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map
    ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom (unS X k) ((X.mcat unitCat).id w))
      ((X.mcat unitCat).assoc y₁ y₂ w).inv))

variable {P Q R} in
def innerQR (y₂ w : (X.mcat unitCat).Obj) (q : PF Q j y₂) (r : PF R j w) :
    PF (dayObj Q R) j ((X.mcat unitCat).tensorObj y₂ w) :=
  Quot.mk (DRel X unitCat _ PUnit.unit (PF Q j) (PF R j) (PM Q j) (PM R j))
    ⟨y₂, w, (X.mcat unitCat).id _, q, r⟩


theorem assoc_inv_nat (C : MonSmallCat) {a₁ b₁ a₂ b₂ a₃ b₃ : C.Obj} (f : C.Hom a₁ b₁)
    (g : C.Hom a₂ b₂) (h : C.Hom a₃ b₃) :
    C.comp (C.assoc b₁ b₂ b₃).inv (C.tensorHom f (C.tensorHom g h)) =
      C.comp (C.tensorHom (C.tensorHom f g) h) (C.assoc a₁ a₂ a₃).inv := by
  have hn := C.assoc_nat f g h
  calc C.comp (C.assoc b₁ b₂ b₃).inv (C.tensorHom f (C.tensorHom g h))
      = C.comp (C.assoc b₁ b₂ b₃).inv (C.comp (C.comp (C.tensorHom f (C.tensorHom g h))
          (C.assoc a₁ a₂ a₃).hom) (C.assoc a₁ a₂ a₃).inv) := by
        rw [C.comp_assoc (C.tensorHom f (C.tensorHom g h)), (C.assoc a₁ a₂ a₃).inv_hom, C.comp_id]
    _ = C.comp (C.tensorHom (C.tensorHom f g) h) (C.assoc a₁ a₂ a₃).inv := by
        rw [hn, ← C.comp_assoc, ← C.comp_assoc, (C.assoc b₁ b₂ b₃).hom_inv, C.id_comp]

theorem assoc_core (C : MonSmallCat) {y₁ y₁' y₂ y₂' v w : C.Obj} (uk : C.Hom (C.tensorObj y₁' y₂') v)
    (a : C.Hom y₁ y₁') (b : C.Hom y₂ y₂') :
    C.comp (C.tensorHom (C.comp uk (C.tensorHom a b)) (C.id w)) (C.assoc y₁ y₂ w).inv =
      C.comp (C.comp (C.tensorHom uk (C.id w)) (C.assoc y₁' y₂' w).inv)
        (C.tensorHom a (C.tensorHom b (C.id w))) := by
  rw [C.comp_assoc, assoc_inv_nat, ← C.comp_assoc, ← C.tensor_comp, C.id_comp]

variable {P Q R} in
theorem PM_id (T : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (y : (X.mcat unitCat).Obj) (z : PF T j y) : PM T j ((X.mcat unitCat).id y) z = z :=
  congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) z) ((T.comp unitCat).map_id y)

theorem S_comp2 {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {a b c : (X.mcat unitCat).Obj}
    (h : Yv X c I x i) (B : (X.mcat unitCat).Hom b c) (A : (X.mcat unitCat).Hom a b) :
    (X.mcat unitCat).comp ((X.mcat unitCat).comp h
      ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map B))
      ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map A) =
    (X.mcat unitCat).comp h ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map
      ((X.mcat unitCat).comp B A)) :=
  ((X.mcat unitCat).comp_assoc _ _ _).trans (congrArg _
    ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map_comp B A).symm)

variable {P Q R} in
def assocInner {v w : (X.mcat unitCat).Obj} (h : Yv X ((X.mcat unitCat).tensorObj v w) I x i)
    (r : PF R j w) : PF (dayObj P Q) j v → DayT P (dayObj Q R) I x i j :=
  Quot.lift (fun e2 => Quot.mk (DRel X I x i (PF P j) (PF (dayObj Q R) j) (PM P j)
      (PM (dayObj Q R) j))
    ⟨e2.y, (X.mcat unitCat).tensorObj e2.w w, assocH e2.h h, e2.p, innerQR e2.w w e2.q r⟩)
    (by
      intro e₁ e₂ rel
      cases rel with
      | @left y₁ y₁' y₂ f k p q =>
        refine Eq.trans ?_ ((dsound2 P (dayObj Q R) f ((X.mcat unitCat).id _) (assocH k h) p _).trans
          (dmk_congr rfl rfl (PM_id (dayObj Q R) _ _)))
        refine dmk_congr ?_ rfl rfl
        refine Eq.trans ?_ (S_comp2 h _ _).symm
        refine congrArg (fun t => (X.mcat unitCat).comp h
          ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map t)) ?_
        have e := unS_compS k ((X.mcat unitCat).tensorHom f ((X.mcat unitCat).id y₂))
        refine (congrArg (fun t => (X.mcat unitCat).comp ((X.mcat unitCat).tensorHom t
          ((X.mcat unitCat).id w)) ((X.mcat unitCat).assoc y₁ y₂ w).inv) e).trans ?_
        rw [← (X.mcat unitCat).tensor_id]
        exact assoc_core (X.mcat unitCat) (unS X k) f ((X.mcat unitCat).id y₂)
      | @right y₁ y₂ y₂' g k p q =>
        have hin : PM (dayObj Q R) j ((X.mcat unitCat).tensorHom g ((X.mcat unitCat).id w))
            (innerQR y₂ w q r) = innerQR y₂' w (PM Q j g q) r := by
          refine Eq.trans ?_ ((dsound2 Q R g ((X.mcat unitCat).id w) ((X.mcat unitCat).id _) q r).trans
            (dmk_congr rfl rfl (PM_id R _ _)))
          refine dmk_congr ?_ rfl rfl
          exact ((X.mcat unitCat).comp_id _).trans ((X.mcat unitCat).id_comp _).symm
        refine Eq.trans ?_ ((dsound2 P (dayObj Q R) ((X.mcat unitCat).id y₁)
          ((X.mcat unitCat).tensorHom g ((X.mcat unitCat).id w)) (assocH k h) p _).trans
          (dmk_congr rfl (PM_id P _ _) hin))
        refine dmk_congr ?_ rfl rfl
        refine Eq.trans ?_ (S_comp2 h _ _).symm
        refine congrArg (fun t => (X.mcat unitCat).comp h
          ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map t)) ?_
        have e := unS_compS k ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id y₁) g)
        refine (congrArg (fun t => (X.mcat unitCat).comp ((X.mcat unitCat).tensorHom t
          ((X.mcat unitCat).id w)) ((X.mcat unitCat).assoc y₁ y₂ w).inv) e).trans ?_
        exact assoc_core (X.mcat unitCat) (unS X k) ((X.mcat unitCat).id y₁) g)


theorem assoc_core2 (C : MonSmallCat) {y₁ y₂ v w w' : C.Obj} (uk : C.Hom (C.tensorObj y₁ y₂) v)
    (g : C.Hom w w') :
    C.comp (C.tensorHom (C.id v) g) (C.comp (C.tensorHom uk (C.id w)) (C.assoc y₁ y₂ w).inv) =
      C.comp (C.comp (C.tensorHom uk (C.id w')) (C.assoc y₁ y₂ w').inv)
        (C.tensorHom (C.id y₁) (C.tensorHom (C.id y₂) g)) := by
  rw [C.comp_assoc, assoc_inv_nat, ← C.comp_assoc, ← C.comp_assoc, ← C.tensor_comp,
    ← C.tensor_comp, C.tensor_id, C.comp_id, C.id_comp, C.id_comp, C.comp_id]

theorem S1_comp2 {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {a b c : (X.mcat unitCat).Obj}
    (h : Yv X c I x i) (B : (X.mcat unitCat).Hom b c) (A : (X.mcat unitCat).Hom a b) :
    (X.mcat unitCat).comp h ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map
      ((X.mcat unitCat).comp B A)) =
    (X.mcat unitCat).comp ((X.mcat unitCat).comp h
      ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map B))
      ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map A) := (S_comp2 h B A).symm

variable {P Q R} in
def assocFwdT : DayT (dayObj P Q) R I x i j → DayT P (dayObj Q R) I x i j :=
  Quot.lift (fun e => assocInner (P := P) (Q := Q) e.h e.q e.p) (by
    intro e₁ e₂ rel
    cases rel with
    | @left v v' w f h t r =>
      induction t using Quot.ind with
      | mk e2 =>
      refine dmk_congr ?_ rfl rfl
      show (X.mcat unitCat).comp ((X.mcat unitCat).comp h
        ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map _)) _ =
        (X.mcat unitCat).comp h ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map
          ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom (unS X
            ((X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map f) e2.h))
            ((X.mcat unitCat).id w)) ((X.mcat unitCat).assoc _ _ w).inv))
      rw [S_comp2]
      erw [unS_S1comp]
      dsimp only
      refine congrArg (fun t => (X.mcat unitCat).comp h
          ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map t)) ?_
      rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).id_comp]
    | @right v w w' g h t r =>
      induction t using Quot.ind with
      | mk e2 =>
      have hin : PM (dayObj Q R) j ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id e2.w) g)
          (innerQR e2.w w e2.q r) = innerQR e2.w w' e2.q (PM R j g r) := by
        refine Eq.trans ?_ ((dsound2 Q R ((X.mcat unitCat).id e2.w) g ((X.mcat unitCat).id _) e2.q r).trans
          (dmk_congr rfl (PM_id Q _ _) rfl))
        refine dmk_congr ?_ rfl rfl
        exact ((X.mcat unitCat).comp_id _).trans ((X.mcat unitCat).id_comp _).symm
      refine Eq.trans ?_ ((dsound2 P (dayObj Q R) ((X.mcat unitCat).id e2.y)
        ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id e2.w) g) (assocH e2.h h) e2.p _).trans
        (dmk_congr rfl (PM_id P _ _) hin))
      refine dmk_congr ?_ rfl rfl
      show (X.mcat unitCat).comp ((X.mcat unitCat).comp h
        ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map _)) _ = _
      rw [S_comp2]
      refine Eq.trans ?_ (S_comp2 h _ _).symm
      refine congrArg (fun t => (X.mcat unitCat).comp h
          ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map t)) ?_
      exact assoc_core2 (X.mcat unitCat) (unS X e2.h) g)


theorem assoc_coreB (C : MonSmallCat) {y₁ y₂ y₂' w w' u : C.Obj} (uk : C.Hom (C.tensorObj y₂' w') u)
    (a : C.Hom y₂ y₂') (b : C.Hom w w') :
    C.comp (C.tensorHom (C.id y₁) (C.comp uk (C.tensorHom a b))) (C.assoc y₁ y₂ w).hom =
      C.comp (C.comp (C.tensorHom (C.id y₁) uk) (C.assoc y₁ y₂' w').hom)
        (C.tensorHom (C.tensorHom (C.id y₁) a) b) := by
  rw [C.comp_assoc, ← C.assoc_nat, ← C.comp_assoc, ← C.tensor_comp, C.id_comp]

theorem assoc_coreB2 (C : MonSmallCat) {y₁ y₁' y₂ w u : C.Obj} (uk : C.Hom (C.tensorObj y₂ w) u)
    (f : C.Hom y₁ y₁') :
    C.comp (C.tensorHom f (C.id u)) (C.comp (C.tensorHom (C.id y₁) uk) (C.assoc y₁ y₂ w).hom) =
      C.comp (C.comp (C.tensorHom (C.id y₁') uk) (C.assoc y₁' y₂ w).hom)
        (C.tensorHom (C.tensorHom f (C.id y₂)) (C.id w)) := by
  rw [C.comp_assoc, ← C.assoc_nat, ← C.comp_assoc, ← C.comp_assoc, ← C.tensor_comp,
    ← C.tensor_comp, C.tensor_id, C.comp_id, C.id_comp, C.id_comp, C.comp_id]

/-- `h ∘ ((1 ⊗ k) ∘ α)` -/
def assocH' {y₁ y₂ u w : (X.mcat unitCat).Obj}
    (k : (X.mcat unitCat).Hom ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj
      ((X.mcat unitCat).tensorObj y₂ w)) ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj u))
    (h : Yv X ((X.mcat unitCat).tensorObj y₁ u) I x i) :
    Yv X ((X.mcat unitCat).tensorObj ((X.mcat unitCat).tensorObj y₁ y₂) w) I x i :=
  (X.mcat unitCat).comp h ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map
    ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id y₁) (unS X k))
      ((X.mcat unitCat).assoc y₁ y₂ w).hom))

variable {P Q R} in
def innerPQ (y₁ y₂ : (X.mcat unitCat).Obj) (p : PF P j y₁) (q : PF Q j y₂) :
    PF (dayObj P Q) j ((X.mcat unitCat).tensorObj y₁ y₂) :=
  Quot.mk (DRel X unitCat _ PUnit.unit (PF P j) (PF Q j) (PM P j) (PM Q j))
    ⟨y₁, y₂, (X.mcat unitCat).id _, p, q⟩

variable {P Q R} in
def assocInnerB {y₁ u : (X.mcat unitCat).Obj} (h : Yv X ((X.mcat unitCat).tensorObj y₁ u) I x i)
    (p : PF P j y₁) : PF (dayObj Q R) j u → DayT (dayObj P Q) R I x i j :=
  Quot.lift (fun e2 => Quot.mk (DRel X I x i (PF (dayObj P Q) j) (PF R j) (PM (dayObj P Q) j)
      (PM R j))
    ⟨(X.mcat unitCat).tensorObj y₁ e2.y, e2.w, assocH' e2.h h, innerPQ y₁ e2.y p e2.p, e2.q⟩)
    (by
      intro e₁ e₂ rel
      cases rel with
      | @left y₂ y₂' w a k q r =>
        have hin : PM (dayObj P Q) j ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id y₁) a)
            (innerPQ y₁ y₂ p q) = innerPQ y₁ y₂' p (PM Q j a q) := by
          refine Eq.trans ?_ ((dsound2 P Q ((X.mcat unitCat).id y₁) a ((X.mcat unitCat).id _) p q).trans
            (dmk_congr rfl (PM_id P _ _) rfl))
          refine dmk_congr ?_ rfl rfl
          exact ((X.mcat unitCat).comp_id _).trans ((X.mcat unitCat).id_comp _).symm
        refine Eq.trans ?_ ((dsound2 (dayObj P Q) R
          ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id y₁) a) ((X.mcat unitCat).id w)
          (assocH' k h) _ r).trans (dmk_congr rfl hin (PM_id R _ _)))
        refine dmk_congr ?_ rfl rfl
        refine Eq.trans ?_ (S_comp2 h _ _).symm
        refine congrArg (fun t => (X.mcat unitCat).comp h
          ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map t)) ?_
        have e := unS_compS k ((X.mcat unitCat).tensorHom a ((X.mcat unitCat).id w))
        refine (congrArg (fun t => (X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
          ((X.mcat unitCat).id y₁) t) ((X.mcat unitCat).assoc y₁ y₂ w).hom) e).trans ?_
        exact assoc_coreB (X.mcat unitCat) (unS X k) a ((X.mcat unitCat).id w)
      | @right y₂ w w' b k q r =>
        refine Eq.trans ?_ ((dsound2 (dayObj P Q) R ((X.mcat unitCat).id _) b
          (assocH' k h) _ r).trans (dmk_congr rfl (PM_id (dayObj P Q) _ _) rfl))
        refine dmk_congr ?_ rfl rfl
        refine Eq.trans ?_ (S_comp2 h _ _).symm
        refine congrArg (fun t => (X.mcat unitCat).comp h
          ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map t)) ?_
        have e := unS_compS k ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id y₂) b)
        refine (congrArg (fun t => (X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
          ((X.mcat unitCat).id y₁) t) ((X.mcat unitCat).assoc y₁ y₂ w).hom) e).trans ?_
        rw [← (X.mcat unitCat).tensor_id]
        exact assoc_coreB (X.mcat unitCat) (unS X k) ((X.mcat unitCat).id y₂) b)

variable {P Q R} in
def assocInvT : DayT P (dayObj Q R) I x i j → DayT (dayObj P Q) R I x i j :=
  Quot.lift (fun e => assocInnerB (Q := Q) (R := R) e.h e.p e.q) (by
    intro e₁ e₂ rel
    cases rel with
    | @left y₁ y₁' u f h p t =>
      induction t using Quot.ind with
      | mk e2 =>
      have hin : PM (dayObj P Q) j ((X.mcat unitCat).tensorHom f ((X.mcat unitCat).id e2.y))
          (innerPQ y₁ e2.y p e2.p) = innerPQ y₁' e2.y (PM P j f p) e2.p := by
        refine Eq.trans ?_ ((dsound2 P Q f ((X.mcat unitCat).id e2.y) ((X.mcat unitCat).id _) p e2.p).trans
          (dmk_congr rfl rfl (PM_id Q _ _)))
        refine dmk_congr ?_ rfl rfl
        exact ((X.mcat unitCat).comp_id _).trans ((X.mcat unitCat).id_comp _).symm
      refine Eq.trans ?_ ((dsound2 (dayObj P Q) R
        ((X.mcat unitCat).tensorHom f ((X.mcat unitCat).id e2.y)) ((X.mcat unitCat).id e2.w)
        (assocH' e2.h h) _ e2.q).trans (dmk_congr rfl hin (PM_id R _ _)))
      refine dmk_congr ?_ rfl rfl
      show (X.mcat unitCat).comp ((X.mcat unitCat).comp h
        ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map _)) _ = _
      rw [S_comp2]
      refine Eq.trans ?_ (S_comp2 h _ _).symm
      refine congrArg (fun t => (X.mcat unitCat).comp h
          ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map t)) ?_
      exact assoc_coreB2 (X.mcat unitCat) (unS X e2.h) f
    | @right y₁ u u' g h p t =>
      induction t using Quot.ind with
      | mk e2 =>
      refine dmk_congr ?_ rfl rfl
      show (X.mcat unitCat).comp ((X.mcat unitCat).comp h
        ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map _)) _ =
        (X.mcat unitCat).comp h ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map
          ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id y₁) (unS X
            ((X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map g) e2.h)))
            ((X.mcat unitCat).assoc y₁ _ _).hom))
      rw [S_comp2]
      erw [unS_S1comp]
      dsimp only
      refine congrArg (fun t => (X.mcat unitCat).comp h
          ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map t)) ?_
      rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).id_comp])


theorem S1_unS {a b : (X.mcat unitCat).Obj}
    (k : (X.mcat unitCat).Hom ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj a)
      ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj b)) :
    (X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map (unS X k))
      ((X.mcat unitCat).id _) = k := by
  rw [(X.mcat unitCat).comp_id]
  simp only [unS, s_map]
  repeat erw [(X.mcat unitCat).comp_assoc]
  repeat erw [seq_trans']
  repeat erw [seq_trans]
  erw [seq_self, seq_self, (X.mcat unitCat).id_comp, (X.mcat unitCat).comp_id]

theorem assoc_inv_fwd (t : DayT (dayObj P Q) R I x i j) : assocInvT (assocFwdT t) = t := by
  induction t using Quot.ind with
  | mk e =>
  rcases e with ⟨v, w, h, t, r⟩
  induction t using Quot.ind with
  | mk e2 =>
  rcases e2 with ⟨y₁, y₂, k, p, q⟩
  refine Eq.trans ?_ ((dsound2 (dayObj P Q) R (unS X k) ((X.mcat unitCat).id w) h
    (innerPQ y₁ y₂ p q) r).trans (dmk_congr rfl (dmk_congr (S1_unS k) rfl rfl) (PM_id R _ _)))
  refine dmk_congr ?_ rfl rfl
  show (X.mcat unitCat).comp ((X.mcat unitCat).comp h
    ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map _)) _ = _
  rw [S_comp2]
  refine congrArg (fun t => (X.mcat unitCat).comp h
    ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map t)) ?_
  erw [unS_id]
  rw [(X.mcat unitCat).tensor_id, (X.mcat unitCat).id_comp, (X.mcat unitCat).comp_assoc,
    ((X.mcat unitCat).assoc _ _ _).hom_inv, (X.mcat unitCat).comp_id]

theorem assoc_fwd_inv (t : DayT P (dayObj Q R) I x i j) : assocFwdT (assocInvT t) = t := by
  induction t using Quot.ind with
  | mk e =>
  rcases e with ⟨y₁, u, h, p, t⟩
  induction t using Quot.ind with
  | mk e2 =>
  rcases e2 with ⟨y₂, w, k, q, r⟩
  refine Eq.trans ?_ ((dsound2 P (dayObj Q R) ((X.mcat unitCat).id y₁) (unS X k) h
    p (innerQR y₂ w q r)).trans (dmk_congr rfl (PM_id P _ _) (dmk_congr (S1_unS k) rfl rfl)))
  refine dmk_congr ?_ rfl rfl
  show (X.mcat unitCat).comp ((X.mcat unitCat).comp h
    ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map _)) _ = _
  rw [S_comp2]
  refine congrArg (fun t => (X.mcat unitCat).comp h
    ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map t)) ?_
  erw [unS_id]
  rw [(X.mcat unitCat).tensor_id, (X.mcat unitCat).id_comp, (X.mcat unitCat).comp_assoc,
    ((X.mcat unitCat).assoc _ _ _).inv_hom, (X.mcat unitCat).comp_id]


variable (X) in
theorem pb2u (z : (X.mcat unitCat).Obj) :
    (X.pb2 (pointNatTrans (I := unitCat) (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit)).app z =
      (X.mcat unitCat).id _ := X.pb2_id _ _

variable (X) in
theorem pb2uo (z : (X.mcat unitCat).Obj) :
    (X.pb2 (pointNatTrans (I := unitCat.op) (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit)).app z =
      (X.mcat unitCat).id _ := X.pb2_id _ _

theorem ymap_unfold (a : (X.mcat unitCat).Obj) {I : SmallCat} (x : (X.mcat I).Obj) {i₁ i₂ : I.Obj}
    (f : I.Hom i₁ i₂) (h : Yv X a I x i₁) :
    (((yonedaObj X unitCat a).comp I).obj x).map (a := (i₁, PUnit.unit)) (b := (i₂, PUnit.unit))
      (f, PUnit.unit) h = (X.mcat unitCat).comp ((X.pb2 (pointNatTrans f)).app x) h := by
  show (X.mcat unitCat).comp _ ((X.mcat unitCat).comp h _) = _
  erw [pb2uo, (X.mcat unitCat).comp_id]

theorem ymap_unit (a : (X.mcat unitCat).Obj) (x : (X.mcat unitCat).Obj) (h : Yv X a unitCat x PUnit.unit) :
    (((yonedaObj X unitCat a).comp unitCat).obj x).map (a := (PUnit.unit, PUnit.unit))
      (b := (PUnit.unit, PUnit.unit)) (PUnit.unit, PUnit.unit) h = h := by
  show (X.mcat unitCat).comp _ ((X.mcat unitCat).comp h _) = _
  erw [pb2uo, pb2u, (X.mcat unitCat).comp_id, (X.mcat unitCat).id_comp]

theorem assocFwd_nat {i₁ i₂ : I.Obj} {j₁ j₂ : J.Obj} (f : I.Hom i₁ i₂) (g : J.Hom j₁ j₂)
    (t : DayT (dayObj P Q) R I x i₁ j₁) :
    assocFwdT ((dayDiag (P := dayObj P Q) (Q := R) I x).map (a := (i₁, j₁)) (b := (i₂, j₂)) (f, g) t) =
      (dayDiag (P := P) (Q := dayObj Q R) I x).map (a := (i₁, j₁)) (b := (i₂, j₂)) (f, g)
        (assocFwdT t) := by
  induction t using Quot.ind with
  | mk e =>
  rcases e with ⟨v, w, h, t, r⟩
  induction t using Quot.ind with
  | mk e2 =>
  rcases e2 with ⟨y₁, y₂, k, p, q⟩
  refine dmk_congr ?_ rfl (dmk_congr ?_ rfl rfl)
  · dsimp only
    erw [ymap_unit, ymap_unfold, ymap_unfold]
    simp only [assocH]
    erw [(X.mcat unitCat).comp_assoc]
  · dsimp only
    erw [ymap_unit]


theorem assocInv_nat {i₁ i₂ : I.Obj} {j₁ j₂ : J.Obj} (f : I.Hom i₁ i₂) (g : J.Hom j₁ j₂)
    (t : DayT P (dayObj Q R) I x i₁ j₁) :
    assocInvT ((dayDiag (P := P) (Q := dayObj Q R) I x).map (a := (i₁, j₁)) (b := (i₂, j₂)) (f, g) t) =
      (dayDiag (P := dayObj P Q) (Q := R) I x).map (a := (i₁, j₁)) (b := (i₂, j₂)) (f, g)
        (assocInvT t) := by
  induction t using Quot.ind with
  | mk e =>
  rcases e with ⟨y₁, u, h, p, t⟩
  induction t using Quot.ind with
  | mk e2 =>
  rcases e2 with ⟨y₂, w, k, q, r⟩
  refine dmk_congr ?_ (dmk_congr ?_ rfl rfl) rfl
  · dsimp only
    erw [ymap_unit, ymap_unfold, ymap_unfold]
    simp only [assocH']
    erw [(X.mcat unitCat).comp_assoc]
  · dsimp only
    erw [ymap_unit]

/-- the associator at one level and object -/
def assocFwdD (I : SmallCat) (x : (X.mcat I).Obj) :
    SetDiagramHom (((dayObj (dayObj P Q) R).comp I).obj x) (((dayObj P (dayObj Q R)).comp I).obj x) where
  app := fun ij t => assocFwdT (i := ij.1) (j := ij.2) t
  naturality := fun {ij₁ ij₂} fg t => (assocFwd_nat P Q R fg.1 fg.2 t).symm

def assocInvD (I : SmallCat) (x : (X.mcat I).Obj) :
    SetDiagramHom (((dayObj P (dayObj Q R)).comp I).obj x) (((dayObj (dayObj P Q) R).comp I).obj x) where
  app := fun ij t => assocInvT (i := ij.1) (j := ij.2) t
  naturality := fun {ij₁ ij₂} fg t => (assocInv_nat P Q R fg.1 fg.2 t).symm

def assocFwdM : Modification (dayObj (dayObj P Q) R) (dayObj P (dayObj Q R)) where
  app := assocFwdD P Q R
  naturality := fun I {x x'} f => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨v, w, h, t, r⟩
    induction t using Quot.ind with
    | mk e2 =>
    refine dmk_congr ?_ rfl rfl
    exact ((X.mcat unitCat).comp_assoc _ _ _).symm
  ps_compat := fun {I K} u x => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨v, w, h, t, r⟩
    induction t using Quot.ind with
    | mk e2 =>
    refine dmk_congr ?_ rfl rfl
    exact ((X.mcat unitCat).comp_assoc _ _ _)

def assocInvM : Modification (dayObj P (dayObj Q R)) (dayObj (dayObj P Q) R) where
  app := assocInvD P Q R
  naturality := fun I {x x'} f => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨y₁, u, h, p, t⟩
    induction t using Quot.ind with
    | mk e2 =>
    refine dmk_congr ?_ rfl rfl
    exact ((X.mcat unitCat).comp_assoc _ _ _).symm
  ps_compat := fun {I K} u x => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨y₁, u, h, p, t⟩
    induction t using Quot.ind with
    | mk e2 =>
    refine dmk_congr ?_ rfl rfl
    exact ((X.mcat unitCat).comp_assoc _ _ _)

def dayAssoc : @LargeIso (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (dayObj (dayObj P Q) R) (dayObj P (dayObj Q R)) where
  hom := assocFwdM P Q R
  inv := assocInvM P Q R
  hom_inv := mod_ext fun I x => sdh_ext fun ij t => assoc_inv_fwd P Q R t
  inv_hom := mod_ext fun I x => sdh_ext fun ij t => assoc_fwd_inv P Q R t


theorem pentagon_inv (C : MonSmallCat) (a b c d : C.Obj) :
    C.comp (C.tensorHom (C.assoc a b c).inv (C.id d)) (C.assoc a (C.tensorObj b c) d).inv =
      C.comp (C.assoc (C.tensorObj a b) c d).inv (C.comp (C.assoc a b (C.tensorObj c d)).inv
        (C.tensorHom (C.id a) (C.assoc b c d).hom)) := by
  have hp := C.pentagon a b c d
  let B := C.comp (C.assoc a b (C.tensorObj c d)).hom (C.assoc (C.tensorObj a b) c d).hom
  let Bi := C.comp (C.assoc (C.tensorObj a b) c d).inv (C.assoc a b (C.tensorObj c d)).inv
  have hBi : C.comp Bi B = C.id _ := by
    show C.comp (C.comp _ _) (C.comp _ _) = _
    rw [C.comp_assoc, ← C.comp_assoc (C.assoc a b (C.tensorObj c d)).inv,
      (C.assoc a b (C.tensorObj c d)).hom_inv, C.id_comp, (C.assoc (C.tensorObj a b) c d).hom_inv]
  have hBL : C.comp B (C.comp (C.tensorHom (C.assoc a b c).inv (C.id d))
      (C.assoc a (C.tensorObj b c) d).inv) = C.tensorHom (C.id a) (C.assoc b c d).hom := by
    show C.comp (C.comp _ _) _ = _
    rw [← hp, C.comp_assoc, C.comp_assoc, ← C.comp_assoc (C.tensorHom (C.assoc a b c).hom (C.id d)),
      ← C.tensor_comp, (C.assoc a b c).inv_hom, C.id_comp, C.tensor_id, C.id_comp,
      (C.assoc a (C.tensorObj b c) d).inv_hom, C.comp_id]
  have hBR : C.comp B (C.comp (C.assoc (C.tensorObj a b) c d).inv (C.comp
      (C.assoc a b (C.tensorObj c d)).inv (C.tensorHom (C.id a) (C.assoc b c d).hom))) =
      C.tensorHom (C.id a) (C.assoc b c d).hom := by
    show C.comp (C.comp _ _) _ = _
    rw [C.comp_assoc, ← C.comp_assoc (C.assoc (C.tensorObj a b) c d).hom,
      (C.assoc (C.tensorObj a b) c d).inv_hom, C.id_comp, ← C.comp_assoc,
      (C.assoc a b (C.tensorObj c d)).inv_hom, C.id_comp]
  calc _ = C.comp (C.comp Bi B) (C.comp (C.tensorHom (C.assoc a b c).inv (C.id d))
          (C.assoc a (C.tensorObj b c) d).inv) := by rw [hBi, C.id_comp]
    _ = C.comp Bi (C.tensorHom (C.id a) (C.assoc b c d).hom) := by rw [C.comp_assoc, hBL]
    _ = C.comp (C.comp Bi B) (C.comp (C.assoc (C.tensorObj a b) c d).inv (C.comp
          (C.assoc a b (C.tensorObj c d)).inv (C.tensorHom (C.id a) (C.assoc b c d).hom))) := by
        rw [C.comp_assoc Bi B, hBR]
    _ = _ := by rw [hBi, C.id_comp]

theorem pent_core (C : MonSmallCat) {y₁ y₂ u v w₃ w₄ : C.Obj} (uk : C.Hom (C.tensorObj y₁ y₂) u)
    (uh : C.Hom (C.tensorObj u w₃) v) :
    C.comp (C.tensorHom (C.comp (C.comp uh (C.tensorHom uk (C.id w₃))) (C.assoc y₁ y₂ w₃).inv)
      (C.id w₄)) (C.assoc y₁ (C.tensorObj y₂ w₃) w₄).inv =
    C.comp (C.comp (C.tensorHom uh (C.id w₄)) (C.assoc u w₃ w₄).inv)
      (C.comp (C.comp (C.tensorHom uk (C.id (C.tensorObj w₃ w₄))) (C.assoc y₁ y₂ (C.tensorObj w₃ w₄)).inv)
        (C.tensorHom (C.id y₁) (C.assoc y₂ w₃ w₄).hom)) := by
  have h1 : C.tensorHom (C.comp (C.comp uh (C.tensorHom uk (C.id w₃))) (C.assoc y₁ y₂ w₃).inv)
      (C.id w₄) = C.comp (C.tensorHom uh (C.id w₄)) (C.comp (C.tensorHom (C.tensorHom uk (C.id w₃))
        (C.id w₄)) (C.tensorHom (C.assoc y₁ y₂ w₃).inv (C.id w₄))) := by
    rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.id_comp, C.comp_assoc]
  rw [h1]
  simp only [C.comp_assoc]
  rw [pentagon_inv, ← C.comp_assoc (C.assoc u w₃ w₄).inv, ← C.tensor_id w₃ w₄, assoc_inv_nat]
  simp only [C.comp_assoc]


end asc

section asc2
variable {X : SmallMonPrederivator} {J : SmallCat}

theorem day_assoc_nat {P₁ P₂ Q₁ Q₂ R₁ R₂ : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)}
    (f : Modification P₁ P₂) (g : Modification Q₁ Q₂) (h : Modification R₁ R₂) :
    (internalHomCat _ _).comp (dayHom f (dayHom g h)) (dayAssoc P₁ Q₁ R₁).hom =
      (internalHomCat _ _).comp (dayAssoc P₂ Q₂ R₂).hom (dayHom (dayHom f g) h) :=
  mod_ext fun I x => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨v, w, h, t, r⟩
    induction t using Quot.ind with
    | mk e2 => rfl

theorem day_pentagon (P Q R S : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) :
    (internalHomCat _ _).comp (dayHom ((internalHomCat _ _).id P) (dayAssoc Q R S).hom)
      ((internalHomCat _ _).comp (dayAssoc P (dayObj Q R) S).hom
        (dayHom (dayAssoc P Q R).hom ((internalHomCat _ _).id S))) =
    (internalHomCat _ _).comp (dayAssoc P Q (dayObj R S)).hom (dayAssoc (dayObj P Q) R S).hom :=
  mod_ext fun I x => sdh_ext fun ij t => by
    rcases ij with ⟨i, j⟩
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨v, w₄, h, t, s₄⟩
    induction t using Quot.ind with
    | mk e2 =>
    rcases e2 with ⟨u, w₃, h₂, t, r₃⟩
    induction t using Quot.ind with
    | mk e3 =>
    rcases e3 with ⟨y₁, y₂, k, p, q⟩
    refine Eq.trans ?_ ((dsound2 P (dayObj Q (dayObj R S)) ((X.mcat unitCat).id y₁)
      ((X.mcat unitCat).assoc y₂ w₃ w₄).hom (assocH k (assocH h₂ h)) p
        (Quot.mk (DRel X unitCat _ PUnit.unit (PF Q j) (PF (dayObj R S) j) (PM Q j) (PM (dayObj R S) j))
          ⟨y₂, (X.mcat unitCat).tensorObj w₃ w₄,
            assocH (I := unitCat) (x := (X.mcat unitCat).tensorObj ((X.mcat unitCat).tensorObj y₂ w₃) w₄)
              (i := PUnit.unit) ((X.mcat unitCat).id
              ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj ((X.mcat unitCat).tensorObj y₂ w₃)))
              ((X.mcat unitCat).id ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj
                ((X.mcat unitCat).tensorObj ((X.mcat unitCat).tensorObj y₂ w₃) w₄))),
            q, innerQR w₃ w₄ r₃ s₄⟩)).trans
      (dmk_congr rfl (PM_id P _ _) (dmk_congr ?_ rfl rfl)))
    · refine dmk_congr ?_ rfl rfl
      dsimp only
      show assocH (assocH k h₂) h = (X.mcat unitCat).comp (assocH k (assocH h₂ h))
        ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map ((X.mcat unitCat).tensorHom
          ((X.mcat unitCat).id y₁) ((X.mcat unitCat).assoc y₂ w₃ w₄).hom))
      unfold assocH
      erw [unS_compS]
      rw [S_comp2, S_comp2]
      refine congrArg (fun t => (X.mcat unitCat).comp h
        ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map t)) ?_
      rw [← (X.mcat unitCat).comp_assoc (unS X h₂), (X.mcat unitCat).comp_assoc _ _
        ((X.mcat unitCat).tensorHom _ _)]
      exact pent_core (X.mcat unitCat) (unS X k) (unS X h₂)
    · dsimp only
      show (X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map
        ((X.mcat unitCat).assoc y₂ w₃ w₄).hom) (assocH (I := unitCat)
          (x := (X.mcat unitCat).tensorObj ((X.mcat unitCat).tensorObj y₂ w₃) w₄)
              (i := PUnit.unit) ((X.mcat unitCat).id
              ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj ((X.mcat unitCat).tensorObj y₂ w₃)))
              ((X.mcat unitCat).id ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj
                ((X.mcat unitCat).tensorObj ((X.mcat unitCat).tensorObj y₂ w₃) w₄)))) =
        (X.mcat unitCat).id _
      unfold assocH
      erw [unS_id, (X.mcat unitCat).tensor_id, (X.mcat unitCat).id_comp, (X.mcat unitCat).id_comp,
        ← (X.pb (pointFunctor (I := unitCat) PUnit.unit)).map_comp, ((X.mcat unitCat).assoc _ _ _).inv_hom,
        (X.pb (pointFunctor (I := unitCat) PUnit.unit)).map_id]
      rfl

end asc2
end OMA.P290023


open OMA.S_mo_290023

namespace OMA.P290023

section lfam
variable {X : SmallMonPrederivator} {J : SmallCat}

/-- a level-one natural family `A(y) × B(w) → R(y ⊗ w)` -/
structure L1Fam (A B R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) where
  f : ∀ (y w : (X.mcat unitCat).Obj) (j : J.Obj), PF A j y → PF B j w →
    PF R j ((X.mcat unitCat).tensorObj y w)
  natL : ∀ {y y' w : (X.mcat unitCat).Obj} (g : (X.mcat unitCat).Hom y y') (j : J.Obj)
    (a : PF A j y) (b : PF B j w), f y' w j (PM A j g a) b =
      PM R j ((X.mcat unitCat).tensorHom g ((X.mcat unitCat).id w)) (f y w j a b)
  natR : ∀ {y w w' : (X.mcat unitCat).Obj} (g : (X.mcat unitCat).Hom w w') (j : J.Obj)
    (a : PF A j y) (b : PF B j w), f y w' j a (PM B j g b) =
      PM R j ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id y) g) (f y w j a b)
  natJ : ∀ (y w : (X.mcat unitCat).Obj) {j j' : J.Obj} (g : J.Hom j j') (a : PF A j y)
    (b : PF B j w), f y w j' (((A.comp unitCat).obj y).map (a := (PUnit.unit, j))
      (b := (PUnit.unit, j')) (PUnit.unit, g) a) (((B.comp unitCat).obj w).map (a := (PUnit.unit, j))
      (b := (PUnit.unit, j')) (PUnit.unit, g) b) =
      ((R.comp unitCat).obj ((X.mcat unitCat).tensorObj y w)).map (a := (PUnit.unit, j))
        (b := (PUnit.unit, j')) (PUnit.unit, g) (f y w j a b)

variable {A B R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)}

theorem PM_comp (T : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) (j : J.Obj)
    {a b c : (X.mcat unitCat).Obj} (g : (X.mcat unitCat).Hom b c) (f : (X.mcat unitCat).Hom a b)
    (z : PF T j a) : PM T j ((X.mcat unitCat).comp g f) z = PM T j g (PM T j f z) :=
  congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) z) ((T.comp unitCat).map_comp g f)

def lbVal (Φ : L1Fam A B R) (I : SmallCat) (x : (X.mcat I).Obj) (i : I.Obj) (j : J.Obj)
    (e : DE X I x i (PF A j) (PF B j)) : ((R.comp I).obj x).obj (i, j) :=
  (R.psIso (pointFunctor i) x).inv.app (PUnit.unit, j)
    (PM R j ((X.mcat unitCat).comp e.h (eU X _)) (Φ.f e.y e.w j e.p e.q))

theorem lb_resp (Φ : L1Fam A B R) (I : SmallCat) (x : (X.mcat I).Obj) (i : I.Obj) (j : J.Obj)
    (e₁ e₂ : DE X I x i (PF A j) (PF B j))
    (r : DRel X I x i (PF A j) (PF B j) (PM A j) (PM B j) e₁ e₂) :
    lbVal Φ I x i j e₁ = lbVal Φ I x i j e₂ := by
  cases r with
  | @left y y' w f h p q =>
    unfold lbVal
    refine congrArg ((R.psIso (pointFunctor i) x).inv.app (PUnit.unit, j)) ?_
    have k1 : (X.mcat unitCat).comp (((Ymap X ((X.mcat unitCat).tensorHom f
        ((X.mcat unitCat).id _))).app I x).app (i, PUnit.unit) h) (eU X _) =
        (X.mcat unitCat).comp ((X.mcat unitCat).comp h (eU X _))
          ((X.mcat unitCat).tensorHom f ((X.mcat unitCat).id _)) := by
      show (X.mcat unitCat).comp ((X.mcat unitCat).comp h
        ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map _)) (eU X _) = _
      exact ((X.mcat unitCat).comp_assoc _ _ _).trans ((congrArg ((X.mcat unitCat).comp h)
        (eU_nat X _)).trans ((X.mcat unitCat).comp_assoc _ _ _).symm)
    dsimp only
    rw [Φ.natL, ← PM_comp, k1]
  | @right y w w' g h p q =>
    unfold lbVal
    refine congrArg ((R.psIso (pointFunctor i) x).inv.app (PUnit.unit, j)) ?_
    have k1 : (X.mcat unitCat).comp (((Ymap X ((X.mcat unitCat).tensorHom
        ((X.mcat unitCat).id _) g)).app I x).app (i, PUnit.unit) h) (eU X _) =
        (X.mcat unitCat).comp ((X.mcat unitCat).comp h (eU X _))
          ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id _) g) := by
      show (X.mcat unitCat).comp ((X.mcat unitCat).comp h
        ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map _)) (eU X _) = _
      exact ((X.mcat unitCat).comp_assoc _ _ _).trans ((congrArg ((X.mcat unitCat).comp h)
        (eU_nat X _)).trans ((X.mcat unitCat).comp_assoc _ _ _).symm)
    dsimp only
    rw [Φ.natR, ← PM_comp, k1]


def lbApp (Φ : L1Fam A B R) (I : SmallCat)
    (x : (X.mcat I).Obj) : SetDiagramHom ((dayObj A B).comp I |>.obj x) ((R.comp I).obj x) where
  app := fun ij => Quot.lift (lbVal Φ I x ij.1 ij.2) (lb_resp Φ I x ij.1 ij.2)
  naturality := fun {ij₁ ij₂} fg t => by
    induction t using Quot.ind with
    | mk e =>
    rcases ij₁ with ⟨i₁, j₁⟩; rcases ij₂ with ⟨i₂, j₂⟩; rcases fg with ⟨f, g⟩
    rcases e with ⟨y, w, h, p, q⟩
    let A' := (X.pb2 (pointNatTrans f)).app x
    let k := (X.mcat unitCat).comp h (eU X ((X.mcat unitCat).tensorObj y w))
    let v := Φ.f y w j₁ p q
    have hB : (X.pb2 (pointNatTrans (I := unitCat.op) (i₁ := PUnit.unit) (i₂ := PUnit.unit)
        PUnit.unit)).app ((X.mcat unitCat).tensorObj y w) = (X.mcat unitCat).id _ :=
      X.pb2_id _ _
    have hk : (X.mcat unitCat).comp ((X.mcat unitCat).comp A' ((X.mcat unitCat).comp h
        ((X.pb2 (pointNatTrans (I := unitCat.op) (i₁ := PUnit.unit) (i₂ := PUnit.unit)
          PUnit.unit)).app ((X.mcat unitCat).tensorObj y w)))) (eU X _) =
        (X.mcat unitCat).comp A' k := by
      rw [hB]
      exact (congrArg (fun t => (X.mcat unitCat).comp ((X.mcat unitCat).comp A' t) (eU X _))
        ((X.mcat unitCat).comp_id h)).trans ((X.mcat unitCat).comp_assoc _ _ _)
    have hv := Φ.natJ y w g p q
    show ((R.comp I).obj x).map (f, g) (lbVal Φ I x i₁ j₁ ⟨y, w, h, p, q⟩) =
      lbVal Φ I x i₂ j₂ ⟨y, w, _, _, _⟩
    unfold lbVal
    have hR : ((R.comp unitCat).map ((X.mcat unitCat).comp ((X.mcat unitCat).comp A'
        ((X.mcat unitCat).comp h ((X.pb2 (pointNatTrans (I := unitCat.op) (i₁ := PUnit.unit)
          (i₂ := PUnit.unit) PUnit.unit)).app ((X.mcat unitCat).tensorObj y w)))) (eU X _))).app
          (PUnit.unit, j₂) (Φ.f y w j₂
        (((A.comp unitCat).obj y).map (a := (PUnit.unit, j₁)) (b := (PUnit.unit, j₂)) (PUnit.unit, g) p)
        (((B.comp unitCat).obj w).map (a := (PUnit.unit, j₁)) (b := (PUnit.unit, j₂)) (PUnit.unit, g) q)) =
        ((R.comp unitCat).map A').app (PUnit.unit, j₂)
          (((R.comp unitCat).obj ((X.pb (pointFunctor i₁)).obj x)).map (a := (PUnit.unit, j₁))
            (b := (PUnit.unit, j₂)) (PUnit.unit, g) (((R.comp unitCat).map k).app (PUnit.unit, j₁) v)) := by
      refine (congrArg (fun m => SetDiagramHom.app ((R.comp unitCat).map m) (PUnit.unit, j₂) _) hk).trans ?_
      refine (congrArg (fun t => SetDiagramHom.app ((R.comp unitCat).map ((X.mcat unitCat).comp A' k))
        (PUnit.unit, j₂) t) hv).trans ?_
      have m1 := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j₂)
        (((R.comp unitCat).obj ((X.mcat unitCat).tensorObj y w)).map (a := (PUnit.unit, j₁))
          (b := (PUnit.unit, j₂)) (PUnit.unit, g) v)) ((R.comp unitCat).map_comp A' k)
      refine m1.trans ?_
      exact congrArg (((R.comp unitCat).map A').app (PUnit.unit, j₂))
        (((R.comp unitCat).map k).naturality (a := (PUnit.unit, j₁)) (b := (PUnit.unit, j₂))
          (PUnit.unit, g) v).symm
    refine Eq.trans ?_ (congrArg ((R.psIso (pointFunctor i₂) x).inv.app (PUnit.unit, j₂)) hR).symm
    rw [psi_2cell]
    have hn := (R.psIso (pointFunctor i₁) x).inv.naturality (a := (PUnit.unit, j₁))
      (b := (PUnit.unit, j₂)) (PUnit.unit, g) (((R.comp unitCat).map k).app (PUnit.unit, j₁) v)
    refine Eq.trans ?_ (congrArg (((R.comp I).obj x).map (a := (i₁, j₂)) (b := (i₂, j₂))
      (f, J.id j₂)) hn)
    refine Eq.trans ?_ (((R.comp I).obj x).map_comp (a := (i₁, j₁)) (b := (i₁, j₂)) (c := (i₂, j₂))
      (f, J.id j₂) (I.id i₁, g) _)
    show _ = ((R.comp I).obj x).map (I.comp f (I.id i₁), J.comp (J.id j₂) g) _
    rw [I.comp_id, J.id_comp]

def lellyBack (Φ : L1Fam A B R) : Modification (dayObj A B) R where
  app := lbApp Φ
  naturality := fun I {x x'} f => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e =>
    rcases ij with ⟨i, j⟩
    rcases e with ⟨y, w, h, p, q⟩
    let v := Φ.f y w j p q
    have m := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) v)
      ((R.comp unitCat).map_comp ((X.pb (pointFunctor i)).map f)
        ((X.mcat unitCat).comp h (eU X ((X.mcat unitCat).tensorObj y w))))
    have hc : (X.mcat unitCat).comp ((X.mcat unitCat).comp ((X.pb (pointFunctor i)).map f) h)
        (eU X ((X.mcat unitCat).tensorObj y w)) = (X.mcat unitCat).comp
          ((X.pb (pointFunctor i)).map f) ((X.mcat unitCat).comp h (eU X _)) :=
      (X.mcat unitCat).comp_assoc _ _ _
    show _ = (R.psIso (pointFunctor i) x').inv.app (PUnit.unit, j)
      (((R.comp unitCat).map ((X.mcat unitCat).comp ((X.mcat unitCat).comp
        ((X.pb (pointFunctor i)).map f) h) (eU X _))).app (PUnit.unit, j) v)
    refine Eq.trans ?_ (congrArg (fun m => (R.psIso (pointFunctor i) x').inv.app (PUnit.unit, j)
      (SetDiagramHom.app ((R.comp unitCat).map m) (PUnit.unit, j) v)) hc).symm
    refine Eq.trans ?_ (congrArg ((R.psIso (pointFunctor i) x').inv.app (PUnit.unit, j)) m).symm
    exact (psi_nat X J R f i j _).symm
  ps_compat := fun {I K} u x => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e =>
    rcases ij with ⟨i, j⟩
    rcases e with ⟨y, w, h, p, q⟩
    let v := Φ.f y w j p q
    have m := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) v)
      ((R.comp unitCat).map_comp (pbPointIso X u i x).hom
        ((X.mcat unitCat).comp h (eU X ((X.mcat unitCat).tensorObj y w))))
    have hc : (X.mcat unitCat).comp ((X.mcat unitCat).comp (pbPointIso X u i x).hom h)
        (eU X ((X.mcat unitCat).tensorObj y w)) = (X.mcat unitCat).comp
          (pbPointIso X u i x).hom ((X.mcat unitCat).comp h (eU X _)) :=
      (X.mcat unitCat).comp_assoc _ _ _
    show (R.psIso (pointFunctor i) ((X.pb u).obj x)).inv.app (PUnit.unit, j)
      (((R.comp unitCat).map ((X.mcat unitCat).comp ((X.mcat unitCat).comp
        (pbPointIso X u i x).hom h) (eU X _))).app (PUnit.unit, j) v) = _
    refine (congrArg (fun m => (R.psIso (pointFunctor i) ((X.pb u).obj x)).inv.app (PUnit.unit, j)
      (SetDiagramHom.app ((R.comp unitCat).map m) (PUnit.unit, j) v)) hc).trans ?_
    refine (congrArg ((R.psIso (pointFunctor i) ((X.pb u).obj x)).inv.app (PUnit.unit, j)) m).trans ?_
    exact psi_comp X J R u i x j _


end lfam

def toUnit (J : SmallCat) : CatFunctor J unitCat where
  obj := fun _ => PUnit.unit
  map := fun _ => PUnit.unit
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def dayUnit (X : SmallMonPrederivator) (J : SmallCat) :
    PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J) :=
  internalHomVSetPbObj (toUnit J) (yonedaObj X unitCat (X.mcat unitCat).unitObj)

theorem dayUnit_pb (X : SmallMonPrederivator) {J₁ J : SmallCat} (v : CatFunctor J₁ J) :
    internalHomVSetPbObj v (dayUnit X J) = dayUnit X J₁ := rfl

section unitors
variable {X : SmallMonPrederivator} {J : SmallCat}
variable (P : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))

theorem lunit_inv_nat (C : MonSmallCat) {a b : C.Obj} (g : C.Hom a b) :
    C.comp (C.leftUnitor b).inv g = C.comp (C.tensorHom (C.id C.unitObj) g) (C.leftUnitor a).inv := by
  have hn := C.leftUnitor_nat g
  calc C.comp (C.leftUnitor b).inv g
      = C.comp (C.leftUnitor b).inv (C.comp (C.comp g (C.leftUnitor a).hom) (C.leftUnitor a).inv) := by
        rw [C.comp_assoc g, (C.leftUnitor a).inv_hom, C.comp_id]
    _ = _ := by rw [hn, ← C.comp_assoc, ← C.comp_assoc, (C.leftUnitor b).hom_inv, C.id_comp]

theorem runit_inv_nat (C : MonSmallCat) {a b : C.Obj} (g : C.Hom a b) :
    C.comp (C.rightUnitor b).inv g = C.comp (C.tensorHom g (C.id C.unitObj)) (C.rightUnitor a).inv := by
  have hn := C.rightUnitor_nat g
  calc C.comp (C.rightUnitor b).inv g
      = C.comp (C.rightUnitor b).inv (C.comp (C.comp g (C.rightUnitor a).hom) (C.rightUnitor a).inv) := by
        rw [C.comp_assoc g, (C.rightUnitor a).inv_hom, C.comp_id]
    _ = _ := by rw [hn, ← C.comp_assoc, ← C.comp_assoc, (C.rightUnitor b).hom_inv, C.id_comp]

theorem PU_eq {j : J.Obj} {y y' : (X.mcat unitCat).Obj} (g : (X.mcat unitCat).Hom y y')
    (u : PF (dayUnit X J) j y) :
    PM (dayUnit X J) j g u =
      (X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map g) u := rfl

theorem PU_j (y : (X.mcat unitCat).Obj) {j j' : J.Obj} (g : J.Hom j j') (u : PF (dayUnit X J) j y) :
    (((dayUnit X J).comp unitCat).obj y).map (a := (PUnit.unit, j)) (b := (PUnit.unit, j'))
      (PUnit.unit, g) u = u := ymap_unit _ _ u

def lamFam : L1Fam (dayUnit X J) P P where
  f := fun y w j u p => PM P j ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom (unS X u)
    ((X.mcat unitCat).id w)) ((X.mcat unitCat).leftUnitor w).inv) p
  natL := fun {y y' w} g j u p => by
    rw [← PM_comp]
    congr 1
    rw [PU_eq]
    erw [unS_S1comp]
    rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).id_comp]
  natR := fun {y w w'} g j u p => by
    rw [← PM_comp, ← PM_comp]
    congr 1
    rw [(X.mcat unitCat).comp_assoc, lunit_inv_nat, ← (X.mcat unitCat).comp_assoc,
      ← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).tensor_comp, ← (X.mcat unitCat).tensor_comp,
      (X.mcat unitCat).id_comp, (X.mcat unitCat).id_comp, (X.mcat unitCat).comp_id,
      (X.mcat unitCat).comp_id]
  natJ := fun y w {j j'} g u p => by
    rw [PU_j]
    exact (((P.comp unitCat).map _).naturality (a := (PUnit.unit, j)) (b := (PUnit.unit, j'))
      (PUnit.unit, g) p).symm


variable (X) in
def hlam (a : (X.mcat unitCat).Obj) :
    (X.mcat unitCat).Hom ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj
      ((X.mcat unitCat).tensorObj (X.mcat unitCat).unitObj a)) a :=
  (X.mcat unitCat).comp ((X.mcat unitCat).leftUnitor a).hom
    (SmallCat.eqToHom (X.pb_id_obj unitCat _))

theorem hl_nat {a b : (X.mcat unitCat).Obj} (g : (X.mcat unitCat).Hom a b) :
    (X.mcat unitCat).comp g (hlam X a) = (X.mcat unitCat).comp (hlam X b)
      ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map
        ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id _) g)) := by
  simp only [hlam, sp_map]
  rw [← (X.mcat unitCat).comp_assoc, (X.mcat unitCat).leftUnitor_nat]
  repeat erw [(X.mcat unitCat).comp_assoc]
  erw [seq_trans', seq_self, (X.mcat unitCat).id_comp]
  rfl

variable {P} in
theorem lam_core {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {j : J.Obj} {a : (X.mcat unitCat).Obj}
    (g : (X.mcat unitCat).Hom a ((X.pb (pointFunctor i)).obj x)) (z : PF P j a) :
    (Quot.mk (DRel X I x i (PF (dayUnit X J) j) (PF P j) (PM (dayUnit X J) j) (PM P j))
      ⟨(X.mcat unitCat).unitObj, a, (X.mcat unitCat).comp g (hlam X a),
        (X.mcat unitCat).id _, z⟩ : DayT (dayUnit X J) P I x i j) =
    Quot.mk _ ⟨(X.mcat unitCat).unitObj, (X.pb (pointFunctor i)).obj x,
        hlam X ((X.pb (pointFunctor i)).obj x), (X.mcat unitCat).id _, PM P j g z⟩ := by
  refine Eq.trans (dmk_congr (hl_nat g) rfl rfl) ?_
  exact (dsound2 (dayUnit X J) P ((X.mcat unitCat).id _) g _ _ z).trans
    (dmk_congr rfl (PM_id (dayUnit X J) _ _) rfl)

def lamInvVal (I : SmallCat) (x : (X.mcat I).Obj) (i : I.Obj) (j : J.Obj)
    (p : ((P.comp I).obj x).obj (i, j)) : DayT (dayUnit X J) P I x i j :=
  Quot.mk _ ⟨(X.mcat unitCat).unitObj, (X.pb (pointFunctor i)).obj x,
        hlam X ((X.pb (pointFunctor i)).obj x), (X.mcat unitCat).id _,
        (P.psIso (pointFunctor i) x).hom.app (PUnit.unit, j) p⟩

theorem lamInv_nat_core {I : SmallCat} (x : (X.mcat I).Obj) {i₁ i₂ : I.Obj} {j₁ j₂ : J.Obj}
    (f : I.Hom i₁ i₂) (g : J.Hom j₁ j₂) (p : ((P.comp I).obj x).obj (i₁, j₁)) :
    (dayDiag (P := dayUnit X J) (Q := P) I x).map (a := (i₁, j₁)) (b := (i₂, j₂)) (f, g)
      (lamInvVal P I x i₁ j₁ p) = lamInvVal P I x i₂ j₂ (((P.comp I).obj x).map (f, g) p) := by
  unfold lamInvVal
  refine Eq.trans ?_ (dmk_congr rfl rfl (ps_hom_fg P x f g p).symm)
  refine Eq.trans ?_ (lam_core _ _)
  refine dmk_congr ?_ (PU_j _ g _) rfl
  exact ymap_unfold _ x f _

def lamInvD (I : SmallCat) (x : (X.mcat I).Obj) :
    SetDiagramHom ((P.comp I).obj x) (((dayObj (dayUnit X J) P).comp I).obj x) where
  app := fun ij p => lamInvVal P I x ij.1 ij.2 p
  naturality := fun {_ _} fg p => lamInv_nat_core P x fg.1 fg.2 p

def lamInvM : Modification P (dayObj (dayUnit X J) P) where
  app := lamInvD P
  naturality := fun I {x x'} f => sdh_ext fun ij p => by
    rcases ij with ⟨i, j⟩
    show _ = lamInvVal P I x' i j (((P.comp I).map f).app (i, j) p)
    unfold lamInvVal
    exact (lam_core _ _).trans (dmk_congr rfl rfl (ps_hom_nat P f i j p).symm)
  ps_compat := fun {I K} u x => sdh_ext fun ij p => by
    rcases ij with ⟨i, j⟩
    show lamInvVal P I ((X.pb u).obj x) i j ((P.psIso u x).hom.app (i, j) p) = _
    unfold lamInvVal
    exact (dmk_congr rfl rfl (ps_comp_hom P u i x j p)).trans (lam_core _ _).symm


def lamM : Modification (dayObj (dayUnit X J) P) P := lellyBack (lamFam P)

theorem lam_lamInv : (internalHomCat _ _).comp (lamM P) (lamInvM P) = (internalHomCat _ _).id P := by
  apply mod_ext; intro I x
  apply sdh_ext; intro ij p
  rcases ij with ⟨i, j⟩
  show lbVal (lamFam P) I x i j ⟨(X.mcat unitCat).unitObj, (X.pb (pointFunctor i)).obj x,
        hlam X ((X.pb (pointFunctor i)).obj x), (X.mcat unitCat).id _,
        (P.psIso (pointFunctor i) x).hom.app (PUnit.unit, j) p⟩ = p
  unfold lbVal
  have hc : (X.mcat unitCat).comp ((X.mcat unitCat).comp (hlam X ((X.pb (pointFunctor i)).obj x))
      (eU X _)) ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom (unS X ((X.mcat unitCat).id
        ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj (X.mcat unitCat).unitObj)))
        ((X.mcat unitCat).id _)) ((X.mcat unitCat).leftUnitor _).inv) = (X.mcat unitCat).id _ := by
    rw [unS_id, (X.mcat unitCat).tensor_id, (X.mcat unitCat).id_comp]
    unfold hlam eU
    erw [(X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc, seq_trans', seq_self,
      (X.mcat unitCat).id_comp]
    exact ((X.mcat unitCat).leftUnitor _).inv_hom
  have e1 := (PM_comp P j ((X.mcat unitCat).comp (hlam X ((X.pb (pointFunctor i)).obj x))
      (eU X _)) ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom (unS X ((X.mcat unitCat).id
        ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj (X.mcat unitCat).unitObj)))
        ((X.mcat unitCat).id _)) ((X.mcat unitCat).leftUnitor _).inv)
    ((P.psIso (pointFunctor i) x).hom.app (PUnit.unit, j) p)).symm
  refine (congrArg ((P.psIso (pointFunctor i) x).inv.app (PUnit.unit, j))
    (e1.trans ((congrArg (fun k => PM P j k _) hc).trans (PM_id P _ _)))).trans ?_
  exact viso_hom_inv _ _ _

theorem lamInv_lam : (internalHomCat _ _).comp (lamInvM P) (lamM P) =
    (internalHomCat _ _).id (dayObj (dayUnit X J) P) := by
  apply mod_ext; intro I x
  apply sdh_ext; intro ij t
  rcases ij with ⟨i, j⟩
  induction t using Quot.ind with
  | mk e =>
  rcases e with ⟨y, w, h, u, p⟩
  show lamInvVal P I x i j (lbVal (lamFam P) I x i j ⟨y, w, h, u, p⟩) = _
  unfold lamInvVal lbVal
  have e1 : (P.psIso (pointFunctor i) x).hom.app (PUnit.unit, j)
      ((P.psIso (pointFunctor i) x).inv.app (PUnit.unit, j)
        (PM P j ((X.mcat unitCat).comp h (eU X _)) ((lamFam P).f y w j u p))) =
      PM P j ((X.mcat unitCat).comp ((X.mcat unitCat).comp h (eU X _))
        ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom (unS X u) ((X.mcat unitCat).id w))
          ((X.mcat unitCat).leftUnitor w).inv)) p :=
    (viso_inv_hom _ _ _).trans (PM_comp P j _ _ p).symm
  refine (dmk_congr rfl rfl e1).trans ?_
  refine (lam_core _ _).symm.trans ?_
  have hg : (X.mcat unitCat).comp ((X.mcat unitCat).comp ((X.mcat unitCat).comp h (eU X _))
        ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom (unS X u) ((X.mcat unitCat).id w))
          ((X.mcat unitCat).leftUnitor w).inv)) (hlam X w) =
      (X.mcat unitCat).comp h ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map
        ((X.mcat unitCat).tensorHom (unS X u) ((X.mcat unitCat).id w))) := by
    unfold hlam eU
    rw [sp_map]
    simp only [(X.mcat unitCat).comp_assoc]
    rw [← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).leftUnitor w).inv,
      ((X.mcat unitCat).leftUnitor w).hom_inv, (X.mcat unitCat).id_comp]
    erw [(X.mcat unitCat).comp_assoc]
    rfl
  refine (dmk_congr hg rfl rfl).trans ?_
  refine (Quot.sound (DRel.left (Fp := PF (dayUnit X J) j) (Fq := PF P j) (mp := PM (dayUnit X J) j)
    (mq := PM P j) (unS X u) h _ p)).trans ?_
  exact dmk_congr rfl (S1_unS u) rfl

def dayLeftUnitor : @LargeIso (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (dayObj (dayUnit X J) P) P where
  hom := lamM P
  inv := lamInvM P
  hom_inv := lamInv_lam P
  inv_hom := lam_lamInv P


def rhoFam : L1Fam P (dayUnit X J) P where
  f := fun y w j p u => PM P j ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
    ((X.mcat unitCat).id y) (unS X u)) ((X.mcat unitCat).rightUnitor y).inv) p
  natL := fun {y y' w} g j p u => by
    rw [← PM_comp, ← PM_comp]
    congr 1
    rw [(X.mcat unitCat).comp_assoc, runit_inv_nat, ← (X.mcat unitCat).comp_assoc,
      ← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).tensor_comp, ← (X.mcat unitCat).tensor_comp,
      (X.mcat unitCat).id_comp, (X.mcat unitCat).id_comp, (X.mcat unitCat).comp_id,
      (X.mcat unitCat).comp_id]
  natR := fun {y w w'} g j p u => by
    rw [← PM_comp]
    congr 1
    rw [PU_eq]
    erw [unS_S1comp]
    rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).id_comp]
  natJ := fun y w {j j'} g p u => by
    rw [PU_j]
    exact (((P.comp unitCat).map _).naturality (a := (PUnit.unit, j)) (b := (PUnit.unit, j'))
      (PUnit.unit, g) p).symm

variable (X) in
def hrho (a : (X.mcat unitCat).Obj) :
    (X.mcat unitCat).Hom ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj
      ((X.mcat unitCat).tensorObj a (X.mcat unitCat).unitObj)) a :=
  (X.mcat unitCat).comp ((X.mcat unitCat).rightUnitor a).hom
    (SmallCat.eqToHom (X.pb_id_obj unitCat _))

theorem hr_nat {a b : (X.mcat unitCat).Obj} (g : (X.mcat unitCat).Hom a b) :
    (X.mcat unitCat).comp g (hrho X a) = (X.mcat unitCat).comp (hrho X b)
      ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map
        ((X.mcat unitCat).tensorHom g ((X.mcat unitCat).id _))) := by
  simp only [hrho, sp_map]
  rw [← (X.mcat unitCat).comp_assoc, (X.mcat unitCat).rightUnitor_nat]
  repeat erw [(X.mcat unitCat).comp_assoc]
  erw [seq_trans', seq_self, (X.mcat unitCat).id_comp]
  rfl

variable {P} in
theorem rho_core {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {j : J.Obj} {a : (X.mcat unitCat).Obj}
    (g : (X.mcat unitCat).Hom a ((X.pb (pointFunctor i)).obj x)) (z : PF P j a) :
    (Quot.mk (DRel X I x i (PF P j) (PF (dayUnit X J) j) (PM P j) (PM (dayUnit X J) j))
      ⟨a, (X.mcat unitCat).unitObj, (X.mcat unitCat).comp g (hrho X a),
        z, (X.mcat unitCat).id _⟩ : DayT P (dayUnit X J) I x i j) =
    Quot.mk _ ⟨(X.pb (pointFunctor i)).obj x, (X.mcat unitCat).unitObj,
        hrho X ((X.pb (pointFunctor i)).obj x), PM P j g z, (X.mcat unitCat).id _⟩ := by
  refine Eq.trans (dmk_congr (hr_nat g) rfl rfl) ?_
  exact (dsound2 P (dayUnit X J) g ((X.mcat unitCat).id _) _ z _).trans
    (dmk_congr rfl rfl (PM_id (dayUnit X J) _ _))

def rhoInvVal (I : SmallCat) (x : (X.mcat I).Obj) (i : I.Obj) (j : J.Obj)
    (p : ((P.comp I).obj x).obj (i, j)) : DayT P (dayUnit X J) I x i j :=
  Quot.mk _ ⟨(X.pb (pointFunctor i)).obj x, (X.mcat unitCat).unitObj,
        hrho X ((X.pb (pointFunctor i)).obj x),
        (P.psIso (pointFunctor i) x).hom.app (PUnit.unit, j) p, (X.mcat unitCat).id _⟩

theorem rhoInv_nat_core {I : SmallCat} (x : (X.mcat I).Obj) {i₁ i₂ : I.Obj} {j₁ j₂ : J.Obj}
    (f : I.Hom i₁ i₂) (g : J.Hom j₁ j₂) (p : ((P.comp I).obj x).obj (i₁, j₁)) :
    (dayDiag (P := P) (Q := dayUnit X J) I x).map (a := (i₁, j₁)) (b := (i₂, j₂)) (f, g)
      (rhoInvVal P I x i₁ j₁ p) = rhoInvVal P I x i₂ j₂ (((P.comp I).obj x).map (f, g) p) := by
  unfold rhoInvVal
  refine Eq.trans ?_ (dmk_congr rfl (ps_hom_fg P x f g p).symm rfl)
  refine Eq.trans ?_ (rho_core _ _)
  refine dmk_congr ?_ rfl (PU_j _ g _)
  exact ymap_unfold _ x f _

def rhoInvD (I : SmallCat) (x : (X.mcat I).Obj) :
    SetDiagramHom ((P.comp I).obj x) (((dayObj P (dayUnit X J)).comp I).obj x) where
  app := fun ij p => rhoInvVal P I x ij.1 ij.2 p
  naturality := fun {_ _} fg p => rhoInv_nat_core P x fg.1 fg.2 p

def rhoInvM : Modification P (dayObj P (dayUnit X J)) where
  app := rhoInvD P
  naturality := fun I {x x'} f => sdh_ext fun ij p => by
    rcases ij with ⟨i, j⟩
    show _ = rhoInvVal P I x' i j (((P.comp I).map f).app (i, j) p)
    unfold rhoInvVal
    exact (rho_core _ _).trans (dmk_congr rfl (ps_hom_nat P f i j p).symm rfl)
  ps_compat := fun {I K} u x => sdh_ext fun ij p => by
    rcases ij with ⟨i, j⟩
    show rhoInvVal P I ((X.pb u).obj x) i j ((P.psIso u x).hom.app (i, j) p) = _
    unfold rhoInvVal
    exact (dmk_congr rfl (ps_comp_hom P u i x j p) rfl).trans (rho_core _ _).symm

def rhoM : Modification (dayObj P (dayUnit X J)) P := lellyBack (rhoFam P)

theorem rho_rhoInv : (internalHomCat _ _).comp (rhoM P) (rhoInvM P) = (internalHomCat _ _).id P := by
  apply mod_ext; intro I x
  apply sdh_ext; intro ij p
  rcases ij with ⟨i, j⟩
  show lbVal (rhoFam P) I x i j ⟨(X.pb (pointFunctor i)).obj x, (X.mcat unitCat).unitObj,
        hrho X ((X.pb (pointFunctor i)).obj x),
        (P.psIso (pointFunctor i) x).hom.app (PUnit.unit, j) p, (X.mcat unitCat).id _⟩ = p
  unfold lbVal
  have hc : (X.mcat unitCat).comp ((X.mcat unitCat).comp (hrho X ((X.pb (pointFunctor i)).obj x))
      (eU X _)) ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id _)
        (unS X ((X.mcat unitCat).id
        ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj (X.mcat unitCat).unitObj))))
        ((X.mcat unitCat).rightUnitor _).inv) = (X.mcat unitCat).id _ := by
    rw [unS_id, (X.mcat unitCat).tensor_id, (X.mcat unitCat).id_comp]
    unfold hrho eU
    erw [(X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc, seq_trans', seq_self,
      (X.mcat unitCat).id_comp]
    exact ((X.mcat unitCat).rightUnitor _).inv_hom
  have e1 := (PM_comp P j ((X.mcat unitCat).comp (hrho X ((X.pb (pointFunctor i)).obj x))
      (eU X _)) ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id _)
        (unS X ((X.mcat unitCat).id
        ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj (X.mcat unitCat).unitObj))))
        ((X.mcat unitCat).rightUnitor _).inv)
    ((P.psIso (pointFunctor i) x).hom.app (PUnit.unit, j) p)).symm
  refine (congrArg ((P.psIso (pointFunctor i) x).inv.app (PUnit.unit, j))
    (e1.trans ((congrArg (fun k => PM P j k _) hc).trans (PM_id P _ _)))).trans ?_
  exact viso_hom_inv _ _ _

theorem rhoInv_rho : (internalHomCat _ _).comp (rhoInvM P) (rhoM P) =
    (internalHomCat _ _).id (dayObj P (dayUnit X J)) := by
  apply mod_ext; intro I x
  apply sdh_ext; intro ij t
  rcases ij with ⟨i, j⟩
  induction t using Quot.ind with
  | mk e =>
  rcases e with ⟨y, w, h, p, u⟩
  show rhoInvVal P I x i j (lbVal (rhoFam P) I x i j ⟨y, w, h, p, u⟩) = _
  unfold rhoInvVal lbVal
  have e1 : (P.psIso (pointFunctor i) x).hom.app (PUnit.unit, j)
      ((P.psIso (pointFunctor i) x).inv.app (PUnit.unit, j)
        (PM P j ((X.mcat unitCat).comp h (eU X _)) ((rhoFam P).f y w j p u))) =
      PM P j ((X.mcat unitCat).comp ((X.mcat unitCat).comp h (eU X _))
        ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id y) (unS X u))
          ((X.mcat unitCat).rightUnitor y).inv)) p :=
    (viso_inv_hom _ _ _).trans (PM_comp P j _ _ p).symm
  refine (dmk_congr rfl e1 rfl).trans ?_
  refine (rho_core _ _).symm.trans ?_
  have hg : (X.mcat unitCat).comp ((X.mcat unitCat).comp ((X.mcat unitCat).comp h (eU X _))
        ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id y) (unS X u))
          ((X.mcat unitCat).rightUnitor y).inv)) (hrho X y) =
      (X.mcat unitCat).comp h ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map
        ((X.mcat unitCat).tensorHom ((X.mcat unitCat).id y) (unS X u))) := by
    unfold hrho eU
    rw [sp_map]
    simp only [(X.mcat unitCat).comp_assoc]
    rw [← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).rightUnitor y).inv,
      ((X.mcat unitCat).rightUnitor y).hom_inv, (X.mcat unitCat).id_comp]
    erw [(X.mcat unitCat).comp_assoc]
    rfl
  refine (dmk_congr hg rfl rfl).trans ?_
  refine (Quot.sound (DRel.right (Fp := PF P j) (Fq := PF (dayUnit X J) j) (mp := PM P j)
    (mq := PM (dayUnit X J) j) (unS X u) h p _)).trans ?_
  exact dmk_congr rfl rfl (S1_unS u)

def dayRightUnitor : @LargeIso (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (dayObj P (dayUnit X J)) P where
  hom := rhoM P
  inv := rhoInvM P
  hom_inv := rhoInv_rho P
  inv_hom := rho_rhoInv P

end unitors
end OMA.P290023


open OMA.S_mo_290023

namespace OMA.P290023

section tri
variable {X : SmallMonPrederivator} {J : SmallCat}

theorem mod_psinv {P Q : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)}
    (θ : Modification P Q) {I : SmallCat} (x : (X.mcat I).Obj) (i : I.Obj) (j : J.Obj)
    (z : PF P j ((X.pb (pointFunctor i)).obj x)) :
    (θ.app I x).app (i, j) ((P.psIso (pointFunctor i) x).inv.app (PUnit.unit, j) z) =
      (Q.psIso (pointFunctor i) x).inv.app (PUnit.unit, j)
        ((θ.app unitCat ((X.pb (pointFunctor i)).obj x)).app (PUnit.unit, j) z) := by
  have h := congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j)
    ((P.psIso (pointFunctor i) x).inv.app (PUnit.unit, j) z)) (θ.ps_compat (pointFunctor i) x)
  have h2 : (θ.app unitCat ((X.pb (pointFunctor i)).obj x)).app (PUnit.unit, j) z =
      (Q.psIso (pointFunctor i) x).hom.app (PUnit.unit, j)
        ((θ.app I x).app (i, j) ((P.psIso (pointFunctor i) x).inv.app (PUnit.unit, j) z)) :=
    (congrArg ((θ.app unitCat ((X.pb (pointFunctor i)).obj x)).app (PUnit.unit, j))
      (viso_inv_hom _ _ z).symm).trans h
  rw [h2]
  exact (viso_hom_inv (Q.psIso (pointFunctor i) x) (PUnit.unit, j) _).symm

theorem mod_PM {P Q : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)}
    (θ : Modification P Q) (j : J.Obj) {a b : (X.mcat unitCat).Obj} (g : (X.mcat unitCat).Hom a b)
    (z : PF P j a) :
    (θ.app unitCat b).app (PUnit.unit, j) (PM P j g z) = PM Q j g ((θ.app unitCat a).app (PUnit.unit, j) z) :=
  (congrArg (fun m => SetDiagramHom.app m (PUnit.unit, j) z) (θ.naturality unitCat g)).symm

theorem day_lunit_nat {P Q : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)}
    (θ : Modification P Q) :
    (internalHomCat _ _).comp θ (lamM P) =
      (internalHomCat _ _).comp (lamM Q) (dayHom ((internalHomCat _ _).id (dayUnit X J)) θ) :=
  mod_ext fun I x => sdh_ext fun ij t => by
    rcases ij with ⟨i, j⟩
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨y, w, h, u, p⟩
    show (θ.app I x).app (i, j) (lbVal (lamFam P) I x i j ⟨y, w, h, u, p⟩) =
      lbVal (lamFam Q) I x i j ⟨y, w, h, u, (θ.app unitCat w).app (PUnit.unit, j) p⟩
    unfold lbVal
    rw [mod_psinv]
    refine congrArg ((Q.psIso (pointFunctor i) x).inv.app (PUnit.unit, j)) ?_
    show (θ.app unitCat _).app (PUnit.unit, j) (PM P j _ (PM P j _ p)) = PM Q j _ (PM Q j _ _)
    rw [mod_PM, mod_PM]

theorem day_runit_nat {P Q : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)}
    (θ : Modification P Q) :
    (internalHomCat _ _).comp θ (rhoM P) =
      (internalHomCat _ _).comp (rhoM Q) (dayHom θ ((internalHomCat _ _).id (dayUnit X J))) :=
  mod_ext fun I x => sdh_ext fun ij t => by
    rcases ij with ⟨i, j⟩
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨y, w, h, p, u⟩
    show (θ.app I x).app (i, j) (lbVal (rhoFam P) I x i j ⟨y, w, h, p, u⟩) =
      lbVal (rhoFam Q) I x i j ⟨y, w, h, (θ.app unitCat y).app (PUnit.unit, j) p, u⟩
    unfold lbVal
    rw [mod_psinv]
    refine congrArg ((Q.psIso (pointFunctor i) x).inv.app (PUnit.unit, j)) ?_
    show (θ.app unitCat _).app (PUnit.unit, j) (PM P j _ (PM P j _ p)) = PM Q j _ (PM Q j _ _)
    rw [mod_PM, mod_PM]


theorem triangle_inv (C : MonSmallCat) (a b : C.Obj) :
    C.comp (C.assoc a C.unitObj b).inv (C.tensorHom (C.id a) (C.leftUnitor b).inv) =
      C.tensorHom (C.rightUnitor a).inv (C.id b) := by
  have ht := C.triangle a b
  calc C.comp (C.assoc a C.unitObj b).inv (C.tensorHom (C.id a) (C.leftUnitor b).inv)
      = C.comp (C.comp (C.tensorHom (C.rightUnitor a).inv (C.id b))
          (C.tensorHom (C.rightUnitor a).hom (C.id b)))
          (C.comp (C.assoc a C.unitObj b).inv (C.tensorHom (C.id a) (C.leftUnitor b).inv)) := by
        rw [← C.tensor_comp, (C.rightUnitor a).hom_inv, C.id_comp, C.tensor_id, C.id_comp]
    _ = C.tensorHom (C.rightUnitor a).inv (C.id b) := by
        rw [← ht, C.comp_assoc, C.comp_assoc, ← C.comp_assoc (C.assoc a C.unitObj b).hom,
          (C.assoc a C.unitObj b).inv_hom, C.id_comp, ← C.tensor_comp, (C.leftUnitor b).inv_hom,
          C.id_comp, C.tensor_id, C.comp_id]

theorem tri_core (C : MonSmallCat) {y₁ y₂ v w : C.Obj} (uk : C.Hom (C.tensorObj y₁ y₂) v)
    (uu : C.Hom C.unitObj y₂) :
    C.comp (C.comp (C.tensorHom uk (C.id w)) (C.assoc y₁ y₂ w).inv)
      (C.tensorHom (C.id y₁) (C.comp (C.tensorHom uu (C.id w)) (C.leftUnitor w).inv)) =
    C.tensorHom (C.comp uk (C.comp (C.tensorHom (C.id y₁) uu) (C.rightUnitor y₁).inv)) (C.id w) := by
  have h1 : C.tensorHom (C.id y₁) (C.comp (C.tensorHom uu (C.id w)) (C.leftUnitor w).inv) =
      C.comp (C.tensorHom (C.id y₁) (C.tensorHom uu (C.id w)))
        (C.tensorHom (C.id y₁) (C.leftUnitor w).inv) := by
    rw [← C.tensor_comp, C.id_comp]
  rw [h1, C.comp_assoc, ← C.comp_assoc (C.assoc y₁ y₂ w).inv, assoc_inv_nat, C.comp_assoc,
    triangle_inv, ← C.comp_assoc, ← C.comp_assoc, ← C.tensor_comp, ← C.tensor_comp,
    C.id_comp, C.id_comp]

theorem ps_inv_id (T : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (y : (X.mcat unitCat).Obj) (j : J.Obj)
    (z : PF T j ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj y)) :
    (T.psIso (pointFunctor (I := unitCat) PUnit.unit) y).inv.app (PUnit.unit, j) z =
      PM T j (SmallCat.eqToHom (X.pb_id_obj unitCat y)) z := by
  have h1 := ps_hom_id T y j ((T.psIso (pointFunctor (I := unitCat) PUnit.unit) y).inv.app (PUnit.unit, j) z)
  have h2 : (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) (eU X y) =
      (X.mcat unitCat).id _ := by
    unfold eU; erw [seq_trans]; rfl
  have h3 := PM_comp T j (SmallCat.eqToHom (X.pb_id_obj unitCat y)) (eU X y)
    ((T.psIso (pointFunctor (I := unitCat) PUnit.unit) y).inv.app (PUnit.unit, j) z)
  rw [h2] at h3
  exact (PM_id T _ _).symm.trans (h3.trans (congrArg _ (h1.symm.trans (viso_inv_hom _ _ z))))

theorem day_triangle (P Q : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) :
    (internalHomCat _ _).comp (dayHom ((internalHomCat _ _).id P) (lamM Q))
      (dayAssoc P (dayUnit X J) Q).hom = dayHom (rhoM P) ((internalHomCat _ _).id Q) :=
  mod_ext fun I x => sdh_ext fun ij t => by
    rcases ij with ⟨i, j⟩
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨v, w, h, t, q⟩
    induction t using Quot.ind with
    | mk e2 =>
    rcases e2 with ⟨y₁, y₂, k, p, u⟩
    show (Quot.mk (DRel X I x i (PF P j) (PF Q j) (PM P j) (PM Q j))
      ⟨y₁, (X.mcat unitCat).tensorObj y₂ w, assocH k h, p,
        lbVal (lamFam Q) unitCat ((X.mcat unitCat).tensorObj y₂ w) PUnit.unit j
          ⟨y₂, w, (X.mcat unitCat).id _, u, q⟩⟩ : DayT P Q I x i j) =
      Quot.mk _ ⟨v, w, h, lbVal (rhoFam P) unitCat v PUnit.unit j ⟨y₁, y₂, k, p, u⟩, q⟩
    unfold lbVal
    dsimp only [lamFam, rhoFam]
    rw [ps_inv_id, ps_inv_id]
    simp only [← PM_comp]
    refine (dmk_congr rfl (PM_id P _ p).symm (PM_comp Q j _ _ q).symm).trans ?_
    refine (dsound2 P Q ((X.mcat unitCat).id y₁) _ (assocH k h) p q).symm.trans ?_
    refine Eq.trans ?_ ((dsound2 P Q _ ((X.mcat unitCat).id w) h p q).trans
      (dmk_congr rfl (PM_comp P j _ _ p) (PM_id Q _ q)))
    refine dmk_congr ?_ rfl rfl
    unfold assocH
    rw [S_comp2]
    refine congrArg (fun t => (X.mcat unitCat).comp h
        ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map t)) ?_
    have hL : ∀ {a b : (X.mcat unitCat).Obj} (M : (X.mcat unitCat).Hom a b),
        (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat b))
          ((X.mcat unitCat).comp ((X.mcat unitCat).comp ((X.mcat unitCat).id
            ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj b)) (eU X b)) M) = M := by
      intro a b M
      erw [(X.mcat unitCat).id_comp, ← (X.mcat unitCat).comp_assoc]
      unfold eU
      erw [seq_trans, seq_self, (X.mcat unitCat).id_comp]
    have hR : ∀ {a b c : (X.mcat unitCat).Obj} (N : (X.mcat unitCat).Hom a b)
        (k' : (X.mcat unitCat).Hom ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj b)
          ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj c)),
        (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat c))
          ((X.mcat unitCat).comp ((X.mcat unitCat).comp k' (eU X b)) N) =
        (X.mcat unitCat).comp (unS X k') N := by
      intro a b c N k'
      unfold unS eU
      repeat erw [(X.mcat unitCat).comp_assoc]
      rfl
    erw [hL, hR]
    exact tri_core (X.mcat unitCat) (unS X k) (unS X u)

end tri
end OMA.P290023


open OMA.S_mo_290023

namespace OMA.P290023

theorem ymap_id {X : SmallMonPrederivator} (a : (X.mcat unitCat).Obj) {I : SmallCat}
    (x : (X.mcat I).Obj) (i : I.Obj) (h : Yv X a I x i) :
    (((yonedaObj X unitCat a).comp I).obj x).map (a := (i, PUnit.unit)) (b := (i, PUnit.unit))
      (I.id i, PUnit.unit) h = h := by
  refine (ymap_unfold a x (I.id i) h).trans ?_
  have : pointNatTrans (I.id i) = CatNatTrans.id (pointFunctor i) := rfl
  rw [this, X.pb2_id]
  exact (X.mcat unitCat).id_comp h

def dayMon (X : SmallMonPrederivator) (J : SmallCat) :
    MonStructureOn (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) where
  tensorObj := dayObj
  tensorHom := dayHom
  tensor_id := fun _ _ => dayHom_id
  tensor_comp := fun g₁ f₁ g₂ f₂ => dayHom_comp g₁ f₁ g₂ f₂
  unitObj := dayUnit X J
  assoc := dayAssoc
  assoc_nat := fun f g h => day_assoc_nat f g h
  leftUnitor := dayLeftUnitor
  leftUnitor_nat := fun f => day_lunit_nat f
  rightUnitor := dayRightUnitor
  rightUnitor_nat := fun f => day_runit_nat f
  pentagon := fun a b c d => day_pentagon a b c d
  triangle := fun a b => day_triangle a b

def dayPD (X : SmallMonPrederivator) :
    MonPrederivStructureOn (internalHomVSetPrederiv X.toSmallPrederivator) where
  mon := dayMon X
  pb_tensor_obj := fun _ _ _ => rfl
  pb_tensor_map := by intros; rfl
  pb_unit_obj := fun _ => rfl
  pb2_tensor := fun α P Q => mod_ext fun I x => sdh_ext fun ij t => by
    rcases ij with ⟨i, j⟩
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨y, w, h, p, q⟩
    exact dmk_congr (ymap_id _ x i h) rfl rfl
  pb2_unit := fun α => mod_ext fun I x => sdh_ext fun ij u => by
    rcases ij with ⟨i, j⟩
    exact ymap_id _ x i u
  pb_assoc := fun u a b c => mod_ext fun I x => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨v, w, h, t, r⟩
    induction t using Quot.ind with
    | mk e2 => rfl
  pb_leftUnitor := fun u a => mod_ext fun I x => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e => rfl
  pb_rightUnitor := fun u a => mod_ext fun I x => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e => rfl

end OMA.P290023


open OMA.S_mo_290023

namespace OMA.P290023

def sdhInv {K : SmallCat} {F G : SetDiagram K} (θ : SetDiagramHom F G)
    (ι : ∀ a, G.obj a → F.obj a) (h1 : ∀ a x, ι a (θ.app a x) = x)
    (h2 : ∀ a y, θ.app a (ι a y) = y) : SetDiagramHom G F where
  app := ι
  naturality := fun {a b} f y => by
    have e := θ.naturality f (ι a y)
    rw [h2] at e
    rw [e, h1]

section ymon
variable {X : SmallMonPrederivator} {J : SmallCat}

def yhat {c : (X.mcat unitCat).Obj} {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj}
    (h : Yv X c I x i) : (X.mcat unitCat).Hom c ((X.pb (pointFunctor i)).obj x) :=
  (X.mcat unitCat).comp h (SmallCat.eqToHom (X.pb_id_obj unitCat c).symm)

def phat {a : (X.mcat J.op).Obj} {j : J.Obj} {y : (X.mcat unitCat).Obj}
    (p : PF (yonedaObj X J a) j y) :
    (X.mcat unitCat).Hom ((X.pb (pointFunctor (I := J.op) j)).obj a) y :=
  (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) p

theorem phat_PM {a : (X.mcat J.op).Obj} {j : J.Obj} {y y' : (X.mcat unitCat).Obj}
    (f : (X.mcat unitCat).Hom y y') (p : PF (yonedaObj X J a) j y) :
    phat (PM (yonedaObj X J a) j f p) = (X.mcat unitCat).comp f (phat p) := by
  show (X.mcat unitCat).comp _ ((X.mcat unitCat).comp
    ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map f) p) = _
  unfold phat
  rw [s_map]
  repeat erw [(X.mcat unitCat).comp_assoc]
  erw [seq_trans', seq_self, (X.mcat unitCat).id_comp]
  rfl

theorem phat_inj {a : (X.mcat J.op).Obj} {j : J.Obj} {y : (X.mcat unitCat).Obj}
    {p p' : PF (yonedaObj X J a) j y} (e : phat p = phat p') : p = p' := by
  have k : ∀ q : PF (yonedaObj X J a) j y, q = (X.mcat unitCat).comp
      (SmallCat.eqToHom (X.pb_id_obj unitCat y).symm) (phat q) := by
    intro q
    unfold phat
    erw [seq_trans', seq_self, (X.mcat unitCat).id_comp]
  rw [k p, k p', e]

theorem phat_eU {a : (X.mcat J.op).Obj} {j : J.Obj} :
    phat (a := a) (j := j) (eU X ((X.pb (pointFunctor (I := J.op) j)).obj a)) = (X.mcat unitCat).id _ := by
  unfold phat eU
  erw [seq_trans, seq_self]

theorem yhat_ymap {c c' : (X.mcat unitCat).Obj} {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj}
    (g : (X.mcat unitCat).Hom c c') (h : Yv X c' I x i) :
    yhat (((Ymap X g).app I x).app (i, PUnit.unit) h) = (X.mcat unitCat).comp (yhat h) g := by
  show (X.mcat unitCat).comp ((X.mcat unitCat).comp h
    ((X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).map g)) _ = _
  unfold yhat
  rw [sp_map]
  repeat erw [(X.mcat unitCat).comp_assoc]
  erw [seq_trans, seq_self, (X.mcat unitCat).comp_id]
  rfl

theorem yhat_inj {c : (X.mcat unitCat).Obj} {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj}
    {h h' : Yv X c I x i} (e : yhat h = yhat h') : h = h' := by
  have k : ∀ q : Yv X c I x i, q = (X.mcat unitCat).comp (yhat q)
      (SmallCat.eqToHom (X.pb_id_obj unitCat c)) := by
    intro q
    unfold yhat
    erw [(X.mcat unitCat).comp_assoc, seq_trans, seq_self, (X.mcat unitCat).comp_id]
  rw [k h, k h', e]

variable (a b : (X.mcat J.op).Obj)

def muVal {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {j : J.Obj}
    (e : DE X I x i (PF (yonedaObj X J a) j) (PF (yonedaObj X J b) j)) :
    (((yonedaObj X J ((X.mcat J.op).tensorObj a b)).comp I).obj x).obj (i, j) :=
  (X.mcat unitCat).comp (yhat e.h) ((X.mcat unitCat).comp
    ((X.mcat unitCat).tensorHom (phat e.p) (phat e.q))
    (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) j) a b)))

theorem mu_resp {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {j : J.Obj}
    (e₁ e₂ : DE X I x i (PF (yonedaObj X J a) j) (PF (yonedaObj X J b) j))
    (r : DRel X I x i _ _ (PM (yonedaObj X J a) j) (PM (yonedaObj X J b) j) e₁ e₂) :
    muVal a b e₁ = muVal a b e₂ := by
  cases r with
  | left f h p q =>
    unfold muVal
    dsimp only
    rw [yhat_ymap, phat_PM, (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc
      ((X.mcat unitCat).tensorHom f _), ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).id_comp]
  | right g h p q =>
    unfold muVal
    dsimp only
    rw [yhat_ymap, phat_PM, (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc
      ((X.mcat unitCat).tensorHom _ g), ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).id_comp]

theorem yhat_imap {c : (X.mcat unitCat).Obj} {I : SmallCat} {x : (X.mcat I).Obj} {i₁ i₂ : I.Obj}
    (f : I.Hom i₁ i₂) (h : Yv X c I x i₁) :
    yhat ((((yonedaObj X unitCat c).comp I).obj x).map (a := (i₁, PUnit.unit))
      (b := (i₂, PUnit.unit)) (f, PUnit.unit) h) =
      (X.mcat unitCat).comp ((X.pb2 (pointNatTrans f)).app x) (yhat h) := by
  unfold yhat
  rw [ymap_unfold]
  exact (X.mcat unitCat).comp_assoc _ _ _

theorem phat_jmap {a : (X.mcat J.op).Obj} {y : (X.mcat unitCat).Obj} {j₁ j₂ : J.Obj}
    (g : J.Hom j₁ j₂) (p : PF (yonedaObj X J a) j₁ y) :
    phat (j := j₂) (((yonedaObj X J a).comp unitCat).obj y |>.map (a := (PUnit.unit, j₁))
      (b := (PUnit.unit, j₂)) (PUnit.unit, g) p) =
      (X.mcat unitCat).comp (phat p) ((X.pb2 (pointNatTrans (I := J.op) g)).app a) := by
  have hB : (X.pb2 (pointNatTrans (I := unitCat) (i₁ := PUnit.unit) (i₂ := PUnit.unit)
      PUnit.unit)).app y = (X.mcat unitCat).id _ := X.pb2_id _ _
  show (X.mcat unitCat).comp _ ((X.mcat unitCat).comp ((X.pb2 (pointNatTrans (I := unitCat)
      (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit)).app y) _) = _
  rw [hB, (X.mcat unitCat).id_comp]
  unfold phat
  exact ((X.mcat unitCat).comp_assoc _ _ _).symm

theorem mu_nat_core {I : SmallCat} {x : (X.mcat I).Obj} {i₁ i₂ : I.Obj} {j₁ j₂ : J.Obj}
    (f : I.Hom i₁ i₂) (g : J.Hom j₁ j₂) {y w : (X.mcat unitCat).Obj}
    (h : Yv X ((X.mcat unitCat).tensorObj y w) I x i₁) (p : PF (yonedaObj X J a) j₁ y)
    (q : PF (yonedaObj X J b) j₁ w) :
    (((yonedaObj X J ((X.mcat J.op).tensorObj a b)).comp I).obj x).map (a := (i₁, j₁)) (b := (i₂, j₂))
      (f, g) (muVal a b ⟨y, w, h, p, q⟩) =
    muVal a b (i := i₂) (j := j₂) ⟨y, w, (((yonedaObj X unitCat _).comp I).obj x).map (a := (i₁, PUnit.unit))
      (b := (i₂, PUnit.unit)) (f, PUnit.unit) h,
      ((yonedaObj X J a).comp unitCat).obj y |>.map (a := (PUnit.unit, j₁))
      (b := (PUnit.unit, j₂)) (PUnit.unit, g) p,
      ((yonedaObj X J b).comp unitCat).obj w |>.map (a := (PUnit.unit, j₁))
      (b := (PUnit.unit, j₂)) (PUnit.unit, g) q⟩ := by
  show (X.mcat unitCat).comp _ ((X.mcat unitCat).comp _
    ((X.pb2 (pointNatTrans (I := J.op) g)).app ((X.mcat J.op).tensorObj a b))) = _
  unfold muVal
  dsimp only
  rw [yhat_imap, phat_jmap, phat_jmap, X.pb2_tensor, (X.mcat unitCat).tensor_comp]
  simp only [(X.mcat unitCat).comp_assoc]
  erw [seq_trans', seq_self, (X.mcat unitCat).id_comp]

def muD (I : SmallCat) (x : (X.mcat I).Obj) :
    SetDiagramHom (((dayObj (yonedaObj X J a) (yonedaObj X J b)).comp I).obj x)
      (((yonedaObj X J ((X.mcat J.op).tensorObj a b)).comp I).obj x) where
  app := fun ij => Quot.lift (muVal a b (i := ij.1) (j := ij.2)) (mu_resp a b)
  naturality := fun {ij₁ ij₂} fg t => by
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨y, w, h, p, q⟩
    exact mu_nat_core a b fg.1 fg.2 h p q

def muInvVal {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {j : J.Obj}
    (k : (((yonedaObj X J ((X.mcat J.op).tensorObj a b)).comp I).obj x).obj (i, j)) :
    DayT (yonedaObj X J a) (yonedaObj X J b) I x i j :=
  Quot.mk _ ⟨(X.pb (pointFunctor (I := J.op) j)).obj a, (X.pb (pointFunctor (I := J.op) j)).obj b,
    (X.mcat unitCat).comp k (SmallCat.eqToHom ((X.pb_id_obj unitCat _).trans
      (X.pb_tensor_obj (pointFunctor (I := J.op) j) a b).symm)),
    eU X _, eU X _⟩

theorem mu_fwd_inv {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {j : J.Obj}
    (k : (((yonedaObj X J ((X.mcat J.op).tensorObj a b)).comp I).obj x).obj (i, j)) :
    (muD a b I x).app (i, j) (muInvVal a b k) = k := by
  show muVal a b _ = k
  unfold muVal
  dsimp only
  rw [phat_eU, phat_eU, (X.mcat unitCat).tensor_id, (X.mcat unitCat).id_comp]
  unfold yhat
  erw [(X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc, seq_trans, seq_trans, seq_self,
    (X.mcat unitCat).comp_id]

theorem mu_inv_fwd {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {j : J.Obj}
    (t : DayT (yonedaObj X J a) (yonedaObj X J b) I x i j) :
    muInvVal a b ((muD a b I x).app (i, j) t) = t := by
  induction t using Quot.ind with
  | mk e =>
  rcases e with ⟨y, w, h, p, q⟩
  refine Eq.trans ?_ ((dsound2 (yonedaObj X J a) (yonedaObj X J b) (phat p) (phat q) h
    (eU X _) (eU X _)).trans ?_)
  · refine dmk_congr ?_ rfl rfl
    apply yhat_inj
    show yhat ((X.mcat unitCat).comp (muVal a b _) _) = yhat (((Ymap X _).app I x).app (i, PUnit.unit) h)
    rw [yhat_ymap]
    unfold muVal yhat
    dsimp only
    simp only [(X.mcat unitCat).comp_assoc]
    erw [seq_trans, seq_trans, seq_self, (X.mcat unitCat).comp_id]
  · refine dmk_congr rfl ?_ ?_
    · apply phat_inj
      exact (phat_PM (phat p) (eU X _)).trans ((congrArg _ phat_eU).trans ((X.mcat unitCat).comp_id _))
    · apply phat_inj
      exact (phat_PM (phat q) (eU X _)).trans ((congrArg _ phat_eU).trans ((X.mcat unitCat).comp_id _))

theorem muVal_post {I I' : SmallCat} {x : (X.mcat I).Obj} {x' : (X.mcat I').Obj} {i : I.Obj}
    {i' : I'.Obj} {j : J.Obj} {y w : (X.mcat unitCat).Obj}
    (F : (X.mcat unitCat).Hom ((X.pb (pointFunctor i)).obj x) ((X.pb (pointFunctor i')).obj x'))
    (h : Yv X ((X.mcat unitCat).tensorObj y w) I x i) (p : PF (yonedaObj X J a) j y)
    (q : PF (yonedaObj X J b) j w) :
    muVal a b (x := x') (i := i') ⟨y, w, (X.mcat unitCat).comp F h, p, q⟩ =
      (X.mcat unitCat).comp F (muVal a b ⟨y, w, h, p, q⟩) := by
  unfold muVal yhat
  exact (((X.mcat unitCat).comp_assoc _ _ _).trans ((X.mcat unitCat).comp_assoc F h _)).trans
    (congrArg ((X.mcat unitCat).comp F) ((X.mcat unitCat).comp_assoc h _ _).symm)

def muM : Modification (dayObj (yonedaObj X J a) (yonedaObj X J b))
    (yonedaObj X J ((X.mcat J.op).tensorObj a b)) where
  app := muD a b
  naturality := fun I {x x'} f => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨y, w, h, p, q⟩
    exact (muVal_post a b ((X.pb (pointFunctor ij.1)).map f) h p q).symm
  ps_compat := fun {I K} u x => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨y, w, h, p, q⟩
    exact muVal_post a b (pbPointIso X u ij.1 x).hom h p q

def muIso : @LargeIso (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (dayObj (yonedaObj X J a) (yonedaObj X J b)) (yonedaObj X J ((X.mcat J.op).tensorObj a b)) where
  hom := muM a b
  inv := modInv (muM a b) (fun I x => sdhInv (muD a b I x) (fun _ k => muInvVal a b k)
    (fun _ t => mu_inv_fwd a b t) (fun _ k => mu_fwd_inv a b k))
    (fun _ _ => sdh_ext fun _ t => mu_inv_fwd a b t) (fun _ _ => sdh_ext fun _ k => mu_fwd_inv a b k)
  hom_inv := mod_ext fun _ _ => sdh_ext fun _ t => mu_inv_fwd a b t
  inv_hom := mod_ext fun _ _ => sdh_ext fun _ k => mu_fwd_inv a b k

theorem phat_comp {a a' : (X.mcat J.op).Obj} {j : J.Obj} {y : (X.mcat unitCat).Obj}
    (p : PF (yonedaObj X J a) j y)
    (f : (X.mcat unitCat).Hom ((X.pb (pointFunctor (I := J.op) j)).obj a')
      ((X.pb (pointFunctor (I := J.op) j)).obj a)) :
    phat (a := a') ((X.mcat unitCat).comp p f) = (X.mcat unitCat).comp (phat p) f :=
  ((X.mcat unitCat).comp_assoc _ _ _).symm

theorem mu_tnat_core {a₁ b₁ a₂ b₂ : (X.mcat J.op).Obj} (f : (X.mcat J.op).Hom b₁ a₁)
    (g : (X.mcat J.op).Hom b₂ a₂) {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {j : J.Obj}
    {y w : (X.mcat unitCat).Obj} (h : Yv X ((X.mcat unitCat).tensorObj y w) I x i)
    (p : PF (yonedaObj X J a₁) j y) (q : PF (yonedaObj X J a₂) j w) :
    (X.mcat unitCat).comp (muVal a₁ a₂ ⟨y, w, h, p, q⟩)
      ((X.pb (pointFunctor (I := J.op) j)).map ((X.mcat J.op).tensorHom f g)) =
    muVal b₁ b₂ ⟨y, w, h, (X.mcat unitCat).comp p ((X.pb (pointFunctor (I := J.op) j)).map f),
      (X.mcat unitCat).comp q ((X.pb (pointFunctor (I := J.op) j)).map g)⟩ := by
  unfold muVal
  dsimp only
  rw [phat_comp, phat_comp, (X.mcat unitCat).tensor_comp, X.pb_tensor_map]
  simp only [(X.mcat unitCat).comp_assoc]
  erw [seq_trans', seq_self, (X.mcat unitCat).id_comp]

theorem mu_nat {a₁ b₁ a₂ b₂ : (X.mcat J.op).Obj} (f : (X.mcat J.op).Hom b₁ a₁)
    (g : (X.mcat J.op).Hom b₂ a₂) :
    (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)).comp
      ((yonedaFunctor X J).map (a := (X.mcat J.op).tensorObj a₁ a₂)
        (b := (X.mcat J.op).tensorObj b₁ b₂) ((X.mcat J.op).tensorHom f g)) (muIso a₁ a₂).hom =
    (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)).comp (muIso b₁ b₂).hom
      (dayHom ((yonedaFunctor X J).map (a := a₁) (b := b₁) f)
        ((yonedaFunctor X J).map (a := a₂) (b := b₂) g)) :=
  mod_ext fun I x => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨y, w, h, p, q⟩
    exact mu_tnat_core f g h p q

theorem seq_sandwich {C : SmallCat} {a b c : C.Obj} (A : C.Hom b c) (e2 : a = b) (e1 : c = a)
    (h : C.id a = C.comp (SmallCat.eqToHom e1) (C.comp A (SmallCat.eqToHom e2))) :
    A = SmallCat.eqToHom (e2.symm.trans e1.symm) := by
  subst e2; subst e1
  have h' : C.id c = C.comp (C.id c) (C.comp A (C.id c)) := h
  rw [C.id_comp, C.comp_id] at h'
  exact h'.symm

theorem pb2_at_eq {I K : SmallCat} {u v : CatFunctor I K} (α : CatNatTrans u v)
    (z y : (X.mcat K).Obj) (e : z = y) (ez : (X.pb u).obj z = (X.pb v).obj z)
    (hz : (X.pb2 α).app z = SmallCat.eqToHom ez) :
    (X.pb2 α).app y = SmallCat.eqToHom (by subst e; exact ez) := by
  subst e; exact hz

theorem pb2_unitObj {I K : SmallCat} {u v : CatFunctor I K} (α : CatNatTrans u v) :
    (X.pb2 α).app (X.mcat K).unitObj =
      SmallCat.eqToHom ((X.pb_unit_obj u).trans (X.pb_unit_obj v).symm) := by
  have hw := X.pb2_whiskerL (toUnit K) α (X.mcat unitCat).unitObj
  have h0 : (X.pb2 (CatNatTrans.whiskerL (toUnit K) α)).app (X.mcat unitCat).unitObj =
      (X.mcat I).id _ := X.pb2_id (CatFunctor.comp (toUnit K) u) _
  rw [h0] at hw
  have hA := seq_sandwich _ _ _ hw
  exact pb2_at_eq α _ _ (X.pb_unit_obj (toUnit K)) _ hA

theorem epsE (j : J.Obj) : (X.pb (pointFunctor (I := J.op) j)).obj (X.mcat J.op).unitObj =
    (X.pb (pointFunctor (I := unitCat.op) PUnit.unit)).obj (X.mcat unitCat).unitObj :=
  (X.pb_unit_obj _).trans (X.pb_unit_obj _).symm

theorem eps_nat_core {I : SmallCat} {x : (X.mcat I).Obj} {i₁ i₂ : I.Obj} {j₁ j₂ : J.Obj}
    (f : I.Hom i₁ i₂) (g : J.Hom j₁ j₂) (u : Yv X (X.mcat unitCat).unitObj I x i₁) :
    (((yonedaObj X J (X.mcat J.op).unitObj).comp I).obj x).map (a := (i₁, j₁)) (b := (i₂, j₂)) (f, g)
      ((X.mcat unitCat).comp u (SmallCat.eqToHom (epsE j₁))) =
    (X.mcat unitCat).comp ((((yonedaObj X unitCat (X.mcat unitCat).unitObj).comp I).obj x).map
      (a := (i₁, PUnit.unit)) (b := (i₂, PUnit.unit)) (f, PUnit.unit) u)
      (SmallCat.eqToHom (epsE j₂)) := by
  rw [ymap_unfold]
  show (X.mcat unitCat).comp _ ((X.mcat unitCat).comp _
    ((X.pb2 (pointNatTrans (I := J.op) g)).app (X.mcat J.op).unitObj)) = _
  rw [pb2_unitObj]
  exact (congrArg ((X.mcat unitCat).comp _) (((X.mcat unitCat).comp_assoc _ _ _).trans
    (congrArg ((X.mcat unitCat).comp u) (seq_trans _ _)))).trans ((X.mcat unitCat).comp_assoc _ _ _).symm

variable (J) in
def epsD (I : SmallCat) (x : (X.mcat I).Obj) :
    SetDiagramHom (((dayUnit X J).comp I).obj x)
      (((yonedaObj X J (X.mcat J.op).unitObj).comp I).obj x) where
  app := fun ij u => (X.mcat unitCat).comp u (SmallCat.eqToHom (epsE ij.2))
  naturality := fun {ij₁ ij₂} fg u => eps_nat_core fg.1 fg.2 u

variable (X J) in
def epsM : Modification (dayUnit X J) (yonedaObj X J (X.mcat J.op).unitObj) where
  app := epsD J
  naturality := fun I {x x'} f => sdh_ext fun ij u =>
    ((X.mcat unitCat).comp_assoc _ _ _).symm
  ps_compat := fun {I K} u x => sdh_ext fun ij v =>
    (X.mcat unitCat).comp_assoc _ _ _

theorem eps_inv_fwd {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {j : J.Obj}
    (u : Yv X (X.mcat unitCat).unitObj I x i) :
    (X.mcat unitCat).comp ((X.mcat unitCat).comp u (SmallCat.eqToHom (epsE j)))
      (SmallCat.eqToHom (epsE j).symm) = u := by
  exact (((X.mcat unitCat).comp_assoc _ _ _).trans (congrArg _ (seq_trans _ _))).trans
    ((X.mcat unitCat).comp_id _)

theorem eps_fwd_inv {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {j : J.Obj}
    (k : (((yonedaObj X J (X.mcat J.op).unitObj).comp I).obj x).obj (i, j)) :
    (X.mcat unitCat).comp ((X.mcat unitCat).comp k (SmallCat.eqToHom (epsE j).symm))
      (SmallCat.eqToHom (epsE j)) = k := by
  exact (((X.mcat unitCat).comp_assoc _ _ _).trans (congrArg _ (seq_trans _ _))).trans
    ((X.mcat unitCat).comp_id _)

variable (X J) in
def epsIso : @LargeIso (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J))
    (dayUnit X J) (yonedaObj X J (X.mcat J.op).unitObj) where
  hom := epsM X J
  inv := modInv (epsM X J) (fun I x => sdhInv (epsD J I x)
      (fun ij k => (X.mcat unitCat).comp k (SmallCat.eqToHom (epsE ij.2).symm))
      (fun _ u => eps_inv_fwd u) (fun _ k => eps_fwd_inv k))
    (fun _ _ => sdh_ext fun _ u => eps_inv_fwd u) (fun _ _ => sdh_ext fun _ k => eps_fwd_inv k)
  hom_inv := mod_ext fun _ _ => sdh_ext fun _ u => eps_inv_fwd u
  inv_hom := mod_ext fun _ _ => sdh_ext fun _ k => eps_fwd_inv k

theorem ppi_inv {I K : SmallCat} (u : CatFunctor I K) (i : I.Obj) (x : (X.mcat K).Obj) :
    ∃ e, (pbPointIso X u i x).inv = SmallCat.eqToHom e := ⟨_, rfl⟩

theorem lu_inv {I K : SmallCat} (v : CatFunctor I K) (a : (X.mcat K).Obj) :
    (X.mcat I).comp ((X.mcat I).tensorHom (SmallCat.eqToHom (X.pb_unit_obj v)) ((X.mcat I).id _))
      ((X.mcat I).comp (SmallCat.eqToHom (X.pb_tensor_obj v (X.mcat K).unitObj a))
        ((X.pb v).map ((X.mcat K).leftUnitor a).inv)) =
    ((X.mcat I).leftUnitor ((X.pb v).obj a)).inv := by
  have h1 := X.pb_leftUnitor v a
  have h2 : (X.pb v).map ((X.mcat K).leftUnitor a).hom = (X.mcat I).comp
      ((X.mcat I).leftUnitor ((X.pb v).obj a)).hom ((X.mcat I).comp
        ((X.mcat I).tensorHom (SmallCat.eqToHom (X.pb_unit_obj v)) ((X.mcat I).id _))
        (SmallCat.eqToHom (X.pb_tensor_obj v (X.mcat K).unitObj a))) := by
    have h3 := congrArg (fun k => (X.mcat I).comp k
      (SmallCat.eqToHom (X.pb_tensor_obj v (X.mcat K).unitObj a))) h1
    rw [(X.mcat I).comp_assoc, seq_trans, seq_self, (X.mcat I).comp_id] at h3
    rw [h3, (X.mcat I).comp_assoc]
  have h3 : (X.mcat I).comp ((X.mcat I).leftUnitor ((X.pb v).obj a)).inv
      ((X.mcat I).comp ((X.pb v).map ((X.mcat K).leftUnitor a).hom)
        ((X.pb v).map ((X.mcat K).leftUnitor a).inv)) =
      ((X.mcat I).leftUnitor ((X.pb v).obj a)).inv := by
    rw [← (X.pb v).map_comp, ((X.mcat K).leftUnitor a).inv_hom, (X.pb v).map_id, (X.mcat I).comp_id]
  rw [h2, (X.mcat I).comp_assoc, ← (X.mcat I).comp_assoc ((X.mcat I).leftUnitor _).inv,
    ((X.mcat I).leftUnitor _).hom_inv, (X.mcat I).id_comp, (X.mcat I).comp_assoc] at h3
  exact h3

theorem ru_inv {I K : SmallCat} (v : CatFunctor I K) (a : (X.mcat K).Obj) :
    (X.mcat I).comp ((X.mcat I).tensorHom ((X.mcat I).id _) (SmallCat.eqToHom (X.pb_unit_obj v)))
      ((X.mcat I).comp (SmallCat.eqToHom (X.pb_tensor_obj v a (X.mcat K).unitObj))
        ((X.pb v).map ((X.mcat K).rightUnitor a).inv)) =
    ((X.mcat I).rightUnitor ((X.pb v).obj a)).inv := by
  have h1 := X.pb_rightUnitor v a
  have h2 : (X.pb v).map ((X.mcat K).rightUnitor a).hom = (X.mcat I).comp
      ((X.mcat I).rightUnitor ((X.pb v).obj a)).hom ((X.mcat I).comp
        ((X.mcat I).tensorHom ((X.mcat I).id _) (SmallCat.eqToHom (X.pb_unit_obj v)))
        (SmallCat.eqToHom (X.pb_tensor_obj v a (X.mcat K).unitObj))) := by
    have h3 := congrArg (fun k => (X.mcat I).comp k
      (SmallCat.eqToHom (X.pb_tensor_obj v a (X.mcat K).unitObj))) h1
    rw [(X.mcat I).comp_assoc, seq_trans, seq_self, (X.mcat I).comp_id] at h3
    rw [h3, (X.mcat I).comp_assoc]
  have h3 : (X.mcat I).comp ((X.mcat I).rightUnitor ((X.pb v).obj a)).inv
      ((X.mcat I).comp ((X.pb v).map ((X.mcat K).rightUnitor a).hom)
        ((X.pb v).map ((X.mcat K).rightUnitor a).inv)) =
      ((X.mcat I).rightUnitor ((X.pb v).obj a)).inv := by
    rw [← (X.pb v).map_comp, ((X.mcat K).rightUnitor a).inv_hom, (X.pb v).map_id, (X.mcat I).comp_id]
  rw [h2, (X.mcat I).comp_assoc, ← (X.mcat I).comp_assoc ((X.mcat I).rightUnitor _).inv,
    ((X.mcat I).rightUnitor _).hom_inv, (X.mcat I).id_comp, (X.mcat I).comp_assoc] at h3
  exact h3

theorem sS_comp {y y' : (X.mcat unitCat).Obj} {Z : (X.mcat unitCat).Obj} (F : (X.mcat unitCat).Hom y y')
    (k : (X.mcat unitCat).Hom Z ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).obj y)) :
    (X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map F) k =
      (X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y').symm)
        ((X.mcat unitCat).comp F ((X.mcat unitCat).comp (SmallCat.eqToHom (X.pb_id_obj unitCat y)) k)) := by
  rw [s_map]
  erw [(X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc]
  rfl

theorem pm_norm {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {j : J.Obj} {a : (X.mcat J.op).Obj}
    {y w v : (X.mcat unitCat).Obj} (h : Yv X ((X.mcat unitCat).tensorObj y w) I x i)
    (M : (X.mcat unitCat).Hom v ((X.mcat unitCat).tensorObj y w)) (p : PF (yonedaObj X J a) j v) :
    (X.mcat unitCat).comp (pbPointIso X (pointFunctor i) PUnit.unit x).inv
      (PM (yonedaObj X J a) j ((X.mcat unitCat).comp h (eU X _)) (PM (yonedaObj X J a) j M p)) =
    (X.mcat unitCat).comp (yhat h) ((X.mcat unitCat).comp M (phat p)) := by
  obtain ⟨e0, he0⟩ := ppi_inv (X := X) (pointFunctor i) PUnit.unit x
  rw [he0]
  show (X.mcat unitCat).comp _ ((X.mcat unitCat).comp
    ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map ((X.mcat unitCat).comp h (eU X _)))
    ((X.mcat unitCat).comp ((X.pb (pointFunctor (I := unitCat) PUnit.unit)).map M) p)) = _
  rw [sS_comp]
  erw [sS_comp]
  erw [seq_trans', seq_trans', seq_self, seq_self, (X.mcat unitCat).id_comp, (X.mcat unitCat).id_comp]
  rfl

theorem lcoh_core (a : (X.mcat J.op).Obj) {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {j : J.Obj}
    {y w : (X.mcat unitCat).Obj}
    (h : Yv X ((X.mcat unitCat).tensorObj y w) I x i)
    (u : Yv X (X.mcat unitCat).unitObj unitCat y PUnit.unit) (p : PF (yonedaObj X J a) j w) :
    (X.mcat unitCat).comp (muVal (X.mcat J.op).unitObj a
      ⟨y, w, h, (X.mcat unitCat).comp u (SmallCat.eqToHom (epsE j)), p⟩)
      ((X.pb (pointFunctor (I := J.op) j)).map ((X.mcat J.op).leftUnitor a).inv) =
    (X.mcat unitCat).comp (pbPointIso X (pointFunctor i) PUnit.unit x).inv
      (PM (yonedaObj X J a) j ((X.mcat unitCat).comp h (eU X _))
        (PM (yonedaObj X J a) j ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom (unS X u)
          ((X.mcat unitCat).id w)) ((X.mcat unitCat).leftUnitor w).inv) p)) := by
  rw [pm_norm]
  have hu : phat (a := (X.mcat J.op).unitObj) (j := j)
      ((X.mcat unitCat).comp u (SmallCat.eqToHom (epsE j))) =
      (X.mcat unitCat).comp (unS X u) (SmallCat.eqToHom (X.pb_unit_obj (pointFunctor (I := J.op) j))) := by
    unfold phat unS
    erw [(X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc, seq_trans]
    rfl
  unfold muVal
  dsimp only
  rw [hu]
  generalize unS X u = U
  generalize phat p = P
  generalize yhat h = H
  rw [← (X.mcat unitCat).comp_id P, (X.mcat unitCat).tensor_comp]
  rw [(X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc,
    (X.mcat unitCat).comp_assoc, lu_inv, (X.mcat unitCat).comp_id, lunit_inv_nat,
    ← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom U _),
    ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).comp_id, (X.mcat unitCat).id_comp]

theorem rcoh_core (a : (X.mcat J.op).Obj) {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj} {j : J.Obj}
    {y w : (X.mcat unitCat).Obj}
    (h : Yv X ((X.mcat unitCat).tensorObj y w) I x i)
    (p : PF (yonedaObj X J a) j y) (u : Yv X (X.mcat unitCat).unitObj unitCat w PUnit.unit) :
    (X.mcat unitCat).comp (muVal a (X.mcat J.op).unitObj
      ⟨y, w, h, p, (X.mcat unitCat).comp u (SmallCat.eqToHom (epsE j))⟩)
      ((X.pb (pointFunctor (I := J.op) j)).map ((X.mcat J.op).rightUnitor a).inv) =
    (X.mcat unitCat).comp (pbPointIso X (pointFunctor i) PUnit.unit x).inv
      (PM (yonedaObj X J a) j ((X.mcat unitCat).comp h (eU X _))
        (PM (yonedaObj X J a) j ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom
          ((X.mcat unitCat).id y) (unS X u)) ((X.mcat unitCat).rightUnitor y).inv) p)) := by
  rw [pm_norm]
  have hu : phat (a := (X.mcat J.op).unitObj) (j := j)
      ((X.mcat unitCat).comp u (SmallCat.eqToHom (epsE j))) =
      (X.mcat unitCat).comp (unS X u) (SmallCat.eqToHom (X.pb_unit_obj (pointFunctor (I := J.op) j))) := by
    unfold phat unS
    erw [(X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc, seq_trans]
    rfl
  unfold muVal
  dsimp only
  rw [hu]
  generalize unS X u = U
  generalize phat p = P
  generalize yhat h = H
  rw [← (X.mcat unitCat).comp_id P, (X.mcat unitCat).tensor_comp]
  rw [(X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc,
    (X.mcat unitCat).comp_assoc, ru_inv, (X.mcat unitCat).comp_id, runit_inv_nat,
    ← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).tensorHom _ U),
    ← (X.mcat unitCat).tensor_comp, (X.mcat unitCat).comp_id, (X.mcat unitCat).id_comp]

theorem pa_inv {I K : SmallCat} (v : CatFunctor I K) (a b c : (X.mcat K).Obj) :
    (X.mcat I).comp ((X.mcat I).tensorHom (SmallCat.eqToHom (X.pb_tensor_obj v a b))
        ((X.mcat I).id ((X.pb v).obj c)))
      ((X.mcat I).comp (SmallCat.eqToHom (X.pb_tensor_obj v ((X.mcat K).tensorObj a b) c))
        ((X.pb v).map ((X.mcat K).assoc a b c).inv)) =
    (X.mcat I).comp ((X.mcat I).assoc ((X.pb v).obj a) ((X.pb v).obj b) ((X.pb v).obj c)).inv
      ((X.mcat I).comp ((X.mcat I).tensorHom ((X.mcat I).id ((X.pb v).obj a))
          (SmallCat.eqToHom (X.pb_tensor_obj v b c)))
        (SmallCat.eqToHom (X.pb_tensor_obj v a ((X.mcat K).tensorObj b c)))) := by
  have h1 := X.pb_assoc v a b c
  have h2 : (X.pb v).map ((X.mcat K).assoc a b c).hom =
      (X.mcat I).comp (SmallCat.eqToHom (X.pb_tensor_obj v a ((X.mcat K).tensorObj b c)).symm)
        ((X.mcat I).comp ((X.mcat I).comp ((X.mcat I).tensorHom ((X.mcat I).id _)
          (SmallCat.eqToHom (X.pb_tensor_obj v b c).symm))
          ((X.mcat I).comp ((X.mcat I).assoc _ _ _).hom ((X.mcat I).tensorHom
            (SmallCat.eqToHom (X.pb_tensor_obj v a b)) ((X.mcat I).id _))))
          (SmallCat.eqToHom (X.pb_tensor_obj v ((X.mcat K).tensorObj a b) c))) := by
    rw [← h1]
    simp only [(X.mcat I).comp_assoc]
    rw [seq_trans', seq_self, (X.mcat I).id_comp, seq_trans, seq_self, (X.mcat I).comp_id]
  have hG : (X.mcat I).comp ((X.mcat I).comp ((X.mcat I).assoc _ _ _).inv
      ((X.mcat I).comp ((X.mcat I).tensorHom ((X.mcat I).id ((X.pb v).obj a))
          (SmallCat.eqToHom (X.pb_tensor_obj v b c)))
        (SmallCat.eqToHom (X.pb_tensor_obj v a ((X.mcat K).tensorObj b c)))))
      ((X.pb v).map ((X.mcat K).assoc a b c).hom) =
      (X.mcat I).comp ((X.mcat I).tensorHom (SmallCat.eqToHom (X.pb_tensor_obj v a b))
        ((X.mcat I).id ((X.pb v).obj c)))
        (SmallCat.eqToHom (X.pb_tensor_obj v ((X.mcat K).tensorObj a b) c)) := by
    rw [h2]
    simp only [(X.mcat I).comp_assoc]
    rw [seq_trans', seq_self, (X.mcat I).id_comp,
      ← (X.mcat I).comp_assoc ((X.mcat I).tensorHom ((X.mcat I).id _) (SmallCat.eqToHom _)),
      ← (X.mcat I).tensor_comp, (X.mcat I).id_comp, seq_trans, seq_self, (X.mcat I).tensor_id,
      (X.mcat I).id_comp, ← (X.mcat I).comp_assoc ((X.mcat I).assoc _ _ _).inv,
      ((X.mcat I).assoc _ _ _).hom_inv, (X.mcat I).id_comp]
  rw [← (X.mcat I).comp_assoc, ← hG, (X.mcat I).comp_assoc, ← (X.pb v).map_comp,
    ((X.mcat K).assoc a b c).inv_hom, (X.pb v).map_id, (X.mcat I).comp_id]

theorem tc_left (C : MonSmallCat) {a b c d e f : C.Obj} (K : C.Hom b c) (M : C.Hom d b)
    (E : C.Hom a d) (R : C.Hom e f) :
    C.tensorHom (C.comp K (C.comp M E)) R =
      C.comp (C.tensorHom K (C.id f)) (C.comp (C.tensorHom M R) (C.tensorHom E (C.id e))) := by
  rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.comp_id]

theorem tc_right (C : MonSmallCat) {a b c d e : C.Obj} (P : C.Hom a b) (M : C.Hom d e)
    (E : C.Hom c d) :
    C.tensorHom P (C.comp M E) = C.comp (C.tensorHom P M) (C.tensorHom (C.id a) E) := by
  rw [← C.tensor_comp, C.comp_id]

theorem phat_muVal (a b : (X.mcat J.op).Obj) {j : J.Obj} {v y₁ y₂ : (X.mcat unitCat).Obj}
    (k : Yv X ((X.mcat unitCat).tensorObj y₁ y₂) unitCat v PUnit.unit)
    (p : PF (yonedaObj X J a) j y₁) (q : PF (yonedaObj X J b) j y₂) :
    phat (a := (X.mcat J.op).tensorObj a b) (j := j) (muVal a b ⟨y₁, y₂, k, p, q⟩) =
      (X.mcat unitCat).comp (unS X k) ((X.mcat unitCat).comp
        ((X.mcat unitCat).tensorHom (phat p) (phat q))
        (SmallCat.eqToHom (X.pb_tensor_obj (pointFunctor (I := J.op) j) a b))) :=
  ((X.mcat unitCat).comp_assoc _ _ _).symm

theorem phat_yv {A : (X.mcat J.op).Obj} {j : J.Obj} {v y₁ y₂ : (X.mcat unitCat).Obj}
    (k : Yv X ((X.mcat unitCat).tensorObj y₁ y₂) unitCat v PUnit.unit)
    (M : (X.mcat unitCat).Hom ((X.pb (pointFunctor (I := J.op) j)).obj A)
      ((X.mcat unitCat).tensorObj y₁ y₂)) :
    phat (a := A) (j := j) ((X.mcat unitCat).comp (yhat k) M) = (X.mcat unitCat).comp (unS X k) M :=
  ((X.mcat unitCat).comp_assoc _ _ _).symm

theorem acoh_core (a b c : (X.mcat J.op).Obj) {I : SmallCat} {x : (X.mcat I).Obj} {i : I.Obj}
    {j : J.Obj} {v w y₁ y₂ : (X.mcat unitCat).Obj}
    (h : Yv X ((X.mcat unitCat).tensorObj v w) I x i)
    (k : Yv X ((X.mcat unitCat).tensorObj y₁ y₂) unitCat v PUnit.unit)
    (p : PF (yonedaObj X J a) j y₁) (q : PF (yonedaObj X J b) j y₂) (r : PF (yonedaObj X J c) j w) :
    (X.mcat unitCat).comp (muVal ((X.mcat J.op).tensorObj a b) c ⟨v, w, h, muVal a b ⟨y₁, y₂, k, p, q⟩, r⟩)
      ((X.pb (pointFunctor (I := J.op) j)).map ((X.mcat J.op).assoc a b c).inv) =
    muVal a ((X.mcat J.op).tensorObj b c) ⟨y₁, (X.mcat unitCat).tensorObj y₂ w, assocH k h, p,
      muVal b c ⟨y₂, w, (X.mcat unitCat).id _, q, r⟩⟩ := by
  unfold muVal
  dsimp only
  erw [phat_yv, phat_yv, unS_id, (X.mcat unitCat).id_comp]
  have hy : yhat (assocH k h) = (X.mcat unitCat).comp (yhat h)
      ((X.mcat unitCat).comp ((X.mcat unitCat).tensorHom (unS X k) ((X.mcat unitCat).id w))
        ((X.mcat unitCat).assoc y₁ y₂ w).inv) := yhat_ymap _ h
  rw [hy]
  generalize unS X k = K
  generalize phat p = P
  generalize phat q = Q
  generalize phat r = R
  generalize yhat h = H
  rw [tc_left _ K _ _ R, tc_right]
  simp only [(X.mcat unitCat).comp_assoc]
  rw [pa_inv, ← (X.mcat unitCat).comp_assoc ((X.mcat unitCat).assoc y₁ y₂ w).inv, assoc_inv_nat]
  simp only [(X.mcat unitCat).comp_assoc]

end ymon

def yonStrong (X : SmallMonPrederivator) (J : SmallCat) :
    StrongMonFunctorOn (X.mcat J.op).op (dayMon X J) (yonedaFunctor X J) where
  mu := fun a b => muIso a b
  mu_nat := fun f g => mu_nat f g
  eps := epsIso X J
  assoc_coh := fun a b c => mod_ext fun I x => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨v, w, h, s, r⟩
    induction s using Quot.ind with
    | mk e2 =>
    rcases e2 with ⟨y₁, y₂, k, p, q⟩
    exact acoh_core a b c h k p q r
  leftUnit_coh := fun a => mod_ext fun I x => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨y, w, h, u, p⟩
    exact lcoh_core a h u p
  rightUnit_coh := fun a => mod_ext fun I x => sdh_ext fun ij t => by
    induction t using Quot.ind with
    | mk e =>
    rcases e with ⟨y, w, h, p, u⟩
    exact rcoh_core a h p u

theorem part2 :
    (∀ (X : SmallMonPrederivator),
      Nonempty { D : MonPrederivStructureOn (internalHomVSetPrederiv X.toSmallPrederivator) //
        (∀ (J : SmallCat)
            (P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)),
          Nonempty (Equiv1
            (Modification ((D.mon J).tensorObj P Q) R)
            (Modification (extProd X J P Q) (precompTensor X J R)))) ∧
        (∀ J : SmallCat,
          Nonempty (StrongMonFunctorOn (X.mcat J.op).op (D.mon J) (yonedaFunctor X J))) ∧
        (∀ (J : SmallCat) (a : (X.mcat J.op).Obj)
            (R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)),
          Nonempty (Equiv1 (Modification (yonedaObj X J a) R) (YonedaEnd X J a R))) }) :=
  fun X => ⟨⟨dayPD X, fun J P Q R => ⟨kellyEquiv⟩, fun J => ⟨yonStrong X J⟩,
    fun J a R => ⟨yonedaEquiv X J a R⟩⟩⟩


end OMA.P290023

theorem OMA.solution : type_of% @OMA.S_mo_290023.main :=
  ⟨OMA.P290023.part1, OMA.P290023.part2, OMA.P290023.part3⟩
