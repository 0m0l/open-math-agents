import OMAStatements.S_mo_272765
import Mathlib

-- Problem: mo-272765
-- Upstream: https://mathoverflow.net/questions/272765
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_272765
open OMA.S_mo_272765 Cat IndexedSheaves IndexedAdjointSheaves

def transfer {O : Type 1} {A D : O → O → Type} (C : CatOn O D)
    (e : ∀ P Q, A P Q ≃ D P Q) : CatOn O A where
  id P := (e P P).symm (C.id P)
  comp g f := (e _ _).symm (C.comp (e _ _ g) (e _ _ f))
  id_comp f := by simp [C.id_comp]
  comp_id f := by simp [C.comp_id]
  comp_assoc h g f := by simp [C.comp_assoc]

variable {B : Cat} {S : IndexedSheaves B} {P Q R T : TotObj S}

def cc (g : CovPullHom S Q R) (f : CovPullHom S P Q) : CovPullHom S P R :=
  ⟨B.comp g.baseMap f.baseMap, (S.fiber _).comp f.pullMap
    ((S.fiber _).comp (S.pullMap f.baseMap g.pullMap)
      (S.pullCompHom g.baseMap f.baseMap R.sheaf))⟩

theorem ce {a b : B.Hom P.base Q.base} (p : a = b)
    {u : (S.fiber _).Hom (S.pullObj a Q.sheaf) P.sheaf}
    {v : (S.fiber _).Hom (S.pullObj b Q.sheaf) P.sheaf}
    (h : u = (S.fiber _).comp v (eqHom (congrArg (fun k => S.pullObj k Q.sheaf) p.symm)
      rfl ((S.fiber _).id _))) :
    (⟨a,u⟩ : CovPullHom S P Q) = ⟨b,v⟩ := by
  subst b
  simp [eqHom, comp_id] at h
  rw [h]

def cov (S : IndexedSheaves B) : CatOn (TotObj S) (CovPullHom S) where
  id P := ⟨B.id _, S.pullIdHom _ _⟩
  comp := cc
  id_comp f := by
    apply ce (B.id_comp _)
    rw [S.pull_left_unit]
  comp_id f := by
    apply ce (B.comp_id _)
    rw [← comp_assoc, ← pullId_nat, comp_assoc, pull_right_unit]
  comp_assoc h g f := by
    symm
    apply ce (B.comp_assoc _ _ _).symm
    dsimp [cc]
    simp only [pullMap_comp, comp_assoc]
    rw [← comp_assoc _ (S.pullCompHom _ _ _), ← S.pullComp_nat]
    simp only [comp_assoc, S.pull_assoc]

def bc (g : BunHom S Q R) (f : BunHom S P Q) : BunHom S P R :=
  ⟨B.comp g.baseMap f.baseMap, (S.fiber _).comp (S.pullCompInv g.baseMap f.baseMap R.sheaf)
    ((S.fiber _).comp (S.pullMap f.baseMap g.fiberMap) f.fiberMap)⟩

theorem be {a b : B.Hom P.base Q.base} (p : a = b)
    {u : (S.fiber _).Hom P.sheaf (S.pullObj a Q.sheaf)}
    {v : (S.fiber _).Hom P.sheaf (S.pullObj b Q.sheaf)}
    (h : v = (S.fiber _).comp (eqHom (congrArg (fun k => S.pullObj k Q.sheaf) p.symm) rfl
      ((S.fiber _).id _)) u) :
    (⟨a,u⟩ : BunHom S P Q) = ⟨b,v⟩ := by
  subst b
  simp [eqHom, id_comp] at h
  rw [h]

theorem cancel {C : Cat} {X Y Z : C.Obj} {a : C.Hom X Y} {b : C.Hom Y X}
    (p : C.comp b a = C.id X) {u v : C.Hom Z X} (h : C.comp a u = C.comp a v) : u = v := by
  simpa only [← comp_assoc, p, id_comp] using congrArg (C.comp b) h

def bun (S : IndexedSheaves B) : CatOn (TotObj S) (BunHom S) where
  id P := ⟨B.id _, S.pullIdInv _ _⟩
  comp := bc
  id_comp f := by
    apply be (B.id_comp _)
    rw [← pull_left_unit, comp_assoc, ← comp_assoc _ (S.pullCompHom _ _ _),
      pullComp_hom_inv, id_comp, ← comp_assoc, ← pullMap_comp, pullId_hom_inv,
      pullMap_id, id_comp]
  comp_id f := by
    apply be (B.comp_id _)
    rw [← pull_right_unit, comp_assoc, ← comp_assoc _ (S.pullCompHom _ _ _),
      pullComp_hom_inv, id_comp, ← comp_assoc, ← pullId_nat, comp_assoc,
      pullId_hom_inv, comp_id]
  comp_assoc h g f := by
    symm
    apply be (B.comp_assoc _ _ _).symm
    dsimp [bc]
    apply cancel (S.pullComp_inv_hom _ _ _)
    apply cancel (a := S.pullMap f.baseMap (S.pullCompHom h.baseMap g.baseMap _))
      (b := S.pullMap f.baseMap (S.pullCompInv h.baseMap g.baseMap _)) (by
        rw [← pullMap_comp, pullComp_inv_hom, pullMap_id])
    rw [← comp_assoc _ (S.pullCompHom _ _ _), pullComp_hom_inv, id_comp,
      ← comp_assoc _ (S.pullCompHom _ _ _) (eqHom _ _ _), ← comp_assoc _ (S.pullMap _ _)
        ((S.fiber _).comp (S.pullCompHom _ _ _) (eqHom _ _ _)), ← S.pull_assoc,
      comp_assoc, ← comp_assoc _ (S.pullCompHom h.baseMap _ _), pullComp_hom_inv, id_comp,
      ← comp_assoc _ (S.pullCompHom _ _ _), ← pullComp_nat, comp_assoc,
      ← comp_assoc _ (S.pullCompHom g.baseMap _ _), pullComp_hom_inv, id_comp,
      ← comp_assoc, ← pullMap_comp, ← comp_assoc, pullComp_hom_inv, id_comp,
      pullMap_comp, comp_assoc]

variable (A : IndexedAdjointSheaves B)

def adj {X Y : B.Obj} (f : B.Hom X Y) (E : (A.fiber X).Obj) (F : (A.fiber Y).Obj) :
    (A.fiber Y).Hom F (A.pushObj f E) ≃ (A.fiber X).Hom (A.pullObj f F) E where
  toFun u := (A.fiber _).comp (A.adjCounit f E) (A.pullMap f u)
  invFun v := (A.fiber _).comp (A.pushMap f v) (A.adjUnit f F)
  left_inv u := by
    dsimp
    rw [pushMap_comp, comp_assoc, adjUnit_nat, ← comp_assoc, adj_right_tri, id_comp]
  right_inv v := by
    dsimp
    rw [pullMap_comp, ← comp_assoc, ← adjCounit_nat, comp_assoc, adj_left_tri, comp_id]

def trans (P Q : TotObj A.toIndexedSheaves) :
    ComHom A P Q ≃ CovPullHom A.toIndexedSheaves P Q where
  toFun m := ⟨m.baseMap, adj A _ _ _ m.coMap⟩
  invFun m := ⟨m.baseMap, (adj A _ _ _).symm m.pullMap⟩
  left_inv m := by simp
  right_inv m := by simp

def com := transfer (cov A.toIndexedSheaves) (trans A)

theorem bcart {X Y : B.Obj} (f : B.Hom X Y) (F : (S.fiber Y).Obj) :
    IsCartesian (bun S) TotObj.base (fun u => u.baseMap)
      (P := ⟨X,S.pullObj f F⟩) (Q := ⟨Y,F⟩) ⟨f,(S.fiber _).id _⟩ := by
  rintro R ⟨k,v⟩ h rfl
  refine ⟨⟨h,(S.fiber _).comp (S.pullCompHom f h F) v⟩, rfl, ?_, ?_⟩
  · simp [bun, bc, pullMap_id, id_comp, ← comp_assoc, pullComp_inv_hom]
  · rintro ⟨l,w⟩ rfl hw
    simp [bun, bc, pullMap_id, id_comp, BunHom.mk.injEq] at hw
    rw [← hw, ← comp_assoc, pullComp_hom_inv, id_comp]

theorem ccart {X Y : B.Obj} (f : B.Hom X Y) (F : (A.fiber Y).Obj) :
    IsCartesian (com A) TotObj.base (fun u => u.baseMap)
      (P := ⟨X,A.pullObj f F⟩) (Q := ⟨Y,F⟩)
      ((trans A _ _).symm ⟨f,(A.fiber _).id _⟩) := by
  rintro R k h hk
  let v := trans A _ _ k
  have hv : v.baseMap = B.comp f h := hk
  change _ = _ at hv
  suffices ∃ u : CovPullHom A.toIndexedSheaves R ⟨X,A.pullObj f F⟩,
      u.baseMap = h ∧ cc (R := ⟨Y,F⟩) ⟨f,(A.fiber _).id _⟩ u = v ∧
      ∀ w, w.baseMap = h → cc (R := ⟨Y,F⟩) ⟨f,(A.fiber _).id _⟩ w = v → w = u by
    obtain ⟨u,hu,he,uniq⟩ := this
    refine ⟨(trans A _ _).symm u, hu, ?_, ?_⟩
    · apply (trans A _ _).injective
      simpa only [com, transfer, cov, v, Equiv.apply_symm_apply] using he
    · intro w hw hew
      apply (trans A _ _).injective
      rw [Equiv.apply_symm_apply]
      apply uniq _ hw
      simpa only [com, transfer, cov, v, Equiv.apply_symm_apply] using congrArg (trans A _ _) hew
  clear_value v
  rcases v with ⟨l,t⟩
  change l = _ at hv
  subst l
  refine ⟨⟨h,(A.fiber _).comp t (A.pullCompInv f h F)⟩, rfl, ?_, ?_⟩
  · simp [cc, pullMap_id, id_comp, comp_assoc, pullComp_inv_hom, comp_id]
  · rintro ⟨l,w⟩ rfl hw
    simp [cc, pullMap_id, id_comp] at hw
    rw [← hw, comp_assoc, pullComp_hom_inv, comp_id]

theorem cocart {X Y : B.Obj} (f : B.Hom X Y) (E : (A.fiber X).Obj) :
    IsCocartesian (com A) TotObj.base (fun u => u.baseMap)
      (P := ⟨X,E⟩) (Q := ⟨Y,A.pushObj f E⟩)
      ((trans A _ _).symm ⟨f,A.adjCounit f E⟩) := by
  rintro R k h hk
  let v := trans A _ _ k
  have hv : v.baseMap = B.comp h f := hk
  suffices ∃ u : CovPullHom A.toIndexedSheaves ⟨Y,A.pushObj f E⟩ R,
      u.baseMap = h ∧ cc u (P := ⟨X,E⟩) ⟨f,A.adjCounit f E⟩ = v ∧
      ∀ w, w.baseMap = h → cc w (P := ⟨X,E⟩) ⟨f,A.adjCounit f E⟩ = v → w = u by
    obtain ⟨u,hu,he,uniq⟩ := this
    refine ⟨(trans A _ _).symm u, hu, ?_, ?_⟩
    · apply (trans A _ _).injective
      simpa only [com, transfer, cov, v, Equiv.apply_symm_apply] using he
    · intro w hw hew
      apply (trans A _ _).injective
      rw [Equiv.apply_symm_apply]
      apply uniq _ hw
      simpa only [com, transfer, cov, v, Equiv.apply_symm_apply] using congrArg (trans A _ _) hew
  clear_value v
  rcases v with ⟨l,t⟩
  change l = _ at hv
  subst l
  let e := adj A f E (A.pullObj h R.sheaf)
  refine ⟨⟨h,e.symm ((A.fiber _).comp t (A.pullCompInv h f _))⟩, rfl, ?_, ?_⟩
  · unfold cc
    dsimp
    rw [← comp_assoc]
    change (⟨B.comp h f, (A.fiber X).comp (e (e.symm ((A.fiber X).comp t (A.pullCompInv h f _)))) (A.pullCompHom h f _)⟩ : CovPullHom A.toIndexedSheaves ⟨X,E⟩ R) = _
    rw [Equiv.apply_symm_apply, comp_assoc, pullComp_inv_hom, comp_id]
  · rintro ⟨l,w⟩ rfl hw
    simp [cc, ← comp_assoc] at hw
    rw [← hw, comp_assoc, pullComp_hom_inv, comp_id]
    change CovPullHom.mk _ w = CovPullHom.mk _ (e.symm (e w))
    rw [Equiv.symm_apply_apply]

def sq : CatOn TypeBundle BundleSquareHom where
  id E := ⟨fun x => x, fun x => x, fun _ => rfl⟩
  comp g f := ⟨g.baseMap ∘ f.baseMap, g.totalMap ∘ f.totalMap, fun x => by
    simp [g.comm, f.comm]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def bundle (E F : TypeBundle) : PullbackBundleHom E F ≃ BundleSquareHom E F where
  toFun m := ⟨m.baseMap, fun x => (m.fiberMap x).val.2, fun x => by
    rw [← (m.fiberMap x).property, m.coversId]⟩
  invFun m := ⟨m.baseMap, fun x => ⟨⟨E.proj x,m.totalMap x⟩,(m.comm x).symm⟩, fun _ => rfl⟩
  left_inv m := by
    cases m with
    | mk f g h =>
      dsimp
      congr 1
      funext x
      exact Subtype.ext (Prod.ext (h x).symm rfl)
  right_inv _ := rfl

def readBit (k n : Nat) (x : (testGermSys k).level n) : Bool :=
  if h : n < k then false else cast (if_neg h : (if n < k then PUnit else Bool) = Bool) x

theorem readStep (k n : Nat) (x : (testGermSys k).level n) :
    readBit k (n+1) ((testGermSys k).step n x) = readBit k n x := by
  by_cases a : n < k
  · by_cases b : n+1 < k <;> simp [readBit, testGermSys, a, b]
  · have b : ¬ n+1 < k := by omega
    simp [readBit, testGermSys, a, b]

theorem readShift (k n m : Nat) (x : (testGermSys k).level n) :
    readBit k (n+m) ((testGermSys k).shift n m x) = readBit k n x := by
  induction m with
  | zero => rfl
  | succ m ih => exact (readStep k (n+m) ((testGermSys k).shift n m x)).trans ih

def readStalk (k : Nat) : stalkInf (testGermSys k) → Bool :=
  Quot.lift (fun p => readBit k p.1 p.2) (by
    rintro p q ⟨a,b,e,h⟩
    rw [← readShift k p.1 a, ← readShift k q.1 b, ← h]
    exact (show ∀ {i j : Nat} (e : i = j) (x : (testGermSys k).level i),
      readBit k i x = readBit k j (e ▸ x) from by intros; subst_vars; rfl) e _)

end OMA.Aux_mo_272765
open OMA.Aux_mo_272765 OMA.S_mo_272765 OMA.S_mo_272765.Cat OMA.S_mo_272765.IndexedSheaves

theorem OMA.solution : type_of% @OMA.S_mo_272765.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro B A
    refine ⟨com A, cov A.toIndexedSheaves, fun m => trans A _ _ m,
      fun n => (trans A _ _).symm n, fun _ => rfl,
      fun m => Equiv.symm_apply_apply _ m, fun n => Equiv.apply_symm_apply _ n,
      fun _ => Equiv.apply_symm_apply _ _, fun _ _ => Equiv.apply_symm_apply _ _,
      fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · intro X Y f F
      exact ⟨_, rfl, ccart A f F⟩
    · intro X Y f E
      exact ⟨_, rfl, cocart A f E⟩
  · intro B S
    refine ⟨bun S, fun _ => rfl, fun _ _ => rfl, ?_⟩
    intro X Y f F
    exact ⟨_, rfl, bcart f F⟩
  · intro B S X Y f E
    constructor
    · rintro ⟨L,η,H⟩
      refine ⟨L,η,?_⟩
      intro Z F h τ
      obtain ⟨u,hu,uniq⟩ := H (S.pullObj h F) ((S.fiber X).comp (S.pullCompHom h f F) τ)
      refine ⟨u, by rw [hu, ← comp_assoc, pullComp_inv_hom, id_comp], ?_⟩
      intro w hw
      apply uniq
      rw [← hw, ← comp_assoc, pullComp_hom_inv, id_comp]
    · rintro ⟨L,η,H⟩
      refine ⟨L,η,?_⟩
      intro F θ
      let i := S.pullIdInv Y F
      let p := S.pullIdHom Y F
      obtain ⟨u,hu,uniq⟩ := H Y F (B.id Y)
        ((S.fiber X).comp (S.pullCompInv _ f F) ((S.fiber X).comp (S.pullMap f i) θ))
      have he := cancel (S.pullComp_hom_inv _ _ _) hu
      refine ⟨(S.fiber Y).comp p u, ?_, ?_⟩
      · rw [pullMap_comp, comp_assoc, he, ← comp_assoc, ← pullMap_comp,
          S.pullId_hom_inv, pullMap_id, id_comp]
      · intro w hw
        have h := uniq ((S.fiber Y).comp i w) (by rw [pullMap_comp, comp_assoc, hw])
        rw [← h, ← comp_assoc, S.pullId_hom_inv, id_comp]
  · rintro ⟨x,h⟩
    induction x using Quot.inductionOn with
    | _ p =>
      have he := congrArg (readStalk (p.1+1)) (h (p.1+1))
      simp [readStalk, stalkMap, prodGermProj, readBit, testGermSys] at he
  · exact ⟨transfer sq bundle, sq, fun m => bundle _ _ m, fun n => (bundle _ _).symm n,
      fun _ => rfl, fun m => Equiv.symm_apply_apply _ m, fun n => Equiv.apply_symm_apply _ n,
      fun _ => Equiv.apply_symm_apply _ _, fun _ _ => Equiv.apply_symm_apply _ _⟩
