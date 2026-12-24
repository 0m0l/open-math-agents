import OMAStatements.S_mo_162809
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

open OMA.S_mo_162809
namespace OMA.P_mo_162809

theorem relative {W : WaldhausenCat} {C : CylinderData W} {f g : Arrow W.cat}
    (a : ArrowHom W.cat f g) (ha : W.Cof a.srcMap) (hb : W.Cof a.dstMap) :
    ∃ (Q : W.cat.Obj) (i : W.cat.Hom g.src Q) (t : W.cat.Hom (C.T f) Q) (j : W.cat.Hom g.dst Q),
      IsRelCylPushout W C a i t j ∧ W.Cof t := by
  obtain ⟨P,i,t,h,ht⟩ := W.pushout_exists a.srcMap (C.j1 f) ha
  obtain ⟨Q,j,l,k,hl⟩ := W.pushout_exists a.dstMap (W.cat.comp (C.j2 f) t) hb
  refine ⟨Q,W.cat.comp i l,W.cat.comp t l,j,⟨?_,?_,?_⟩,W.cof_comp ht hl⟩
  · rw [← W.cat.assoc, h.1, W.cat.assoc]
  · rw [k.1, W.cat.assoc]
  · intro R u w v hu hv
    obtain ⟨b,bi,bt,bu⟩ := h.2 u w hu
    obtain ⟨d,dj,dl,du⟩ := k.2 v b (by rwa [W.cat.assoc, bt])
    refine ⟨d,by rw [W.cat.assoc,dl,bi],by rw [W.cat.assoc,dl,bt],dj,?_⟩
    intro e ei et ej
    apply du e ej
    exact bu _ (by rwa [← W.cat.assoc]) (by rwa [← W.cat.assoc])

abbrev X (n : ℕ) := Fin (n+1)
abbrev H (n m : ℕ) := { f : X n → X m // f 0 = 0 }
def ident (n : ℕ) : H n n := ⟨id,rfl⟩
def mul {n m l : ℕ} (f : H n m) (g : H m l) : H n l :=
  ⟨fun x => g.val (f.val x), by change g.val (f.val 0) = 0; rw [f.property,g.property]⟩
def z (n m : ℕ) : H n m := ⟨fun _ => 0,rfl⟩
abbrev D : SmallCat := ⟨ℕ,H,ident,@mul,fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

noncomputable def code (A : Type) [Finite A] (a : A) :
    Σ n : ℕ, {e : A ≃ X n // e a = 0} := by
  classical
  letI := Fintype.ofFinite A
  letI : Nonempty A := ⟨a⟩
  have h := Fintype.card_pos (α := A)
  let e := Fintype.equivFinOfCardEq (α := A) (show Fintype.card A = Fintype.card A - 1 + 1 by omega)
  exact ⟨_,⟨e.trans (Equiv.swap (e a) 0), Equiv.swap_apply_left _ _⟩⟩

theorem push {N A B : ℕ} (f : H N A) (g : H N B) :
    ∃ (P : ℕ) (i : H A P) (j : H B P), IsPushout D f g i j := by
  classical
  let r : X A ⊕ X B → X A ⊕ X B → Prop :=
    fun a b => ∃ x : X N, a = Sum.inl (f.val x) ∧ b = Sum.inr (g.val x)
  let q := Quot.mk r
  have rel (x : X N) : q (Sum.inl (f.val x)) = q (Sum.inr (g.val x)) :=
    Quot.sound ⟨x,rfl,rfl⟩
  have zero : q (Sum.inl 0) = q (Sum.inr 0) := by
    simpa only [f.property,g.property] using rel 0
  obtain ⟨P,e,he⟩ := code (Quot r) (q (Sum.inl 0))
  refine ⟨P,⟨fun x => e (q (Sum.inl x)),he⟩,⟨fun x => e (q (Sum.inr x)),by change e (q (Sum.inr 0)) = 0; rw [← zero,he]⟩,?_,?_⟩
  · exact Subtype.ext (funext fun x => congrArg e (rel x))
  · intro Q u v huv
    let d : Quot r → X Q := Quot.lift (Sum.elim u.val v.val) (by
      rintro _ _ ⟨x,rfl,rfl⟩
      exact congrFun (congrArg Subtype.val huv) x)
    have e0 : e.symm 0 = q (Sum.inl 0) := e.symm_apply_eq.mpr he.symm
    refine ⟨⟨fun x => d (e.symm x), by change d (e.symm 0) = 0; rw [e0]; exact u.property⟩,?_,?_,?_⟩
    · exact Subtype.ext (funext fun x => congrArg d (e.symm_apply_apply _))
    · exact Subtype.ext (funext fun x => congrArg d (e.symm_apply_apply _))
    · intro w hu hv
      apply Subtype.ext
      funext x
      obtain ⟨s,rfl⟩ := e.surjective x
      change w.val (e s) = d (e.symm (e s))
      rw [e.symm_apply_apply]
      refine Quot.inductionOn s ?_
      intro y
      cases y with
      | inl x => exact congrFun (congrArg Subtype.val hu) x
      | inr x => exact congrFun (congrArg Subtype.val hv) x

theorem x0 (x : X 0) : x = 0 :=
  Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.isLt))

abbrev W : WaldhausenCat where
  cat := D
  zero := 0
  toZero n := z n 0
  fromZero n := z 0 n
  toZero_unique _ := Subtype.ext (funext fun _ => x0 _)
  fromZero_unique f := Subtype.ext (funext fun x => (x0 x) ▸ f.property)
  Cof _ := True
  Weq _ := True
  cof_of_iso _ := trivial
  cof_comp _ _ := trivial
  cof_fromZero _ := trivial
  weq_of_iso _ := trivial
  weq_comp _ _ := trivial
  pushout_exists f g _ := by obtain ⟨P,i,j,h⟩ := push f g; exact ⟨P,i,j,h,trivial⟩
  gluing := by intros; trivial

noncomputable def pc (n m : ℕ) := code (X n × X m) (0,0)
noncomputable abbrev T (f : Arrow D) := (pc f.src f.dst).1
noncomputable def pack (f : Arrow D) : X f.src × X f.dst ≃ X (T f) :=
  (pc f.src f.dst).2.val
@[simp] theorem pack_zero (f : Arrow D) : pack f (0,0) = 0 := (pc f.src f.dst).2.property
@[simp] theorem unpack_zero (f : Arrow D) : (pack f).symm 0 = (0,0) :=
  (pack f).symm_apply_eq.mpr (pack_zero f).symm

noncomputable def tm {f g : Arrow D} (a : ArrowHom D f g) : H (T f) (T g) :=
  ⟨fun x => pack g (a.srcMap.val ((pack f).symm x).1, a.dstMap.val ((pack f).symm x).2),
    by simp [a.srcMap.property,a.dstMap.property]⟩
noncomputable def left (f : Arrow D) : H f.src (T f) :=
  ⟨fun x => pack f (x,f.mor.val x),by simp [f.mor.property]⟩
noncomputable def right (f : Arrow D) : H f.dst (T f) :=
  ⟨fun x => pack f (0,x),pack_zero f⟩
noncomputable def ret (f : Arrow D) : H (T f) f.dst :=
  ⟨fun x => ((pack f).symm x).2,by simp⟩

noncomputable abbrev C : CylinderData W where
  T := T
  TMap := tm
  TMap_id f := by
    apply Subtype.ext
    funext x
    exact (pack f).apply_symm_apply x
  TMap_comp a b := by
    apply Subtype.ext
    funext x
    simp [tm,D,mul]
  j1 := left
  j2 := right
  p := ret
  p_j1 f := by apply Subtype.ext; funext x; simp [D,mul,left,ret]
  p_j2 f := by apply Subtype.ext; funext x; simp [D,mul,right,ret,ident]
  j1_nat a := by
    apply Subtype.ext
    funext x
    have h := congrFun (congrArg Subtype.val a.comm) x
    simp [D,mul,left,tm] at h ⊢
    rw [h]
  j2_nat a := by
    apply Subtype.ext
    funext x
    simp [D,mul,right,tm,a.srcMap.property]
  p_nat a := by apply Subtype.ext; funext x; simp [D,mul,tm,ret]
  zero_iso n := by
    apply Subtype.ext
    funext x
    simp only [W,D,mul,ret,right,ident]
    rw [show (0, ((pack _).symm x).2) = (pack _).symm x from
      Prod.ext (x0 _).symm rfl, Equiv.apply_symm_apply]
    rfl

theorem poId {D : SmallCat} {A B : D.Obj} (b : D.Hom A B) :
    IsPushout D (D.id A) b b (D.id B) := by
  refine ⟨by rw [D.id_comp,D.comp_id],?_⟩
  intro Q u v h
  rw [D.id_comp] at h
  exact ⟨v,h.symm,D.id_comp _,fun w _ hw => (D.id_comp w).symm.trans hw⟩

theorem poId' {D : SmallCat} {A B : D.Obj} (b : D.Hom A B) :
    IsPushout D b (D.id A) (D.id B) b := by
  refine ⟨by rw [D.comp_id,D.id_comp],?_⟩
  intro Q u v h
  rw [D.id_comp] at h
  exact ⟨u,D.id_comp _,h,fun w hw _ => (D.id_comp w).symm.trans hw⟩

abbrev arr (n m : ℕ) : Arrow D := ⟨n,m,z n m⟩
abbrev ah {n m a b : ℕ} (f : H n a) (g : H m b) : ArrowHom D (arr n m) (arr a b) :=
  ⟨f,g,Subtype.ext (funext fun _ => g.property)⟩

noncomputable def test : H (T (arr 1 1)) 1 :=
  ⟨fun x => if (pack (arr 1 1)).symm x = ((1 : X 1),(1 : X 1)) then 1 else 0,by simp⟩
theorem test_ne : test ≠ z (T (arr 1 1)) 1 := by
  intro h
  have h' := congrFun (congrArg Subtype.val h) (pack (arr 1 1) ((1 : X 1),(1 : X 1)))
  simpa [test,z] using h'

theorem vanish {N : ℕ} {u : H N (T (arr 1 1))}
    (h : ∀ x, ((pack (arr 1 1)).symm (u.val x)).1 = (0 : X 1) ∨
      ((pack (arr 1 1)).symm (u.val x)).2 = (0 : X 1)) :
    mul u test = mul u (z (T (arr 1 1)) 1) := by
  apply Subtype.ext
  funext x
  change (if (pack (arr 1 1)).symm (u.val x) = ((1 : X 1),(1 : X 1)) then 1 else 0) = 0
  have hn : (pack (arr 1 1)).symm (u.val x) ≠ ((1 : X 1),(1 : X 1)) := by
    intro e
    have hx := h x
    rw [e] at hx
    exact (show ¬ ((1 : X 1) = 0 ∨ (1 : X 1) = 0) by decide) hx
  rw [if_neg hn]

theorem witness : IsWeibelCylinder W C ∧ ¬ IsGunnarCylinder W C ∧ ¬ IsWaldhausenCylinder W C := by
  refine ⟨⟨by intros; trivial,by intros; trivial,by intros; trivial,by intros; trivial,
    by intros; trivial⟩,?_,?_⟩
  · intro h
    let a := ah (z 0 1) (z 0 1)
    obtain ⟨Q,i,t,j,hq,_⟩ := relative (W := W) (C := C) a trivial trivial
    obtain ⟨k,ki,kt,kj,_⟩ := hq.2.2 _ _ _ (C.j1_nat a) (C.j2_nat a)
    obtain ⟨l,_,hl⟩ := h.2.2.2 a i t j k hq ki kt kj
    let zz := z (T (arr 1 1)) 1
    have e1 : mul (left (arr 1 1)) test = mul (left (arr 1 1)) zz :=
      vanish (fun x => Or.inr (by simp [left,arr,z]))
    have e2 : mul (tm a) test = mul (tm a) zz :=
      vanish (fun x => Or.inr (by simp [tm,a,ah,z]))
    have e3 : mul (right (arr 1 1)) test = mul (right (arr 1 1)) zz :=
      vanish (fun x => Or.inl (by simp [right]))
    obtain ⟨q,_,_,_,qu⟩ := hq.2.2 (W.cat.comp i (W.cat.comp k zz))
      (W.cat.comp t (W.cat.comp k zz)) (W.cat.comp j (W.cat.comp k zz))
      (by rw [← W.cat.assoc, ← W.cat.assoc, hq.1]; rfl)
      (by rw [← W.cat.assoc, ← W.cat.assoc, hq.2.1]; rfl)
    have eq : W.cat.comp k test = W.cat.comp k zz := by
      refine (qu (W.cat.comp k test) ?_ ?_ ?_).trans (qu (W.cat.comp k zz) rfl rfl rfl).symm
      · exact (congrArg (fun m => mul m test) ki).trans
          (e1.trans (congrArg (fun m => mul m zz) ki).symm)
      · exact (congrArg (fun m => mul m test) kt).trans
          (e2.trans (congrArg (fun m => mul m zz) kt).symm)
      · exact (congrArg (fun m => mul m test) kj).trans
          (e3.trans (congrArg (fun m => mul m zz) kj).symm)
    exact test_ne (by
      have e := congrArg (W.cat.comp l) eq
      rwa [← W.cat.assoc, ← W.cat.assoc, hl, W.cat.id_comp, W.cat.id_comp] at e)
  · intro h
    let a := ah (z 0 1) (ident 0)
    let b := ah (ident 0) (z 0 1)
    let c := ah (ident 1) (z 0 1)
    let d := ah (z 0 1) (ident 1)
    have hp := h.2.2.2.2.2 a b c d trivial trivial
      (poId' (D := D) (z 0 1)) (poId (D := D) (z 0 1))
    have hc : mul (tm c) test = mul (tm c) (z _ 1) := vanish (fun x => Or.inr (by simp [tm,c,ah,z]))
    have hd : mul (tm d) test = mul (tm d) (z _ 1) := vanish (fun x => Or.inl (by simp [tm,d,ah,z]))
    let zz := z (T (arr 1 1)) 1
    have e := congrArg (fun k => W.cat.comp k zz) hp.1
    change W.cat.comp (W.cat.comp (C.TMap a) (C.TMap c)) zz =
      W.cat.comp (W.cat.comp (C.TMap b) (C.TMap d)) zz at e
    rw [W.cat.assoc,W.cat.assoc] at e
    obtain ⟨q,_,_,qu⟩ := hp.2 _ _ e
    exact test_ne ((qu test hc hd).trans (qu (z _ 1) rfl rfl).symm)

end OMA.P_mo_162809

open OMA.P_mo_162809 in
theorem OMA.solution : type_of% @OMA.S_mo_162809.main := by
  refine ⟨?_,?_,⟨W,C,witness⟩⟩
  · intro W C h
    refine ⟨h.1,h.2.1,h.2.2.1,?_,?_⟩
    · intro f g a ha hb
      obtain ⟨Q,i,t,j,hq,ht⟩ := relative (C := C) a ha hb
      obtain ⟨k,ki,kt,kj,_⟩ := hq.2.2 _ _ _ (C.j1_nat a) (C.j2_nat a)
      rw [← kt]
      exact W.cof_comp ht (W.cof_of_iso (h.2.2.2 a i t j k hq ki kt kj))
    · intro f g a Q i t j k _ _ hq ki kt kj
      exact W.cof_of_iso (h.2.2.2 a i t j k hq ki kt kj)
  · intro W C h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
