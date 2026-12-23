import OMAStatements.S_mo_104127
import Mathlib

-- Problem: mo-104127
-- Upstream: https://mathoverflow.net/questions/104127
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_104127
open OMA.S_mo_104127
variable {X Y B : Type} {H : GrpStruct X} {Q : GrpStruct Y} {A : AbGrpStruct B}

abbrev ag (A : AbGrpStruct B) : AddCommGroup B where
  add := A.mul
  zero := A.one
  neg := A.inv
  add_assoc := A.mul_assoc
  zero_add := A.one_mul
  add_zero a := (A.mul_comm _ _).trans (A.one_mul a)
  add_comm := A.mul_comm
  neg_add_cancel := A.inv_mul_cancel
  nsmul := @nsmulRec B ⟨A.one⟩ ⟨A.mul⟩
  zsmul := @zsmulRec B ⟨A.one⟩ ⟨A.mul⟩ ⟨A.inv⟩ (@nsmulRec B ⟨A.one⟩ ⟨A.mul⟩)

lemma ops (A : AbGrpStruct B) :
    let _inst := ag A
    A.mul = (· + ·) ∧ A.inv = Neg.neg ∧ A.one = 0 := by
  exact ⟨rfl,rfl,rfl⟩

lemma ext3 {a b : NormCocycle3 Q A} (h : ∀ x y z, a.f x y z = b.f x y z) : a = b := by
  cases a
  cases b
  congr
  exact funext fun x => funext fun y => funext (h x y)

def prod (a b : NormCocycle3 Q A) : NormCocycle3 Q A where
  f x y z := A.mul (a.f x y z) (b.f x y z)
  norm1 := by simp [a.norm1,b.norm1,A.one_mul]
  norm2 := by simp [a.norm2,b.norm2,A.one_mul]
  norm3 := by simp [a.norm3,b.norm3,A.one_mul]
  cocycle x y z w := by
    let _inst := ag A
    have h := a.cocycle x y z w
    have k := b.cocycle x y z w
    simp only [(ops A).1] at h k ⊢
    have t := congrArg₂ (· + ·) h k
    refine Eq.trans ?_ (t.trans ?_) <;> abel

def unit3 (Q : GrpStruct Y) (A : AbGrpStruct B) : NormCocycle3 Q A where
  f _ _ _ := A.one
  norm1 _ _ := rfl
  norm2 _ _ := rfl
  norm3 _ _ := rfl
  cocycle := by simp [A.one_mul]

def rev3 (a : NormCocycle3 Q A) : NormCocycle3 Q A := by
  let _inst := ag A
  refine ⟨fun x y z => -a.f x y z, ?_, ?_, ?_, ?_⟩
  · simp [a.norm1,(ops A).2.2]
  · simp [a.norm2,(ops A).2.2]
  · simp [a.norm3,(ops A).2.2]
  intro x y z w
  have h := congrArg Neg.neg (a.cocycle x y z w)
  simpa only [(ops A).1, neg_add] using h

lemma compat (a b c : NormCocycle3 Q A) (h : H3Rel Q A b c) :
    H3Rel Q A (prod a b) (prod a c) := by
  let _inst := ag A
  obtain ⟨e,he⟩ := h
  refine ⟨e, fun x y z => ?_⟩
  rw [← he]
  simp only [prod,(ops A).1,(ops A).2.1]
  abel

lemma comm3 (a b : NormCocycle3 Q A) : prod a b = prod b a :=
  ext3 fun _ _ _ => A.mul_comm _ _

def group3 (Q : GrpStruct Y) (A : AbGrpStruct B) : AbGrpStruct (H3 Q A) where
  mul := Quot.map₂ prod compat (by
    intro a b c h
    rw [comm3 a, comm3 b]
    exact compat c a b h)
  one := Quot.mk _ (unit3 Q A)
  inv := Quot.map rev3 (by
    rintro a b ⟨e,he⟩
    let _inst := ag A
    refine ⟨⟨fun x y => -e.g x y, by simp [e.norm1,(ops A).2.2],
      by simp [e.norm2,(ops A).2.2]⟩, fun x y z => ?_⟩
    have h := congrArg Neg.neg (he x y z)
    simpa only [rev3,coboundary3,(ops A).1,(ops A).2.1,neg_add] using h)
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact congrArg (Quot.mk _) (show prod (prod a b) c = prod a (prod b c) from
      ext3 fun _ _ _ => A.mul_assoc _ _ _)
  one_mul := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk _) (show prod (unit3 Q A) a = a from
      ext3 fun _ _ _ => A.one_mul _)
  mul_comm := by
    rintro ⟨a⟩ ⟨b⟩
    exact congrArg (Quot.mk _) (comm3 a b)
  inv_mul_cancel := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk _) (show prod (rev3 a) a = unit3 Q A from
      ext3 fun _ _ _ => A.inv_mul_cancel _)

lemma idmap (p : GrpHom H Q) : p.toFun H.one = Q.one := by
  have h := p.map_mul H.one H.one
  rw [H.one_mul] at h
  have k := congrArg (Q.mul (Q.inv (p.toFun H.one))) h
  rw [← Q.mul_assoc, Q.inv_mul_cancel, Q.one_mul] at k
  exact k.symm

def restrict3 (p : GrpHom H Q) (a : NormCocycle3 Q A) : NormCocycle3 H A where
  f x y z := a.f (p.toFun x) (p.toFun y) (p.toFun z)
  norm1 := by simp [idmap,a.norm1]
  norm2 := by simp [idmap,a.norm2]
  norm3 := by simp [idmap,a.norm3]
  cocycle := by intros; simp only [p.map_mul]; apply a.cocycle

def pull (A : AbGrpStruct B) (p : GrpHom H Q) : AbHom (group3 Q A) (group3 H A) where
  toFun := Quot.map (restrict3 p) (by
    rintro a b ⟨e,he⟩
    refine ⟨⟨fun x y => e.g (p.toFun x) (p.toFun y), by simp [idmap,e.norm1],
      by simp [idmap,e.norm2]⟩, fun x y z => ?_⟩
    simp only [restrict3,he,coboundary3,p.map_mul])
  map_mul := by rintro ⟨a⟩ ⟨b⟩; rfl

lemma conjugate (p q : GrpHom H Q) (g : Y)
    (hg : ∀ x, q.toFun x = Q.mul (Q.mul g (p.toFun x)) (Q.inv g))
    (a : NormCocycle3 Q A) : H3Rel H A (restrict3 p a) (restrict3 q a) := by
  let _inst := ag A
  have move (x : X) : Q.mul (q.toFun x) g = Q.mul g (p.toFun x) := by
    rw [hg, Q.mul_assoc _ (Q.inv g), Q.inv_mul_cancel,Q.mul_one]
  refine ⟨⟨fun x y => a.f g (p.toFun x) (p.toFun y) + -a.f (q.toFun x) g (p.toFun y) +
    a.f (q.toFun x) (q.toFun y) g, ?_, ?_⟩, ?_⟩
  · simp [idmap,a.norm1,a.norm2,(ops A).2.2]
  · simp [idmap,a.norm2,a.norm3,(ops A).2.2]
  intro x y z
  have h₁ := a.cocycle g (p.toFun x) (p.toFun y) (p.toFun z)
  have h₂ := a.cocycle (q.toFun x) g (p.toFun y) (p.toFun z)
  have h₃ := a.cocycle (q.toFun x) (q.toFun y) g (p.toFun z)
  have h₄ := a.cocycle (q.toFun x) (q.toFun y) (q.toFun z) g
  simp only [restrict3,coboundary3,p.map_mul,q.map_mul,(ops A).1,(ops A).2.1]
  simp only [move,(ops A).1] at h₁ h₂ h₃ h₄
  have t := congrArg₂ (· + ·) (congrArg₂ (· - ·) h₁ h₂) (congrArg₂ (· - ·) h₃ h₄)
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr t)
  abel

def tors (A : AbGrpStruct B) : AbGrpStruct (TwoTorsion A) where
  mul x y := ⟨A.mul x.val y.val, by
    have h := congrArg₂ A.mul x.property y.property
    rw [A.one_mul] at h
    let _inst := ag A
    simp only [(ops A).1] at h ⊢
    exact (add_add_add_comm _ _ _ _).trans h⟩
  one := ⟨A.one,A.one_mul _⟩
  inv := id
  mul_assoc _ _ _ := Subtype.ext (A.mul_assoc _ _ _)
  one_mul _ := Subtype.ext (A.one_mul _)
  mul_comm _ _ := Subtype.ext (A.mul_comm _ _)
  inv_mul_cancel x := Subtype.ext x.property

def value (a : NormCocycle3 z2Grp A) : TwoTorsion A :=
  ⟨a.f true true true, by
    have h := a.cocycle true true true true
    change A.mul (A.mul _ (a.f true z2Grp.one true)) _ =
      A.mul (a.f true true z2Grp.one) (a.f z2Grp.one true true) at h
    rw [a.norm2,a.norm3,a.norm1,A.one_mul,A.mul_comm _ A.one,A.one_mul] at h
    exact h⟩

def eval3 (A : AbGrpStruct B) : AbHom (group3 z2Grp A) (tors A) where
  toFun := Quot.lift value (by
    rintro a b ⟨e,he⟩
    have h := he true true true
    unfold coboundary3 at h
    rw [show z2Grp.mul true true = z2Grp.one from rfl,e.norm1,e.norm2] at h
    let _inst := ag A
    simp only [(ops A).1,(ops A).2.1,(ops A).2.2,neg_zero,add_zero,zero_add,
      add_neg_cancel] at h
    exact Subtype.ext (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h)))
  map_mul := by rintro ⟨a⟩ ⟨b⟩; rfl

def build (b : TwoTorsion A) : NormCocycle3 z2Grp A where
  f x y z := if x && y && z then b.val else A.one
  norm1 _ _ := rfl
  norm2 := by simp [z2Grp]
  norm3 := by simp [z2Grp]
  cocycle := by
    have right (x : B) : A.mul x A.one = x := (A.mul_comm _ _).trans (A.one_mul _)
    intro x y z w
    cases x <;> cases y <;> cases z <;> cases w <;>
      simp [z2Grp,A.one_mul,right,b.property]

def back (A : AbGrpStruct B) : AbHom (tors A) (group3 z2Grp A) where
  toFun b := Quot.mk _ (build b)
  map_mul x y := by
    change Quot.mk (H3Rel z2Grp A) (build ((tors A).mul x y)) = Quot.mk _ (prod (build x) (build y))
    apply congrArg (Quot.mk _)
    apply ext3
    intro i j k
    cases i <;> cases j <;> cases k <;> simp [build,prod,tors,A.one_mul]

lemma recover (c : H3 z2Grp A) : (back A).toFun ((eval3 A).toFun c) = c := by
  obtain ⟨a⟩ := c
  change Quot.mk _ (build (value a)) = Quot.mk _ a
  apply congrArg (Quot.mk _)
  apply ext3
  intro i j k
  cases i
  · exact (a.norm1 j k).symm
  cases j
  · exact (a.norm2 true k).symm
  cases k
  · exact (a.norm3 true true).symm
  rfl

end OMA.Aux_mo_104127

open OMA.S_mo_104127 OMA.Aux_mo_104127

theorem OMA.solution : type_of% @OMA.S_mo_104127.main := by
  constructor
  · intro X Y B H Q A
    refine ⟨group3 Q A, group3 H A, pull A, ?_, ?_, ?_, ?_⟩
    · exact fun a b => ⟨prod a b, fun _ _ _ => rfl, rfl⟩
    · exact fun a b => ⟨prod a b, fun _ _ _ => rfl, rfl⟩
    · exact fun p a => ⟨restrict3 p a, fun _ _ _ => rfl, rfl⟩
    · rintro p q g hg ⟨a⟩
      exact Quot.sound (conjugate p q g hg a)
  · intro B A
    refine ⟨group3 z2Grp A,tors A,eval3 A,back A,fun _ _ => rfl,rfl,
      fun _ => rfl,recover,fun _ => rfl,?_⟩
    intro z hz hzz hall
    let u : TwoTorsion A := (tors A).one
    let v : TwoTorsion A := ⟨z,hzz⟩
    refine ⟨(back A).toFun u,(back A).toFun v,?_,?_⟩
    · intro h
      exact hz (congrArg (fun c => ((eval3 A).toFun c).val) h.symm)
    · intro c
      have h : (eval3 A).toFun c = u ∨ (eval3 A).toFun c = v :=
        (hall _ ((eval3 A).toFun c).property).imp Subtype.ext Subtype.ext
      exact h.imp (fun e => (recover c).symm.trans (congrArg (back A).toFun e))
        (fun e => (recover c).symm.trans (congrArg (back A).toFun e))
