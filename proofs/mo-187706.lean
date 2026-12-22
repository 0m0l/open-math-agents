import OMAStatements.S_mo_187706
import Mathlib

-- Problem: mo-187706
-- Upstream: https://mathoverflow.net/questions/187706
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_187706
namespace OMA.Aux_mo_187706

variable {C D : SmallCat}

structure Universal (L : CatFunctor C D) where
  obj : D.Obj → C.Obj
  eps : (y : D.Obj) → D.Hom (L.obj (obj y)) y
  fac : {x : C.Obj} → {y : D.Obj} → D.Hom (L.obj x) y → C.Hom x (obj y)
  spec : ∀ {x y} (f : D.Hom (L.obj x) y), D.comp (eps y) (L.map (fac f)) = f
  cancel : ∀ {x y} (u v : C.Hom x (obj y)),
    D.comp (eps y) (L.map u) = D.comp (eps y) (L.map v) → u = v

variable {L : CatFunctor C D} (U : Universal L)

def right : CatFunctor D C where
  obj := U.obj
  map := fun {x _} f => U.fac (D.comp f (U.eps x))
  map_id := by
    intro x
    apply U.cancel
    rw [U.spec, L.map_id, D.id_comp, D.comp_id]
  map_comp := by
    intro x y z g f
    apply U.cancel
    rw [U.spec, L.map_comp, ← D.comp_assoc, U.spec, D.comp_assoc, D.comp_assoc, U.spec]

def adj : CatAdjunction L (right U) where
  unit := {
    app := fun x => U.fac (D.id (L.obj x))
    nat := by
      intro x y f
      change C.comp (U.fac (D.comp (L.map f) (U.eps (L.obj x)))) (U.fac (D.id (L.obj x))) =
        C.comp (U.fac (D.id (L.obj y))) f
      apply U.cancel
      rw [L.map_comp, L.map_comp, ← D.comp_assoc, U.spec, D.comp_assoc,
        U.spec, ← D.comp_assoc (U.eps (L.obj y)), U.spec, D.id_comp, D.comp_id] }
  counit := {
    app := U.eps
    nat := fun f => (U.spec (D.comp f _)).symm }
  left_triangle := fun x => U.spec (D.id (L.obj x))
  right_triangle := by
    intro y
    change C.comp (U.fac (D.comp (U.eps y) (U.eps _))) (U.fac (D.id (L.obj (U.obj y)))) = C.id (U.obj y)
    apply U.cancel
    rw [L.map_comp, ← D.comp_assoc, U.spec, D.comp_assoc, U.spec, L.map_id,
      D.comp_id]

theorem iso {F G : CatFunctor D C} (h : IsGroupoid C) (t : NatTrans F G) :
    Nonempty (NatIso F G) := by
  let i := fun x => Classical.choose (h (t.app x))
  have hi : ∀ x, C.comp (i x) (t.app x) = C.id (F.obj x) := fun x =>
    (Classical.choose_spec (h (t.app x))).1
  have hj : ∀ x, C.comp (t.app x) (i x) = C.id (G.obj x) := fun x =>
    (Classical.choose_spec (h (t.app x))).2
  refine ⟨t, ⟨i, ?_⟩, hj, hi⟩
  intro x y f
  calc
    _ = C.comp (C.comp (i y) (t.app y)) (C.comp (F.map f) (i x)) := by
      rw [hi, C.id_comp]
    _ = _ := by
      rw [C.comp_assoc, ← C.comp_assoc (t.app y), ← t.nat, C.comp_assoc (G.map f),
        hj, C.comp_id]

theorem eqcomp (S : SmallCat) {a b c : S.Obj} (e : b = c) (d : a = b) :
    S.comp (eqToHom S e) (eqToHom S d) = eqToHom S (d.trans e) := by
  cases d
  cases e
  exact S.id_comp _

variable {X S : SmallCat} (r : RightFib X S) (s : S.Obj)

theorem fe {p : CatFunctor X S} {s : S.Obj} {a b : FiberObj p s}
    {f g : FiberHom p s a b} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem group : IsGroupoid (FiberCat r.proj s) := by
  intro a b f
  have hc : S.comp (r.proj.map f.hom) (eqToHom S (b.over.trans a.over.symm)) =
      r.proj.map (X.id b.obj) := by
    rw [f.over_eq, eqcomp, r.proj.map_id]
    rfl
  let g : FiberHom r.proj s b a :=
    ⟨r.cartHom _ _ _ hc, r.cartMap _ _ _ hc⟩
  have hg : X.comp f.hom g.hom = X.id b.obj := r.cartComp _ _ _ hc
  refine ⟨g, fe ?_, fe hg⟩
  change X.comp g.hom f.hom = X.id a.obj
  apply r.cartUniq f.hom
  · rw [← X.comp_assoc, hg, X.id_comp, X.comp_id]
  · rw [r.proj.map_comp, g.over_eq, f.over_eq, eqcomp, r.proj.map_id]
    rfl

def pull (y : StObj r.proj s) : FiberObj r.proj s :=
  ⟨r.liftObj y.obj s y.mor, r.liftOver y.obj s y.mor⟩

def arrow (y : StObj r.proj s) :
    StHom r.proj s ((fiberIncl r.proj s).obj (pull r s y)) y :=
  ⟨r.liftHom y.obj s y.mor, r.liftMap y.obj s y.mor⟩

theorem compat {a : FiberObj r.proj s} {y : StObj r.proj s}
    (f : StHom r.proj s ((fiberIncl r.proj s).obj a) y) :
    S.comp (r.proj.map (arrow r s y).hom)
      (eqToHom S (a.over.trans (pull r s y).over.symm)) = r.proj.map f.hom := by
  have ha : S.comp (r.proj.map (arrow r s y).hom)
      (eqToHom S (pull r s y).over.symm) = y.mor := (arrow r s y).comm
  have hf : S.comp (r.proj.map f.hom) (eqToHom S a.over.symm) = y.mor := f.comm
  have h := congrArg (fun u => S.comp u (eqToHom S a.over)) (ha.trans hf.symm)
  erw [S.comp_assoc, S.comp_assoc, eqcomp, eqcomp] at h
  exact h.trans (S.comp_id _)

def universal : Universal (fiberIncl r.proj s) where
  obj := pull r s
  eps := arrow r s
  fac := fun f => ⟨r.cartHom _ _ _ (compat r s f), r.cartMap _ _ _ (compat r s f)⟩
  spec := by
    intro a y f
    have ext : ∀ u v : StHom r.proj s ((fiberIncl r.proj s).obj a) y,
        u.hom = v.hom → u = v := by
      intro u v e
      cases u
      cases v
      cases e
      rfl
    apply ext
    exact r.cartComp _ _ _ (compat r s f)
  cancel := by
    intro a y u v e
    apply fe
    apply r.cartUniq (arrow r s y).hom
    · exact congrArg (fun w : StHom r.proj s ((fiberIncl r.proj s).obj a) y => w.hom) e
    · exact u.over_eq.trans v.over_eq.symm

theorem funextCat {F G : CatFunctor C D} (h : ∀ x, F.obj x = G.obj x)
    (k : ∀ {x y} (f : C.Hom x y), HEq (F.map f) (G.map f)) : F = G := by
  cases F with
  | mk A m _ _ =>
    cases G with
    | mk B n _ _ =>
      have e : A = B := funext h
      cases e
      have d : @m = @n := by
        funext x y f
        exact eq_of_heq (k f)
      cases d
      rfl

theorem stHeq {p : CatFunctor X S} {s : S.Obj} {x y : X.Obj}
    {a b : S.Hom s (p.obj x)} {c d : S.Hom s (p.obj y)}
    (e : a = b) (h : c = d) (u : X.Hom x y)
    (i : S.comp (p.map u) a = c) (j : S.comp (p.map u) b = d) :
    HEq (StHom.mk (p := p) (s := s) (a := ⟨x,a⟩) (b := ⟨y,c⟩) u i)
      (StHom.mk (p := p) (s := s) (a := ⟨x,b⟩) (b := ⟨y,d⟩) u j) := by
  cases e
  cases h
  rfl

def elements (P : Presheaf S) : RightFib (UnStCat P) S where
  proj := unstProj P
  liftObj := fun x t g => ⟨t, P.map g x.elem⟩
  liftOver := fun _ _ _ => rfl
  liftHom := fun _ _ g => ⟨g, rfl⟩
  liftMap := fun _ _ g => S.comp_id g
  cartHom := fun {x y z} u v h e => ⟨h, by
    change S.comp u.baseHom h = v.baseHom at e
    change P.map h y.elem = z.elem
    erw [← u.pres, ← P.map_comp, e, v.pres]⟩
  cartComp := by
    intro x y z u v h e
    cases v
    change S.comp u.baseHom h = _ at e
    cases e
    rfl
  cartMap := fun _ _ _ _ => rfl
  cartUniq := by
    intro x y z u v w _ e
    change v.baseHom = w.baseHom at e
    cases v
    cases w
    cases e
    rfl

def indiscrete (A : Type) : SmallCat where
  Obj := A
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

def parity : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun g f => g ^^ f
  id_comp := by intro x y f; cases f <;> rfl
  comp_id := by intro x y f; cases f <;> rfl
  comp_assoc := by intro w x y z h g f; cases h <;> cases g <;> cases f <;> rfl

def constant (A : SmallCat) {B : Type} (b : B) : CatFunctor A (indiscrete B) where
  obj := fun _ => b
  map := fun _ => ()
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def exampleFib : RightFib parity (indiscrete Unit) where
  proj := constant parity ()
  liftObj := fun _ _ _ => ()
  liftOver := fun _ _ _ => rfl
  liftHom := fun _ _ _ => false
  liftMap := fun _ _ _ => rfl
  cartHom := fun u v _ _ => (u : Bool) ^^ (v : Bool)
  cartComp := by intro x y z u v h e; cases u <;> cases v <;> rfl
  cartMap := fun _ _ _ _ => rfl
  cartUniq := by
    intro x y z u v w e _
    cases u <;> cases v <;> cases w <;> first | rfl | cases e

end OMA.Aux_mo_187706
open OMA.Aux_mo_187706

theorem OMA.solution : type_of% @OMA.S_mo_187706.main := by
  refine ⟨fun _ _ => group, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro X S p s
    apply funextCat
    · intro a
      exact congrArg (fun m => StObj.mk (p := p) (s := s) a.obj m) (S.comp_id a.mor)
    · intro a b f
      exact stHeq (p := p) (x := a.obj) (y := b.obj) (S.comp_id a.mor)
        (S.comp_id b.mor) f.hom ((stPullback p (S.id s)).map f).comm f.comm
  · intro X S p a b c f g
    apply funextCat
    · intro z
      exact congrArg (fun m => StObj.mk (p := p) (s := a) z.obj m)
        (S.comp_assoc z.mor g f).symm
    · intro x y u
      exact stHeq (p := p) (x := x.obj) (y := y.obj) (S.comp_assoc x.mor g f).symm
        (S.comp_assoc y.mor g f).symm u.hom ((stPullback p (S.comp g f)).map u).comm
        ((stPullback p f).map ((stPullback p g).map u)).comm
  · intro X S r s
    let U := universal r s
    refine ⟨right U, ⟨adj U⟩, iso (group r s) (adj U).unit, ?_, ?_⟩
    · intro c
      induction c using Quot.ind with
      | _ x => exact (Quot.sound ⟨(adj U).unit.app x⟩).symm
    · intro d
      induction d using Quot.ind with
      | _ y => exact Quot.sound ⟨(adj U).counit.app y⟩
  · intro S P
    refine ⟨elements P, rfl, fun s => ⟨fun a => ⟨⟨s,a⟩,rfl⟩,
      fun b => P.map (eqToHom S b.over.symm) b.obj.elem, P.map_id s, ?_⟩⟩
    rintro ⟨⟨t,a⟩,h⟩
    change t = s at h
    subst s
    change FiberObj.mk (p := unstProj P) (s := t) ⟨t,P.map (S.id t) a⟩ rfl = _
    rw [P.map_id]
  · exact ⟨parity, indiscrete Unit, exampleFib, (), (), (), (), (), rfl, rfl,
      false, true, Bool.false_ne_true, rfl, rfl⟩
  · refine ⟨parity, indiscrete Bool, constant parity false, true, ?_, ⟨⟨(),()⟩⟩⟩
    exact fun a => Bool.false_ne_true a.over
