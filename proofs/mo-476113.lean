import OMAStatements.S_mo_476113
import Mathlib.Data.Quot

open OMA.S_mo_476113

namespace Germs

variable {C : Cat} {F : FiberFunctor C} {R : RingData}
  (S : EtaleFiberSite C F) (M : ModPresheaf C R)

def g {X : C.Obj} (x : F.obj X) (t : M.obj X) : Stalk (F := F) M :=
  Quot.mk _ ⟨X, x, t⟩

theorem restrict {X Y : C.Obj} (p : C.Hom X Y) (x : F.obj X) (t : M.obj Y) :
    g M x ((M.res p).toFun t) = g M (F.map p x) t :=
  Quot.sound ⟨X, x, C.id X, p, F.map_id X x, rfl, M.res_id X _⟩

include S in
theorem equiv : Equivalence (StalkRel (F := F) M) := by
  constructor
  · intro a
    exact ⟨a.Y, a.y, C.id _, C.id _, F.map_id _ _, F.map_id _ _, rfl⟩
  · rintro a b ⟨Z,z,p,q,h,k,e⟩
    exact ⟨Z,z,q,p,k,h,e.symm⟩
  · rintro a b c ⟨Z,z,p,q,h,k,e⟩ ⟨T,t,u,v,l,m,d⟩
    obtain ⟨W,w,i,j,hi,hj,E⟩ := S.pullback q u z t (k.trans l.symm)
    refine ⟨W,w,C.comp i p,C.comp j v,?_,?_,?_⟩
    · rw [F.map_comp, hi, h]
    · rw [F.map_comp, hj, m]
    · rw [M.res_comp, M.res_comp, e, ← d, ← M.res_comp, E, M.res_comp]

def raw (a b : GermRep (F := F) M) :=
  g M (S.prodPt a.y b.y) ((M.mod _).add ((M.res S.fst).toFun a.t)
    ((M.res S.snd).toFun b.t))

theorem joint (a b : GermRep (F := F) M) {Z : C.Obj} (z : F.obj Z)
    (p : C.Hom Z a.Y) (q : C.Hom Z b.Y) (h : F.map p z = a.y)
    (k : F.map q z = b.y) :
    raw S M a b = g M z ((M.mod Z).add ((M.res p).toFun a.t) ((M.res q).toFun b.t)) := by
  have E : F.map (S.pair p q) z = S.prodPt a.y b.y := by
    apply S.prodPt_uniq
    · rw [← F.map_comp, S.pair_fst, h]
    · rw [← F.map_comp, S.pair_snd, k]
  unfold raw
  rw [← E, ← restrict, ModHom.map_add, ← M.res_comp, ← M.res_comp,
    S.pair_fst, S.pair_snd]

theorem respect {a b c d : GermRep (F := F) M}
    (h : StalkRel M a c) (k : StalkRel M b d) : raw S M a b = raw S M c d := by
  obtain ⟨Z,z,p,q,hp,hq,e⟩ := h
  obtain ⟨T,t,u,v,hu,hv,f⟩ := k
  let w := S.prodPt z t
  rw [joint S M a b w (C.comp S.fst p) (C.comp S.snd u)
        (by rw [F.map_comp, S.prodPt_fst, hp]) (by rw [F.map_comp, S.prodPt_snd, hu]),
      joint S M c d w (C.comp S.fst q) (C.comp S.snd v)
        (by rw [F.map_comp, S.prodPt_fst, hq]) (by rw [F.map_comp, S.prodPt_snd, hv])]
  simp only [M.res_comp, e, f]

def plus : Stalk (F := F) M → Stalk (F := F) M → Stalk (F := F) M :=
  Quot.lift₂ (raw S M)
    (fun a _ _ h => respect S M ((equiv S M).refl a) h)
    (fun _ _ b h => respect S M h ((equiv S M).refl b))

theorem plus_g {X : C.Obj} (x : F.obj X) (t u : M.obj X) :
    plus S M (g M x t) (g M x u) = g M x ((M.mod X).add t u) := by
  exact (joint S M ⟨X,x,t⟩ ⟨X,x,u⟩ x (C.id X) (C.id X)
    (F.map_id X x) (F.map_id X x)).trans (by simp only [M.res_id])

def nil : Stalk (F := F) M := g M S.basePt (M.mod _).zero

theorem nil_g {X : C.Obj} (x : F.obj X) : nil S M = g M x (M.mod X).zero := by
  apply Quot.sound
  refine ⟨_, S.prodPt S.basePt x, S.fst, S.snd, S.prodPt_fst _ _, S.prodPt_snd _ _, ?_⟩
  exact (M.res S.fst).map_zero.trans (M.res S.snd).map_zero.symm

include S in
theorem two (P : Stalk (F := F) M → Stalk (F := F) M → Prop)
    (h : ∀ X (x : F.obj X) (t u : M.obj X), P (g M x t) (g M x u)) :
    ∀ a b, P a b := by
  intro a b
  induction a using Quot.ind with
  | _ a =>
    induction b using Quot.ind with
    | _ b =>
      have H := h _ (S.prodPt a.y b.y) ((M.res S.fst).toFun a.t) ((M.res S.snd).toFun b.t)
      rw [restrict, restrict, S.prodPt_fst, S.prodPt_snd] at H
      exact H

include S in
theorem three (P : Stalk (F := F) M → Stalk (F := F) M → Stalk (F := F) M → Prop)
    (h : ∀ X (x : F.obj X) (t u v : M.obj X), P (g M x t) (g M x u) (g M x v)) :
    ∀ a b c, P a b c := by
  apply two S M
  intro X x t u c
  induction c using Quot.ind with
  | _ b =>
    have H := h _ (S.prodPt x b.y) ((M.res S.fst).toFun t)
      ((M.res S.fst).toFun u) ((M.res S.snd).toFun b.t)
    rw [restrict, restrict, restrict, S.prodPt_fst, S.prodPt_snd] at H
    exact H

theorem mapNeg {A B : Type} {L : ModStruct R A} {K : ModStruct R B}
    (f : ModHom L K) (x : A) : f.toFun (L.neg x) = K.neg (f.toFun x) := by
  calc
    _ = K.add K.zero (f.toFun (L.neg x)) := (K.zero_add _).symm
    _ = _ := by
      rw [← K.neg_add (f.toFun x), K.add_assoc, K.add_comm (f.toFun x),
        ← f.map_add, L.neg_add, f.map_zero, K.add_comm, K.zero_add]

def unary (op : ∀ X, M.obj X → M.obj X)
    (h : ∀ {X Y} (p : C.Hom X Y) t, (M.res p).toFun (op Y t) = op X ((M.res p).toFun t)) :
    Stalk (F := F) M → Stalk (F := F) M := by
  refine Quot.lift (fun a => g M a.y (op _ a.t)) ?_
  rintro a b ⟨Z,z,p,q,hp,hq,e⟩
  apply Quot.sound
  exact ⟨Z,z,p,q,hp,hq,(h p _).trans ((congrArg (op Z) e).trans (h q _).symm)⟩

def scale (r : R.Carrier) : Stalk (F := F) M → Stalk (F := F) M :=
  unary M (fun X => (M.mod X).smul r) (fun p => (M.res p).map_smul r)

theorem scale_g {X : C.Obj} (r : R.Carrier) (x : F.obj X) (t : M.obj X) :
    scale M r (g M x t) = g M x ((M.mod X).smul r t) := rfl

theorem oneG (P : Stalk (F := F) M → Prop)
    (h : ∀ X (x : F.obj X) (t : M.obj X), P (g M x t)) : ∀ a, P a :=
  fun a => Quot.ind (fun b => h b.Y b.y b.t) a

def moduleS : ModStruct R (Stalk (F := F) M) where
  zero := nil S M
  add := plus S M
  neg := unary M (fun X => (M.mod X).neg) (fun p => mapNeg (M.res p))
  smul := scale M
  add_assoc := by
    apply three S M
    intro X x t u v
    rw [plus_g, plus_g, plus_g, plus_g, (M.mod X).add_assoc]
  add_comm := by
    apply two S M
    intro X x t u
    rw [plus_g, plus_g, (M.mod X).add_comm]
  zero_add := by
    apply oneG M
    intro X x t
    rw [nil_g S M x, plus_g, (M.mod X).zero_add]
  neg_add := by
    apply oneG M
    intro X x t
    change plus S M (g M x ((M.mod X).neg t)) (g M x t) = nil S M
    rw [plus_g, (M.mod X).neg_add, nil_g S M x]
  one_smul := by
    apply oneG M
    intro X x t
    rw [scale_g, (M.mod X).one_smul]
  mul_smul := by
    intro r s
    apply oneG M
    intro X x t
    rw [scale_g, scale_g, scale_g, (M.mod X).mul_smul]
  smul_add := by
    intro r
    apply two S M
    intro X x t u
    rw [plus_g, scale_g, scale_g, scale_g, plus_g, (M.mod X).smul_add]
  add_smul := by
    intro r s
    apply oneG M
    intro X x t
    rw [scale_g, scale_g, scale_g, plus_g, (M.mod X).add_smul]
  zero_smul := by
    apply oneG M
    intro X x t
    rw [scale_g, (M.mod X).zero_smul, nil_g S M x]

variable {M} {N : ModPresheaf C R}

def push (σ : Pi1 F) (φ : ModPresheafHom M N) :
    Stalk (F := F) M → Stalk (F := F) N := by
  refine Quot.lift (fun a => g N (σ.app _ a.y) ((φ.app _).toFun a.t)) ?_
  rintro a b ⟨Z,z,p,q,hp,hq,e⟩
  apply Quot.sound
  refine ⟨Z,σ.app Z z,p,q,?_,?_,?_⟩
  · rw [σ.naturality, hp]
  · rw [σ.naturality, hq]
  · exact (φ.naturality p _).trans
      ((congrArg (φ.app Z).toFun e).trans (φ.naturality q _).symm)

theorem push_g (σ : Pi1 F) (φ : ModPresheafHom M N) {X : C.Obj}
    (x : F.obj X) (t : M.obj X) :
    push σ φ (g M x t) = g N (σ.app X x) ((φ.app X).toFun t) := rfl

def linear (σ : Pi1 F) (φ : ModPresheafHom M N) :
    ModHom (moduleS S M) (moduleS S N) where
  toFun := push σ φ
  map_zero := by
    change push σ φ (g M S.basePt (M.mod _).zero) = nil S N
    rw [push_g, ModHom.map_zero, nil_g S N (σ.app _ S.basePt)]
  map_add := by
    change ∀ a b, push σ φ (plus S M a b) = plus S N (push σ φ a) (push σ φ b)
    apply two S M
    intro X x t u
    rw [plus_g, push_g, push_g, push_g, plus_g, ModHom.map_add]
  map_smul := by
    intro r
    change ∀ a, push σ φ (scale M r a) = scale N r (push σ φ a)
    apply oneG M
    intro X x t
    rw [scale_g, push_g, push_g, scale_g, ModHom.map_smul]

def ident (M : ModPresheaf C R) : ModPresheafHom M M where
  app _ := ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  naturality _ _ := rfl

def ev (F : FiberFunctor C) (X : C.Obj) : RepStalk F X → F.obj X := by
  refine Quot.lift (fun a => F.map a.f a.y) ?_
  rintro a b ⟨Z,z,p,q,h,k,e⟩
  rw [← h, ← k, ← F.map_comp, ← F.map_comp, e]

def sectionG (F : FiberFunctor C) (X : C.Obj) (x : F.obj X) : RepStalk F X :=
  Quot.mk _ ⟨X,x,C.id X⟩

theorem back (F : FiberFunctor C) (X : C.Obj) (a : RepGerm F X) :
    sectionG F X (F.map a.f a.y) = Quot.mk _ a := by
  apply Quot.sound
  exact ⟨a.Y,a.y,a.f,C.id _,rfl,F.map_id _ _,(C.comp_id a.f).trans (C.id_comp a.f).symm⟩

end Germs

open Germs

theorem OMA.solution : type_of% @OMA.S_mo_476113.main := by
  intro C F S R
  constructor
  · refine ⟨moduleS S, fun M σ => linear S σ (ident M), equiv S, ?_, ?_, ?_, ?_, ?_⟩
    · intros
      rfl
    · intro M
      apply oneG M
      intros
      rfl
    · intro M σ τ
      apply oneG M
      intros
      rfl
    · intro M σ
      apply oneG M
      intro X x t
      change g M (σ.inv X (σ.app X x)) t = g M x t ∧
        g M (σ.app X (σ.inv X x)) t = g M x t
      rw [σ.inv_app, σ.app_inv]
      exact ⟨rfl,rfl⟩
    · intro M N φ
      refine ⟨linear S (pi1Id F) φ, fun _ => rfl, ?_⟩
      intro σ
      apply oneG M
      intros
      rfl
  · intro X
    refine ⟨ev F X, sectionG F X, fun σ q => sectionG F X (σ.app X (ev F X q)),
      fun _ => rfl, F.map_id X, ?_, ?_, ?_⟩
    · intro q
      induction q using Quot.ind with
      | _ a => exact back F X a
    · intro σ a
      change sectionG F X (σ.app X (F.map a.f a.y)) = _
      rw [← σ.naturality]
      exact back F X ⟨a.Y,σ.app a.Y a.y,a.f⟩
    · intro σ q
      exact F.map_id X _
