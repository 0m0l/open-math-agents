import OMAStatements.S_mo_356444

namespace DerivedHelper
open OMA.S_mo_356444
variable {C D E : Cat}

abbrev Witness {X Y : D.Obj} (f : D.Hom X Y) := OMA.S_mo_356444.Inv f

def mapped (G : Functor C D) {X Y : C.Obj} {f : C.Hom X Y}
    (i : Witness f) : Witness (G.map f) where
  inv := G.map i.inv
  hom_inv := by rw [← G.map_comp, i.hom_inv, G.map_id]
  inv_hom := by rw [← G.map_comp, i.inv_hom, G.map_id]

def pairInv {X Y Z : D.Obj} {f : D.Hom X Y} {g : D.Hom Y Z}
    (i : Witness f) (j : Witness g) : Witness (D.comp f g) where
  inv := D.comp j.inv i.inv
  hom_inv := by rw [D.assoc, ← D.assoc g, j.hom_inv, D.id_comp, i.hom_inv]
  inv_hom := by rw [D.assoc, ← D.assoc i.inv, i.inv_hom, D.id_comp, j.inv_hom]

theorem cancelL {X Y Z : D.Obj} {f : D.Hom X Y} (i : Witness f)
    {g h : D.Hom Y Z} (e : D.comp f g = D.comp f h) : g = h := by
  have t := congrArg (fun k => D.comp i.inv k) e
  simpa only [← D.assoc, i.inv_hom, D.id_comp] using t

theorem cancelR {X Y Z : D.Obj} {f : D.Hom Y Z} (i : Witness f)
    {g h : D.Hom X Y} (e : D.comp g f = D.comp h f) : g = h := by
  have t := congrArg (fun k => D.comp k i.inv) e
  simpa only [D.assoc, i.hom_inv, D.comp_id] using t

variable {F G H : Functor C D}

def vert (a : NatTrans F G) (b : NatTrans G H) : NatTrans F H where
  app X := D.comp (a.app X) (b.app X)
  naturality f := by
    rw [← D.assoc, a.naturality, D.assoc, b.naturality, D.assoc]

def identity (F : Functor C D) : NatTrans F F where
  app X := D.id (F.obj X)
  naturality f := by rw [D.comp_id, D.id_comp]

def reverseT (a : NatTrans F G) (i : ∀ X, Witness (a.app X)) : NatTrans G F where
  app X := (i X).inv
  naturality {X Y} f := by
    apply cancelL (i X)
    rw [← D.assoc, ← a.naturality, D.assoc, (i Y).hom_inv, D.comp_id,
      ← D.assoc, (i X).hom_inv, D.id_comp]

def pre (K : Functor E C) (a : NatTrans F G) :
    NatTrans (compFunctor K F) (compFunctor K G) where
  app X := a.app (K.obj X)
  naturality f := a.naturality (K.map f)

def post (a : NatTrans F G) (K : Functor D E) :
    NatTrans (compFunctor F K) (compFunctor G K) where
  app X := K.map (a.app X)
  naturality f := by
    change E.comp (K.map (F.map f)) _ = E.comp _ (K.map (G.map f))
    rw [← K.map_comp, ← K.map_comp, a.naturality]

def flipIso (e : NatIso F G) : NatIso G F :=
  ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

def joinIso (e : NatIso F G) (d : NatIso G H) : NatIso F H where
  hom := vert e.hom d.hom
  inv := vert d.inv e.inv
  hom_inv X := by
    simp only [vert, D.assoc, ← D.assoc (d.hom.app X) (d.inv.app X),
      d.hom_inv, D.id_comp, e.hom_inv]
  inv_hom X := by
    simp only [vert, D.assoc, ← D.assoc (e.inv.app X) (e.hom.app X),
      e.inv_hom, D.id_comp, d.inv_hom]

def preIso (K : Functor E C) (e : NatIso F G) :
    NatIso (compFunctor K F) (compFunctor K G) :=
  ⟨pre K e.hom, pre K e.inv, fun X => e.hom_inv (K.obj X), fun X => e.inv_hom (K.obj X)⟩

variable {W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop} {L : Localization C W}

def stepInv (d : RightDeformation C W F) (K : Functor L.Ho D) (X : C.Obj) :
    Witness ((compFunctor L.loc K).map (d.r.app X)) :=
  mapped K (L.inverts _ (d.r_weak X))

theorem criterion (d : RightDeformation C W F) (P : Functor L.Ho D)
    (a : NatTrans F (compFunctor L.loc P))
    (i : ∀ X, d.A X → Witness (a.app X)) : IsRightDerived L F P a := by
  intro Q b
  let U := compFunctor L.loc P
  let V := compFunctor L.loc Q
  let j := fun X => i (d.R.obj X) (d.R_acyclic X)
  constructor
  · let t : NatTrans U V := vert (post d.r U)
      (vert (reverseT (pre d.R a) j)
        (vert (pre d.R b) (reverseT (post d.r V) (stepInv d Q))))
    refine ⟨L.liftNat t, fun X => ?_⟩
    rw [L.liftNat_app]
    change D.comp (a.app X) (D.comp (U.map (d.r.app X))
      (D.comp (j X).inv (D.comp (b.app (d.R.obj X)) (stepInv d Q X).inv))) = _
    have ha : D.comp (F.map (d.r.app X)) (a.app (d.R.obj X)) =
        D.comp (a.app X) (U.map (d.r.app X)) := a.naturality _
    have hb : D.comp (F.map (d.r.app X)) (b.app (d.R.obj X)) =
        D.comp (b.app X) (V.map (d.r.app X)) := b.naturality _
    rw [← D.assoc, ← ha, D.assoc, ← D.assoc (a.app (d.R.obj X)),
      (j X).hom_inv, D.id_comp, ← D.assoc, hb, D.assoc]
    have hv : D.comp (V.map (d.r.app X)) (stepInv d Q X).inv = _ :=
      (stepInv d Q X).hom_inv
    rw [hv, D.comp_id]
  · intro p q hp hq
    apply L.liftNat_unique
    intro X
    have e := cancelL (j X) ((hp (d.R.obj X)).trans (hq (d.R.obj X)).symm)
    apply cancelR (stepInv d Q X)
    change D.comp (p.app (L.loc.obj X)) (Q.map (L.loc.map (d.r.app X))) =
      D.comp (q.app (L.loc.obj X)) (Q.map (L.loc.map (d.r.app X)))
    rw [← p.naturality, ← q.naturality]
    exact congrArg (fun k => D.comp (P.map (L.loc.map (d.r.app X))) k) e

theorem existence (L : Localization C W) (d : RightDeformation C W F) :
    ∃ (P : Functor L.Ho D) (a : NatTrans F (compFunctor L.loc P)),
      IsRightDerived L F P a ∧ Nonempty (NatIso (compFunctor L.loc P) (compFunctor d.R F)) := by
  obtain ⟨P, e⟩ := L.descend (compFunctor d.R F) (fun {X Y} w hw =>
    d.F_inverts_A (d.R_acyclic X) (d.R_acyclic Y) _ (d.R_preserves_W w hw))
  let a : NatTrans F (compFunctor L.loc P) := vert (post d.r F) e.inv
  refine ⟨P, a, criterion d P a ?_, ⟨e⟩⟩
  intro X hx
  exact pairInv (d.F_inverts_A hx (d.R_acyclic X) _ (d.r_weak X))
    (show Witness (e.inv.app X) from ⟨e.hom.app X, e.inv_hom X, e.hom_inv X⟩)

theorem uniqueIso {P Q : Functor L.Ho D}
    {a : NatTrans F (compFunctor L.loc P)} {b : NatTrans F (compFunctor L.loc Q)}
    (ha : IsRightDerived L F P a) (hb : IsRightDerived L F Q b) :
    ∃ e : NatIso P Q, ∀ X, D.comp (a.app X) (e.hom.app (L.loc.obj X)) = b.app X := by
  obtain ⟨p, hp⟩ := (ha Q b).1
  obtain ⟨q, hq⟩ := (hb P a).1
  refine ⟨⟨p, q, ?_, ?_⟩, hp⟩
  · apply (ha P a).2 (vert p q) (identity P)
    · intro X
      simp only [vert, ← D.assoc, hp, hq]
    · intro X
      exact D.comp_id _
  · apply (hb Q b).2 (vert q p) (identity Q)
    · intro X
      simp only [vert, ← D.assoc, hq, hp]
    · intro X
      exact D.comp_id _

end DerivedHelper

open DerivedHelper

theorem OMA.solution : type_of% @OMA.S_mo_356444.main := by
  intro C D W L F
  refine ⟨existence L, ?_, ?_, ?_⟩
  · intro P Q a b ha hb
    exact uniqueIso ha hb
  · intro d P a Q b ha i
    exact uniqueIso ha (criterion d Q b i)
  · intro d₁ d₂
    obtain ⟨P, a, ha, ⟨e⟩⟩ := existence L d₁
    obtain ⟨Q, b, hb, ⟨f⟩⟩ := existence L d₂
    obtain ⟨g, _⟩ := uniqueIso ha hb
    exact ⟨joinIso (flipIso e) (joinIso (preIso L.loc g) f)⟩
