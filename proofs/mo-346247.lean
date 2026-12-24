import OMAStatements.S_mo_346247
import Mathlib

-- Credit: @pankajarm

namespace OMA.X94W1

open OMA.S_mo_346247

theorem p5 : Nonempty (LaxEndoIso (embedCat terminalCat) idEndo) := by
  refine ⟨LaxEndoIso.mk ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact
    { vcomp := fun _ p => p.2
      vcomp_nat := fun _ _ => rfl
      hcomp := fun _ p => p.2
      hcomp_left := fun _ _ => rfl
      hcomp_right := fun _ _ => rfl
      hcomp_nat := fun _ _ => rfl
      hcomp_unit := fun _ _ => rfl
      hcomp_mul := fun _ _ _ _ _ => rfl }
  · exact
    { vcomp := fun _ x => ((), x)
      vcomp_nat := fun _ _ => rfl
      hcomp := fun _ s => (CatMor.id terminalCat (), s)
      hcomp_left := fun _ _ => rfl
      hcomp_right := fun _ _ => rfl
      hcomp_nat := fun _ _ => rfl
      hcomp_unit := fun _ _ => rfl
      hcomp_mul := fun _ _ _ _ _ => rfl }
  · intro X a; rfl
  · intro X b; rfl
  · intro X Y S e
    rcases e with ⟨⟨⟨⟩, ⟨⟩, ⟨⟩⟩, s⟩; rfl
  · intro X Y S e; rfl

theorem p6 (C D : SmallCat) :
    Nonempty (LaxEndoIso (embedCat (prodCat C D)) (compEndo (embedCat C) (embedCat D))) := by
  refine ⟨LaxEndoIso.mk ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact
    { vcomp := fun _ p => (p.1.1, (p.1.2, p.2))
      vcomp_nat := fun _ _ => rfl
      hcomp := fun _ p => (⟨p.1.dom.1, p.1.cod.1, p.1.hom.1⟩, (⟨p.1.dom.2, p.1.cod.2, p.1.hom.2⟩, p.2))
      hcomp_left := fun _ _ => rfl
      hcomp_right := fun _ _ => rfl
      hcomp_nat := fun _ _ => rfl
      hcomp_unit := fun _ _ => rfl
      hcomp_mul := by
        intro X Y Z T S e₂ e₁ he
        rcases e₂ with ⟨⟨y, z, g⟩, t⟩
        rcases e₁ with ⟨⟨x, y', f⟩, s⟩
        have h1 : y' = y := congrArg Prod.fst he
        cases h1
        rfl }
  · exact
    { vcomp := fun _ p => ((p.1, p.2.1), p.2.2)
      vcomp_nat := fun _ _ => rfl
      hcomp := fun _ p => (⟨(p.1.dom, p.2.1.dom), (p.1.cod, p.2.1.cod), (p.1.hom, p.2.1.hom)⟩, p.2.2)
      hcomp_left := fun _ _ => rfl
      hcomp_right := fun _ _ => rfl
      hcomp_nat := fun _ _ => rfl
      hcomp_unit := fun _ _ => rfl
      hcomp_mul := by
        intro X Y Z T S e₂ e₁ he
        rcases e₂ with ⟨⟨y, z, g⟩, ⟨⟨y2, z2, g2⟩, t⟩⟩
        rcases e₁ with ⟨⟨x, y', f⟩, ⟨⟨x2, y2', f2⟩, s⟩⟩
        have h1 : y' = y := congrArg Prod.fst he
        have h2 : y2' = y2 := congrArg (fun q => q.2.1) he
        cases h1; cases h2
        rfl }
  · intro X a; rfl
  · intro X b; rfl
  · intro X Y S e; rfl
  · intro X Y S e; rfl

theorem p7 : constFalseFunctor ≠ constTrueFunctor ∧
      Nonempty (LaxEndoMod (embedFunctor constFalseFunctor) (embedFunctor constTrueFunctor)) ∧
      IsEmpty (LaxEndoMod (embedFunctor constTrueFunctor) (embedFunctor constFalseFunctor)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun F : CatFunctor terminalCat arrowCat => F.obj ()) h
    exact Bool.false_ne_true this
  · refine ⟨LaxEndoMod.mk (fun _ p => (⟨false, true, ()⟩, p.2)) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) ?_⟩
    intro X Y S e
    rcases e with ⟨⟨⟨⟩, ⟨⟩, ⟨⟩⟩, s⟩
    rfl
  · refine ⟨fun μ => ?_⟩
    have hl := μ.mcomp_left Unit ((), ())
    have hr := μ.mcomp_right Unit ((), ())
    revert hl hr
    generalize μ.mcomp Unit ((), ()) = p
    rcases p with ⟨⟨a, b, h⟩, u⟩
    intro hl hr
    have ha : a = true := congrArg Prod.fst hl
    have hb : b = false := congrArg Prod.fst hr
    subst ha hb
    exact (h : Empty).elim

theorem p8 (C : SmallCat) : IsEmpty (LaxEndoIso (embedCat C) quadEndo) := by
  refine ⟨fun μ => ?_⟩
  have hsub : Subsingleton C.Obj := by
    refine ⟨fun c d => ?_⟩
    have h1 := μ.left_inv_v Unit (c, ())
    have h2 := μ.left_inv_v Unit (d, ())
    have : μ.toTrans.vcomp Unit (c, ()) = μ.toTrans.vcomp Unit (d, ()) :=
      Subsingleton.elim (α := Unit × Unit) _ _
    have h3 := congrArg (fun q => (μ.invTrans.vcomp Unit q).1) this
    simp only [h1, h2] at h3
    exact h3
  have hinj : Function.Injective (fun p : Bool × Bool => (μ.invTrans.vcomp Bool p).2) := by
    intro p q hpq
    have h3 : μ.invTrans.vcomp Bool p = μ.invTrans.vcomp Bool q :=
      Prod.ext (Subsingleton.elim _ _) hpq
    have := congrArg (μ.toTrans.vcomp Bool) h3
    rw [μ.right_inv_v Bool p, μ.right_inv_v Bool q] at this
    exact this
  have := Fintype.card_le_of_injective _ hinj
  simp at this


def castHom {D : SmallCat} : ∀ (m : CatMor D) {a b : D.Obj}, m.dom = a → m.cod = b → D.Hom a b
  | ⟨_, _, h⟩, _, _, rfl, rfl => h

theorem mk_castHom {D : SmallCat} (m : CatMor D) {a b : D.Obj} (ha : m.dom = a)
    (hb : m.cod = b) : (⟨a, b, castHom m ha hb⟩ : CatMor D) = m := by
  rcases m with ⟨x, y, h⟩
  dsimp only at ha hb
  subst ha hb
  rfl

theorem castHom_eq {D : SmallCat} (m : CatMor D) {a b : D.Obj} (ha : m.dom = a)
    (hb : m.cod = b) (f : D.Hom a b) (h : m = ⟨a, b, f⟩) : castHom m ha hb = f := by
  subst h
  rfl

theorem catMor_hom_eq {D : SmallCat} {a b : D.Obj} {f g : D.Hom a b}
    (h : (⟨a, b, f⟩ : CatMor D) = ⟨a, b, g⟩) : f = g := by
  cases h; rfl

theorem comp_mk {D : SmallCat} (m₂ m₁ : CatMor D) (h : m₁.cod = m₂.dom) {a b c : D.Obj}
    (g : D.Hom b c) (f : D.Hom a b) (h₂ : m₂ = ⟨b, c, g⟩) (h₁ : m₁ = ⟨a, b, f⟩) :
    CatMor.comp m₂ m₁ h = ⟨a, c, D.comp g f⟩ := by
  subst h₂ h₁
  rfl

theorem endoTrans_ext {E₁ E₂ : LaxSpanEndo} (τ σ : LaxEndoTrans E₁ E₂)
    (h1 : ∀ X a, τ.vcomp X a = σ.vcomp X a)
    (h2 : ∀ {X Y : Type} (S : Span X Y) e, τ.hcomp S e = σ.hcomp S e) : τ = σ := by
  rcases τ with ⟨v, _, hc, _⟩
  rcases σ with ⟨v', _, hc', _⟩
  dsimp only at h1 h2
  have e1 : v = v' := funext fun X => funext fun a => h1 X a
  have e2 : @hc = @hc' := by
    funext X Y S e
    exact h2 S e
  subst e1 e2
  rfl

section P3
variable {C D : SmallCat} (τ : LaxEndoTrans (embedCat C) (embedCat D))

def tFo (c : C.Obj) : D.Obj := (τ.vcomp Unit (c, ())).1

def tG (m : CatMor C) : CatMor D := (τ.hcomp (idSpan Unit) (m, ())).1

theorem t_hv {X : Type} (c : C.Obj) (x : X) : τ.vcomp X (c, x) = (tFo τ c, x) :=
  τ.vcomp_nat (fun _ : Unit => x) (c, ())

theorem t_hh {X Y : Type} (S : Span X Y) (m : CatMor C) (s : S.Apex) :
    τ.hcomp S (m, s) = (tG τ m, s) :=
  τ.hcomp_nat (⟨fun _ => s, fun _ => rfl, fun _ => rfl⟩ :
    SpanSquare (fun _ : Unit => S.left s) (fun _ : Unit => S.right s) (idSpan Unit) S) (m, ())

theorem tG_dom (m : CatMor C) : (tG τ m).dom = tFo τ m.dom :=
  congrArg Prod.fst (τ.hcomp_left (idSpan Unit) (m, ()))

theorem tG_cod (m : CatMor C) : (tG τ m).cod = tFo τ m.cod :=
  congrArg Prod.fst (τ.hcomp_right (idSpan Unit) (m, ()))

def tMap {x y : C.Obj} (f : C.Hom x y) : D.Hom (tFo τ x) (tFo τ y) :=
  castHom (tG τ ⟨x, y, f⟩) (tG_dom τ _) (tG_cod τ _)

theorem tG_eq {x y : C.Obj} (f : C.Hom x y) : tG τ ⟨x, y, f⟩ = ⟨tFo τ x, tFo τ y, tMap τ f⟩ :=
  (mk_castHom _ _ _).symm

def tFun : CatFunctor C D where
  obj := tFo τ
  map := tMap τ
  map_id c := by
    apply castHom_eq
    exact congrArg Prod.fst (τ.hcomp_unit Unit (c, ()))
  map_comp {x y z} g f := by
    apply castHom_eq
    have h := τ.hcomp_mul (idSpan Unit) (idSpan Unit) (⟨y, z, g⟩, ()) (⟨x, y, f⟩, ()) rfl
    have h' := congrArg Prod.fst h
    have h2 := t_hh τ (compSpan (idSpan Unit) (idSpan Unit)) ⟨x, z, C.comp g f⟩
      (⟨((), ()), rfl⟩ : (compSpan (idSpan Unit) (idSpan Unit)).Apex)
    exact (congrArg Prod.fst h2).symm.trans (h'.trans
      (comp_mk _ _ _ _ _ (tG_eq τ g) (tG_eq τ f)))

end P3

theorem p3 (C D : SmallCat) :
    ∃ e : CatFunctor C D ≃ LaxEndoTrans (embedCat C) (embedCat D),
        (∀ F, e F = embedFunctor F) ∧
        (∀ (E : SmallCat) (G : CatFunctor D E) (F : CatFunctor C D),
          embedFunctor (compCatFunctor G F) = compEndoTrans (embedFunctor G) (embedFunctor F)) := by
  refine ⟨⟨embedFunctor, tFun, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
  · intro F; rfl
  · intro τ
    apply endoTrans_ext
    · intro X a
      exact (t_hv τ a.1 a.2).symm
    · intro X Y S e
      refine Eq.trans ?_ (t_hh τ S e.1 e.2).symm
      exact congrArg (fun m => (m, e.2)) (tG_eq τ e.1.hom).symm


theorem endoMod_ext {E₁ E₂ : LaxSpanEndo} {τ₁ τ₂ : LaxEndoTrans E₁ E₂} (μ ν : LaxEndoMod τ₁ τ₂)
    (h : ∀ X a, μ.mcomp X a = ν.mcomp X a) : μ = ν := by
  rcases μ with ⟨m, _⟩
  rcases ν with ⟨m', _⟩
  dsimp only at h
  have e1 : m = m' := funext fun X => funext fun a => h X a
  subst e1
  rfl

theorem natTrans_ext {C D : SmallCat} {F G : CatFunctor C D} (θ η : NatTrans F G)
    (h : ∀ c, θ.app c = η.app c) : θ = η := by
  rcases θ with ⟨a, _⟩
  rcases η with ⟨a', _⟩
  dsimp only at h
  have e1 : a = a' := funext h
  subst e1
  rfl

section P4
variable {C D : SmallCat} {F G : CatFunctor C D} (μ : LaxEndoMod (embedFunctor F) (embedFunctor G))

theorem m_dom (c : C.Obj) : (μ.mcomp Unit (c, ())).1.dom = F.obj c :=
  congrArg Prod.fst (μ.mcomp_left Unit (c, ()))

theorem m_cod (c : C.Obj) : (μ.mcomp Unit (c, ())).1.cod = G.obj c :=
  congrArg Prod.fst (μ.mcomp_right Unit (c, ()))

def mApp (c : C.Obj) : D.Hom (F.obj c) (G.obj c) :=
  castHom (μ.mcomp Unit (c, ())).1 (m_dom μ c) (m_cod μ c)

theorem m_eq (c : C.Obj) : (μ.mcomp Unit (c, ())).1 = ⟨F.obj c, G.obj c, mApp μ c⟩ :=
  (mk_castHom _ _ _).symm

theorem m_hm {X : Type} (c : C.Obj) (x : X) : μ.mcomp X (c, x) = ((μ.mcomp Unit (c, ())).1, x) :=
  (μ.mcomp_vnat (fun _ : Unit => x) (c, ())).symm

def mNat : NatTrans F G where
  app := mApp μ
  naturality {x y} f := by
    have h := congrArg Prod.fst (μ.mcomp_hnat (idSpan Unit) (⟨x, y, f⟩, ()))
    have h1 := (comp_mk _ _ _ _ _ rfl (m_eq μ x)).symm.trans
      (h.trans (comp_mk _ _ _ _ _ (m_eq μ y) rfl))
    exact catMor_hom_eq h1

end P4

theorem p4 (C D : SmallCat) (F G : CatFunctor C D) :
    ∃ e : NatTrans F G ≃ LaxEndoMod (embedFunctor F) (embedFunctor G),
      ∀ θ, e θ = embedNatTrans θ := by
  refine ⟨⟨embedNatTrans, mNat, ?_, ?_⟩, fun _ => rfl⟩
  · intro θ; rfl
  · intro μ
    apply endoMod_ext
    intro X a
    refine Eq.trans ?_ (m_hm μ a.1 a.2).symm
    exact congrArg (fun m => (m, a.2)) (m_eq μ a.1).symm


theorem catFunctor_ext {C D : SmallCat} (F G : CatFunctor C D) (hobj : ∀ x, F.obj x = G.obj x)
    (hmap : ∀ (x y : C.Obj) (f : C.Hom x y),
      (⟨F.obj x, F.obj y, F.map f⟩ : CatMor D) = ⟨G.obj x, G.obj y, G.map f⟩) : F = G := by
  rcases F with ⟨o, m, _, _⟩
  rcases G with ⟨o', m', _, _⟩
  dsimp only at hobj hmap
  have e1 : o = o' := funext hobj
  subst e1
  have e2 : @m = @m' := by
    funext x y f
    exact catMor_hom_eq (hmap x y f)
  subst e2
  rfl

section P1
variable {D C : SmallCat} (F : CatFunctor D C)

theorem total_hom_ext {x y : (totalCat (displayFunctor F)).Obj}
    (f g : (totalCat (displayFunctor F)).Hom x y) (h : f.1.2.1 = g.1.2.1) : f = g := by
  rcases f with ⟨⟨u, ⟨m, hx, hy, hu⟩⟩, hl, hr⟩
  rcases g with ⟨⟨u', ⟨m', hx', hy', hu'⟩⟩, hl', hr'⟩
  dsimp only at h
  subst h hu hu'
  rfl

def p1To : CatFunctor (totalCat (displayFunctor F)) D where
  obj x := x.2.1
  map {x y} f := castHom f.1.2.1 (congrArg Subtype.val f.2.1) (congrArg Subtype.val f.2.2)
  map_id x := castHom_eq _ _ _ _ rfl
  map_comp {x y z} g f := by
    apply castHom_eq
    exact comp_mk _ _ _ _ _ (mk_castHom _ _ _).symm (mk_castHom _ _ _).symm

def p1Inv : CatFunctor D (totalCat (displayFunctor F)) where
  obj d := ⟨F.obj d, ⟨d, rfl⟩⟩
  map {d d'} h := ⟨⟨F.map h, ⟨⟨d, d', h⟩, rfl, rfl, rfl⟩⟩, rfl, rfl⟩
  map_id d := total_hom_ext F _ _ rfl
  map_comp g f := total_hom_ext F _ _ rfl

theorem p1_left_inv_obj (x : (totalCat (displayFunctor F)).Obj) :
    (p1Inv F).obj ((p1To F).obj x) = x := by
  rcases x with ⟨c, d, h⟩
  subst h
  rfl

def p1Iso : CatIsoOver C (totalProj (displayFunctor F)) F where
  toFun := p1To F
  invFun := p1Inv F
  left_inv_obj := p1_left_inv_obj F
  right_inv_obj _ := rfl
  left_inv_map {x x'} f := by
    rcases x with ⟨c, d, h⟩
    rcases x' with ⟨c', d', h'⟩
    subst h h'
    apply total_hom_ext
    exact mk_castHom _ _ _
  right_inv_map _ := rfl
  comm_to := by
    apply catFunctor_ext
    · intro x; exact x.2.2
    · intro x y f
      rcases x with ⟨c, d, h⟩
      rcases y with ⟨c', d', h'⟩
      subst h h'
      rcases f with ⟨⟨u, ⟨⟨a, b, mh⟩, hx, hy, hu⟩⟩, hl, hr⟩
      have ha : a = d := congrArg Subtype.val hl
      have hb : b = d' := congrArg Subtype.val hr
      subst ha hb hu
      rfl
  comm_inv := rfl

end P1

section P2
variable {C : SmallCat} (Φ : LaxSpanFunctor C)

def objTo (x : C.Obj) : (displayFunctor (totalProj Φ)).obj x → Φ.obj x
  | ⟨⟨_, a⟩, rfl⟩ => a

def objEq (x : C.Obj) : (displayFunctor (totalProj Φ)).obj x ≃ Φ.obj x where
  toFun := objTo Φ x
  invFun a := ⟨⟨x, a⟩, rfl⟩
  left_inv d := by
    rcases d with ⟨⟨c, a⟩, h⟩
    subst h
    rfl
  right_inv _ := rfl

theorem dm_ty {x y : C.Obj} (f : C.Hom x y) (m : DisplayMor (totalProj Φ) f) :
    (Φ.map m.1.hom.1.1).Apex = (Φ.map f).Apex := by
  rcases m with ⟨⟨⟨c1, a1⟩, ⟨c2, a2⟩, ⟨⟨u, e⟩, hl, hr⟩⟩, hx, hy, hu⟩
  dsimp only at hx hy
  cases hx; cases hy; cases hu
  rfl

def dmTo {x y : C.Obj} (f : C.Hom x y) (m : DisplayMor (totalProj Φ) f) : (Φ.map f).Apex :=
  cast (dm_ty Φ f m) m.1.hom.1.2

def canon' {x y : C.Obj} (f : C.Hom x y) (a1 : Φ.obj x) (a2 : Φ.obj y) (e : (Φ.map f).Apex)
    (hl : (Φ.map f).left e = a1) (hr : (Φ.map f).right e = a2) : DisplayMor (totalProj Φ) f :=
  ⟨⟨⟨x, a1⟩, ⟨y, a2⟩, ⟨⟨f, e⟩, hl, hr⟩⟩, rfl, rfl, rfl⟩

theorem dm_aux (c1 c2 : C.Obj) (a1 : Φ.obj c1) (a2 : Φ.obj c2) (u : C.Hom c1 c2)
    (e : (Φ.map u).Apex) (hl : (Φ.map u).left e = a1) (hr : (Φ.map u).right e = a2)
    {x y : C.Obj} (f : C.Hom x y) (P : DisplayMor (totalProj Φ) f → Prop)
    (h : ∀ a1 a2 e hl hr, P (canon' Φ f a1 a2 e hl hr))
    (m : DisplayMor (totalProj Φ) f)
    (hm1 : m.1 = (⟨⟨c1, a1⟩, ⟨c2, a2⟩, ⟨⟨u, e⟩, hl, hr⟩⟩ : CatMor (totalCat Φ))) : P m := by
  rcases m with ⟨m, hx, hy, hu⟩
  dsimp only at hm1
  subst hm1
  cases hx; cases hy; cases hu
  exact h a1 a2 e hl hr

theorem dm_ind {x y : C.Obj} (f : C.Hom x y) (P : DisplayMor (totalProj Φ) f → Prop)
    (h : ∀ a1 a2 e hl hr, P (canon' Φ f a1 a2 e hl hr)) (m : DisplayMor (totalProj Φ) f) : P m := by
  rcases m with ⟨⟨⟨c1, a1⟩, ⟨c2, a2⟩, ⟨⟨u, e⟩, hl, hr⟩⟩, hm⟩
  exact dm_aux Φ c1 c2 a1 a2 u e hl hr f P h _ rfl

theorem dm_rec {x y : C.Obj} {f : C.Hom x y} {P : DisplayMor (totalProj Φ) f → Prop}
    (h : ∀ a1 a2 e hl hr, P (canon' Φ f a1 a2 e hl hr)) (m : DisplayMor (totalProj Φ) f) : P m :=
  dm_ind Φ f P h m

def mapEq {x y : C.Obj} (f : C.Hom x y) :
    ((displayFunctor (totalProj Φ)).map f).Apex ≃ (Φ.map f).Apex where
  toFun := dmTo Φ f
  invFun e := canon' Φ f _ _ e rfl rfl
  left_inv m := by
    refine dm_ind Φ f (fun m => canon' Φ f _ _ (dmTo Φ f m) rfl rfl = m) ?_ m
    intro a1 a2 e hl hr
    subst hl hr
    rfl
  right_inv _ := rfl

def p2Iso : LaxSpanIso (displayFunctor (totalProj Φ)) Φ where
  objEquiv := objEq Φ
  mapEquiv := mapEq Φ
  left_comm {x y} f m := by
    refine dm_ind Φ f (fun m => (Φ.map f).left (dmTo Φ f m) =
      objTo Φ x (((displayFunctor (totalProj Φ)).map f).left m)) ?_ m
    intro a1 a2 e hl hr
    subst hl hr
    rfl
  right_comm {x y} f m := by
    refine dm_ind Φ f (fun m => (Φ.map f).right (dmTo Φ f m) =
      objTo Φ y (((displayFunctor (totalProj Φ)).map f).right m)) ?_ m
    intro a1 a2 e hl hr
    subst hl hr
    rfl
  unit_comm x a := by
    rcases a with ⟨⟨c, a⟩, h⟩
    subst h
    rfl
  mul_comm {x y z} g f e₂ e₁ h := by
    induction e₂ using dm_rec with
    | h b1 b2 d2 hl2 hr2 =>
    induction e₁ using dm_rec with
    | h a1 a2 d1 hl1 hr1 =>
    have h' : a2 = b1 := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
    subst h' hl1 hr1 hr2
    rfl

end P2

theorem sol346247 : type_of% @OMA.S_mo_346247.main :=
  ⟨fun _ _ F => ⟨p1Iso F⟩, fun _ Φ => ⟨p2Iso Φ⟩, p3, p4, p5, p6, p7, p8⟩

end OMA.X94W1

theorem OMA.solution : type_of% @OMA.S_mo_346247.main := OMA.X94W1.sol346247
