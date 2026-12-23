import OMAStatements.S_mo_445166

open OMA.S_mo_445166

namespace OMA.P_mo_445166

universe u

/-! ### Generic helpers -/

theorem hom_ext {C : SmallCat.{u}} {F G : Psh C} {α β : PshHom F G}
    (h : ∀ X x, α.app X x = β.app X x) : α = β := by
  cases α with
  | mk a na =>
    cases β with
    | mk b nb =>
      have hab : a = b := funext fun X => funext fun x => h X x
      subst hab
      rfl

theorem app_eq {C : SmallCat.{u}} {F G : Psh C} {α β : PshHom F G} (h : α = β)
    (X : C.Obj) (x : F.obj X) : α.app X x = β.app X x := by
  (erw [h] <;> try rfl)

theorem qind {α : Type u} {r : α → α → Prop} (P : Quot r → Prop)
    (h : ∀ a, P (Quot.mk r a)) : ∀ q, P q := Quot.ind h

def qlift2 {α β γ : Type u} {r : α → α → Prop} {s : β → β → Prop} (f : α → β → γ)
    (hr : ∀ a b₁ b₂, s b₁ b₂ → f a b₁ = f a b₂) (hs : ∀ a₁ a₂ b, r a₁ a₂ → f a₁ b = f a₂ b)
    (q₁ : Quot r) (q₂ : Quot s) : γ :=
  Quot.lift (fun a => Quot.lift (f a) (hr a) q₂) (fun a₁ a₂ h => by
    revert q₂
    exact qind _ fun b => hs a₁ a₂ b h) q₁

def mkIso {C : SmallCat.{u}} {F G : Psh C} (f : PshHom F G) (g : PshHom G F)
    (h1 : ∀ X x, g.app X (f.app X x) = x) (h2 : ∀ X x, f.app X (g.app X x) = x) :
    PshIso F G where
  toHom := f
  invHom := g
  left_inv := hom_ext (fun X x => h1 X x)
  right_inv := hom_ext (fun X x => h2 X x)

theorem iso_left {C : SmallCat.{u}} {F G : Psh C} (i : PshIso F G) (X : C.Obj) (x : F.obj X) :
    i.invHom.app X (i.toHom.app X x) = x := app_eq i.left_inv X x

theorem iso_right {C : SmallCat.{u}} {F G : Psh C} (i : PshIso F G) (X : C.Obj) (x : G.obj X) :
    i.toHom.app X (i.invHom.app X x) = x := app_eq i.right_inv X x

def isoTrans {C : SmallCat.{u}} {F G H : Psh C} (i : PshIso F G) (j : PshIso G H) : PshIso F H :=
  mkIso (PshHom.comp j.toHom i.toHom) (PshHom.comp i.invHom j.invHom)
    (fun X x => by
      show i.invHom.app X (j.invHom.app X (j.toHom.app X (i.toHom.app X x))) = x
      (erw [iso_left j, iso_left i] <;> try rfl))
    (fun X x => by
      show j.toHom.app X (i.toHom.app X (i.invHom.app X (j.invHom.app X x))) = x
      (erw [iso_right i, iso_right j] <;> try rfl))

def isoSymm {C : SmallCat.{u}} {F G : Psh C} (i : PshIso F G) : PshIso G F :=
  mkIso i.invHom i.toHom (iso_right i) (iso_left i)

def mkNatIso {C D : SmallCat.{u}} {Φ Ψ : PshFunctor C D} (e : ∀ F, PshIso (Φ.obj F) (Ψ.obj F))
    (h : ∀ {F G : Psh C} (α : PshHom F G) (X : D.Obj) (x : (Φ.obj F).obj X),
      (e G).toHom.app X ((Φ.map α).app X x) = (Ψ.map α).app X ((e F).toHom.app X x)) :
    PshNatIso Φ Ψ :=
  ⟨e, fun α => hom_ext (h α)⟩

/-! ### Left Kan extension helpers -/

abbrev lmk {C D : SmallCat.{u}} (f : CatFunctor C D) (F : Psh C) {d : D.Obj} (c : C.Obj)
    (h : D.Hom d (f.obj c)) (x : F.obj c) : ((pshLan f).obj F).obj d :=
  Quot.mk (LanRel f F d) ⟨c, (h, x)⟩

theorem lmk_step {C D : SmallCat.{u}} (f : CatFunctor C D) (F : Psh C) {d : D.Obj}
    {c₁ c₂ : C.Obj} (u : C.Hom c₁ c₂) (h : D.Hom d (f.obj c₁)) (x : F.obj c₂) :
    lmk f F c₁ h (F.map u x) = lmk f F c₂ (D.comp (f.map u) h) x :=
  Quot.sound (LanRel.step u h x)

/-! ### Part 1: adjunctions -/

def lanAdj {C D : SmallCat.{u}} (f : CatFunctor C D) :
    PshAdjunction (pshLan f) (pshPullback f) where
  homEquivTo {F G} α :=
    { app := fun c x => α.app (f.obj c) (lmk f F c (D.id (f.obj c)) x)
      naturality := fun {c₁ c₂} u x => by
        show α.app (f.obj c₁) (lmk f F c₁ (D.id (f.obj c₁)) (F.map u x)) =
          G.map (f.map u) (α.app (f.obj c₂) (lmk f F c₂ (D.id (f.obj c₂)) x))
        (erw [← α.naturality, lmk_step] <;> try rfl)
        show α.app (f.obj c₁) (lmk f F c₂ (D.comp (f.map u) (D.id (f.obj c₁))) x) =
          α.app (f.obj c₁) (lmk f F c₂ (D.comp (D.id (f.obj c₂)) (f.map u)) x)
        (erw [D.comp_id, D.id_comp] <;> try rfl) }
  homEquivInv {F G} β :=
    { app := fun d => Quot.lift (fun (r : LanRaw f F d) => G.map r.2.1 (β.app r.1 r.2.2)) (by
        intro r₁ r₂ hab
        cases hab with
        | step u h x =>
          show G.map h (β.app _ (F.map u x)) = G.map (D.comp (f.map u) h) (β.app _ x)
          exact (congrArg (G.map h) (β.naturality u x)).trans (G.map_comp _ _ _).symm)
      naturality := fun {d₁ d₂} w => qind _ fun r => by
        show G.map (D.comp r.2.1 w) (β.app r.1 r.2.2) = G.map w (G.map r.2.1 (β.app r.1 r.2.2))
        (erw [G.map_comp] <;> try rfl) }
  left_inv {F G} α := hom_ext fun d => qind _ fun r => by
    obtain ⟨c, h, x⟩ := r
    show G.map h (α.app (f.obj c) (lmk f F c (D.id (f.obj c)) x)) = α.app d (lmk f F c h x)
    (erw [← α.naturality] <;> try rfl)
    show α.app d (lmk f F c (D.comp (D.id (f.obj c)) h) x) = _
    (erw [D.id_comp] <;> try rfl)
  right_inv {F G} β := hom_ext fun c x => by
    show G.map (D.id (f.obj c)) (β.app c x) = β.app c x
    (erw [G.map_id] <;> try rfl)
  naturality_left {F₁ F₂ G} u α := hom_ext fun c x => rfl
  naturality_right {F G₁ G₂} v α := hom_ext fun c x => rfl

def ranAdj {C D : SmallCat.{u}} (f : CatFunctor C D) :
    PshAdjunction (pshPullback f) (pshRan f) where
  homEquivTo {G F} α :=
    { app := fun d y =>
        { app := fun c h => α.app c (G.map h y)
          naturality := fun {c₁ c₂} u h => by
            show α.app c₁ (G.map (D.comp h (f.map u)) y) = F.map u (α.app c₂ (G.map h y))
            (erw [G.map_comp] <;> try rfl)
            exact α.naturality u (G.map h y) }
      naturality := fun {d₁ d₂} w y => hom_ext fun c h => by
        show α.app c (G.map h (G.map w y)) = α.app c (G.map (D.comp w h) y)
        (erw [G.map_comp] <;> try rfl) }
  homEquivInv {G F} β :=
    { app := fun c y => (β.app (f.obj c) y).app c (D.id (f.obj c))
      naturality := fun {c₁ c₂} u y => by
        show (β.app (f.obj c₁) (G.map (f.map u) y)).app c₁ (D.id (f.obj c₁)) =
          F.map u ((β.app (f.obj c₂) y).app c₂ (D.id (f.obj c₂)))
        (erw [← (β.app (f.obj c₂) y).naturality u (D.id (f.obj c₂))] <;> try rfl)
        refine (app_eq (β.naturality (f.map u) y) c₁ (D.id (f.obj c₁))).trans ?_
        show (β.app (f.obj c₂) y).app c₁ (D.comp (f.map u) (D.id (f.obj c₁))) =
          (β.app (f.obj c₂) y).app c₁ (D.comp (D.id (f.obj c₂)) (f.map u))
        (erw [D.comp_id, D.id_comp] <;> try rfl) }
  left_inv {G F} α := hom_ext fun c y => by
    show α.app c (G.map (D.id (f.obj c)) y) = α.app c y
    (erw [G.map_id] <;> try rfl)
  right_inv {G F} β := hom_ext fun d y => hom_ext fun c h => by
    refine (app_eq (β.naturality h y) c (D.id (f.obj c))).trans ?_
    show (β.app d y).app c (D.comp h (D.id (f.obj c))) = _
    (erw [D.comp_id] <;> try rfl)
  naturality_left {G₁ G₂ F} u α := hom_ext fun d y => hom_ext fun c h => by
    show α.app c (u.app (f.obj c) (G₁.map h y)) = α.app c (G₂.map h (u.app d y))
    (erw [u.naturality] <;> try rfl)
  naturality_right {G F₁ F₂} v α := hom_ext fun d y => hom_ext fun c h => rfl

/-! ### Part 1: functoriality -/

def lanIdIso {C : SmallCat.{u}} (F : Psh C) : PshIso ((pshLan (CatFunctor.id C)).obj F) F :=
  mkIso
    { app := fun d => Quot.lift (fun (r : LanRaw (CatFunctor.id C) F d) => F.map r.2.1 r.2.2) (by
        intro r₁ r₂ hab
        cases hab with
        | step u h x =>
          show F.map h (F.map u x) = F.map (C.comp u h) x
          (erw [F.map_comp] <;> try rfl))
      naturality := fun {d₁ d₂} w => qind _ fun r => by
        show F.map (C.comp r.2.1 w) r.2.2 = F.map w (F.map r.2.1 r.2.2)
        (erw [F.map_comp] <;> try rfl) }
    { app := fun d x => lmk (CatFunctor.id C) F d (C.id d) x
      naturality := fun {d₁ d₂} w x => by
        show lmk (CatFunctor.id C) F d₁ (C.id d₁) (F.map w x) =
          lmk (CatFunctor.id C) F d₂ (C.comp (C.id d₂) w) x
        (erw [lmk_step, C.id_comp] <;> try rfl)
        show lmk (CatFunctor.id C) F d₂ (C.comp w (C.id d₁)) x = _
        (erw [C.comp_id] <;> try rfl) }
    (fun d => qind _ fun r => by
      obtain ⟨c, h, x⟩ := r
      show lmk (CatFunctor.id C) F d (C.id d) (F.map h x) = lmk (CatFunctor.id C) F c h x
      (erw [lmk_step] <;> try rfl)
      show lmk (CatFunctor.id C) F c (C.comp h (C.id d)) x = _
      (erw [C.comp_id] <;> try rfl))
    (fun d x => F.map_id d x)

def lanIdNat (C : SmallCat.{u}) : PshNatIso (pshLan (CatFunctor.id C)) (PshFunctor.id C) :=
  mkNatIso (fun F => lanIdIso F) (fun α X => qind _ fun r => (α.naturality r.2.1 r.2.2).symm)

def ranIdIso {C : SmallCat.{u}} (F : Psh C) : PshIso ((pshRan (CatFunctor.id C)).obj F) F :=
  mkIso
    { app := fun d η => η.app d (C.id d)
      naturality := fun {d₁ d₂} w η => by
        show η.app d₁ (C.comp w (C.id d₁)) = F.map w (η.app d₂ (C.id d₂))
        (erw [← η.naturality] <;> try rfl)
        show _ = η.app d₁ (C.comp (C.id d₂) w)
        (erw [C.comp_id, C.id_comp] <;> try rfl) }
    { app := fun d x =>
        { app := fun c h => F.map h x
          naturality := fun u h => by
            show F.map (C.comp h u) x = F.map u (F.map h x)
            (erw [F.map_comp] <;> try rfl) }
      naturality := fun w x => hom_ext fun c h => by
        show F.map h (F.map w x) = F.map (C.comp w h) x
        (erw [F.map_comp] <;> try rfl) }
    (fun d η => hom_ext fun c h => by
      show F.map h (η.app d (C.id d)) = η.app c h
      (erw [← η.naturality] <;> try rfl)
      show η.app c (C.comp (C.id d) h) = _
      (erw [C.id_comp] <;> try rfl))
    (fun d x => F.map_id d x)

def ranIdNat (C : SmallCat.{u}) : PshNatIso (pshRan (CatFunctor.id C)) (PshFunctor.id C) :=
  mkNatIso (fun F => ranIdIso F) (fun α X x => rfl)

def lanCompIso {C D E : SmallCat.{u}} (g : CatFunctor D E) (f : CatFunctor C D) (F : Psh C) :
    PshIso ((pshLan (CatFunctor.comp g f)).obj F) ((pshLan g).obj ((pshLan f).obj F)) :=
  mkIso
    { app := fun e => Quot.lift (fun (r : LanRaw (CatFunctor.comp g f) F e) =>
          lmk g ((pshLan f).obj F) (f.obj r.1) r.2.1 (lmk f F r.1 (D.id (f.obj r.1)) r.2.2)) (by
        intro r₁ r₂ hab
        cases hab with
        | step u h x =>
          show lmk g ((pshLan f).obj F) (f.obj _) h (lmk f F _ (D.id _) (F.map u x)) =
            lmk g ((pshLan f).obj F) (f.obj _) (E.comp (g.map (f.map u)) h)
              (lmk f F _ (D.id _) x)
          (erw [lmk_step f F u, ← lmk_step g ((pshLan f).obj F) (f.map u)] <;> try rfl)
          show lmk g _ _ h (lmk f F _ (D.comp (f.map u) (D.id _)) x) =
            lmk g _ _ h (lmk f F _ (D.comp (D.id _) (f.map u)) x)
          (erw [D.comp_id, D.id_comp] <;> try rfl))
      naturality := fun {e₁ e₂} w => qind _ fun r => rfl }
    { app := fun e => Quot.lift (fun (r : LanRaw g ((pshLan f).obj F) e) =>
          Quot.lift (fun (s : LanRaw f F r.1) =>
            lmk (CatFunctor.comp g f) F s.1 (E.comp (g.map s.2.1) r.2.1) s.2.2) (by
            intro s₁ s₂ hab
            cases hab with
            | step u h x =>
              show lmk (CatFunctor.comp g f) F _ (E.comp (g.map h) r.2.1) (F.map u x) =
                lmk (CatFunctor.comp g f) F _ (E.comp (g.map (D.comp (f.map u) h)) r.2.1) x
              (erw [lmk_step, g.map_comp, E.comp_assoc] <;> try rfl)
              all_goals rfl) r.2.2) (by
        intro r₁ r₂ hab
        cases hab with
        | step v k q =>
          revert q
          refine qind _ fun s => ?_
          show lmk (CatFunctor.comp g f) F s.1 (E.comp (g.map (D.comp s.2.1 v)) k) s.2.2 =
            lmk (CatFunctor.comp g f) F s.1 (E.comp (g.map s.2.1) (E.comp (g.map v) k)) s.2.2
          (erw [g.map_comp, E.comp_assoc] <;> try rfl))
      naturality := fun {e₁ e₂} w => qind _ fun r => by
        obtain ⟨d, k, q⟩ := r
        revert q
        refine qind _ fun s => ?_
        show lmk (CatFunctor.comp g f) F s.1 (E.comp (g.map s.2.1) (E.comp k w)) s.2.2 =
          lmk (CatFunctor.comp g f) F s.1 (E.comp (E.comp (g.map s.2.1) k) w) s.2.2
        (erw [E.comp_assoc] <;> try rfl) }
    (fun e => qind _ fun r => by
      obtain ⟨c, h, x⟩ := r
      show lmk (CatFunctor.comp g f) F c (E.comp (g.map (D.id (f.obj c))) h) x =
        lmk (CatFunctor.comp g f) F c h x
      (erw [g.map_id, E.id_comp] <;> try rfl))
    (fun e => qind _ fun r => by
      obtain ⟨d, k, q⟩ := r
      revert q
      refine qind _ fun s => ?_
      obtain ⟨c, h, x⟩ := s
      show lmk g ((pshLan f).obj F) (f.obj c) (E.comp (g.map h) k) (lmk f F c (D.id (f.obj c)) x) =
        lmk g ((pshLan f).obj F) d k (lmk f F c h x)
      (erw [← lmk_step g ((pshLan f).obj F) h k] <;> try rfl)
      show lmk g ((pshLan f).obj F) d k (lmk f F c (D.comp (D.id (f.obj c)) h) x) = _
      (erw [D.id_comp] <;> try rfl))

def lanCompNat {C D E : SmallCat.{u}} (g : CatFunctor D E) (f : CatFunctor C D) :
    PshNatIso (pshLan (CatFunctor.comp g f)) (PshFunctor.comp (pshLan g) (pshLan f)) :=
  mkNatIso (fun F => lanCompIso g f F) (fun α X => qind _ fun r => rfl)

def ranCompIso {C D E : SmallCat.{u}} (g : CatFunctor D E) (f : CatFunctor C D) (F : Psh C) :
    PshIso ((pshRan (CatFunctor.comp g f)).obj F) ((pshRan g).obj ((pshRan f).obj F)) :=
  mkIso
    { app := fun e η =>
        { app := fun d k =>
            { app := fun c h => η.app c (E.comp k (g.map h))
              naturality := fun {c₁ c₂} u h => by
                show η.app c₁ (E.comp k (g.map (D.comp h (f.map u)))) =
                  F.map u (η.app c₂ (E.comp k (g.map h)))
                (erw [← η.naturality] <;> try rfl)
                show η.app c₁ (E.comp k (g.map (D.comp h (f.map u)))) =
                  η.app c₁ (E.comp (E.comp k (g.map h)) (g.map (f.map u)))
                (erw [g.map_comp, E.comp_assoc] <;> try rfl) }
          naturality := fun {d₁ d₂} v k => hom_ext fun c h => by
            show η.app c (E.comp (E.comp k (g.map v)) (g.map h)) =
              η.app c (E.comp k (g.map (D.comp v h)))
            (erw [g.map_comp, E.comp_assoc] <;> try rfl) }
      naturality := fun {e₁ e₂} w η => hom_ext fun d k => hom_ext fun c h => by
        show η.app c (E.comp w (E.comp k (g.map h))) = η.app c (E.comp (E.comp w k) (g.map h))
        (erw [E.comp_assoc] <;> try rfl) }
    { app := fun e θ =>
        { app := fun c k => (θ.app (f.obj c) k).app c (D.id (f.obj c))
          naturality := fun {c₁ c₂} u k => by
            show (θ.app (f.obj c₁) (E.comp k (g.map (f.map u)))).app c₁ (D.id (f.obj c₁)) =
              F.map u ((θ.app (f.obj c₂) k).app c₂ (D.id (f.obj c₂)))
            (erw [← (θ.app (f.obj c₂) k).naturality u (D.id (f.obj c₂))] <;> try rfl)
            refine (app_eq (θ.naturality (f.map u) k) c₁ (D.id (f.obj c₁))).trans ?_
            show (θ.app (f.obj c₂) k).app c₁ (D.comp (f.map u) (D.id (f.obj c₁))) =
              (θ.app (f.obj c₂) k).app c₁ (D.comp (D.id (f.obj c₂)) (f.map u))
            (erw [D.comp_id, D.id_comp] <;> try rfl) }
      naturality := fun {e₁ e₂} w θ => hom_ext fun c k => rfl }
    (fun e η => hom_ext fun c k => by
      show η.app c (E.comp k (g.map (D.id (f.obj c)))) = η.app c k
      (erw [g.map_id, E.comp_id] <;> try rfl))
    (fun e θ => hom_ext fun d k => hom_ext fun c h => by
      refine (app_eq (θ.naturality h k) c (D.id (f.obj c))).trans ?_
      show (θ.app d k).app c (D.comp h (D.id (f.obj c))) = _
      (erw [D.comp_id] <;> try rfl))

def ranCompNat {C D E : SmallCat.{u}} (g : CatFunctor D E) (f : CatFunctor C D) :
    PshNatIso (pshRan (CatFunctor.comp g f)) (PshFunctor.comp (pshRan g) (pshRan f)) :=
  mkNatIso (fun F => ranCompIso g f F) (fun α X x => hom_ext fun d k => hom_ext fun c h => rfl)

/-! ### Realization (left Kan extension along Yoneda) -/

abbrev RRaw {P E : SmallCat.{u}} (B : CatToPshFunctor P E) (F : Psh P) (e : E.Obj) : Type u :=
  Σ p : P.Obj, F.obj p × (B.obj p).obj e

inductive RRel {P E : SmallCat.{u}} (B : CatToPshFunctor P E) (F : Psh P) (e : E.Obj) :
    RRaw B F e → RRaw B F e → Prop
  | step : ∀ {p₁ p₂ : P.Obj} (m : P.Hom p₁ p₂) (x : F.obj p₂) (b : (B.obj p₁).obj e),
      RRel B F e ⟨p₁, (F.map m x, b)⟩ ⟨p₂, (x, (B.map m).app e b)⟩

abbrev rmk {P E : SmallCat.{u}} (B : CatToPshFunctor P E) (F : Psh P) {e : E.Obj} (p : P.Obj)
    (x : F.obj p) (b : (B.obj p).obj e) : Quot (RRel B F e) :=
  Quot.mk _ ⟨p, (x, b)⟩

theorem rmk_step {P E : SmallCat.{u}} (B : CatToPshFunctor P E) (F : Psh P) {e : E.Obj}
    {p₁ p₂ : P.Obj} (m : P.Hom p₁ p₂) (x : F.obj p₂) (b : (B.obj p₁).obj e) :
    rmk B F p₁ (F.map m x) b = rmk B F p₂ x ((B.map m).app e b) :=
  Quot.sound (RRel.step m x b)

def realObj {P E : SmallCat.{u}} (B : CatToPshFunctor P E) (F : Psh P) : Psh E where
  obj e := Quot (RRel B F e)
  map {e₁ e₂} w := Quot.lift (fun (r : RRaw B F e₂) =>
      rmk B F r.1 r.2.1 ((B.obj r.1).map w r.2.2)) (by
    intro r₁ r₂ hab
    cases hab with
    | step m x b =>
      show rmk B F _ (F.map m x) ((B.obj _).map w b) =
        rmk B F _ x ((B.obj _).map w ((B.map m).app e₂ b))
      (erw [rmk_step, (B.map m).naturality] <;> try rfl))
  map_id e := qind _ fun r => by
    obtain ⟨p, x, b⟩ := r
    show rmk B F p x ((B.obj p).map (E.id e) b) = rmk B F p x b
    (erw [(B.obj p).map_id] <;> try rfl)
  map_comp {e₁ e₂ e₃} g f := qind _ fun r => by
    obtain ⟨p, x, b⟩ := r
    show rmk B F p x ((B.obj p).map (E.comp g f) b) = rmk B F p x ((B.obj p).map f ((B.obj p).map g b))
    (erw [(B.obj p).map_comp] <;> try rfl)

def realMap {P E : SmallCat.{u}} (B : CatToPshFunctor P E) {F G : Psh P} (α : PshHom F G) :
    PshHom (realObj B F) (realObj B G) where
  app e := Quot.lift (fun (r : RRaw B F e) => rmk B G r.1 (α.app r.1 r.2.1) r.2.2) (by
    intro r₁ r₂ hab
    cases hab with
    | step m x b =>
      show rmk B G _ (α.app _ (F.map m x)) b = rmk B G _ (α.app _ x) ((B.map m).app e b)
      (erw [α.naturality, rmk_step] <;> try rfl))
  naturality w := qind _ fun r => rfl

def real {P E : SmallCat.{u}} (B : CatToPshFunctor P E) : PshFunctor P E where
  obj := realObj B
  map := realMap B
  map_id F := hom_ext fun e => qind _ fun r => rfl
  map_comp β α := hom_ext fun e => qind _ fun r => rfl

def realRight {P E : SmallCat.{u}} (B : CatToPshFunctor P E) : PshFunctor E P where
  obj G :=
    { obj := fun p => PshHom (B.obj p) G
      map := fun m η => PshHom.comp η (B.map m)
      map_id := fun p η => (congrArg (PshHom.comp η) (B.map_id p)).trans rfl
      map_comp := fun g f η => (congrArg (PshHom.comp η) (B.map_comp g f)).trans rfl }
  map β :=
    { app := fun p η => PshHom.comp β η
      naturality := fun m η => rfl }
  map_id G := rfl
  map_comp β α := rfl

def realAdj {P E : SmallCat.{u}} (B : CatToPshFunctor P E) :
    PshAdjunction (real B) (realRight B) where
  homEquivTo {F G} α :=
    { app := fun p x =>
        { app := fun e b => α.app e (rmk B F p x b)
          naturality := fun {e₁ e₂} w b => α.naturality w (rmk B F p x b) }
      naturality := fun {p₁ p₂} m x => hom_ext fun e b => by
        show α.app e (rmk B F p₁ (F.map m x) b) = α.app e (rmk B F p₂ x ((B.map m).app e b))
        (erw [rmk_step] <;> try rfl) }
  homEquivInv {F G} β :=
    { app := fun e => Quot.lift (fun (r : RRaw B F e) => (β.app r.1 r.2.1).app e r.2.2) (by
        intro r₁ r₂ hab
        cases hab with
        | step m x b => exact app_eq (β.naturality m x) e b)
      naturality := fun {e₁ e₂} w => qind _ fun r => by
        exact (β.app r.1 r.2.1).naturality w r.2.2 }
  left_inv {F G} α := hom_ext fun e => qind _ fun r => rfl
  right_inv {F G} β := rfl
  naturality_left {F₁ F₂ G} u α := rfl
  naturality_right {F G₁ G₂} v α := rfl

def realYon {P E : SmallCat.{u}} (B : CatToPshFunctor P E) (p : P.Obj) :
    PshHom ((real B).obj (yoneda P p)) (B.obj p) where
  app e := Quot.lift (fun (r : RRaw B (yoneda P p) e) => (B.map r.2.1).app e r.2.2) (by
    intro r₁ r₂ hab
    cases hab with
    | step m x b => exact app_eq (B.map_comp x m) e b)
  naturality w := qind _ fun r => by
    exact (B.map r.2.1).naturality w r.2.2

def realYonIso {P E : SmallCat.{u}} (B : CatToPshFunctor P E) (p : P.Obj) :
    PshIso ((real B).obj (yoneda P p)) (B.obj p) :=
  mkIso (realYon B p)
    { app := fun e b => rmk B (yoneda P p) p (P.id p) b
      naturality := fun w b => rfl }
    (fun e => qind _ fun r => by
      obtain ⟨q, h, b⟩ := r
      show rmk B (yoneda P p) p (P.id p) ((B.map h).app e b) = rmk B (yoneda P p) q h b
      (erw [← rmk_step] <;> try rfl)
      show rmk B (yoneda P p) q (P.comp (P.id p) h) b = _
      (erw [P.id_comp] <;> try rfl))
    (fun e b => app_eq (B.map_id p) e b)

theorem tensor1 {C D E : SmallCat.{u}} (B : CatToPshFunctor (ProdCat C D) E) :
    ∃ M : PrLMor (ProdCat C D) E,
      ∃ e : ∀ p : (ProdCat C D).Obj,
        PshIso (M.leftFun.obj (extProd (yoneda C p.1) (yoneda D p.2))) (B.obj p),
      ∀ {p q : (ProdCat C D).Obj} (m : (ProdCat C D).Hom p q),
        PshHom.comp (e q).toHom (M.leftFun.map (extProdMap (yonedaMap m.1) (yonedaMap m.2))) =
        PshHom.comp (B.map m) (e p).toHom :=
  ⟨⟨real B, realRight B, realAdj B⟩, fun p => realYonIso B p, fun {p q} m =>
    hom_ext fun e => qind _ fun r => by
      exact app_eq (B.map_comp m r.2.1) e r.2.2⟩

/-! ### Comparison of a left adjoint with the realization of its restriction -/

def yhat {P : SmallCat.{u}} (F : Psh P) {p : P.Obj} (x : F.obj p) : PshHom (yoneda P p) F where
  app q h := F.map h x
  naturality m h := F.map_comp h m x

def restr {P E : SmallCat.{u}} (L : PshFunctor P E) : CatToPshFunctor P E where
  obj p := L.obj (yoneda P p)
  map m := L.map (yonedaMap m)
  map_id p := by
    have h : yonedaMap (P.id p) = PshHom.id (yoneda P p) := hom_ext fun q h => P.id_comp h
    (erw [h, L.map_id] <;> try rfl)
  map_comp g f := by
    have h : yonedaMap (P.comp g f) = PshHom.comp (yonedaMap g) (yonedaMap f) :=
      hom_ext fun q h => P.comp_assoc g f h
    (erw [h, L.map_comp] <;> try rfl)

def phi {P E : SmallCat.{u}} (L : PshFunctor P E) (F : Psh P) :
    PshHom ((real (restr L)).obj F) (L.obj F) where
  app e := Quot.lift (fun (r : RRaw (restr L) F e) => (L.map (yhat F r.2.1)).app e r.2.2) (by
    intro r₁ r₂ hab
    cases hab with
    | step m x b =>
      have h : yhat F (F.map m x) = PshHom.comp (yhat F x) (yonedaMap m) :=
        hom_ext fun q h => (F.map_comp m h x).symm
      show (L.map (yhat F (F.map m x))).app e b =
        (L.map (yhat F x)).app e ((L.map (yonedaMap m)).app e b)
      (erw [h] <;> try rfl)
      exact app_eq (L.map_comp _ _) e b)
  naturality w := qind _ fun r => by
    exact (L.map (yhat F r.2.1)).naturality w r.2.2

theorem phi_nat {P E : SmallCat.{u}} (L : PshFunctor P E) {F G : Psh P} (α : PshHom F G)
    (e : E.Obj) (z : ((real (restr L)).obj F).obj e) :
    (phi L G).app e ((realMap (restr L) α).app e z) = (L.map α).app e ((phi L F).app e z) := by
  revert z
  refine qind _ fun r => ?_
  obtain ⟨p, x, b⟩ := r
  show (L.map (yhat G (α.app p x))).app e b = (L.map α).app e ((L.map (yhat F x)).app e b)
  have h : yhat G (α.app p x) = PshHom.comp α (yhat F x) :=
    hom_ext fun q h => (α.naturality h x).symm
  (erw [h] <;> try rfl)
  exact app_eq (L.map_comp _ _) e b

def jx {P E : SmallCat.{u}} (L : PshFunctor P E) (F : Psh P) {p : P.Obj} (x : F.obj p) :
    PshHom (L.obj (yoneda P p)) ((real (restr L)).obj F) where
  app e b := rmk (restr L) F p x b
  naturality w b := rfl

theorem jx_map {P E : SmallCat.{u}} (L : PshFunctor P E) (F : Psh P) {p₁ p₂ : P.Obj}
    (m : P.Hom p₁ p₂) (x : F.obj p₂) :
    jx L F (F.map m x) = PshHom.comp (jx L F x) (L.map (yonedaMap m)) :=
  hom_ext fun e b => rmk_step (restr L) F m x b

def beta {P E : SmallCat.{u}} {L : PshFunctor P E} {R : PshFunctor E P}
    (adj : PshAdjunction L R) (F : Psh P) : PshHom F (R.obj ((real (restr L)).obj F)) where
  app p x := (adj.homEquivTo (jx L F x)).app p (P.id p)
  naturality {p₁ p₂} m x := by
    show (adj.homEquivTo (jx L F (F.map m x))).app p₁ (P.id p₁) =
      (R.obj ((real (restr L)).obj F)).map m ((adj.homEquivTo (jx L F x)).app p₂ (P.id p₂))
    (erw [← (adj.homEquivTo (jx L F x)).naturality m (P.id p₂), jx_map, adj.naturality_left] <;> try rfl)
    show (adj.homEquivTo (jx L F x)).app p₁ (P.comp m (P.id p₁)) =
      (adj.homEquivTo (jx L F x)).app p₁ (P.comp (P.id p₂) m)
    (erw [P.comp_id, P.id_comp] <;> try rfl)

theorem beta_eq {P E : SmallCat.{u}} {L : PshFunctor P E} {R : PshFunctor E P}
    (adj : PshAdjunction L R) (F : Psh P) {q p : P.Obj} (m : P.Hom q p) (x : F.obj p) :
    (beta adj F).app q (F.map m x) = (adj.homEquivTo (jx L F x)).app q m := by
  show (adj.homEquivTo (jx L F (F.map m x))).app q (P.id q) = _
  (erw [jx_map, adj.naturality_left] <;> try rfl)
  show (adj.homEquivTo (jx L F x)).app q (P.comp m (P.id q)) = _
  (erw [P.comp_id] <;> try rfl)

theorem psi_phi {P E : SmallCat.{u}} {L : PshFunctor P E} {R : PshFunctor E P}
    (adj : PshAdjunction L R) (F : Psh P) (e : E.Obj) (z : ((real (restr L)).obj F).obj e) :
    (adj.homEquivInv (beta adj F)).app e ((phi L F).app e z) = z := by
  revert z
  refine qind _ fun r => ?_
  obtain ⟨p, x, b⟩ := r
  have h1 : adj.homEquivTo (PshHom.comp (adj.homEquivInv (beta adj F)) (L.map (yhat F x))) =
      adj.homEquivTo (jx L F x) := by
    (erw [adj.naturality_left, adj.right_inv] <;> try rfl)
    exact hom_ext fun q m => beta_eq adj F m x
  have key : PshHom.comp (adj.homEquivInv (beta adj F)) (L.map (yhat F x)) = jx L F x :=
    (adj.left_inv _).symm.trans ((congrArg (fun γ => adj.homEquivInv γ) h1).trans (adj.left_inv _))
  exact app_eq key e b

theorem phi_psi {P E : SmallCat.{u}} {L : PshFunctor P E} {R : PshFunctor E P}
    (adj : PshAdjunction L R) (F : Psh P) (e : E.Obj) (y : (L.obj F).obj e) :
    (phi L F).app e ((adj.homEquivInv (beta adj F)).app e y) = y := by
  have h1 : adj.homEquivTo (PshHom.comp (phi L F) (adj.homEquivInv (beta adj F))) =
      adj.homEquivTo (PshHom.id (L.obj F)) := by
    (erw [adj.naturality_right, adj.right_inv] <;> try rfl)
    refine hom_ext fun p x => ?_
    show (R.map (phi L F)).app p ((adj.homEquivTo (jx L F x)).app p (P.id p)) =
      (adj.homEquivTo (PshHom.id (L.obj F))).app p x
    have h2 := adj.naturality_right (phi L F) (jx L F x)
    have h3 := adj.naturality_left (yhat F x) (PshHom.id (L.obj F))
    refine (app_eq h2 p (P.id p)).symm.trans ?_
    refine (app_eq h3 p (P.id p)).trans ?_
    show (adj.homEquivTo (PshHom.id (L.obj F))).app p (F.map (P.id p) x) = _
    (erw [F.map_id] <;> try rfl)
  have key : PshHom.comp (phi L F) (adj.homEquivInv (beta adj F)) = PshHom.id (L.obj F) :=
    (adj.left_inv _).symm.trans ((congrArg (fun γ => adj.homEquivInv γ) h1).trans (adj.left_inv _))
  exact app_eq key e y

def cmpIso {P E : SmallCat.{u}} {L : PshFunctor P E} {R : PshFunctor E P}
    (adj : PshAdjunction L R) (F : Psh P) : PshIso ((real (restr L)).obj F) (L.obj F) :=
  mkIso (phi L F) (adj.homEquivInv (beta adj F)) (psi_phi adj F) (phi_psi adj F)

theorem psi_nat {P E : SmallCat.{u}} {L : PshFunctor P E} {R : PshFunctor E P}
    (adj : PshAdjunction L R) {F G : Psh P} (α : PshHom F G) (X : E.Obj) (y : (L.obj F).obj X) :
    (adj.homEquivInv (beta adj G)).app X ((L.map α).app X y) =
      (realMap (restr L) α).app X ((adj.homEquivInv (beta adj F)).app X y) := by
  exact (congrArg (fun w => (adj.homEquivInv (beta adj G)).app X ((L.map α).app X w))
    (phi_psi adj F X y).symm).trans ((congrArg (fun w => (adj.homEquivInv (beta adj G)).app X w)
    (phi_nat L α X _).symm).trans (psi_phi adj G X _))

def realTrans {P E : SmallCat.{u}} {B₁ B₂ : CatToPshFunctor P E}
    (τ : ∀ p, PshHom (B₁.obj p) (B₂.obj p))
    (hτ : ∀ {p q : P.Obj} (m : P.Hom p q),
      PshHom.comp (τ q) (B₁.map m) = PshHom.comp (B₂.map m) (τ p))
    (F : Psh P) : PshHom ((real B₁).obj F) ((real B₂).obj F) where
  app e := Quot.lift (fun (r : RRaw B₁ F e) => rmk B₂ F r.1 r.2.1 ((τ r.1).app e r.2.2)) (by
    intro r₁ r₂ hab
    cases hab with
    | step m x b =>
      show rmk B₂ F _ (F.map m x) ((τ _).app e b) = rmk B₂ F _ x ((τ _).app e ((B₁.map m).app e b))
      (erw [rmk_step] <;> try rfl)
      exact congrArg (fun y => rmk B₂ F (e := e) _ x y) (app_eq (hτ m) e b).symm)
  naturality w := qind _ fun r => by
    obtain ⟨p, x, b⟩ := r
    show rmk B₂ F p x ((τ p).app _ ((B₁.obj p).map w b)) =
      rmk B₂ F p x ((B₂.obj p).map w ((τ p).app _ b))
    (erw [(τ p).naturality] <;> try rfl)

theorem realTrans_nat {P E : SmallCat.{u}} {B₁ B₂ : CatToPshFunctor P E}
    (τ : ∀ p, PshHom (B₁.obj p) (B₂.obj p))
    (hτ : ∀ {p q : P.Obj} (m : P.Hom p q),
      PshHom.comp (τ q) (B₁.map m) = PshHom.comp (B₂.map m) (τ p))
    {F G : Psh P} (α : PshHom F G) (X : E.Obj) (z : ((real B₁).obj F).obj X) :
    (realTrans τ hτ G).app X ((realMap B₁ α).app X z) =
      (realMap B₂ α).app X ((realTrans τ hτ F).app X z) := by
  revert z
  exact qind _ fun r => rfl

theorem inv_nat {P E : SmallCat.{u}} {B₁ B₂ : CatToPshFunctor P E}
    (e : ∀ p, PshIso (B₁.obj p) (B₂.obj p))
    (hτ : ∀ {p q : P.Obj} (m : P.Hom p q),
      PshHom.comp (e q).toHom (B₁.map m) = PshHom.comp (B₂.map m) (e p).toHom)
    {p q : P.Obj} (m : P.Hom p q) :
    PshHom.comp (e q).invHom (B₂.map m) = PshHom.comp (B₁.map m) (e p).invHom :=
  hom_ext fun X b => by
    calc (e q).invHom.app X ((B₂.map m).app X b)
        = (e q).invHom.app X ((B₂.map m).app X ((e p).toHom.app X ((e p).invHom.app X b))) := by
          (erw [iso_right (e p) X b] <;> try rfl)
      _ = (e q).invHom.app X ((e q).toHom.app X ((B₁.map m).app X ((e p).invHom.app X b))) :=
          congrArg ((e q).invHom.app X) (app_eq (hτ m) X ((e p).invHom.app X b)).symm
      _ = (B₁.map m).app X ((e p).invHom.app X b) := iso_left (e q) X _

def realIso {P E : SmallCat.{u}} {B₁ B₂ : CatToPshFunctor P E}
    (e : ∀ p, PshIso (B₁.obj p) (B₂.obj p))
    (hτ : ∀ {p q : P.Obj} (m : P.Hom p q),
      PshHom.comp (e q).toHom (B₁.map m) = PshHom.comp (B₂.map m) (e p).toHom)
    (F : Psh P) : PshIso ((real B₁).obj F) ((real B₂).obj F) :=
  mkIso (realTrans (fun p => (e p).toHom) hτ F) (realTrans (fun p => (e p).invHom) (inv_nat e hτ) F)
    (fun X => qind _ fun r => by
      obtain ⟨p, x, b⟩ := r
      show rmk B₁ F p x ((e p).invHom.app X ((e p).toHom.app X b)) = rmk B₁ F p x b
      (erw [iso_left] <;> try rfl))
    (fun X => qind _ fun r => by
      obtain ⟨p, x, b⟩ := r
      show rmk B₂ F p x ((e p).toHom.app X ((e p).invHom.app X b)) = rmk B₂ F p x b
      (erw [iso_right] <;> try rfl))

theorem tensor2 {C D E : SmallCat.{u}} (M₁ M₂ : PrLMor (ProdCat C D) E)
    (e : ∀ p : (ProdCat C D).Obj,
      PshIso ((restrictExtYoneda M₁.leftFun).obj p) ((restrictExtYoneda M₂.leftFun).obj p))
    (he : ∀ {p q : (ProdCat C D).Obj} (m : (ProdCat C D).Hom p q),
      PshHom.comp (e q).toHom ((restrictExtYoneda M₁.leftFun).map m) =
      PshHom.comp ((restrictExtYoneda M₂.leftFun).map m) (e p).toHom) :
    Nonempty (PshNatIso M₁.leftFun M₂.leftFun) :=
  ⟨mkNatIso
    (fun F => isoTrans (isoSymm (cmpIso M₁.adj F)) (isoTrans (realIso e he F) (cmpIso M₂.adj F)))
    (fun {F G} α X y => by
      refine (congrArg (fun w => (phi M₂.leftFun G).app X
        ((realTrans (fun p => (e p).toHom) he G).app X w)) (psi_nat M₁.adj α X y)).trans ?_
      refine (congrArg (fun w => (phi M₂.leftFun G).app X w)
        (realTrans_nat (fun p => (e p).toHom) he α X _)).trans ?_
      exact phi_nat M₂.leftFun α X _)⟩

/-! ### Part 4 -/

theorem lmk_prod_right {C C' D D' : SmallCat.{u}} (f : CatFunctor C C') (g : CatFunctor D D')
    (F : Psh C) (G : Psh D) (p : (ProdCat C' D').Obj) (c : C.Obj) {d₁ d₂ : D.Obj}
    (h1 : C'.Hom p.1 (f.obj c)) (x1 : F.obj c)
    (u : D.Hom d₁ d₂) (h : D'.Hom p.2 (g.obj d₁)) (x : G.obj d₂) :
    lmk (CatFunctor.prod f g) (extProd F G) (d := p) (c, d₁) (h1, h) (x1, G.map u x) =
    lmk (CatFunctor.prod f g) (extProd F G) (d := p) (c, d₂) (h1, D'.comp (g.map u) h) (x1, x) := by
  have e1 : lmk (CatFunctor.prod f g) (extProd F G) (d := p) (c, d₁) (h1, h)
      (F.map (C.id c) x1, G.map u x) =
      lmk (CatFunctor.prod f g) (extProd F G) (d := p) (c, d₂)
        (C'.comp (f.map (C.id c)) h1, D'.comp (g.map u) h) (x1, x) :=
    lmk_step (CatFunctor.prod f g) (extProd F G) (c₁ := (c, d₁)) (c₂ := (c, d₂))
      (C.id c, u) (h1, h) (x1, x)
  have e2 : C'.comp (f.map (C.id c)) h1 = h1 := by (erw [f.map_id, C'.id_comp] <;> try rfl)
  erw [e2, F.map_id] at e1
  exact e1

theorem lmk_prod_left {C C' D D' : SmallCat.{u}} (f : CatFunctor C C') (g : CatFunctor D D')
    (F : Psh C) (G : Psh D) (p : (ProdCat C' D').Obj) (d : D.Obj) {c₁ c₂ : C.Obj}
    (u : C.Hom c₁ c₂) (h : C'.Hom p.1 (f.obj c₁)) (x : F.obj c₂)
    (h2 : D'.Hom p.2 (g.obj d)) (x2 : G.obj d) :
    lmk (CatFunctor.prod f g) (extProd F G) (d := p) (c₁, d) (h, h2) (F.map u x, x2) =
    lmk (CatFunctor.prod f g) (extProd F G) (d := p) (c₂, d) (C'.comp (f.map u) h, h2) (x, x2) := by
  have e1 : lmk (CatFunctor.prod f g) (extProd F G) (d := p) (c₁, d) (h, h2)
      (F.map u x, G.map (D.id d) x2) =
      lmk (CatFunctor.prod f g) (extProd F G) (d := p) (c₂, d)
        (C'.comp (f.map u) h, D'.comp (g.map (D.id d)) h2) (x, x2) :=
    lmk_step (CatFunctor.prod f g) (extProd F G) (c₁ := (c₁, d)) (c₂ := (c₂, d))
      (u, D.id d) (h, h2) (x, x2)
  have e2 : D'.comp (g.map (D.id d)) h2 = h2 := by (erw [g.map_id, D'.id_comp] <;> try rfl)
  erw [e2, G.map_id] at e1
  exact e1

def lanProdIso {C C' D D' : SmallCat.{u}} (f : CatFunctor C C') (g : CatFunctor D D')
    (F : Psh C) (G : Psh D) :
    PshIso ((pshLan (CatFunctor.prod f g)).obj (extProd F G))
      (extProd ((pshLan f).obj F) ((pshLan g).obj G)) :=
  mkIso
    { app := fun p => Quot.lift (fun (r : LanRaw (CatFunctor.prod f g) (extProd F G) p) =>
          ((lmk f F r.1.1 r.2.1.1 r.2.2.1, lmk g G r.1.2 r.2.1.2 r.2.2.2) :
            (extProd ((pshLan f).obj F) ((pshLan g).obj G)).obj p)) (by
        intro r₁ r₂ hab
        cases hab with
        | step u h x =>
          show (lmk f F _ h.1 (F.map u.1 x.1), lmk g G _ h.2 (G.map u.2 x.2)) =
            (lmk f F _ (C'.comp (f.map u.1) h.1) x.1, lmk g G _ (D'.comp (g.map u.2) h.2) x.2)
          (erw [lmk_step, lmk_step] <;> try rfl))
      naturality := fun w => qind _ fun r => rfl }
    { app := fun p z => qlift2 (r := LanRel f F p.1) (s := LanRel g G p.2)
          (fun a b => lmk (CatFunctor.prod f g) (extProd F G) (d := p) (a.1, b.1)
            (a.2.1, b.2.1) (a.2.2, b.2.2))
          (fun a b₁ b₂ hb => by
            cases hb with
            | step u h x => exact lmk_prod_right f g F G p a.1 a.2.1 a.2.2 u h x)
          (fun a₁ a₂ b ha => by
            cases ha with
            | step u h x => exact lmk_prod_left f g F G p b.1 u h x b.2.1 b.2.2)
          z.1 z.2
      naturality := fun {p₁ p₂} w z => by
        obtain ⟨z1, z2⟩ := z
        revert z1 z2
        exact qind _ fun a => qind _ fun b => rfl }
    (fun X => qind _ fun r => rfl)
    (fun X z => by
      obtain ⟨z1, z2⟩ := z
      revert z1 z2
      exact qind _ fun a => qind _ fun b => rfl)

def lanLUIso {C : SmallCat.{u}} (F : Psh C) :
    PshIso ((pshLan (prodLeftUnitor C)).obj (extProd (yoneda UnitCat.{u} PUnit.unit) F)) F :=
  mkIso
    { app := fun d => Quot.lift (fun (r : LanRaw (prodLeftUnitor C)
          (extProd (yoneda UnitCat.{u} PUnit.unit) F) d) => F.map r.2.1 r.2.2.2) (by
        intro r₁ r₂ hab
        cases hab with
        | step u h x =>
          show F.map h (F.map u.2 x.2) = F.map (C.comp u.2 h) x.2
          (erw [F.map_comp] <;> try rfl))
      naturality := fun w => qind _ fun r => by
        show F.map (C.comp r.2.1 w) r.2.2.2 = F.map w (F.map r.2.1 r.2.2.2)
        (erw [F.map_comp] <;> try rfl) }
    { app := fun d x => lmk (prodLeftUnitor C) (extProd (yoneda UnitCat.{u} PUnit.unit) F)
          (d := d) (PUnit.unit, d) (C.id d) (PUnit.unit, x)
      naturality := fun {d₁ d₂} w x => by
        have e1 : lmk (prodLeftUnitor C) (extProd (yoneda UnitCat.{u} PUnit.unit) F) (d := d₁)
            (PUnit.unit, d₁) (C.id d₁) (PUnit.unit, F.map w x) =
            lmk (prodLeftUnitor C) (extProd (yoneda UnitCat.{u} PUnit.unit) F) (d := d₁)
            (PUnit.unit, d₂) (C.comp w (C.id d₁)) (PUnit.unit, x) :=
          lmk_step (prodLeftUnitor C) (extProd (yoneda UnitCat.{u} PUnit.unit) F)
            (c₁ := (PUnit.unit, d₁)) (c₂ := (PUnit.unit, d₂)) (PUnit.unit, w) (C.id d₁)
            (PUnit.unit, x)
        refine e1.trans ?_
        show _ = lmk (prodLeftUnitor C) (extProd (yoneda UnitCat.{u} PUnit.unit) F) (d := d₁)
            (PUnit.unit, d₂) (C.comp (C.id d₂) w) (PUnit.unit, x)
        (erw [C.comp_id, C.id_comp] <;> try rfl) }
    (fun d => qind _ fun r => by
      obtain ⟨⟨⟨⟩, c⟩, h, ⟨⟨⟩, x⟩⟩ := r
      have e1 : lmk (prodLeftUnitor C) (extProd (yoneda UnitCat.{u} PUnit.unit) F) (d := d)
          (PUnit.unit, d) (C.id d) (PUnit.unit, F.map h x) =
          lmk (prodLeftUnitor C) (extProd (yoneda UnitCat.{u} PUnit.unit) F) (d := d)
          (PUnit.unit, c) (C.comp h (C.id d)) (PUnit.unit, x) :=
        lmk_step (prodLeftUnitor C) (extProd (yoneda UnitCat.{u} PUnit.unit) F)
          (c₁ := (PUnit.unit, d)) (c₂ := (PUnit.unit, c)) (PUnit.unit, h) (C.id d)
          (PUnit.unit, x)
      erw [C.comp_id] at e1
      exact e1)
    (fun d x => F.map_id d x)

def lanSwapIso {C D : SmallCat.{u}} (F : Psh C) (G : Psh D) :
    PshIso ((pshLan (prodSwap C D)).obj (extProd F G)) (extProd G F) :=
  mkIso
    { app := fun p => Quot.lift (fun (r : LanRaw (prodSwap C D) (extProd F G) p) =>
          ((G.map r.2.1.1 r.2.2.2, F.map r.2.1.2 r.2.2.1) : (extProd G F).obj p)) (by
        intro r₁ r₂ hab
        cases hab with
        | step u h x =>
          show (G.map h.1 (G.map u.2 x.2), F.map h.2 (F.map u.1 x.1)) =
            (G.map (D.comp u.2 h.1) x.2, F.map (C.comp u.1 h.2) x.1)
          (erw [G.map_comp, F.map_comp] <;> try rfl))
      naturality := fun w => qind _ fun r => by
        show (G.map (D.comp r.2.1.1 w.1) r.2.2.2, F.map (C.comp r.2.1.2 w.2) r.2.2.1) =
          (G.map w.1 (G.map r.2.1.1 r.2.2.2), F.map w.2 (F.map r.2.1.2 r.2.2.1))
        (erw [G.map_comp, F.map_comp] <;> try rfl) }
    { app := fun p z => lmk (prodSwap C D) (extProd F G) (d := p) (p.2, p.1)
          (D.id p.1, C.id p.2) (z.2, z.1)
      naturality := fun {p₁ p₂} (w : D.Hom p₁.1 p₂.1 × C.Hom p₁.2 p₂.2)
          (z : G.obj p₂.1 × F.obj p₂.2) => by
        have e1 : lmk (prodSwap C D) (extProd F G) (d := p₁) (p₁.2, p₁.1) (D.id p₁.1, C.id p₁.2)
            (F.map w.2 z.2, G.map w.1 z.1) =
            lmk (prodSwap C D) (extProd F G) (d := p₁) (p₂.2, p₂.1)
            (D.comp w.1 (D.id p₁.1), C.comp w.2 (C.id p₁.2)) (z.2, z.1) :=
          lmk_step (prodSwap C D) (extProd F G) (c₁ := (p₁.2, p₁.1)) (c₂ := (p₂.2, p₂.1))
            (w.2, w.1) (D.id p₁.1, C.id p₁.2) (z.2, z.1)
        refine e1.trans ?_
        show _ = lmk (prodSwap C D) (extProd F G) (d := p₁) (p₂.2, p₂.1)
            (D.comp (D.id p₂.1) w.1, C.comp (C.id p₂.2) w.2) (z.2, z.1)
        (erw [D.comp_id, C.comp_id, D.id_comp, C.id_comp] <;> try rfl) }
    (fun p => qind _ fun r => by
      obtain ⟨⟨c, d⟩, ⟨h1, h2⟩, ⟨x, y⟩⟩ := r
      have e1 : lmk (prodSwap C D) (extProd F G) (d := p) (p.2, p.1) (D.id p.1, C.id p.2)
          (F.map h2 x, G.map h1 y) =
          lmk (prodSwap C D) (extProd F G) (d := p) (c, d)
          (D.comp h1 (D.id p.1), C.comp h2 (C.id p.2)) (x, y) :=
        lmk_step (prodSwap C D) (extProd F G) (c₁ := (p.2, p.1)) (c₂ := (c, d))
          (h2, h1) (D.id p.1, C.id p.2) (x, y)
      erw [D.comp_id, C.comp_id] at e1
      exact e1)
    (fun p z => by
      obtain ⟨z1, z2⟩ := z
      show (G.map (D.id p.1) z1, F.map (C.id p.2) z2) = (z1, z2)
      (erw [G.map_id, F.map_id] <;> try rfl))

/-! ### Part 5 -/

def ranProdHom {C C' D D' : SmallCat.{u}} (f : CatFunctor C C') (g : CatFunctor D D')
    (F : Psh C) (G : Psh D) :
    PshHom (extProd ((pshRan f).obj F) ((pshRan g).obj G))
      ((pshRan (CatFunctor.prod f g)).obj (extProd F G)) where
  app p z :=
    { app := fun q h => (z.1.app q.1 h.1, z.2.app q.2 h.2)
      naturality := fun m h => Prod.ext (z.1.naturality m.1 h.1) (z.2.naturality m.2 h.2) }
  naturality w z := rfl

theorem notIso : ¬ Nonempty (PshIso
    (extProd ((pshRan emptyToUnit.{u}).obj (emptyPsh EmptyCat.{u}))
      ((pshRan (CatFunctor.id UnitCat.{u})).obj (emptyPsh UnitCat.{u})))
    ((pshRan (CatFunctor.prod emptyToUnit.{u} (CatFunctor.id UnitCat.{u}))).obj
      (extProd (emptyPsh EmptyCat.{u}) (emptyPsh UnitCat.{u})))) := by
  intro h
  obtain ⟨i⟩ := h
  let y : ((pshRan (CatFunctor.prod emptyToUnit.{u} (CatFunctor.id UnitCat.{u}))).obj
      (extProd (emptyPsh EmptyCat.{u}) (emptyPsh UnitCat.{u}))).obj (PUnit.unit, PUnit.unit) :=
    { app := fun p _ => PEmpty.elim p.1
      naturality := fun {X} _ _ => PEmpty.elim X.1 }
  exact PEmpty.elim ((i.invHom.app (PUnit.unit, PUnit.unit) y).2.app PUnit.unit PUnit.unit)

end OMA.P_mo_445166

open OMA.P_mo_445166

theorem OMA.solution : type_of% @OMA.S_mo_445166.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact fun f => ⟨⟨lanAdj f⟩, ⟨ranAdj f⟩⟩
  · exact fun C => ⟨rfl, ⟨lanIdNat C⟩, ⟨ranIdNat C⟩⟩
  · exact fun g f => ⟨rfl, ⟨lanCompNat g f⟩, ⟨ranCompNat g f⟩⟩
  · intro C D E
    unfold PshTensorUniversal
    refine ⟨fun B => tensor1 B, fun M₁ M₂ _ h => ?_⟩
    obtain ⟨e, he⟩ := h
    exact tensor2 M₁ M₂ e he
  · exact fun f g F' G' => rfl
  · intros; rfl
  · exact fun F G H K a b c d x => rfl
  · exact fun F G a b x => rfl
  · exact fun F G a b x => rfl
  · exact fun F G H a b c x => rfl
  · exact fun f g => ⟨fun F G => lanProdIso f g F G, fun α β => hom_ext fun X => qind _ fun r => rfl⟩
  · exact fun F => ⟨lanLUIso F⟩
  · exact fun F G => ⟨lanSwapIso F G⟩
  · exact fun f g => ⟨fun F G => ranProdHom f g F G, fun α β => rfl⟩
  · exact fun f => ⟨⟨pshRan f, pshPullback f, ranAdj f⟩, rfl, rfl⟩
  · exact notIso
