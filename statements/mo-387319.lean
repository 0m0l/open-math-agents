import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_387319

/-- A small category with objects and morphisms in Type 0. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ a : Obj, Hom a a
  comp : ∀ {a b c : Obj}, Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id b) = f
  comp_assoc : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)

/-- A covariant functor between small categories. -/
structure Functor (D C : SmallCat) where
  mapObj : D.Obj → C.Obj
  mapHom : ∀ {a b : D.Obj}, D.Hom a b → C.Hom (mapObj a) (mapObj b)
  map_id : ∀ a : D.Obj, mapHom (D.id a) = C.id (mapObj a)
  map_comp : ∀ {a b c : D.Obj} (f : D.Hom a b) (g : D.Hom b c),
    mapHom (D.comp f g) = C.comp (mapHom f) (mapHom g)

/-- Constructive data witnessing that a functor is fully faithful. -/
structure FullFaithful {D C : SmallCat} (F : Functor D C) where
  homEquiv : ∀ a b : D.Obj, D.Hom a b ≃ C.Hom (F.mapObj a) (F.mapObj b)
  toFun_eq : ∀ {a b : D.Obj} (f : D.Hom a b), (homEquiv a b) f = F.mapHom f

/-- A category-level adjunction F ⊣ G between functors of small categories. -/
structure CatAdjunction {D C : SmallCat} (F : Functor D C) (G : Functor C D) where
  homEquiv : ∀ (d : D.Obj) (c : C.Obj), C.Hom (F.mapObj d) c ≃ D.Hom d (G.mapObj c)
  natural_left : ∀ {d₁ d₂ : D.Obj} {c : C.Obj} (g : D.Hom d₁ d₂) (h : C.Hom (F.mapObj d₂) c),
    (homEquiv d₁ c) (C.comp (F.mapHom g) h) = D.comp g ((homEquiv d₂ c) h)
  natural_right : ∀ {d : D.Obj} {c₁ c₂ : C.Obj} (h : C.Hom (F.mapObj d) c₁) (k : C.Hom c₁ c₂),
    (homEquiv d c₂) (C.comp h k) = D.comp ((homEquiv d c₁) h) (G.mapHom k)

/-- A functor F admits a right adjoint in SmallCat. -/
def HasRightAdjoint {D C : SmallCat} (F : Functor D C) : Prop :=
  Nonempty (Σ G : Functor C D, CatAdjunction F G)

/-- A presheaf on a small category C: a contravariant functor C^op → Type. -/
structure Presheaf (C : SmallCat) where
  obj : C.Obj → Type
  map : ∀ {a b : C.Obj}, C.Hom a b → obj b → obj a
  map_id : ∀ {a : C.Obj} (x : obj a), map (C.id a) x = x
  map_comp : ∀ {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c) (x : obj c),
    map (C.comp f g) x = map f (map g x)

/-- A natural transformation between presheaves on C. -/
structure NatTrans {C : SmallCat} (P Q : Presheaf C) where
  app : ∀ c : C.Obj, P.obj c → Q.obj c
  natural : ∀ {a b : C.Obj} (f : C.Hom a b) (x : P.obj b),
    app a (P.map f x) = Q.map f (app b x)

/-- Identity natural transformation on a presheaf. -/
def NatTrans.id {C : SmallCat} (P : Presheaf C) : NatTrans P P where
  app _ x := x
  natural _ _ := rfl

/-- Composition of natural transformations between presheaves. -/
def NatTrans.comp {C : SmallCat} {P Q R : Presheaf C}
    (α : NatTrans P Q) (β : NatTrans Q R) : NatTrans P R where
  app c x := β.app c (α.app c x)
  natural f x := by rw [α.natural f x, β.natural f]

/-- An isomorphism between presheaves on C. -/
structure PshIso {C : SmallCat} (P Q : Presheaf C) where
  hom : NatTrans P Q
  inv : NatTrans Q P
  hom_inv : NatTrans.comp hom inv = NatTrans.id P
  inv_hom : NatTrans.comp inv hom = NatTrans.id Q

/-- The Yoneda embedding y_C(c) = Hom_C(-, c) as a presheaf on C. -/
def yoneda (C : SmallCat) (c : C.Obj) : Presheaf C where
  obj x := C.Hom x c
  map f g := C.comp f g
  map_id g := C.id_comp g
  map_comp f g h := C.comp_assoc f g h

/-- Action of the Yoneda embedding on morphisms. -/
def yonedaHom (C : SmallCat) {a b : C.Obj} (f : C.Hom a b) :
    NatTrans (yoneda C a) (yoneda C b) where
  app _ g := C.comp g f
  natural h g := C.comp_assoc h g f

/-- Binary coproduct of presheaves computed pointwise. -/
def coprodPsh {C : SmallCat} (P Q : Presheaf C) : Presheaf C where
  obj c := Sum (P.obj c) (Q.obj c)
  map f x := match x with
    | Sum.inl p => Sum.inl (P.map f p)
    | Sum.inr q => Sum.inr (Q.map f q)
  map_id x := by
    cases x with
    | inl p => exact congrArg Sum.inl (P.map_id p)
    | inr q => exact congrArg Sum.inr (Q.map_id q)
  map_comp f g x := by
    cases x with
    | inl p => exact congrArg Sum.inl (P.map_comp f g p)
    | inr q => exact congrArg Sum.inr (Q.map_comp f g q)

/-- Precomposition / restriction functor F* : Psh(C) → Psh(D). -/
def resPsh {D C : SmallCat} (F : Functor D C) (P : Presheaf C) : Presheaf D where
  obj d := P.obj (F.mapObj d)
  map g x := P.map (F.mapHom g) x
  map_id x := by rw [F.map_id, P.map_id]
  map_comp f g x := by rw [F.map_comp, P.map_comp]

/-- Action of F* on natural transformations. -/
def resPshMap {D C : SmallCat} (F : Functor D C) {P Q : Presheaf C}
    (α : NatTrans P Q) : NatTrans (resPsh F P) (resPsh F Q) where
  app d x := α.app (F.mapObj d) x
  natural g x := α.natural (F.mapHom g) x

/-- The Yoneda-nerve functor R(P)(d) := NatTrans (y_C(F d)) P : Psh(C) → Psh(D). -/
def nervePsh {D C : SmallCat} (F : Functor D C) (P : Presheaf C) : Presheaf D where
  obj d := NatTrans (yoneda C (F.mapObj d)) P
  map g α := NatTrans.comp (yonedaHom C (F.mapHom g)) α
  map_id α := by
    cases α with
    | mk app nat =>
      simp only [NatTrans.comp, yonedaHom, F.map_id]
      congr 1
      funext x h
      exact congrArg (app x) (C.comp_id h)
  map_comp f g α := by
    cases α with
    | mk app nat =>
      simp only [NatTrans.comp, yonedaHom, F.map_comp]
      congr 1
      funext x h
      exact congrArg (app x) (C.comp_assoc h (F.mapHom f) (F.mapHom g)).symm

/-- Action of the Yoneda-nerve functor on natural transformations. -/
def nervePshMap {D C : SmallCat} (F : Functor D C) {P Q : Presheaf C}
    (β : NatTrans P Q) : NatTrans (nervePsh F P) (nervePsh F Q) where
  app _ α := NatTrans.comp α β
  natural _ _ := rfl

/-- Raw generators for the coend left Kan extension Lan_F(Q)(c) = ∫^d Q(d) × Hom_C(c, F d). -/
abbrev LanRaw {D C : SmallCat} (F : Functor D C) (Q : Presheaf D) (c : C.Obj) : Type :=
  Σ d : D.Obj, Q.obj d × C.Hom c (F.mapObj d)

/-- Coend generating relation identifying ⟨d₁, Q(g)(q), h⟩ with ⟨d₂, q, h ∘ F(g)⟩. -/
inductive LanRel {D C : SmallCat} (F : Functor D C) (Q : Presheaf D) (c : C.Obj) :
    LanRaw F Q c → LanRaw F Q c → Prop where
  | slide {d₁ d₂ : D.Obj} (g : D.Hom d₁ d₂) (q : Q.obj d₂) (h : C.Hom c (F.mapObj d₁)) :
      LanRel F Q c ⟨d₁, Q.map g q, h⟩ ⟨d₂, q, C.comp h (F.mapHom g)⟩

/-- Coend / left Kan extension functor Lan_F : Psh(D) → Psh(C). -/
def lanPsh {D C : SmallCat} (F : Functor D C) (Q : Presheaf D) : Presheaf C where
  obj c := Quot (LanRel F Q c)
  map {a b} f :=
    Quot.lift (fun x : LanRaw F Q b => Quot.mk (LanRel F Q a) ⟨x.1, x.2.1, C.comp f x.2.2⟩)
      (by
        intro x y hrel
        cases hrel with
        | slide g q h =>
          dsimp
          rw [← C.comp_assoc]
          exact Quot.sound (LanRel.slide g q (C.comp f h)))
  map_id {a} x := by
    induction x using Quot.ind with
    | _ r =>
      rcases r with ⟨d, q, h⟩
      exact congrArg (Quot.mk (LanRel F Q a)) (by dsimp; rw [C.id_comp])
  map_comp {a b c} f g x := by
    induction x using Quot.ind with
    | _ r =>
      rcases r with ⟨d, q, h⟩
      exact congrArg (Quot.mk (LanRel F Q a)) (by dsimp; rw [C.comp_assoc])

/-- Action of Lan_F on natural transformations. -/
def lanPshMap {D C : SmallCat} (F : Functor D C) {Q₁ Q₂ : Presheaf D}
    (α : NatTrans Q₁ Q₂) : NatTrans (lanPsh F Q₁) (lanPsh F Q₂) where
  app c :=
    Quot.lift (fun x : LanRaw F Q₁ c => Quot.mk (LanRel F Q₂ c) ⟨x.1, α.app x.1 x.2.1, x.2.2⟩)
      (by
        intro x y hrel
        cases hrel with
        | slide g q h =>
          dsimp
          rw [α.natural g q]
          exact Quot.sound (LanRel.slide g (α.app _ q) h))
  natural {a b} f x := by
    induction x using Quot.ind with
    | _ r => rfl

/-- Canonical unit natural transformation η_Q : Q → F*(Lan_F(Q)). -/
def lanUnit {D C : SmallCat} (F : Functor D C) (Q : Presheaf D) :
    NatTrans Q (resPsh F (lanPsh F Q)) where
  app d q := Quot.mk (LanRel F Q (F.mapObj d)) ⟨d, q, C.id (F.mapObj d)⟩
  natural {d₁ d₂} g q := by
    dsimp [resPsh, lanPsh]
    rw [C.comp_id, ← C.id_comp (F.mapHom g)]
    exact Quot.sound (LanRel.slide g q (C.id (F.mapObj d₁)))

/-- Right Kan extension functor Ran_F : Psh(D) → Psh(C), Ran_F(Q)(c) = NatTrans (F*(y_C c)) Q. -/
def ranPsh {D C : SmallCat} (F : Functor D C) (Q : Presheaf D) : Presheaf C where
  obj c := NatTrans (resPsh F (yoneda C c)) Q
  map f α := NatTrans.comp (resPshMap F (yonedaHom C f)) α
  map_id α := by
    cases α with
    | mk app nat =>
      simp only [NatTrans.comp, resPshMap, yonedaHom]
      congr 1
      funext d h
      exact congrArg (app d) (C.comp_id h)
  map_comp f g α := by
    cases α with
    | mk app nat =>
      simp only [NatTrans.comp, resPshMap, yonedaHom]
      congr 1
      funext d h
      exact congrArg (app d) (C.comp_assoc h f g).symm

/-- Action of Ran_F on natural transformations. -/
def ranPshMap {D C : SmallCat} (F : Functor D C) {Q₁ Q₂ : Presheaf D}
    (β : NatTrans Q₁ Q₂) : NatTrans (ranPsh F Q₁) (ranPsh F Q₂) where
  app _ α := NatTrans.comp α β
  natural _ _ := rfl

/-- Adjunction between functors on presheaf categories, with naturality in both arguments. -/
structure PshAdjunction {D C : SmallCat}
    (L : Presheaf D → Presheaf C)
    (mapL : ∀ {Q₁ Q₂ : Presheaf D}, NatTrans Q₁ Q₂ → NatTrans (L Q₁) (L Q₂))
    (R : Presheaf C → Presheaf D)
    (mapR : ∀ {P₁ P₂ : Presheaf C}, NatTrans P₁ P₂ → NatTrans (R P₁) (R P₂)) where
  homEquiv : ∀ (Q : Presheaf D) (P : Presheaf C), NatTrans (L Q) P ≃ NatTrans Q (R P)
  natural_left : ∀ {Q₁ Q₂ : Presheaf D} {P : Presheaf C}
      (α : NatTrans Q₁ Q₂) (φ : NatTrans (L Q₂) P),
    (homEquiv Q₁ P) (NatTrans.comp (mapL α) φ) = NatTrans.comp α ((homEquiv Q₂ P) φ)
  natural_right : ∀ {Q : Presheaf D} {P₁ P₂ : Presheaf C}
      (φ : NatTrans (L Q) P₁) (β : NatTrans P₁ P₂),
    (homEquiv Q P₂) (NatTrans.comp φ β) = NatTrans.comp ((homEquiv Q P₁) φ) (mapR β)

/-- A natural transformation is an isomorphism in Psh(C) if it admits a two-sided inverse. -/
def IsPshIso {C : SmallCat} {P Q : Presheaf C} (α : NatTrans P Q) : Prop :=
  ∃ β : NatTrans Q P, NatTrans.comp α β = NatTrans.id P ∧ NatTrans.comp β α = NatTrans.id Q

/-- The terminal small category with one object and one morphism. -/
def OneCat : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The discrete small category on two objects (Bool). -/
def Discrete2Cat : SmallCat where
  Obj := Bool
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The collapsing functor Discrete2Cat → OneCat. -/
def collapseFunctor : Functor Discrete2Cat OneCat where
  mapObj _ := ()
  mapHom _ := ()
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion functor OneCat → Discrete2Cat selecting true. -/
def inclFunctor : Functor OneCat Discrete2Cat where
  mapObj _ := true
  mapHom _ := ⟨rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Main theorem for mo-387319 (All functors are left adjoints on free cocompletions):
(1a) Yoneda lemma and Yoneda-nerve vs. precomposition isomorphism;
(1b) Every functor F : D → C induces a presheaf left adjoint Lan_F extending F,
     fitting into the triple adjunction Lan_F ⊣ F* ⊣ Ran_F and Lan_F ⊣ nerve_F;
(1c) Lan_F extends F along Yoneda embeddings and preserves binary presheaf coproducts;
(1d) If F is fully faithful, the adjunction unit η_Q : Q → F*(Lan_F Q) is an isomorphism for all Q;
(2a) Non-degenerate positive witnesses: neither collapseFunctor nor inclFunctor admits a
     right adjoint in SmallCat, yet inclFunctor is fully faithful and both become left
     adjoints upon passage to presheaves;
(2b) Contrast witness: for the non-fully-faithful collapseFunctor, the adjunction unit
     at y(true) fails to be an isomorphism. -/
theorem main :
    -- (1a) Yoneda lemma and Yoneda-nerve ≅ restriction F*
    (∀ (C : SmallCat) (c : C.Obj) (P : Presheaf C),
      Nonempty (NatTrans (yoneda C c) P ≃ P.obj c)) ∧
    (∀ (D C : SmallCat) (F : Functor D C) (P : Presheaf C),
      Nonempty (PshIso (nervePsh F P) (resPsh F P))) ∧
    -- (1b) Universal presheaf triple adjunction Lan_F ⊣ F* ⊣ Ran_F and Lan_F ⊣ nerve_F
    (∀ (D C : SmallCat) (F : Functor D C),
      Nonempty (PshAdjunction (lanPsh F) (lanPshMap F) (resPsh F) (resPshMap F)) ∧
      Nonempty (PshAdjunction (lanPsh F) (lanPshMap F) (nervePsh F) (nervePshMap F)) ∧
      Nonempty (PshAdjunction (resPsh F) (resPshMap F) (ranPsh F) (ranPshMap F))) ∧
    -- (1c) Extension along Yoneda embeddings and preservation of binary coproducts
    (∀ (D C : SmallCat) (F : Functor D C) (d : D.Obj),
      Nonempty (PshIso (lanPsh F (yoneda D d)) (yoneda C (F.mapObj d)))) ∧
    (∀ (D C : SmallCat) (F : Functor D C) (Q₁ Q₂ : Presheaf D),
      Nonempty (PshIso (lanPsh F (coprodPsh Q₁ Q₂))
        (coprodPsh (lanPsh F Q₁) (lanPsh F Q₂)))) ∧
    -- (1d) Full faithfulness of F implies the adjunction unit η_Q is an isomorphism for all Q
    (∀ (D C : SmallCat) (F : Functor D C),
      FullFaithful F → ∀ (Q : Presheaf D), IsPshIso (lanUnit F Q)) ∧
    -- (2a) Non-degenerate positive witnesses: functors with no right adjoint in SmallCat
    (¬ HasRightAdjoint collapseFunctor ∧
      ¬ HasRightAdjoint inclFunctor ∧
      Nonempty (FullFaithful inclFunctor)) ∧
    -- (2b) Contrast witness: without full faithfulness, the unit need not be an isomorphism
    (¬ IsPshIso (lanUnit collapseFunctor (yoneda Discrete2Cat true))) := by
  sorry

end OMA.S_mo_387319
