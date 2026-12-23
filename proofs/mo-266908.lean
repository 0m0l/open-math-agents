/-
Proof for mo-266908: Every locally small category is a localization of a concrete locally small category.
Source: https://mathoverflow.net/questions/266908/every-category-is-a-localization-of-a-concrete-one

Proof summary:
For any locally small category `K`, we construct its 2-truncated barycentric subdivision category `sdCat K`:
- Objects are vertices `v X` (objects of `K`), edges `e f` (morphisms `f : X -> Y` of `K`), and
  composable triangles `t g f` (pairs `X -f-> Y -g-> Z`).
- Non-identity morphisms go strictly down in dimension (`t -> e -> v`), modeled as subtypes of the
  finite enumerations `EdgeToVert`, `TriToEdge`, `TriToVert`, so every hom-set lies in `Type 0`.
- Concreteness: the covariant functor `sdU : sdCat K -> SetCat` sending `v X`, `e f`, `t g f` to
  `Fin 1 -> Bool`, `Fin 2 -> Bool`, `Fin 3 -> Bool` (via precomposition with simplicial face maps)
  is faithful.
- Localization: the projection `sdQ : sdCat K -> K` sends `v X, e f, t g f` to their initial vertex `X`,
  and inverts `sdW = { s_f } U { t_{id_X} } U { d2_{g,f} }`. Any functor `F : sdCat K -> E` inverting
  `sdW` descends to `Fbar : K -> E` via `Fbar(f) = F(t_f) o F(s_f)^{-1}` with an explicit natural
  isomorphism `F ~= Fbar o sdQ`, and whiskering along `sdQ` is bijective on natural transformations.
-/

import OMAStatements.S_mo_266908

namespace OMA.P_mo_266908

open OMA.S_mo_266908

private lemma natTrans_ext {C D : SmallHomCat} {F G : Functor C D}
    {α β : NatTrans F G} (h : ∀ X : C.Obj, α.app X = β.app X) : α = β := by
  cases α with
  | mk a ha =>
    cases β with
    | mk b hb =>
      have hab : a = b := funext h
      subst hab
      rfl

private inductive SdObj (K : SmallHomCat) : Type 1
  | v (X : K.Obj) : SdObj K
  | e {X Y : K.Obj} (f : K.Hom X Y) : SdObj K
  | t {X Y Z : K.Obj} (g : K.Hom Y Z) (f : K.Hom X Y) : SdObj K

private inductive EdgeToVert : Type 0 | s | t
private inductive TriToEdge : Type 0 | d0 | d1 | d2
private inductive TriToVert : Type 0 | v0 | v1 | v2

private def SdHom (K : SmallHomCat) : SdObj K → SdObj K → Type 0
  | .v X, .v Y => PLift (X = Y)
  | .e f, .e f' => PLift (SdObj.e f = SdObj.e f')
  | .t g f, .t g' f' => PLift (SdObj.t g f = SdObj.t g' f')
  | @SdObj.e _ X Y _, .v W =>
      { tag : EdgeToVert // match tag with | .s => X = W | .t => Y = W }
  | @SdObj.t _ _ _ _ g f, .e h =>
      { tag : TriToEdge // match tag with
        | .d0 => SdObj.e g = SdObj.e h
        | .d1 => SdObj.e (K.comp g f) = SdObj.e h
        | .d2 => SdObj.e f = SdObj.e h }
  | @SdObj.t _ X Y Z _ _, .v W =>
      { tag : TriToVert // match tag with | .v0 => X = W | .v1 => Y = W | .v2 => Z = W }
  | _, _ => PEmpty

private def sdId (K : SmallHomCat) : (A : SdObj K) → SdHom K A A
  | .v _ => ⟨rfl⟩
  | .e _ => ⟨rfl⟩
  | .t _ _ => ⟨rfl⟩

private def sdComp (K : SmallHomCat) :
    {A B C : SdObj K} → SdHom K B C → SdHom K A B → SdHom K A C
  | .v _, .v _, .v _, ⟨h2⟩, ⟨h1⟩ => ⟨h1.trans h2⟩
  | .e _, .e _, .e _, ⟨h2⟩, ⟨h1⟩ => ⟨h1.trans h2⟩
  | .t _ _, .t _ _, .t _ _, ⟨h2⟩, ⟨h1⟩ => ⟨h1.trans h2⟩
  | .e _, .e _, .v _, m2, ⟨h1⟩ => ⟨m2.1, by cases h1; exact m2.2⟩
  | .e _, .v _, .v _, ⟨h2⟩, m1 => ⟨m1.1, by subst h2; exact m1.2⟩
  | .t _ _, .t _ _, .e _, m2, ⟨h1⟩ => ⟨m2.1, by cases h1; exact m2.2⟩
  | .t _ _, .e _, .e _, ⟨h2⟩, m1 => ⟨m1.1, by cases h2; exact m1.2⟩
  | .t _ _, .t _ _, .v _, m2, ⟨h1⟩ => ⟨m2.1, by cases h1; exact m2.2⟩
  | .t _ _, .v _, .v _, ⟨h2⟩, m1 => ⟨m1.1, by subst h2; exact m1.2⟩
  | .t _ _, .e _, .v _, ⟨.s, h2⟩, ⟨.d0, h1⟩ => ⟨.v1, by cases h1; exact h2⟩
  | .t _ _, .e _, .v _, ⟨.t, h2⟩, ⟨.d0, h1⟩ => ⟨.v2, by cases h1; exact h2⟩
  | .t _ _, .e _, .v _, ⟨.s, h2⟩, ⟨.d1, h1⟩ => ⟨.v0, by cases h1; exact h2⟩
  | .t _ _, .e _, .v _, ⟨.t, h2⟩, ⟨.d1, h1⟩ => ⟨.v2, by cases h1; exact h2⟩
  | .t _ _, .e _, .v _, ⟨.s, h2⟩, ⟨.d2, h1⟩ => ⟨.v0, by cases h1; exact h2⟩
  | .t _ _, .e _, .v _, ⟨.t, h2⟩, ⟨.d2, h1⟩ => ⟨.v1, by cases h1; exact h2⟩
  | .v _, .e _, _, _, m1 => PEmpty.elim m1
  | .v _, .t _ _, _, _, m1 => PEmpty.elim m1
  | .e _, .t _ _, _, _, m1 => PEmpty.elim m1
  | .v _, .v _, .e _, m2, _ => PEmpty.elim m2
  | .v _, .v _, .t _ _, m2, _ => PEmpty.elim m2
  | .e _, .v _, .e _, m2, _ => PEmpty.elim m2
  | .e _, .v _, .t _ _, m2, _ => PEmpty.elim m2
  | .e _, .e _, .t _ _, m2, _ => PEmpty.elim m2
  | .t _ _, .v _, .e _, m2, _ => PEmpty.elim m2
  | .t _ _, .v _, .t _ _, m2, _ => PEmpty.elim m2
  | .t _ _, .e _, .t _ _, m2, _ => PEmpty.elim m2

private abbrev sdCat (K : SmallHomCat) : SmallHomCat where
  Obj := SdObj K
  Hom := SdHom K
  id := sdId K
  comp := sdComp K
  id_comp := by
    intro A B f
    cases A <;> cases B
    · cases f; rfl
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · cases f; rfl
    · cases f; rfl
    · exact PEmpty.elim f
    · cases f; rfl
    · cases f; rfl
    · cases f; rfl
  comp_id := by
    intro A B f
    cases A <;> cases B
    · cases f; rfl
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · cases f; rfl
    · cases f; rfl
    · exact PEmpty.elim f
    · cases f; rfl
    · cases f; rfl
    · cases f; rfl
  assoc := by
    intro W X Y Z h g f
    cases W <;> cases X <;> cases Y <;> cases Z <;>
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | exact PEmpty.elim h
      | (cases f; cases g; cases h; rfl)
      | (cases h; cases g with | mk tg pg => cases f with | mk tf pf => cases tg <;> cases tf <;> rfl)
      | (cases g; cases h with | mk th ph => cases f with | mk tf pf => cases th <;> cases tf <;> rfl)
      | (cases f; cases h with | mk th ph => cases g with | mk tg pg => cases th <;> cases tg <;> rfl)

/-- Faithful functor `sdCat K -> SetCat` into finite sets of sizes 2, 4, and 8. -/
private def sdU (K : SmallHomCat) : Functor (sdCat K) SetCat where
  obj
    | .v _ => Fin 1 → Bool
    | .e _ => Fin 2 → Bool
    | .t _ _ => Fin 3 → Bool
  map {A B} m :=
    match A, B, m with
    | .v _, .v _, _ => fun p => p
    | .e _, .e _, _ => fun p => p
    | .t _ _, .t _ _, _ => fun p => p
    | .e _, .v _, ⟨.s, _⟩ => fun p _ => p 0
    | .e _, .v _, ⟨.t, _⟩ => fun p _ => p 1
    | .t _ _, .e _, ⟨.d0, _⟩ => fun q i => if i.1 = 0 then q 1 else q 2
    | .t _ _, .e _, ⟨.d1, _⟩ => fun q i => if i.1 = 0 then q 0 else q 2
    | .t _ _, .e _, ⟨.d2, _⟩ => fun q i => if i.1 = 0 then q 0 else q 1
    | .t _ _, .v _, ⟨.v0, _⟩ => fun q _ => q 0
    | .t _ _, .v _, ⟨.v1, _⟩ => fun q _ => q 1
    | .t _ _, .v _, ⟨.v2, _⟩ => fun q _ => q 2
    | .v _, .e _, m => PEmpty.elim m
    | .v _, .t _ _, m => PEmpty.elim m
    | .e _, .t _ _, m => PEmpty.elim m
  map_id A := by cases A <;> rfl
  map_comp {A B C} g f := by
    cases A <;> cases B <;> cases C <;>
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | rfl
      | (cases f with | mk tf pf => cases tf <;> rfl)
      | (cases g with | mk tg pg => cases tg <;> rfl)
      | (cases g with | mk tg pg => cases f with | mk tf pf => cases tg <;> cases tf <;> rfl)

private lemma sdU_faithful (K : SmallHomCat) : IsFaithful (sdU K) := by
  intro A B f g hfg
  cases A <;> cases B
  · cases f; cases g; rfl
  · exact PEmpty.elim f
  · exact PEmpty.elim f
  · cases f with
    | mk tf pf =>
      cases g with
      | mk tg pg =>
        cases tf <;> cases tg
        · rfl
        · exfalso
          have h := congrFun (congrFun hfg (fun i => decide (i.1 = 0))) 0
          exact Bool.noConfusion h
        · exfalso
          have h := congrFun (congrFun hfg (fun i => decide (i.1 = 0))) 0
          exact Bool.noConfusion h
        · rfl
  · cases f; cases g; rfl
  · exact PEmpty.elim f
  · cases f with
    | mk tf pf =>
      cases g with
      | mk tg pg =>
        cases tf <;> cases tg
        · rfl
        · exfalso
          have h := congrFun (congrFun hfg (fun i => decide (i.1 = 0))) 0
          exact Bool.noConfusion h
        · exfalso
          have h := congrFun (congrFun hfg (fun i => decide (i.1 = 0))) 0
          exact Bool.noConfusion h
        · exfalso
          have h := congrFun (congrFun hfg (fun i => decide (i.1 = 0))) 0
          exact Bool.noConfusion h
        · rfl
        · exfalso
          have h := congrFun (congrFun hfg (fun i => decide (i.1 = 1))) 0
          exact Bool.noConfusion h
        · exfalso
          have h := congrFun (congrFun hfg (fun i => decide (i.1 = 0))) 0
          exact Bool.noConfusion h
        · exfalso
          have h := congrFun (congrFun hfg (fun i => decide (i.1 = 1))) 0
          exact Bool.noConfusion h
        · rfl
  · cases f with
    | mk tf pf =>
      cases g with
      | mk tg pg =>
        cases tf <;> cases tg
        · rfl
        · exfalso
          have h := congrFun (congrFun hfg (fun i => decide (i.1 = 0))) 0
          exact Bool.noConfusion h
        · exfalso
          have h := congrFun (congrFun hfg (fun i => decide (i.1 = 0))) 0
          exact Bool.noConfusion h
        · exfalso
          have h := congrFun (congrFun hfg (fun i => decide (i.1 = 0))) 0
          exact Bool.noConfusion h
        · rfl
        · exfalso
          have h := congrFun (congrFun hfg (fun i => decide (i.1 = 1))) 1
          exact Bool.noConfusion h
        · exfalso
          have h := congrFun (congrFun hfg (fun i => decide (i.1 = 0))) 0
          exact Bool.noConfusion h
        · exfalso
          have h := congrFun (congrFun hfg (fun i => decide (i.1 = 1))) 1
          exact Bool.noConfusion h
        · rfl
  · cases f; cases g; rfl

/-- Initial-vertex projection `sdQ : sdCat K -> K`. -/
private abbrev sdDom {K : SmallHomCat} : SdObj K → K.Obj
  | .v X => X
  | @SdObj.e _ X _ _ => X
  | @SdObj.t _ X _ _ _ _ => X

private abbrev sdQ (K : SmallHomCat) : Functor (sdCat K) K where
  obj := sdDom
  map {A B} m :=
    match A, B, m with
    | .v X, .v _, ⟨h⟩ => h ▸ K.id X
    | @SdObj.e _ X _ _, .e _, ⟨h⟩ => (congrArg sdDom h) ▸ K.id X
    | @SdObj.t _ X _ _ _ _, .t _ _, ⟨h⟩ => (congrArg sdDom h) ▸ K.id X
    | @SdObj.e _ X _ _, .v _, ⟨.s, h⟩ => h ▸ K.id X
    | @SdObj.e _ _ _ f, .v _, ⟨.t, h⟩ => h ▸ f
    | @SdObj.t _ _ _ _ _ f, .e _, ⟨.d0, h⟩ => (congrArg sdDom h) ▸ f
    | @SdObj.t _ X _ _ _ _, .e _, ⟨.d1, h⟩ => (congrArg sdDom h) ▸ K.id X
    | @SdObj.t _ X _ _ _ _, .e _, ⟨.d2, h⟩ => (congrArg sdDom h) ▸ K.id X
    | @SdObj.t _ X _ _ _ _, .v _, ⟨.v0, h⟩ => h ▸ K.id X
    | @SdObj.t _ _ _ _ _ f, .v _, ⟨.v1, h⟩ => h ▸ f
    | @SdObj.t _ _ _ _ g f, .v _, ⟨.v2, h⟩ => h ▸ K.comp g f
    | .v _, .e _, m => PEmpty.elim m
    | .v _, .t _ _, m => PEmpty.elim m
    | .e _, .t _ _, m => PEmpty.elim m
  map_id A := by cases A <;> rfl
  map_comp {A B C} m2 m1 := by
    cases A <;> cases B <;> cases C
    · cases m1 with | up h1 => cases m2 with | up h2 => subst h1; subst h2; exact (K.id_comp _).symm
    · exact PEmpty.elim m2
    · exact PEmpty.elim m2
    · exact PEmpty.elim m1
    · exact PEmpty.elim m1
    · exact PEmpty.elim m1
    · exact PEmpty.elim m1
    · exact PEmpty.elim m1
    · exact PEmpty.elim m1
    · cases m2 with | up h2 => subst h2; cases m1 with | mk t1 p1 => cases t1 <;> (subst p1; exact (K.id_comp _).symm)
    · exact PEmpty.elim m2
    · exact PEmpty.elim m2
    · cases m1 with | up h1 => cases h1; cases m2 with | mk t2 p2 => cases t2 <;> (subst p2; exact (K.comp_id _).symm)
    · cases m1 with | up h1 => cases m2 with | up h2 => cases h1; cases h2; exact (K.id_comp _).symm
    · exact PEmpty.elim m2
    · exact PEmpty.elim m1
    · exact PEmpty.elim m1
    · exact PEmpty.elim m1
    · cases m2 with | up h2 => subst h2; cases m1 with | mk t1 p1 => cases t1 <;> (subst p1; exact (K.id_comp _).symm)
    · exact PEmpty.elim m2
    · exact PEmpty.elim m2
    · cases m2 with
      | mk t2 p2 =>
        cases m1 with
        | mk t1 p1 =>
          cases t2 <;> cases t1 <;>
            (cases p1; subst p2; first | exact (K.id_comp _).symm | exact (K.comp_id _).symm | rfl)
    · cases m2 with
      | up h2 =>
        cases h2
        cases m1 with
        | mk t1 p1 => cases t1 <;> (cases p1; exact (K.id_comp _).symm)
    · exact PEmpty.elim m2
    · cases m1 with
      | up h1 =>
        cases h1
        cases m2 with
        | mk t2 p2 => cases t2 <;> (subst p2; exact (K.comp_id _).symm)
    · cases m1 with
      | up h1 =>
        cases h1
        cases m2 with
        | mk t2 p2 => cases t2 <;> (cases p2; exact (K.comp_id _).symm)
    · cases m1 with | up h1 => cases m2 with | up h2 => cases h1; cases h2; exact (K.id_comp _).symm

/-- Generating class `sdW` of morphisms inverted by `sdQ`: all `s_f`, all `t_{id_X}`, and all `d2_{g,f}`. -/
private def sdW (K : SmallHomCat) : (A B : SdObj K) → SdHom K A B → Prop
  | .e _, .v _, ⟨.s, _⟩ => True
  | @SdObj.e _ X Y f, .v _, ⟨.t, _⟩ => ∃ h : X = Y, f = h ▸ K.id X
  | .t _ _, .e _, ⟨.d2, _⟩ => True
  | _, _, _ => False

private abbrev morS {K : SmallHomCat} {X Y : K.Obj} (f : K.Hom X Y) : (sdCat K).Hom (.e f) (.v X) :=
  ⟨.s, rfl⟩

private abbrev morT {K : SmallHomCat} {X Y : K.Obj} (f : K.Hom X Y) : (sdCat K).Hom (.e f) (.v Y) :=
  ⟨.t, rfl⟩

private abbrev morD0 {K : SmallHomCat} {X Y Z : K.Obj} (g : K.Hom Y Z) (f : K.Hom X Y) :
    (sdCat K).Hom (.t g f) (.e g) :=
  ⟨.d0, rfl⟩

private abbrev morD1 {K : SmallHomCat} {X Y Z : K.Obj} (g : K.Hom Y Z) (f : K.Hom X Y) :
    (sdCat K).Hom (.t g f) (.e (K.comp g f)) :=
  ⟨.d1, rfl⟩

private abbrev morD2 {K : SmallHomCat} {X Y Z : K.Obj} (g : K.Hom Y Z) (f : K.Hom X Y) :
    (sdCat K).Hom (.t g f) (.e f) :=
  ⟨.d2, rfl⟩

private abbrev morV0 {K : SmallHomCat} {X Y Z : K.Obj} (g : K.Hom Y Z) (f : K.Hom X Y) :
    (sdCat K).Hom (.t g f) (.v X) :=
  ⟨.v0, rfl⟩

private lemma sdQ_inverts (K : SmallHomCat) : Inverts (sdW K) (sdQ K) := by
  intro A B w hw
  cases A <;> cases B
  · exact False.elim hw
  · exact PEmpty.elim w
  · exact PEmpty.elim w
  · cases w with
    | mk tw pw =>
      cases tw
      · subst pw; exact ⟨K.id _, K.id_comp _, K.id_comp _⟩
      · rcases hw with ⟨hxy, rfl⟩
        subst hxy; subst pw
        exact ⟨K.id _, K.id_comp _, K.id_comp _⟩
  · exact False.elim hw
  · exact PEmpty.elim w
  · exact False.elim hw
  · cases w with
    | mk tw pw =>
      cases tw
      · exact False.elim hw
      · exact False.elim hw
      · cases pw; exact ⟨K.id _, K.id_comp _, K.id_comp _⟩
  · exact False.elim hw

private lemma sdQ_isLocalization (K : SmallHomCat) : IsLocalization (sdW K) (sdQ K) := by
  refine ⟨sdQ_inverts K, ?_, ?_⟩
  · -- Essential surjectivity of precomposition with `sdQ K`.
    intro E F hF
    let invS : ∀ {X Y : K.Obj} (f : K.Hom X Y), E.Hom (F.obj (.v X)) (F.obj (.e f)) :=
      fun f => Classical.choose (hF _ _ (morS f) trivial)
    have hS_r : ∀ {X Y : K.Obj} (f : K.Hom X Y), E.comp (F.map (morS f)) (invS f) = E.id (F.obj (.v X)) :=
      fun f => (Classical.choose_spec (hF _ _ (morS f) trivial)).1
    have hS_l : ∀ {X Y : K.Obj} (f : K.Hom X Y), E.comp (invS f) (F.map (morS f)) = E.id (F.obj (.e f)) :=
      fun f => (Classical.choose_spec (hF _ _ (morS f) trivial)).2
    let invD2 : ∀ {X Y Z : K.Obj} (g : K.Hom Y Z) (f : K.Hom X Y), E.Hom (F.obj (.e f)) (F.obj (.t g f)) :=
      fun g f => Classical.choose (hF _ _ (morD2 g f) trivial)
    have hD2_r : ∀ {X Y Z : K.Obj} (g : K.Hom Y Z) (f : K.Hom X Y),
        E.comp (F.map (morD2 g f)) (invD2 g f) = E.id (F.obj (.e f)) :=
      fun g f => (Classical.choose_spec (hF _ _ (morD2 g f) trivial)).1
    have hD2_l : ∀ {X Y Z : K.Obj} (g : K.Hom Y Z) (f : K.Hom X Y),
        E.comp (invD2 g f) (F.map (morD2 g f)) = E.id (F.obj (.t g f)) :=
      fun g f => (Classical.choose_spec (hF _ _ (morD2 g f) trivial)).2
    let fbarMap : ∀ {X Y : K.Obj}, K.Hom X Y → E.Hom (F.obj (.v X)) (F.obj (.v Y)) :=
      fun f => E.comp (F.map (morT f)) (invS f)
    have hfbar_comp : ∀ {X Y Z : K.Obj} (g : K.Hom Y Z) (f : K.Hom X Y),
        fbarMap (K.comp g f) = E.comp (fbarMap g) (fbarMap f) := by
      intro X Y Z g f
      have hv0_d2 : (sdCat K).comp (morS f) (morD2 g f) = morV0 g f := rfl
      have hv0_d1 : (sdCat K).comp (morS (K.comp g f)) (morD1 g f) = morV0 g f := rfl
      have hv1_eq : (sdCat K).comp (morT f) (morD2 g f) = (sdCat K).comp (morS g) (morD0 g f) := rfl
      have hv2_eq : (sdCat K).comp (morT g) (morD0 g f) = (sdCat K).comp (morT (K.comp g f)) (morD1 g f) := rfl
      have h1 : E.comp (fbarMap f) (F.map (morV0 g f)) = E.comp (F.map (morS g)) (F.map (morD0 g f)) := by
        calc E.comp (fbarMap f) (F.map (morV0 g f))
            = E.comp (E.comp (F.map (morT f)) (invS f)) (E.comp (F.map (morS f)) (F.map (morD2 g f))) := by
                rw [← hv0_d2, F.map_comp]
          _ = E.comp (F.map (morT f)) (E.comp (E.comp (invS f) (F.map (morS f))) (F.map (morD2 g f))) := by
                rw [← E.assoc, E.assoc (invS f)]
          _ = E.comp (F.map (morT f)) (F.map (morD2 g f)) := by rw [hS_l, E.id_comp]
          _ = E.comp (F.map (morS g)) (F.map (morD0 g f)) := by rw [← F.map_comp, hv1_eq, F.map_comp]
      have h2 : E.comp (E.comp (fbarMap g) (fbarMap f)) (F.map (morV0 g f)) =
          E.comp (F.map (morT (K.comp g f))) (F.map (morD1 g f)) := by
        calc E.comp (E.comp (fbarMap g) (fbarMap f)) (F.map (morV0 g f))
            = E.comp (fbarMap g) (E.comp (fbarMap f) (F.map (morV0 g f))) := by rw [← E.assoc]
          _ = E.comp (E.comp (F.map (morT g)) (invS g)) (E.comp (F.map (morS g)) (F.map (morD0 g f))) := by rw [h1]
          _ = E.comp (F.map (morT g)) (E.comp (E.comp (invS g) (F.map (morS g))) (F.map (morD0 g f))) := by
                rw [← E.assoc, E.assoc (invS g)]
          _ = E.comp (F.map (morT g)) (F.map (morD0 g f)) := by rw [hS_l, E.id_comp]
          _ = E.comp (F.map (morT (K.comp g f))) (F.map (morD1 g f)) := by rw [← F.map_comp, hv2_eq, F.map_comp]
      have h3 : E.comp (fbarMap (K.comp g f)) (F.map (morV0 g f)) =
          E.comp (F.map (morT (K.comp g f))) (F.map (morD1 g f)) := by
        calc E.comp (fbarMap (K.comp g f)) (F.map (morV0 g f))
            = E.comp (E.comp (F.map (morT (K.comp g f))) (invS (K.comp g f)))
                (E.comp (F.map (morS (K.comp g f))) (F.map (morD1 g f))) := by
                  rw [← hv0_d1, F.map_comp]
          _ = E.comp (F.map (morT (K.comp g f)))
                (E.comp (E.comp (invS (K.comp g f)) (F.map (morS (K.comp g f)))) (F.map (morD1 g f))) := by
                  rw [← E.assoc, E.assoc (invS (K.comp g f))]
          _ = E.comp (F.map (morT (K.comp g f))) (F.map (morD1 g f)) := by rw [hS_l, E.id_comp]
      have hv0_inv : E.comp (F.map (morV0 g f)) (E.comp (invD2 g f) (invS f)) = E.id (F.obj (.v X)) := by
        calc E.comp (F.map (morV0 g f)) (E.comp (invD2 g f) (invS f))
            = E.comp (E.comp (F.map (morS f)) (F.map (morD2 g f))) (E.comp (invD2 g f) (invS f)) := by
                rw [← hv0_d2, F.map_comp]
          _ = E.comp (F.map (morS f)) (E.comp (E.comp (F.map (morD2 g f)) (invD2 g f)) (invS f)) := by
                rw [← E.assoc, E.assoc (F.map (morD2 g f))]
          _ = E.id (F.obj (.v X)) := by rw [hD2_r, E.id_comp, hS_r]
      calc fbarMap (K.comp g f)
          = E.comp (fbarMap (K.comp g f)) (E.id (F.obj (.v X))) := (E.comp_id _).symm
        _ = E.comp (fbarMap (K.comp g f)) (E.comp (F.map (morV0 g f)) (E.comp (invD2 g f) (invS f))) := by
              rw [hv0_inv]
        _ = E.comp (E.comp (fbarMap (K.comp g f)) (F.map (morV0 g f))) (E.comp (invD2 g f) (invS f)) := by
              rw [E.assoc]
        _ = E.comp (E.comp (E.comp (fbarMap g) (fbarMap f)) (F.map (morV0 g f))) (E.comp (invD2 g f) (invS f)) := by
              rw [h3, ← h2]
        _ = E.comp (E.comp (fbarMap g) (fbarMap f)) (E.comp (F.map (morV0 g f)) (E.comp (invD2 g f) (invS f))) := by
              rw [← E.assoc]
        _ = E.comp (fbarMap g) (fbarMap f) := by rw [hv0_inv, E.comp_id]
    have hfbar_id : ∀ X : K.Obj, fbarMap (K.id X) = E.id (F.obj (.v X)) := by
      intro X
      have hidem : E.comp (fbarMap (K.id X)) (fbarMap (K.id X)) = fbarMap (K.id X) := by
        rw [← hfbar_comp, K.id_comp]
      rcases hF _ _ (morT (K.id X)) ⟨rfl, rfl⟩ with ⟨invT, hT_r, _⟩
      let invId := E.comp (F.map (morS (K.id X))) invT
      have hinv_r : E.comp (fbarMap (K.id X)) invId = E.id (F.obj (.v X)) := by
        calc E.comp (E.comp (F.map (morT (K.id X))) (invS (K.id X))) (E.comp (F.map (morS (K.id X))) invT)
            = E.comp (F.map (morT (K.id X)))
                (E.comp (E.comp (invS (K.id X)) (F.map (morS (K.id X)))) invT) := by
                  rw [← E.assoc, E.assoc (invS (K.id X))]
          _ = E.id (F.obj (.v X)) := by rw [hS_l, E.id_comp, hT_r]
      calc fbarMap (K.id X)
          = E.comp (fbarMap (K.id X)) (E.id (F.obj (.v X))) := (E.comp_id _).symm
        _ = E.comp (fbarMap (K.id X)) (E.comp (fbarMap (K.id X)) invId) := by rw [hinv_r]
        _ = E.comp (E.comp (fbarMap (K.id X)) (fbarMap (K.id X))) invId := by rw [E.assoc]
        _ = E.comp (fbarMap (K.id X)) invId := by rw [hidem]
        _ = E.id (F.obj (.v X)) := hinv_r
    let Fbar : Functor K E :=
      { obj := fun X => F.obj (.v X)
        map := fun f => fbarMap f
        map_id := hfbar_id
        map_comp := hfbar_comp }
    let αHom : NatTrans F (Functor.comp Fbar (sdQ K)) :=
      { app := fun A =>
          match A with
          | .v X => E.id (F.obj (.v X))
          | .e f => F.map (morS f)
          | .t g f => F.map (morV0 g f)
        naturality := by
          intro A B m
          match A, B, m with
          | .v X, .v Y, ⟨h⟩ =>
            subst h; dsimp [Functor.comp, sdQ, Fbar]; rw [hfbar_id, E.id_comp]
            change _ = E.comp _ (F.map ((sdCat K).id _)); rw [F.map_id, E.comp_id]
          | .v _, .e _, m => exact PEmpty.elim m
          | .v _, .t _ _, m => exact PEmpty.elim m
          | .e f, .v W, ⟨.s, pm⟩ =>
            subst pm; dsimp [Functor.comp, sdQ, Fbar]; rw [hfbar_id, E.id_comp]; try rw [E.id_comp]
          | .e f, .v W, ⟨.t, pm⟩ =>
            subst pm; dsimp [Functor.comp, sdQ, Fbar, fbarMap]
            rw [E.id_comp, ← E.assoc, hS_l, E.comp_id]
          | .e f, .e f', ⟨h⟩ =>
            cases h; dsimp [Functor.comp, sdQ, Fbar]; rw [hfbar_id, E.id_comp]
            change _ = E.comp _ (F.map ((sdCat K).id _)); rw [F.map_id, E.comp_id]
          | .e _, .t _ _, m => exact PEmpty.elim m
          | .t g f, .v W, ⟨.v0, pm⟩ =>
            subst pm; dsimp [Functor.comp, sdQ, Fbar]; rw [hfbar_id, E.id_comp]; try rw [E.id_comp]
          | .t g f, .v W, ⟨.v1, pm⟩ =>
            subst pm; dsimp [Functor.comp, sdQ, Fbar, fbarMap]
            have hv0_d2 : (sdCat K).comp (morS f) (morD2 g f) = morV0 g f := rfl
            have hv1_d2 : (sdCat K).comp (morT f) (morD2 g f) = (⟨.v1, rfl⟩ : (sdCat K).Hom (.t g f) (.v _)) := rfl
            rw [E.id_comp, ← hv0_d2, F.map_comp, ← E.assoc, E.assoc (invS f), hS_l, E.id_comp, ← F.map_comp, hv1_d2]
          | .t g f, .v W, ⟨.v2, pm⟩ =>
            subst pm; dsimp [Functor.comp, sdQ, Fbar, fbarMap]
            have hv0_d1 : (sdCat K).comp (morS (K.comp g f)) (morD1 g f) = morV0 g f := rfl
            have hv2_d1 : (sdCat K).comp (morT (K.comp g f)) (morD1 g f) = (⟨.v2, rfl⟩ : (sdCat K).Hom (.t g f) (.v _)) := rfl
            rw [E.id_comp, ← hv0_d1, F.map_comp, ← E.assoc, E.assoc (invS (K.comp g f)), hS_l, E.id_comp, ← F.map_comp, hv2_d1]
          | .t g f, .e h, ⟨.d0, pm⟩ =>
            cases pm; dsimp [Functor.comp, sdQ, Fbar, fbarMap]
            have hv0_d2 : (sdCat K).comp (morS f) (morD2 g f) = morV0 g f := rfl
            have hv1_eq : (sdCat K).comp (morT f) (morD2 g f) = (sdCat K).comp (morS g) (morD0 g f) := rfl
            rw [← hv0_d2, F.map_comp, ← E.assoc, E.assoc (invS f), hS_l, E.id_comp, ← F.map_comp, hv1_eq, F.map_comp]
          | .t g f, .e h, ⟨.d1, pm⟩ =>
            cases pm; dsimp [Functor.comp, sdQ, Fbar]
            have hv0_d1 : (sdCat K).comp (morS (K.comp g f)) (morD1 g f) = morV0 g f := rfl
            rw [hfbar_id, E.id_comp]; change F.map (morV0 g f) = E.comp (F.map (morS (K.comp g f))) (F.map (morD1 g f)); rw [← F.map_comp, hv0_d1]
          | .t g f, .e h, ⟨.d2, pm⟩ =>
            cases pm; dsimp [Functor.comp, sdQ, Fbar]
            have hv0_d2 : (sdCat K).comp (morS f) (morD2 g f) = morV0 g f := rfl
            rw [hfbar_id, E.id_comp]; change F.map (morV0 g f) = E.comp (F.map (morS f)) (F.map (morD2 g f)); rw [← F.map_comp, hv0_d2]
          | .t g f, .t g' f', ⟨h⟩ =>
            cases h; dsimp [Functor.comp, sdQ, Fbar]; rw [hfbar_id, E.id_comp]
            change _ = E.comp _ (F.map ((sdCat K).id _)); rw [F.map_id, E.comp_id] }
    let αInvApp : ∀ A : SdObj K, E.Hom ((Functor.comp Fbar (sdQ K)).obj A) (F.obj A)
      | .v X => E.id (F.obj (.v X))
      | .e f => invS f
      | .t g f => E.comp (invD2 g f) (invS f)
    have hhom_inv : ∀ A : SdObj K, E.comp (αHom.app A) (αInvApp A) = E.id ((Functor.comp Fbar (sdQ K)).obj A) := by
      intro A; cases A with
      | v X => exact E.id_comp _
      | e f => exact hS_r f
      | t g f =>
        have hv0_d2 : (sdCat K).comp (morS f) (morD2 g f) = morV0 g f := rfl
        dsimp [αHom, αInvApp, Functor.comp, sdQ, sdDom, Fbar]
        rw [← hv0_d2, F.map_comp, ← E.assoc, E.assoc (F.map (morD2 g f)), hD2_r, E.id_comp, hS_r]
    have hinv_hom : ∀ A : SdObj K, E.comp (αInvApp A) (αHom.app A) = E.id (F.obj A) := by
      intro A; cases A with
      | v X => exact E.id_comp _
      | e f => exact hS_l f
      | t g f =>
        have hv0_d2 : (sdCat K).comp (morS f) (morD2 g f) = morV0 g f := rfl
        dsimp [αHom, αInvApp, Functor.comp, sdQ, sdDom, Fbar]
        rw [← hv0_d2, F.map_comp, ← E.assoc, E.assoc (invS f), hS_l, E.id_comp, hD2_l]
    let αInv : NatTrans (Functor.comp Fbar (sdQ K)) F :=
      { app := αInvApp
        naturality := by
          intro A B m
          calc E.comp (F.map m) (αInvApp A)
              = E.comp (E.id _) (E.comp (F.map m) (αInvApp A)) := (E.id_comp _).symm
            _ = E.comp (E.comp (αInvApp B) (αHom.app B)) (E.comp (F.map m) (αInvApp A)) := by rw [hinv_hom B]
            _ = E.comp (αInvApp B) (E.comp (E.comp (αHom.app B) (F.map m)) (αInvApp A)) := by
                  rw [← E.assoc, E.assoc (αHom.app B)]
            _ = E.comp (αInvApp B) (E.comp (E.comp ((Functor.comp Fbar (sdQ K)).map m) (αHom.app A)) (αInvApp A)) := by
                  rw [αHom.naturality m]
            _ = E.comp (αInvApp B) (E.comp ((Functor.comp Fbar (sdQ K)).map m) (E.comp (αHom.app A) (αInvApp A))) := by
                  rw [← E.assoc]
            _ = E.comp (αInvApp B) ((Functor.comp Fbar (sdQ K)).map m) := by rw [hhom_inv A, E.comp_id] }
    exact ⟨Fbar, ⟨⟨αHom, αInv, hhom_inv, hinv_hom⟩⟩⟩
  · -- Fullness and faithfulness of precomposition with `sdQ K`.
    intro E G H β
    have hβ_e : ∀ {X Y : K.Obj} (f : K.Hom X Y), β.app (.v X) = β.app (.e f) := by
      intro X Y f
      have h := β.naturality (morS f)
      dsimp [Functor.comp, sdQ, sdDom] at h
      rw [H.map_id, G.map_id, E.id_comp, E.comp_id] at h
      exact h.symm
    have hβ_t : ∀ {X Y Z : K.Obj} (g : K.Hom Y Z) (f : K.Hom X Y), β.app (.v X) = β.app (.t g f) := by
      intro X Y Z g f
      have h := β.naturality (morV0 g f)
      dsimp [Functor.comp, sdQ, sdDom] at h
      rw [H.map_id, G.map_id, E.id_comp, E.comp_id] at h
      exact h.symm
    let α : NatTrans G H :=
      { app := fun X => β.app (.v X)
        naturality := by
          intro X Y f
          have h := β.naturality (morT f)
          dsimp [Functor.comp, sdQ, sdDom] at h
          rw [← hβ_e f] at h
          exact h }
    refine ⟨α, ?_, ?_⟩
    · intro A; cases A with
      | v X => rfl
      | e f => exact hβ_e f
      | t g f => exact hβ_t g f
    · intro α' hα'
      exact natTrans_ext fun X => hα' (.v X)

end OMA.P_mo_266908

theorem OMA.solution : type_of% @OMA.S_mo_266908.main :=
  fun K => ⟨OMA.P_mo_266908.sdCat K, OMA.P_mo_266908.sdW K, OMA.P_mo_266908.sdQ K,
    ⟨OMA.P_mo_266908.sdU K, OMA.P_mo_266908.sdU_faithful K⟩,
    OMA.P_mo_266908.sdQ_isLocalization K⟩
