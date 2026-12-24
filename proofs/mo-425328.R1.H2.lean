import OMAReductions.R_mo_425328_R1

/-!
# Proof of mo-425328.R1.H2

We construct the two monoidal biclosed structures `M_cart` and `M_funny` on `SmallCat` whose
tensor products are `cartProd` and `funnyProd`, respectively. Both have unit `terminalCat`.
For `M_cart`, the internal hom is the usual functor category with natural transformations.
For `M_funny`, the internal hom is the category of functors and unnatural transformations,
and all functoriality, associator, unitor, and coherence equations follow from the universal
property and generator extensionality principle for `funnyProd`.
-/

open OMA.S_mo_425328

namespace OMA.Proof_mo_425328_R1_H2

/-! ### General `CatFunctor` helpers -/

private lemma catFunctor_ext {A B : SmallCat} {F G : CatFunctor A B}
    (hobj : ∀ x, F.obj x = G.obj x)
    (hmap : ∀ {x y : A.Obj} (f : A.Hom x y), HEq (F.map f) (G.map f)) :
    F = G := by
  cases F with
  | mk o1 m1 _ _ =>
    cases G with
    | mk o2 m2 _ _ =>
      have ho : o1 = o2 := funext hobj
      subst ho
      have hm : @m1 = @m2 := by
        funext x y f
        exact eq_of_heq (hmap f)
      subst hm
      rfl

private lemma catFunctor_id_comp {A B : SmallCat} (F : CatFunctor A B) :
    CatFunctor.comp (CatFunctor.id A) F = F := by
  cases F; rfl

/-! ### Cartesian monoidal biclosed structure `M_cart` -/

private def cartObj {A B : SmallCat} (a : A.Obj) (b : B.Obj) : (cartProd A B).Obj :=
  (a, b)

private def cartHom {A B : SmallCat} {a₁ a₂ : A.Obj} {b₁ b₂ : B.Obj}
    (f : A.Hom a₁ a₂) (g : B.Hom b₁ b₂) :
    (cartProd A B).Hom (cartObj a₁ b₁) (cartObj a₂ b₂) :=
  (f, g)

private lemma cartHom_comp {A B : SmallCat} {a₁ a₂ a₃ : A.Obj} {b₁ b₂ b₃ : B.Obj}
    (f₁ : A.Hom a₁ a₂) (f₂ : A.Hom a₂ a₃) (g₁ : B.Hom b₁ b₂) (g₂ : B.Hom b₂ b₃) :
    (cartProd A B).comp (cartHom f₁ g₁) (cartHom f₂ g₂) =
      cartHom (A.comp f₁ f₂) (B.comp g₁ g₂) :=
  rfl

private def cartMap {A A' B B' : SmallCat}
    (F : CatFunctor A A') (G : CatFunctor B B') :
    CatFunctor (cartProd A B) (cartProd A' B') where
  obj p := cartObj (F.obj p.1) (G.obj p.2)
  map f := (F.map f.1, G.map f.2)
  map_id p := Prod.ext (F.map_id p.1) (G.map_id p.2)
  map_comp f g := Prod.ext (F.map_comp f.1 g.1) (G.map_comp f.2 g.2)

private def cartAssoc (A B C : SmallCat) :
    CatIso (cartProd (cartProd A B) C) (cartProd A (cartProd B C)) where
  toFun :=
    { obj := fun p => (p.1.1, (p.1.2, p.2))
      map := fun f => (f.1.1, (f.1.2, f.2))
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  invFun :=
    { obj := fun p => ((p.1, p.2.1), p.2.2)
      map := fun f => ((f.1, f.2.1), f.2.2)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  left_inv := rfl
  right_inv := rfl

private def cartLeftUnitor (A : SmallCat) :
    CatIso (cartProd terminalCat A) A where
  toFun :=
    { obj := fun p => p.2
      map := fun f => f.2
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  invFun :=
    { obj := fun a => (PUnit.unit, a)
      map := fun f => (PUnit.unit, f)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  left_inv := by
    apply catFunctor_ext
    · intro p; cases p with | mk u a => cases u; rfl
    · intro p q f
      cases p with | mk u1 a1 =>
      cases q with | mk u2 a2 =>
      cases u1; cases u2
      cases f with | mk m1 m2 => cases m1; exact HEq.rfl
  right_inv := rfl

private def cartRightUnitor (A : SmallCat) :
    CatIso (cartProd A terminalCat) A where
  toFun :=
    { obj := fun p => p.1
      map := fun f => f.1
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  invFun :=
    { obj := fun a => (a, PUnit.unit)
      map := fun f => (f, PUnit.unit)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  left_inv := by
    apply catFunctor_ext
    · intro p; cases p with | mk a u => cases u; rfl
    · intro p q f
      cases p with | mk a1 u1 =>
      cases q with | mk a2 u2 =>
      cases u1; cases u2
      cases f with | mk m1 m2 => cases m2; exact HEq.rfl
  right_inv := rfl

private def cartSwap (A B : SmallCat) : CatFunctor (cartProd A B) (cartProd B A) where
  obj p := (p.2, p.1)
  map f := (f.2, f.1)
  map_id _ := rfl
  map_comp _ _ := rfl

private structure NatTrans {B C : SmallCat} (F G : CatFunctor B C) where
  app : ∀ b : B.Obj, C.Hom (F.obj b) (G.obj b)
  naturality : ∀ {b₁ b₂ : B.Obj} (g : B.Hom b₁ b₂),
    C.comp (F.map g) (app b₂) = C.comp (app b₁) (G.map g)

private lemma natTrans_ext {B C : SmallCat} {F G : CatFunctor B C}
    {α β : NatTrans F G} (h : ∀ b, α.app b = β.app b) : α = β := by
  cases α
  cases β
  have ha := funext h
  subst ha
  rfl

private def functorCat (B C : SmallCat) : SmallCat where
  Obj := CatFunctor B C
  Hom F G := NatTrans F G
  id F :=
    { app := fun b => C.id (F.obj b)
      naturality := fun g => by rw [C.comp_id, C.id_comp] }
  comp α β :=
    { app := fun b => C.comp (α.app b) (β.app b)
      naturality := fun g => by
        rw [← C.comp_assoc, α.naturality, C.comp_assoc, β.naturality, ← C.comp_assoc] }
  id_comp α := natTrans_ext fun b => C.id_comp (α.app b)
  comp_id α := natTrans_ext fun b => C.comp_id (α.app b)
  comp_assoc α β γ := natTrans_ext fun b => C.comp_assoc (α.app b) (β.app b) (γ.app b)

private def cartRAdjTo {A B C : SmallCat} (F : CatFunctor (cartProd A B) C) :
    CatFunctor A (functorCat B C) where
  obj a :=
    { obj := fun b => F.obj (cartObj a b)
      map := fun g => F.map (cartHom (A.id a) g)
      map_id := fun b => F.map_id (cartObj a b)
      map_comp := fun {b₁ b₂ b₃} g₁ g₂ => by
        rw [← F.map_comp, cartHom_comp, A.id_comp] }
  map {a₁ a₂} f :=
    { app := fun b => F.map (cartHom f (B.id b))
      naturality := fun {b₁ b₂} g => by
        change C.comp (F.map (cartHom (A.id a₁) g)) (F.map (cartHom f (B.id b₂))) =
          C.comp (F.map (cartHom f (B.id b₁))) (F.map (cartHom (A.id a₂) g))
        rw [← F.map_comp, ← F.map_comp, cartHom_comp, cartHom_comp,
          A.id_comp, A.comp_id, B.comp_id, B.id_comp] }
  map_id a := natTrans_ext fun b => F.map_id (cartObj a b)
  map_comp {a₁ a₂ a₃} f₁ f₂ := natTrans_ext fun b => by
    change F.map (cartHom (A.comp f₁ f₂) (B.id b)) =
      C.comp (F.map (cartHom f₁ (B.id b))) (F.map (cartHom f₂ (B.id b)))
    rw [← F.map_comp, cartHom_comp, B.id_comp]

private def cartRAdjInv {A B C : SmallCat} (G : CatFunctor A (functorCat B C)) :
    CatFunctor (cartProd A B) C where
  obj p := (G.obj p.1).obj p.2
  map {p q} fg := C.comp ((G.obj p.1).map fg.2) ((G.map fg.1).app q.2)
  map_id p := by
    cases p with | mk a b =>
    change C.comp ((G.obj a).map (B.id b)) ((G.map (A.id a)).app b) = C.id ((G.obj a).obj b)
    have hid : (G.map (A.id a)).app b = C.id ((G.obj a).obj b) := by
      rw [G.map_id]; rfl
    rw [(G.obj a).map_id, hid, C.id_comp]
  map_comp {p q r} fg₁ fg₂ := by
    cases p with | mk a₁ b₁ =>
    cases q with | mk a₂ b₂ =>
    cases r with | mk a₃ b₃ =>
    cases fg₁ with | mk f₁ g₁ =>
    cases fg₂ with | mk f₂ g₂ =>
    have hcomp : (G.map (A.comp f₁ f₂)).app b₃ =
        C.comp ((G.map f₁).app b₃) ((G.map f₂).app b₃) := by
      rw [G.map_comp]; rfl
    change C.comp ((G.obj a₁).map (B.comp g₁ g₂)) ((G.map (A.comp f₁ f₂)).app b₃) =
      C.comp (C.comp ((G.obj a₁).map g₁) ((G.map f₁).app b₂))
        (C.comp ((G.obj a₂).map g₂) ((G.map f₂).app b₃))
    rw [(G.obj a₁).map_comp, hcomp, C.comp_assoc,
      ← C.comp_assoc ((G.obj a₁).map g₂), (G.map f₁).naturality g₂,
      C.comp_assoc, C.comp_assoc]

private def cartRAdj (A B C : SmallCat) :
    CatFunctor (cartProd A B) C ≃ CatFunctor A (functorCat B C) where
  toFun := cartRAdjTo
  invFun := cartRAdjInv
  left_inv F := by
    apply catFunctor_ext
    · intro p; rfl
    · intro p q fg
      cases p with | mk a₁ b₁ =>
      cases q with | mk a₂ b₂ =>
      cases fg with | mk f g =>
      apply heq_of_eq
      change C.comp (F.map (cartHom (A.id a₁) g)) (F.map (cartHom f (B.id b₂))) =
        F.map (cartHom f g)
      rw [← F.map_comp, cartHom_comp, A.id_comp, B.comp_id]
  right_inv G := by
    have hobj : ∀ a, (cartRAdjTo (cartRAdjInv G)).obj a = G.obj a := by
      intro a
      apply catFunctor_ext
      · intro b; rfl
      · intro b₁ b₂ g
        apply heq_of_eq
        change C.comp ((G.obj a).map g) ((G.map (A.id a)).app b₂) = (G.obj a).map g
        have hid : (G.map (A.id a)).app b₂ = C.id ((G.obj a).obj b₂) := by
          rw [G.map_id]; rfl
        rw [hid, C.comp_id]
    apply catFunctor_ext hobj
    intro a₁ a₂ f
    have h1 := hobj a₁
    have h2 := hobj a₂
    have heq : ∀ (X Y : CatFunctor B C) (hX : X = G.obj a₁) (hY : Y = G.obj a₂)
        (α : NatTrans X Y) (β : NatTrans (G.obj a₁) (G.obj a₂)),
        (∀ b, HEq (α.app b) (β.app b)) → HEq α β := by
      rintro _ _ rfl rfl α β h
      exact heq_of_eq (natTrans_ext fun b => eq_of_heq (h b))
    apply heq _ _ h1 h2
    intro b
    apply heq_of_eq
    change C.comp ((G.obj a₁).map (B.id b)) ((G.map f).app b) = (G.map f).app b
    rw [(G.obj a₁).map_id, C.id_comp]

private lemma cartRAdj_nat {A₁ A₂ B C : SmallCat}
    (f : CatFunctor A₁ A₂) (g : CatFunctor (cartProd A₂ B) C) :
    cartRAdj A₁ B C (CatFunctor.comp (cartMap f (CatFunctor.id B)) g) =
      CatFunctor.comp f (cartRAdj A₂ B C g) := by
  have hobj : ∀ a, (cartRAdj A₁ B C (CatFunctor.comp (cartMap f (CatFunctor.id B)) g)).obj a =
      (CatFunctor.comp f (cartRAdj A₂ B C g)).obj a := by
    intro a
    apply catFunctor_ext
    · intro b; rfl
    · intro b₁ b₂ h
      apply heq_of_eq
      change g.map (cartHom (f.map (A₁.id a)) h) = g.map (cartHom (A₂.id (f.obj a)) h)
      rw [f.map_id]
  apply catFunctor_ext hobj
  intro a₁ a₂ k
  have h1 := hobj a₁
  have h2 := hobj a₂
  have heq : ∀ (X Y X' Y' : CatFunctor B C) (hX : X = X') (hY : Y = Y')
      (α : NatTrans X Y) (β : NatTrans X' Y'),
      (∀ b, HEq (α.app b) (β.app b)) → HEq α β := by
    rintro _ _ _ _ rfl rfl α β h
    exact heq_of_eq (natTrans_ext fun b => eq_of_heq (h b))
  apply heq _ _ _ _ h1 h2
  intro b
  exact HEq.rfl

private def cartSwapEquiv (A B C : SmallCat) :
    CatFunctor (cartProd A B) C ≃ CatFunctor (cartProd B A) C where
  toFun F := CatFunctor.comp (cartSwap B A) F
  invFun G := CatFunctor.comp (cartSwap A B) G
  left_inv F := by cases F; rfl
  right_inv G := by cases G; rfl

private def cartLAdj (A B C : SmallCat) :
    CatFunctor (cartProd A B) C ≃ CatFunctor B (functorCat A C) :=
  (cartSwapEquiv A B C).trans (cartRAdj B A C)

private lemma cartLAdj_nat {A B₁ B₂ C : SmallCat}
    (f : CatFunctor B₁ B₂) (g : CatFunctor (cartProd A B₂) C) :
    cartLAdj A B₁ C (CatFunctor.comp (cartMap (CatFunctor.id A) f) g) =
      CatFunctor.comp f (cartLAdj A B₂ C g) := by
  change cartRAdj B₁ A C (CatFunctor.comp (cartSwap B₁ A)
      (CatFunctor.comp (cartMap (CatFunctor.id A) f) g)) =
    CatFunctor.comp f (cartRAdj B₂ A C (CatFunctor.comp (cartSwap B₂ A) g))
  have hsw : CatFunctor.comp (cartSwap B₁ A) (CatFunctor.comp (cartMap (CatFunctor.id A) f) g) =
      CatFunctor.comp (cartMap f (CatFunctor.id A)) (CatFunctor.comp (cartSwap B₂ A) g) := rfl
  rw [hsw]
  exact cartRAdj_nat f (CatFunctor.comp (cartSwap B₂ A) g)

private def M_cart : MonoidalBiclosedCat where
  tensor := cartProd
  tensorMap := cartMap
  tensorMap_id _ _ := rfl
  tensorMap_comp _ _ _ _ := rfl
  unit := terminalCat
  assoc := cartAssoc
  assoc_nat _ _ _ := rfl
  leftUnitor := cartLeftUnitor
  leftUnitor_nat _ := rfl
  rightUnitor := cartRightUnitor
  rightUnitor_nat _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl
  rHom := functorCat
  rAdj := cartRAdj
  rAdj_nat := cartRAdj_nat
  lHom := functorCat
  lAdj := cartLAdj
  lAdj_nat := cartLAdj_nat

/-! ### Universal property and extensionality for `funnyProd` -/

private def termId : terminalCat.Hom PUnit.unit PUnit.unit := PUnit.unit

private def funnyLeft (A B : SmallCat) {a₁ a₂ : A.Obj} (f : A.Hom a₁ a₂) (b : B.Obj) :
    (funnyProd A B).Hom (a₁, b) (a₂, b) :=
  Quot.mk _ (.cons (.left f b) .nil)

private def funnyRight (A B : SmallCat) (a : A.Obj) {b₁ b₂ : B.Obj} (g : B.Hom b₁ b₂) :
    (funnyProd A B).Hom (a, b₁) (a, b₂) :=
  Quot.mk _ (.cons (.right a g) .nil)

private lemma funnyLeft_id (A B : SmallCat) (a : A.Obj) (b : B.Obj) :
    funnyLeft A B (A.id a) b = (funnyProd A B).id (a, b) :=
  Quot.sound (FunnyRel.id_left a b)

private lemma funnyLeft_comp (A B : SmallCat) {a₁ a₂ a₃ : A.Obj}
    (f : A.Hom a₁ a₂) (f' : A.Hom a₂ a₃) (b : B.Obj) :
    funnyLeft A B (A.comp f f') b =
      (funnyProd A B).comp (funnyLeft A B f b) (funnyLeft A B f' b) :=
  (Quot.sound (FunnyRel.comp_left f f' b)).symm

private lemma funnyRight_id (A B : SmallCat) (a : A.Obj) (b : B.Obj) :
    funnyRight A B a (B.id b) = (funnyProd A B).id (a, b) :=
  Quot.sound (FunnyRel.id_right a b)

private lemma funnyRight_comp (A B : SmallCat) (a : A.Obj) {b₁ b₂ b₃ : B.Obj}
    (g : B.Hom b₁ b₂) (g' : B.Hom b₂ b₃) :
    funnyRight A B a (B.comp g g') =
      (funnyProd A B).comp (funnyRight A B a g) (funnyRight A B a g') :=
  (Quot.sound (FunnyRel.comp_right a g g')).symm

private def funnyPathEval {A B C : SmallCat}
    (obj : A.Obj → B.Obj → C.Obj)
    (mapL : ∀ {a₁ a₂ : A.Obj}, A.Hom a₁ a₂ → ∀ b : B.Obj, C.Hom (obj a₁ b) (obj a₂ b))
    (mapR : ∀ {b₁ b₂ : B.Obj} (a : A.Obj), B.Hom b₁ b₂ → C.Hom (obj a b₁) (obj a b₂))
    {p q : A.Obj × B.Obj} : FunnyPath A B p q → C.Hom (obj p.1 p.2) (obj q.1 q.2)
  | .nil => C.id (obj p.1 p.2)
  | .cons (.left f b) xs => C.comp (mapL f b) (funnyPathEval obj mapL mapR xs)
  | .cons (.right a g) xs => C.comp (mapR a g) (funnyPathEval obj mapL mapR xs)

private lemma funnyPathEval_append {A B C : SmallCat}
    (obj : A.Obj → B.Obj → C.Obj)
    (mapL : ∀ {a₁ a₂ : A.Obj}, A.Hom a₁ a₂ → ∀ b : B.Obj, C.Hom (obj a₁ b) (obj a₂ b))
    (mapR : ∀ {b₁ b₂ : B.Obj} (a : A.Obj), B.Hom b₁ b₂ → C.Hom (obj a b₁) (obj a b₂))
    {p q r : A.Obj × B.Obj} (xs : FunnyPath A B p q) (ys : FunnyPath A B q r) :
    funnyPathEval obj mapL mapR (xs.append ys) =
      C.comp (funnyPathEval obj mapL mapR xs) (funnyPathEval obj mapL mapR ys) := by
  induction xs with
  | nil =>
    exact (C.id_comp _).symm
  | cons s xs ih =>
    cases s with
    | left f b =>
      change C.comp (mapL f b) (funnyPathEval obj mapL mapR (xs.append ys)) =
        C.comp (C.comp (mapL f b) (funnyPathEval obj mapL mapR xs)) (funnyPathEval obj mapL mapR ys)
      rw [ih ys, C.comp_assoc]
    | right a g =>
      change C.comp (mapR a g) (funnyPathEval obj mapL mapR (xs.append ys)) =
        C.comp (C.comp (mapR a g) (funnyPathEval obj mapL mapR xs)) (funnyPathEval obj mapL mapR ys)
      rw [ih ys, C.comp_assoc]

private def funnyLift {A B C : SmallCat}
    (obj : A.Obj → B.Obj → C.Obj)
    (mapL : ∀ {a₁ a₂ : A.Obj}, A.Hom a₁ a₂ → ∀ b : B.Obj, C.Hom (obj a₁ b) (obj a₂ b))
    (mapR : ∀ {b₁ b₂ : B.Obj} (a : A.Obj), B.Hom b₁ b₂ → C.Hom (obj a b₁) (obj a b₂))
    (mapL_id : ∀ a b, mapL (A.id a) b = C.id (obj a b))
    (mapL_comp : ∀ {a₁ a₂ a₃} (f : A.Hom a₁ a₂) (f' : A.Hom a₂ a₃) (b : B.Obj),
      mapL (A.comp f f') b = C.comp (mapL f b) (mapL f' b))
    (mapR_id : ∀ a b, mapR a (B.id b) = C.id (obj a b))
    (mapR_comp : ∀ {b₁ b₂ b₃} (a : A.Obj) (g : B.Hom b₁ b₂) (g' : B.Hom b₂ b₃),
      mapR a (B.comp g g') = C.comp (mapR a g) (mapR a g')) :
    CatFunctor (funnyProd A B) C where
  obj p := obj p.1 p.2
  map {p q} := Quot.lift (funnyPathEval obj mapL mapR) (by
    intro xs ys h
    induction h with
    | id_left a b =>
      change C.comp (mapL (A.id a) b) (C.id (obj a b)) = C.id (obj a b)
      rw [mapL_id, C.id_comp]
    | comp_left f f' b =>
      change C.comp (mapL f b) (C.comp (mapL f' b) (C.id _)) =
        C.comp (mapL (A.comp f f') b) (C.id _)
      rw [mapL_comp, C.comp_id, C.comp_id]
    | id_right a b =>
      change C.comp (mapR a (B.id b)) (C.id (obj a b)) = C.id (obj a b)
      rw [mapR_id, C.id_comp]
    | comp_right a g g' =>
      change C.comp (mapR a g) (C.comp (mapR a g') (C.id _)) =
        C.comp (mapR a (B.comp g g')) (C.id _)
      rw [mapR_comp, C.comp_id, C.comp_id]
    | append_left xs _ ih =>
      rw [funnyPathEval_append, funnyPathEval_append, ih]
    | append_right ys _ ih =>
      rw [funnyPathEval_append, funnyPathEval_append, ih])
  map_id _ := rfl
  map_comp := fun f g => by
    induction f using Quot.ind with | _ xs =>
    induction g using Quot.ind with | _ ys =>
    exact funnyPathEval_append obj mapL mapR xs ys

private lemma funnyLift_left {A B C : SmallCat}
    (obj : A.Obj → B.Obj → C.Obj)
    (mapL : ∀ {a₁ a₂ : A.Obj}, A.Hom a₁ a₂ → ∀ b : B.Obj, C.Hom (obj a₁ b) (obj a₂ b))
    (mapR : ∀ {b₁ b₂ : B.Obj} (a : A.Obj), B.Hom b₁ b₂ → C.Hom (obj a b₁) (obj a b₂))
    (mapL_id mapL_comp mapR_id mapR_comp)
    {a₁ a₂ : A.Obj} (f : A.Hom a₁ a₂) (b : B.Obj) :
    (funnyLift obj mapL mapR mapL_id mapL_comp mapR_id mapR_comp).map (funnyLeft A B f b) =
      mapL f b :=
  C.comp_id (mapL f b)

private lemma funnyLift_right {A B C : SmallCat}
    (obj : A.Obj → B.Obj → C.Obj)
    (mapL : ∀ {a₁ a₂ : A.Obj}, A.Hom a₁ a₂ → ∀ b : B.Obj, C.Hom (obj a₁ b) (obj a₂ b))
    (mapR : ∀ {b₁ b₂ : B.Obj} (a : A.Obj), B.Hom b₁ b₂ → C.Hom (obj a b₁) (obj a b₂))
    (mapL_id mapL_comp mapR_id mapR_comp)
    (a : A.Obj) {b₁ b₂ : B.Obj} (g : B.Hom b₁ b₂) :
    (funnyLift obj mapL mapR mapL_id mapL_comp mapR_id mapR_comp).map (funnyRight A B a g) =
      mapR a g :=
  C.comp_id (mapR a g)

private lemma funny_ext {A B C : SmallCat} {F G : CatFunctor (funnyProd A B) C}
    (hobj : ∀ p, F.obj p = G.obj p)
    (hL : ∀ {a₁ a₂ : A.Obj} (f : A.Hom a₁ a₂) (b : B.Obj),
      HEq (F.map (funnyLeft A B f b)) (G.map (funnyLeft A B f b)))
    (hR : ∀ (a : A.Obj) {b₁ b₂ : B.Obj} (g : B.Hom b₁ b₂),
      HEq (F.map (funnyRight A B a g)) (G.map (funnyRight A B a g))) :
    F = G := by
  cases F with
  | mk o1 m1 mi1 mc1 =>
    cases G with
    | mk o2 m2 mi2 mc2 =>
      have ho : o1 = o2 := funext hobj
      subst ho
      have hm : @m1 = @m2 := by
        funext p q u
        induction u using Quot.ind with | _ xs =>
        induction xs with
        | nil =>
          exact (mi1 _).trans (mi2 _).symm
        | cons s xs ih =>
          have h1 : m1 (Quot.mk _ (FunnyPath.cons s xs)) =
              C.comp (m1 (Quot.mk _ (FunnyPath.cons s .nil))) (m1 (Quot.mk _ xs)) :=
            mc1 (Quot.mk _ (FunnyPath.cons s .nil)) (Quot.mk _ xs)
          have h2 : m2 (Quot.mk _ (FunnyPath.cons s xs)) =
              C.comp (m2 (Quot.mk _ (FunnyPath.cons s .nil))) (m2 (Quot.mk _ xs)) :=
            mc2 (Quot.mk _ (FunnyPath.cons s .nil)) (Quot.mk _ xs)
          rw [h1, h2, ih]
          cases s with
          | left f b =>
            exact congrArg (fun k => C.comp k _) (eq_of_heq (hL f b))
          | right a g =>
            exact congrArg (fun k => C.comp k _) (eq_of_heq (hR a g))
      subst hm
      rfl

/-! ### Funny monoidal biclosed structure `M_funny` -/

private def funnyMap {A A' B B' : SmallCat}
    (F : CatFunctor A A') (G : CatFunctor B B') :
    CatFunctor (funnyProd A B) (funnyProd A' B') :=
  funnyLift
    (fun a b => (F.obj a, G.obj b))
    (fun f b => funnyLeft A' B' (F.map f) (G.obj b))
    (fun a g => funnyRight A' B' (F.obj a) (G.map g))
    (fun a b => (congrArg (fun k => funnyLeft A' B' k (G.obj b)) (F.map_id a)).trans
      (funnyLeft_id A' B' (F.obj a) (G.obj b)))
    (fun f f' b => (congrArg (fun k => funnyLeft A' B' k (G.obj b)) (F.map_comp f f')).trans
      (funnyLeft_comp A' B' (F.map f) (F.map f') (G.obj b)))
    (fun a b => (congrArg (fun k => funnyRight A' B' (F.obj a) k) (G.map_id b)).trans
      (funnyRight_id A' B' (F.obj a) (G.obj b)))
    (fun a g g' => (congrArg (fun k => funnyRight A' B' (F.obj a) k) (G.map_comp g g')).trans
      (funnyRight_comp A' B' (F.obj a) (G.map g) (G.map g')))

private lemma funnyMap_left {A A' B B' : SmallCat}
    (F : CatFunctor A A') (G : CatFunctor B B')
    {a₁ a₂ : A.Obj} (f : A.Hom a₁ a₂) (b : B.Obj) :
    (funnyMap F G).map (funnyLeft A B f b) = funnyLeft A' B' (F.map f) (G.obj b) :=
  funnyLift_left _ _ _ _ _ _ _ f b

private lemma funnyMap_right {A A' B B' : SmallCat}
    (F : CatFunctor A A') (G : CatFunctor B B')
    (a : A.Obj) {b₁ b₂ : B.Obj} (g : B.Hom b₁ b₂) :
    (funnyMap F G).map (funnyRight A B a g) = funnyRight A' B' (F.obj a) (G.map g) :=
  funnyLift_right _ _ _ _ _ _ _ a g

private lemma funnyMap_id (A B : SmallCat) :
    funnyMap (CatFunctor.id A) (CatFunctor.id B) = CatFunctor.id (funnyProd A B) := by
  apply funny_ext
  · intro p; rfl
  · intro a₁ a₂ f b
    exact heq_of_eq (funnyMap_left (CatFunctor.id A) (CatFunctor.id B) f b)
  · intro a b₁ b₂ g
    exact heq_of_eq (funnyMap_right (CatFunctor.id A) (CatFunctor.id B) a g)

private lemma funnyMap_comp {A₁ A₂ A₃ B₁ B₂ B₃ : SmallCat}
    (f₁ : CatFunctor A₁ A₂) (f₂ : CatFunctor A₂ A₃)
    (g₁ : CatFunctor B₁ B₂) (g₂ : CatFunctor B₂ B₃) :
    funnyMap (CatFunctor.comp f₁ f₂) (CatFunctor.comp g₁ g₂) =
      CatFunctor.comp (funnyMap f₁ g₁) (funnyMap f₂ g₂) := by
  apply funny_ext
  · intro p; rfl
  · intro a₁ a₂ f b
    apply heq_of_eq
    have h1 := funnyMap_left (CatFunctor.comp f₁ f₂) (CatFunctor.comp g₁ g₂) f b
    have h2 := (funnyMap_left f₂ g₂ (f₁.map f) (g₁.obj b)).symm
    have h3 := congrArg (fun k => (funnyMap f₂ g₂).map k) (funnyMap_left f₁ g₁ f b).symm
    exact h1.trans (h2.trans h3)
  · intro a b₁ b₂ g
    apply heq_of_eq
    have h1 := funnyMap_right (CatFunctor.comp f₁ f₂) (CatFunctor.comp g₁ g₂) a g
    have h2 := (funnyMap_right f₂ g₂ (f₁.obj a) (g₁.map g)).symm
    have h3 := congrArg (fun k => (funnyMap f₂ g₂).map k) (funnyMap_right f₁ g₁ a g).symm
    exact h1.trans (h2.trans h3)

private def funnyAssocLeftSlice (A B C : SmallCat) (c : C.Obj) :
    CatFunctor (funnyProd A B) (funnyProd A (funnyProd B C)) :=
  funnyLift
    (fun a b => (a, (b, c)))
    (fun f b => funnyLeft A (funnyProd B C) f (b, c))
    (fun a g => funnyRight A (funnyProd B C) a (funnyLeft B C g c))
    (fun a b => funnyLeft_id A (funnyProd B C) a (b, c))
    (fun f f' b => funnyLeft_comp A (funnyProd B C) f f' (b, c))
    (fun a b => (congrArg (fun k => funnyRight A (funnyProd B C) a k) (funnyLeft_id B C b c)).trans
      (funnyRight_id A (funnyProd B C) a (b, c)))
    (fun a g g' => (congrArg (fun k => funnyRight A (funnyProd B C) a k) (funnyLeft_comp B C g g' c)).trans
      (funnyRight_comp A (funnyProd B C) a (funnyLeft B C g c) (funnyLeft B C g' c)))

private def funnyAssocTo (A B C : SmallCat) :
    CatFunctor (funnyProd (funnyProd A B) C) (funnyProd A (funnyProd B C)) :=
  funnyLift
    (fun p c => (p.1, (p.2, c)))
    (fun u c => (funnyAssocLeftSlice A B C c).map u)
    (fun p h => funnyRight A (funnyProd B C) p.1 (funnyRight B C p.2 h))
    (fun p c => (funnyAssocLeftSlice A B C c).map_id p)
    (fun u v c => (funnyAssocLeftSlice A B C c).map_comp u v)
    (fun p c => (congrArg (fun k => funnyRight A (funnyProd B C) p.1 k) (funnyRight_id B C p.2 c)).trans
      (funnyRight_id A (funnyProd B C) p.1 (p.2, c)))
    (fun p h h' => (congrArg (fun k => funnyRight A (funnyProd B C) p.1 k)
        (funnyRight_comp B C p.2 h h')).trans
      (funnyRight_comp A (funnyProd B C) p.1 (funnyRight B C p.2 h) (funnyRight B C p.2 h')))

private lemma funnyAssocTo_left_left (A B C : SmallCat) {a₁ a₂ : A.Obj}
    (f : A.Hom a₁ a₂) (b : B.Obj) (c : C.Obj) :
    (funnyAssocTo A B C).map (funnyLeft (funnyProd A B) C (funnyLeft A B f b) c) =
      funnyLeft A (funnyProd B C) f (b, c) :=
  (funnyLift_left _ _ _ _ _ _ _ (funnyLeft A B f b) c).trans (funnyLift_left _ _ _ _ _ _ _ f b)

private lemma funnyAssocTo_left_right (A B C : SmallCat) (a : A.Obj) {b₁ b₂ : B.Obj}
    (g : B.Hom b₁ b₂) (c : C.Obj) :
    (funnyAssocTo A B C).map (funnyLeft (funnyProd A B) C (funnyRight A B a g) c) =
      funnyRight A (funnyProd B C) a (funnyLeft B C g c) :=
  (funnyLift_left _ _ _ _ _ _ _ (funnyRight A B a g) c).trans (funnyLift_right _ _ _ _ _ _ _ a g)

private lemma funnyAssocTo_right (A B C : SmallCat) (a : A.Obj) (b : B.Obj) {c₁ c₂ : C.Obj}
    (h : C.Hom c₁ c₂) :
    (funnyAssocTo A B C).map (funnyRight (funnyProd A B) C (a, b) h) =
      funnyRight A (funnyProd B C) a (funnyRight B C b h) :=
  funnyLift_right (A := funnyProd A B) (B := C) _ _ _ _ _ _ _ ((a, b) : (funnyProd A B).Obj) h

private def funnyAssocRightSlice (A B C : SmallCat) (a : A.Obj) :
    CatFunctor (funnyProd B C) (funnyProd (funnyProd A B) C) :=
  funnyLift
    (fun b c => ((a, b), c))
    (fun g c => funnyLeft (funnyProd A B) C (funnyRight A B a g) c)
    (fun b h => funnyRight (funnyProd A B) C (a, b) h)
    (fun b c => (congrArg (fun k => funnyLeft (funnyProd A B) C k c) (funnyRight_id A B a b)).trans
      (funnyLeft_id (funnyProd A B) C (a, b) c))
    (fun g g' c => (congrArg (fun k => funnyLeft (funnyProd A B) C k c)
        (funnyRight_comp A B a g g')).trans
      (funnyLeft_comp (funnyProd A B) C (funnyRight A B a g) (funnyRight A B a g') c))
    (fun b c => funnyRight_id (funnyProd A B) C (a, b) c)
    (fun b h h' => funnyRight_comp (funnyProd A B) C (a, b) h h')

private def funnyAssocInv (A B C : SmallCat) :
    CatFunctor (funnyProd A (funnyProd B C)) (funnyProd (funnyProd A B) C) :=
  funnyLift
    (fun a q => ((a, q.1), q.2))
    (fun f q => funnyLeft (funnyProd A B) C (funnyLeft A B f q.1) q.2)
    (fun a v => (funnyAssocRightSlice A B C a).map v)
    (fun a q => (congrArg (fun k => funnyLeft (funnyProd A B) C k q.2) (funnyLeft_id A B a q.1)).trans
      (funnyLeft_id (funnyProd A B) C (a, q.1) q.2))
    (fun f f' q => (congrArg (fun k => funnyLeft (funnyProd A B) C k q.2)
        (funnyLeft_comp A B f f' q.1)).trans
      (funnyLeft_comp (funnyProd A B) C (funnyLeft A B f q.1) (funnyLeft A B f' q.1) q.2))
    (fun a q => (funnyAssocRightSlice A B C a).map_id q)
    (fun a u v => (funnyAssocRightSlice A B C a).map_comp u v)

private lemma funnyAssocInv_left (A B C : SmallCat) {a₁ a₂ : A.Obj}
    (f : A.Hom a₁ a₂) (b : B.Obj) (c : C.Obj) :
    (funnyAssocInv A B C).map (funnyLeft A (funnyProd B C) f (b, c)) =
      funnyLeft (funnyProd A B) C (funnyLeft A B f b) c :=
  funnyLift_left (A := A) (B := funnyProd B C) _ _ _ _ _ _ _ f ((b, c) : (funnyProd B C).Obj)

private lemma funnyAssocInv_right_left (A B C : SmallCat) (a : A.Obj) {b₁ b₂ : B.Obj}
    (g : B.Hom b₁ b₂) (c : C.Obj) :
    (funnyAssocInv A B C).map (funnyRight A (funnyProd B C) a (funnyLeft B C g c)) =
      funnyLeft (funnyProd A B) C (funnyRight A B a g) c :=
  (funnyLift_right _ _ _ _ _ _ _ a (funnyLeft B C g c)).trans (funnyLift_left _ _ _ _ _ _ _ g c)

private lemma funnyAssocInv_right_right (A B C : SmallCat) (a : A.Obj) (b : B.Obj) {c₁ c₂ : C.Obj}
    (h : C.Hom c₁ c₂) :
    (funnyAssocInv A B C).map (funnyRight A (funnyProd B C) a (funnyRight B C b h)) =
      funnyRight (funnyProd A B) C (a, b) h :=
  (funnyLift_right _ _ _ _ _ _ _ a (funnyRight B C b h)).trans (funnyLift_right _ _ _ _ _ _ _ b h)

private lemma funny_ext_left {A B C D : SmallCat}
    {F G : CatFunctor (funnyProd (funnyProd A B) C) D}
    (hobj : ∀ p, F.obj p = G.obj p)
    (hLL : ∀ {a₁ a₂} (f : A.Hom a₁ a₂) (b : B.Obj) (c : C.Obj),
      HEq (F.map (funnyLeft (funnyProd A B) C (funnyLeft A B f b) c))
        (G.map (funnyLeft (funnyProd A B) C (funnyLeft A B f b) c)))
    (hLR : ∀ (a : A.Obj) {b₁ b₂} (g : B.Hom b₁ b₂) (c : C.Obj),
      HEq (F.map (funnyLeft (funnyProd A B) C (funnyRight A B a g) c))
        (G.map (funnyLeft (funnyProd A B) C (funnyRight A B a g) c)))
    (hR : ∀ (a : A.Obj) (b : B.Obj) {c₁ c₂} (h : C.Hom c₁ c₂),
      HEq (F.map (funnyRight (funnyProd A B) C (a, b) h))
        (G.map (funnyRight (funnyProd A B) C (a, b) h))) :
    F = G := by
  apply funny_ext hobj
  · intro p₁ p₂ u c
    let F' : CatFunctor (funnyProd A B) D :=
      { obj := fun p => F.obj (p, c)
        map := fun v => F.map (funnyLeft (funnyProd A B) C v c)
        map_id := fun p =>
          (congrArg (fun k => F.map k) (funnyLeft_id (funnyProd A B) C p c)).trans (F.map_id (p, c))
        map_comp := fun v₁ v₂ =>
          (congrArg (fun k => F.map k) (funnyLeft_comp (funnyProd A B) C v₁ v₂ c)).trans
            (F.map_comp (funnyLeft (funnyProd A B) C v₁ c) (funnyLeft (funnyProd A B) C v₂ c)) }
    let G' : CatFunctor (funnyProd A B) D :=
      { obj := fun p => G.obj (p, c)
        map := fun v => G.map (funnyLeft (funnyProd A B) C v c)
        map_id := fun p =>
          (congrArg (fun k => G.map k) (funnyLeft_id (funnyProd A B) C p c)).trans (G.map_id (p, c))
        map_comp := fun v₁ v₂ =>
          (congrArg (fun k => G.map k) (funnyLeft_comp (funnyProd A B) C v₁ v₂ c)).trans
            (G.map_comp (funnyLeft (funnyProd A B) C v₁ c) (funnyLeft (funnyProd A B) C v₂ c)) }
    have heq : F' = G' :=
      funny_ext (fun p => hobj (p, c)) (fun f b => hLL f b c) (fun a _ _ g => hLR a g c)
    have hmap : ∀ {X Y : CatFunctor (funnyProd A B) D}, X = Y → HEq (X.map u) (Y.map u) := by
      rintro X _ rfl; exact HEq.rfl
    exact hmap heq
  · intro p c₁ c₂ h
    cases p with | mk a b => exact hR a b h

private lemma funny_ext_right {A B C D : SmallCat}
    {F G : CatFunctor (funnyProd A (funnyProd B C)) D}
    (hobj : ∀ p, F.obj p = G.obj p)
    (hL : ∀ {a₁ a₂} (f : A.Hom a₁ a₂) (b : B.Obj) (c : C.Obj),
      HEq (F.map (funnyLeft A (funnyProd B C) f (b, c)))
        (G.map (funnyLeft A (funnyProd B C) f (b, c))))
    (hRL : ∀ (a : A.Obj) {b₁ b₂} (g : B.Hom b₁ b₂) (c : C.Obj),
      HEq (F.map (funnyRight A (funnyProd B C) a (funnyLeft B C g c)))
        (G.map (funnyRight A (funnyProd B C) a (funnyLeft B C g c))))
    (hRR : ∀ (a : A.Obj) (b : B.Obj) {c₁ c₂} (h : C.Hom c₁ c₂),
      HEq (F.map (funnyRight A (funnyProd B C) a (funnyRight B C b h)))
        (G.map (funnyRight A (funnyProd B C) a (funnyRight B C b h)))) :
    F = G := by
  apply funny_ext hobj
  · intro a₁ a₂ f q
    cases q with | mk b c => exact hL f b c
  · intro a q₁ q₂ v
    let F' : CatFunctor (funnyProd B C) D :=
      { obj := fun q => F.obj (a, q)
        map := fun w => F.map (funnyRight A (funnyProd B C) a w)
        map_id := fun q =>
          (congrArg (fun k => F.map k) (funnyRight_id A (funnyProd B C) a q)).trans (F.map_id (a, q))
        map_comp := fun w₁ w₂ =>
          (congrArg (fun k => F.map k) (funnyRight_comp A (funnyProd B C) a w₁ w₂)).trans
            (F.map_comp (funnyRight A (funnyProd B C) a w₁) (funnyRight A (funnyProd B C) a w₂)) }
    let G' : CatFunctor (funnyProd B C) D :=
      { obj := fun q => G.obj (a, q)
        map := fun w => G.map (funnyRight A (funnyProd B C) a w)
        map_id := fun q =>
          (congrArg (fun k => G.map k) (funnyRight_id A (funnyProd B C) a q)).trans (G.map_id (a, q))
        map_comp := fun w₁ w₂ =>
          (congrArg (fun k => G.map k) (funnyRight_comp A (funnyProd B C) a w₁ w₂)).trans
            (G.map_comp (funnyRight A (funnyProd B C) a w₁) (funnyRight A (funnyProd B C) a w₂)) }
    have heq : F' = G' :=
      funny_ext (fun q => hobj (a, q)) (fun g c => hRL a g c) (fun b _ _ h => hRR a b h)
    have hmap : ∀ {X Y : CatFunctor (funnyProd B C) D}, X = Y → HEq (X.map v) (Y.map v) := by
      rintro X _ rfl; exact HEq.rfl
    exact hmap heq

private def funnyAssoc (A B C : SmallCat) :
    CatIso (funnyProd (funnyProd A B) C) (funnyProd A (funnyProd B C)) where
  toFun := funnyAssocTo A B C
  invFun := funnyAssocInv A B C
  left_inv := by
    apply funny_ext_left
    · intro p; rfl
    · intro a₁ a₂ f b c
      exact heq_of_eq
        ((congrArg (fun k => (funnyAssocInv A B C).map k) (funnyAssocTo_left_left A B C f b c)).trans
          (funnyAssocInv_left A B C f b c))
    · intro a b₁ b₂ g c
      exact heq_of_eq
        ((congrArg (fun k => (funnyAssocInv A B C).map k) (funnyAssocTo_left_right A B C a g c)).trans
          (funnyAssocInv_right_left A B C a g c))
    · intro a b c₁ c₂ h
      exact heq_of_eq
        ((congrArg (fun k => (funnyAssocInv A B C).map k) (funnyAssocTo_right A B C a b h)).trans
          (funnyAssocInv_right_right A B C a b h))
  right_inv := by
    apply funny_ext_right
    · intro p; rfl
    · intro a₁ a₂ f b c
      exact heq_of_eq
        ((congrArg (fun k => (funnyAssocTo A B C).map k) (funnyAssocInv_left A B C f b c)).trans
          (funnyAssocTo_left_left A B C f b c))
    · intro a b₁ b₂ g c
      exact heq_of_eq
        ((congrArg (fun k => (funnyAssocTo A B C).map k) (funnyAssocInv_right_left A B C a g c)).trans
          (funnyAssocTo_left_right A B C a g c))
    · intro a b c₁ c₂ h
      exact heq_of_eq
        ((congrArg (fun k => (funnyAssocTo A B C).map k) (funnyAssocInv_right_right A B C a b h)).trans
          (funnyAssocTo_right A B C a b h))

private lemma funnyAssoc_nat {A A' B B' C C' : SmallCat}
    (f : CatFunctor A A') (g : CatFunctor B B') (h : CatFunctor C C') :
    CatFunctor.comp (funnyMap (funnyMap f g) h) (funnyAssoc A' B' C').toFun =
      CatFunctor.comp (funnyAssoc A B C).toFun (funnyMap f (funnyMap g h)) := by
  apply funny_ext_left
  · intro p; rfl
  · intro a₁ a₂ u b c
    apply heq_of_eq
    have h1 := congrArg (fun k => (funnyAssocTo A' B' C').map k)
      (funnyMap_left (funnyMap f g) h (funnyLeft A B u b) c)
    have h2 := congrArg (fun k => (funnyAssocTo A' B' C').map (funnyLeft (funnyProd A' B') C' k (h.obj c)))
      (funnyMap_left f g u b)
    have h3 := funnyAssocTo_left_left A' B' C' (f.map u) (g.obj b) (h.obj c)
    have h4 := (funnyMap_left f (funnyMap g h) u (b, c)).symm
    have h5 := congrArg (fun k => (funnyMap f (funnyMap g h)).map k)
      (funnyAssocTo_left_left A B C u b c).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  · intro a b₁ b₂ v c
    apply heq_of_eq
    have h1 := congrArg (fun k => (funnyAssocTo A' B' C').map k)
      (funnyMap_left (funnyMap f g) h (funnyRight A B a v) c)
    have h2 := congrArg (fun k => (funnyAssocTo A' B' C').map (funnyLeft (funnyProd A' B') C' k (h.obj c)))
      (funnyMap_right f g a v)
    have h3 := funnyAssocTo_left_right A' B' C' (f.obj a) (g.map v) (h.obj c)
    have h4 := congrArg (fun k => funnyRight A' (funnyProd B' C') (f.obj a) k)
      (funnyMap_left g h v c).symm
    have h5 := (funnyMap_right f (funnyMap g h) a (funnyLeft B C v c)).symm
    have h6 := congrArg (fun k => (funnyMap f (funnyMap g h)).map k)
      (funnyAssocTo_left_right A B C a v c).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
  · intro a b c₁ c₂ w
    apply heq_of_eq
    have h1 := congrArg (fun k => (funnyAssocTo A' B' C').map k)
      (funnyMap_right (funnyMap f g) h (a, b) w)
    have h2 := funnyAssocTo_right A' B' C' (f.obj a) (g.obj b) (h.map w)
    have h3 := congrArg (fun k => funnyRight A' (funnyProd B' C') (f.obj a) k)
      (funnyMap_right g h b w).symm
    have h4 := (funnyMap_right f (funnyMap g h) a (funnyRight B C b w)).symm
    have h5 := congrArg (fun k => (funnyMap f (funnyMap g h)).map k)
      (funnyAssocTo_right A B C a b w).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

private def funnyLeftUnitorTo (A : SmallCat) : CatFunctor (funnyProd terminalCat A) A :=
  funnyLift
    (fun _ a => a)
    (fun _ a => A.id a)
    (fun _ g => g)
    (fun _ _ => rfl)
    (fun _ _ _ => (A.id_comp _).symm)
    (fun _ _ => rfl)
    (fun _ _ _ => rfl)

private lemma funnyLeftUnitorTo_left (A : SmallCat) (a : A.Obj) :
    (funnyLeftUnitorTo A).map (funnyLeft terminalCat A termId a) = A.id a :=
  funnyLift_left _ _ _ _ _ _ _ termId a

private lemma funnyLeftUnitorTo_right (A : SmallCat) (u : terminalCat.Obj) {a₁ a₂ : A.Obj}
    (g : A.Hom a₁ a₂) :
    (funnyLeftUnitorTo A).map (funnyRight terminalCat A u g) = g :=
  funnyLift_right _ _ _ _ _ _ _ u g

private def funnyLeftUnitorInv (A : SmallCat) : CatFunctor A (funnyProd terminalCat A) where
  obj a := (PUnit.unit, a)
  map g := funnyRight terminalCat A PUnit.unit g
  map_id a := funnyRight_id terminalCat A PUnit.unit a
  map_comp g g' := funnyRight_comp terminalCat A PUnit.unit g g'

private def funnyLeftUnitor (A : SmallCat) : CatIso (funnyProd terminalCat A) A where
  toFun := funnyLeftUnitorTo A
  invFun := funnyLeftUnitorInv A
  left_inv := by
    apply funny_ext
    · intro p; cases p with | mk u a => cases u; rfl
    · intro u₁ u₂ f a
      cases u₁; cases u₂; cases f
      apply heq_of_eq
      exact (congrArg (fun k => (funnyLeftUnitorInv A).map k) (funnyLeftUnitorTo_left A a)).trans
        ((funnyRight_id terminalCat A PUnit.unit a).trans
          (funnyLeft_id terminalCat A PUnit.unit a).symm)
    · intro u a₁ a₂ g
      cases u
      exact heq_of_eq
        (congrArg (fun k => (funnyLeftUnitorInv A).map k) (funnyLeftUnitorTo_right A PUnit.unit g))
  right_inv := by
    apply catFunctor_ext
    · intro a; rfl
    · intro a₁ a₂ g
      exact heq_of_eq (funnyLeftUnitorTo_right A PUnit.unit g)

private lemma funnyLeftUnitor_nat {A A' : SmallCat} (f : CatFunctor A A') :
    CatFunctor.comp (funnyMap (CatFunctor.id terminalCat) f) (funnyLeftUnitor A').toFun =
      CatFunctor.comp (funnyLeftUnitor A).toFun f := by
  apply funny_ext
  · intro p; rfl
  · intro u₁ u₂ k a
    cases u₁; cases u₂; cases k
    apply heq_of_eq
    have h1 := congrArg (fun m => (funnyLeftUnitorTo A').map m)
      (funnyMap_left (CatFunctor.id terminalCat) f termId a)
    have h2 := funnyLeftUnitorTo_left A' (f.obj a)
    have h3 := (f.map_id a).symm
    have h4 := congrArg (fun m => f.map m) (funnyLeftUnitorTo_left A a).symm
    exact h1.trans (h2.trans (h3.trans h4))
  · intro u a₁ a₂ g
    apply heq_of_eq
    have h1 := congrArg (fun m => (funnyLeftUnitorTo A').map m)
      (funnyMap_right (CatFunctor.id terminalCat) f u g)
    have h2 := funnyLeftUnitorTo_right A' u (f.map g)
    have h3 := congrArg (fun m => f.map m) (funnyLeftUnitorTo_right A u g).symm
    exact h1.trans (h2.trans h3)

private def funnyRightUnitorTo (A : SmallCat) : CatFunctor (funnyProd A terminalCat) A :=
  funnyLift
    (fun a _ => a)
    (fun f _ => f)
    (fun a _ => A.id a)
    (fun _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun _ _ => rfl)
    (fun _ _ _ => (A.id_comp _).symm)

private lemma funnyRightUnitorTo_left (A : SmallCat) {a₁ a₂ : A.Obj} (f : A.Hom a₁ a₂)
    (u : terminalCat.Obj) :
    (funnyRightUnitorTo A).map (funnyLeft A terminalCat f u) = f :=
  funnyLift_left _ _ _ _ _ _ _ f u

private lemma funnyRightUnitorTo_right (A : SmallCat) (a : A.Obj) :
    (funnyRightUnitorTo A).map (funnyRight A terminalCat a termId) = A.id a :=
  funnyLift_right _ _ _ _ _ _ _ a termId

private def funnyRightUnitorInv (A : SmallCat) : CatFunctor A (funnyProd A terminalCat) where
  obj a := (a, PUnit.unit)
  map f := funnyLeft A terminalCat f PUnit.unit
  map_id a := funnyLeft_id A terminalCat a PUnit.unit
  map_comp f f' := funnyLeft_comp A terminalCat f f' PUnit.unit

private def funnyRightUnitor (A : SmallCat) : CatIso (funnyProd A terminalCat) A where
  toFun := funnyRightUnitorTo A
  invFun := funnyRightUnitorInv A
  left_inv := by
    apply funny_ext
    · intro p; cases p with | mk a u => cases u; rfl
    · intro a₁ a₂ f u
      cases u
      exact heq_of_eq
        (congrArg (fun k => (funnyRightUnitorInv A).map k) (funnyRightUnitorTo_left A f PUnit.unit))
    · intro a u₁ u₂ g
      cases u₁; cases u₂; cases g
      apply heq_of_eq
      exact (congrArg (fun k => (funnyRightUnitorInv A).map k) (funnyRightUnitorTo_right A a)).trans
        ((funnyLeft_id A terminalCat a PUnit.unit).trans
          (funnyRight_id A terminalCat a PUnit.unit).symm)
  right_inv := by
    apply catFunctor_ext
    · intro a; rfl
    · intro a₁ a₂ f
      exact heq_of_eq (funnyRightUnitorTo_left A f PUnit.unit)

private lemma funnyRightUnitor_nat {A A' : SmallCat} (f : CatFunctor A A') :
    CatFunctor.comp (funnyMap f (CatFunctor.id terminalCat)) (funnyRightUnitor A').toFun =
      CatFunctor.comp (funnyRightUnitor A).toFun f := by
  apply funny_ext
  · intro p; rfl
  · intro a₁ a₂ g u
    apply heq_of_eq
    have h1 := congrArg (fun m => (funnyRightUnitorTo A').map m)
      (funnyMap_left f (CatFunctor.id terminalCat) g u)
    have h2 := funnyRightUnitorTo_left A' (f.map g) u
    have h3 := congrArg (fun m => f.map m) (funnyRightUnitorTo_left A g u).symm
    exact h1.trans (h2.trans h3)
  · intro a u₁ u₂ k
    cases u₁; cases u₂; cases k
    apply heq_of_eq
    have h1 := congrArg (fun m => (funnyRightUnitorTo A').map m)
      (funnyMap_right f (CatFunctor.id terminalCat) a termId)
    have h2 := funnyRightUnitorTo_right A' (f.obj a)
    have h3 := (f.map_id a).symm
    have h4 := congrArg (fun m => f.map m) (funnyRightUnitorTo_right A a).symm
    exact h1.trans (h2.trans (h3.trans h4))

private lemma funnyPentagon (A B C D : SmallCat) :
    CatFunctor.comp (funnyMap (funnyAssoc A B C).toFun (CatFunctor.id D))
      (CatFunctor.comp (funnyAssoc A (funnyProd B C) D).toFun
        (funnyMap (CatFunctor.id A) (funnyAssoc B C D).toFun)) =
      CatFunctor.comp (funnyAssoc (funnyProd A B) C D).toFun
        (funnyAssoc A B (funnyProd C D)).toFun := by
  let L := CatFunctor.comp (funnyMap (funnyAssoc A B C).toFun (CatFunctor.id D))
    (CatFunctor.comp (funnyAssoc A (funnyProd B C) D).toFun
      (funnyMap (CatFunctor.id A) (funnyAssoc B C D).toFun))
  let R := CatFunctor.comp (funnyAssoc (funnyProd A B) C D).toFun
    (funnyAssoc A B (funnyProd C D)).toFun
  change L = R
  apply funny_ext_left
  · intro p; rfl
  · intro p₁ p₂ u c d
    let F' : CatFunctor (funnyProd A B) (funnyProd A (funnyProd B (funnyProd C D))) :=
      { obj := fun p => (p.1, (p.2, (c, d)))
        map := fun v => L.map (funnyLeft (funnyProd (funnyProd A B) C) D (funnyLeft (funnyProd A B) C v c) d)
        map_id := fun p =>
          (congrArg (fun k => L.map (funnyLeft (funnyProd (funnyProd A B) C) D k d))
            (funnyLeft_id (funnyProd A B) C p c)).trans
            ((congrArg (fun k => L.map k) (funnyLeft_id (funnyProd (funnyProd A B) C) D (p, c) d)).trans
              (L.map_id ((p, c), d)))
        map_comp := fun v₁ v₂ =>
          (congrArg (fun k => L.map (funnyLeft (funnyProd (funnyProd A B) C) D k d))
            (funnyLeft_comp (funnyProd A B) C v₁ v₂ c)).trans
            ((congrArg (fun k => L.map k)
              (funnyLeft_comp (funnyProd (funnyProd A B) C) D
                (funnyLeft (funnyProd A B) C v₁ c) (funnyLeft (funnyProd A B) C v₂ c) d)).trans
              (L.map_comp
                (funnyLeft (funnyProd (funnyProd A B) C) D (funnyLeft (funnyProd A B) C v₁ c) d)
                (funnyLeft (funnyProd (funnyProd A B) C) D (funnyLeft (funnyProd A B) C v₂ c) d))) }
    let G' : CatFunctor (funnyProd A B) (funnyProd A (funnyProd B (funnyProd C D))) :=
      { obj := fun p => (p.1, (p.2, (c, d)))
        map := fun v => R.map (funnyLeft (funnyProd (funnyProd A B) C) D (funnyLeft (funnyProd A B) C v c) d)
        map_id := fun p =>
          (congrArg (fun k => R.map (funnyLeft (funnyProd (funnyProd A B) C) D k d))
            (funnyLeft_id (funnyProd A B) C p c)).trans
            ((congrArg (fun k => R.map k) (funnyLeft_id (funnyProd (funnyProd A B) C) D (p, c) d)).trans
              (R.map_id ((p, c), d)))
        map_comp := fun v₁ v₂ =>
          (congrArg (fun k => R.map (funnyLeft (funnyProd (funnyProd A B) C) D k d))
            (funnyLeft_comp (funnyProd A B) C v₁ v₂ c)).trans
            ((congrArg (fun k => R.map k)
              (funnyLeft_comp (funnyProd (funnyProd A B) C) D
                (funnyLeft (funnyProd A B) C v₁ c) (funnyLeft (funnyProd A B) C v₂ c) d)).trans
              (R.map_comp
                (funnyLeft (funnyProd (funnyProd A B) C) D (funnyLeft (funnyProd A B) C v₁ c) d)
                (funnyLeft (funnyProd (funnyProd A B) C) D (funnyLeft (funnyProd A B) C v₂ c) d))) }
    have heq : F' = G' := by
      apply funny_ext
      · intro p; rfl
      · intro a₁ a₂ f b
        apply heq_of_eq
        have hL1 := funnyMap_left (funnyAssocTo A B C) (CatFunctor.id D)
          (funnyLeft (funnyProd A B) C (funnyLeft A B f b) c) d
        have hL2 := congrArg (fun k => funnyLeft (funnyProd A (funnyProd B C)) D k d)
          (funnyAssocTo_left_left A B C f b c)
        have hL3 := funnyAssocTo_left_left A (funnyProd B C) D f (b, c) d
        have hL4 := funnyMap_left (CatFunctor.id A) (funnyAssocTo B C D) f ((b, c), d)
        have hR1 := funnyAssocTo_left_left (funnyProd A B) C D (funnyLeft A B f b) c d
        have hR2 := funnyAssocTo_left_left A B (funnyProd C D) f b (c, d)
        have s1 := congrArg (fun k => (funnyMap (CatFunctor.id A) (funnyAssocTo B C D)).map
          ((funnyAssocTo A (funnyProd B C) D).map k)) (hL1.trans hL2)
        have s2 := congrArg (fun k => (funnyMap (CatFunctor.id A) (funnyAssocTo B C D)).map k) hL3
        have s3 := congrArg (fun k => (funnyAssocTo A B (funnyProd C D)).map k) hR1.symm
        exact s1.trans (s2.trans (hL4.trans (hR2.symm.trans s3)))
      · intro a b₁ b₂ g
        apply heq_of_eq
        have hL1 := funnyMap_left (funnyAssocTo A B C) (CatFunctor.id D)
          (funnyLeft (funnyProd A B) C (funnyRight A B a g) c) d
        have hL2 := congrArg (fun k => funnyLeft (funnyProd A (funnyProd B C)) D k d)
          (funnyAssocTo_left_right A B C a g c)
        have hL3 := funnyAssocTo_left_right A (funnyProd B C) D a (funnyLeft B C g c) d
        have hL4 := funnyMap_right (CatFunctor.id A) (funnyAssocTo B C D) a
          (funnyLeft (funnyProd B C) D (funnyLeft B C g c) d)
        have hL5 := congrArg (fun k => funnyRight A (funnyProd B (funnyProd C D)) a k)
          (funnyAssocTo_left_left B C D g c d)
        have hR1 := funnyAssocTo_left_left (funnyProd A B) C D (funnyRight A B a g) c d
        have hR2 := funnyAssocTo_left_right A B (funnyProd C D) a g (c, d)
        have s1 := congrArg (fun k => (funnyMap (CatFunctor.id A) (funnyAssocTo B C D)).map
          ((funnyAssocTo A (funnyProd B C) D).map k)) (hL1.trans hL2)
        have s2 := congrArg (fun k => (funnyMap (CatFunctor.id A) (funnyAssocTo B C D)).map k) hL3
        have s3 := congrArg (fun k => (funnyAssocTo A B (funnyProd C D)).map k) hR1.symm
        exact s1.trans (s2.trans ((hL4.trans hL5).trans (hR2.symm.trans s3)))
    have hmap : ∀ {X Y : CatFunctor (funnyProd A B) (funnyProd A (funnyProd B (funnyProd C D)))},
        X = Y → HEq (X.map u) (Y.map u) := by
      rintro X _ rfl; exact HEq.rfl
    exact hmap heq
  · intro p c₁ c₂ h d
    cases p with | mk a b =>
    apply heq_of_eq
    have hL1 := funnyMap_left (funnyAssocTo A B C) (CatFunctor.id D)
      (funnyRight (funnyProd A B) C (a, b) h) d
    have hL2 := congrArg (fun k => funnyLeft (funnyProd A (funnyProd B C)) D k d)
      (funnyAssocTo_right A B C a b h)
    have hL3 := funnyAssocTo_left_right A (funnyProd B C) D a (funnyRight B C b h) d
    have hL4 := funnyMap_right (CatFunctor.id A) (funnyAssocTo B C D) a
      (funnyLeft (funnyProd B C) D (funnyRight B C b h) d)
    have hL5 := congrArg (fun k => funnyRight A (funnyProd B (funnyProd C D)) a k)
      (funnyAssocTo_left_right B C D b h d)
    have hR1 := funnyAssocTo_left_right (funnyProd A B) C D (a, b) h d
    have hR2 := funnyAssocTo_right A B (funnyProd C D) a b (funnyLeft C D h d)
    have s1 := congrArg (fun k => (funnyMap (CatFunctor.id A) (funnyAssocTo B C D)).map
      ((funnyAssocTo A (funnyProd B C) D).map k)) (hL1.trans hL2)
    have s2 := congrArg (fun k => (funnyMap (CatFunctor.id A) (funnyAssocTo B C D)).map k) hL3
    have s3 := congrArg (fun k => (funnyAssocTo A B (funnyProd C D)).map k) hR1.symm
    exact s1.trans (s2.trans ((hL4.trans hL5).trans (hR2.symm.trans s3)))
  · intro p c d₁ d₂ k
    cases p with | mk a b =>
    apply heq_of_eq
    have hL1 := funnyMap_right (funnyAssocTo A B C) (CatFunctor.id D) ((a, b), c) k
    have hL2 := funnyAssocTo_right A (funnyProd B C) D a (b, c) k
    have hL3 := funnyMap_right (CatFunctor.id A) (funnyAssocTo B C D) a
      (funnyRight (funnyProd B C) D (b, c) k)
    have hL4 := congrArg (fun m => funnyRight A (funnyProd B (funnyProd C D)) a m)
      (funnyAssocTo_right B C D b c k)
    have hR1 := funnyAssocTo_right (funnyProd A B) C D (a, b) c k
    have hR2 := funnyAssocTo_right A B (funnyProd C D) a b (funnyRight C D c k)
    have s1 := congrArg (fun m => (funnyMap (CatFunctor.id A) (funnyAssocTo B C D)).map
      ((funnyAssocTo A (funnyProd B C) D).map m)) hL1
    have s2 := congrArg (fun m => (funnyMap (CatFunctor.id A) (funnyAssocTo B C D)).map m) hL2
    have s3 := congrArg (fun m => (funnyAssocTo A B (funnyProd C D)).map m) hR1.symm
    exact s1.trans (s2.trans ((hL3.trans hL4).trans (hR2.symm.trans s3)))

private lemma funnyTriangle (A B : SmallCat) :
    CatFunctor.comp (funnyAssoc A terminalCat B).toFun
      (funnyMap (CatFunctor.id A) (funnyLeftUnitor B).toFun) =
      funnyMap (funnyRightUnitor A).toFun (CatFunctor.id B) := by
  apply funny_ext_left
  · intro p; rfl
  · intro a₁ a₂ f u b
    cases u
    apply heq_of_eq
    have h1 := congrArg (fun k => (funnyMap (CatFunctor.id A) (funnyLeftUnitorTo B)).map k)
      (funnyAssocTo_left_left A terminalCat B f PUnit.unit b)
    have h2 := funnyMap_left (CatFunctor.id A) (funnyLeftUnitorTo B) f (PUnit.unit, b)
    have h3 := congrArg (fun k => funnyLeft A B k b) (funnyRightUnitorTo_left A f PUnit.unit).symm
    have h4 := (funnyMap_left (funnyRightUnitorTo A) (CatFunctor.id B)
      (funnyLeft A terminalCat f PUnit.unit) b).symm
    exact h1.trans (h2.trans (h3.trans h4))
  · intro a u₁ u₂ k b
    cases u₁; cases u₂; cases k
    apply heq_of_eq
    have h1 := congrArg (fun m => (funnyMap (CatFunctor.id A) (funnyLeftUnitorTo B)).map m)
      (funnyAssocTo_left_right A terminalCat B a termId b)
    have h2 := funnyMap_right (CatFunctor.id A) (funnyLeftUnitorTo B) a
      (funnyLeft terminalCat B termId b)
    have h3 := congrArg (fun m => funnyRight A B a m) (funnyLeftUnitorTo_left B b)
    have h4 := (funnyRight_id A B a b).trans (funnyLeft_id A B a b).symm
    have h5 := congrArg (fun m => funnyLeft A B m b) (funnyRightUnitorTo_right A a).symm
    have h6 := (funnyMap_left (funnyRightUnitorTo A) (CatFunctor.id B)
      (funnyRight A terminalCat a termId) b).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
  · intro a u b₁ b₂ g
    cases u
    apply heq_of_eq
    have h1 := congrArg (fun m => (funnyMap (CatFunctor.id A) (funnyLeftUnitorTo B)).map m)
      (funnyAssocTo_right A terminalCat B a PUnit.unit g)
    have h2 := funnyMap_right (CatFunctor.id A) (funnyLeftUnitorTo B) a
      (funnyRight terminalCat B PUnit.unit g)
    have h3 := congrArg (fun m => funnyRight A B a m) (funnyLeftUnitorTo_right B PUnit.unit g)
    have h4 := (funnyMap_right (funnyRightUnitorTo A) (CatFunctor.id B) (a, PUnit.unit) g).symm
    exact h1.trans (h2.trans (h3.trans h4))

/-! ### Unnatural functor category and adjunctions for `M_funny` -/

private def unnatFunCat (B C : SmallCat) : SmallCat where
  Obj := CatFunctor B C
  Hom F G := ∀ b : B.Obj, C.Hom (F.obj b) (G.obj b)
  id F := fun b => C.id (F.obj b)
  comp α β := fun b => C.comp (α b) (β b)
  id_comp α := funext fun b => C.id_comp (α b)
  comp_id α := funext fun b => C.comp_id (α b)
  comp_assoc α β γ := funext fun b => C.comp_assoc (α b) (β b) (γ b)

private def funnyRAdjTo {A B C : SmallCat} (F : CatFunctor (funnyProd A B) C) :
    CatFunctor A (unnatFunCat B C) where
  obj a :=
    { obj := fun b => F.obj (a, b)
      map := fun g => F.map (funnyRight A B a g)
      map_id := fun b => (congrArg (fun k => F.map k) (funnyRight_id A B a b)).trans (F.map_id (a, b))
      map_comp := fun g g' =>
        (congrArg (fun k => F.map k) (funnyRight_comp A B a g g')).trans
          (F.map_comp (funnyRight A B a g) (funnyRight A B a g')) }
  map f := fun b => F.map (funnyLeft A B f b)
  map_id a := funext fun b =>
    (congrArg (fun k => F.map k) (funnyLeft_id A B a b)).trans (F.map_id (a, b))
  map_comp f f' := funext fun b =>
    (congrArg (fun k => F.map k) (funnyLeft_comp A B f f' b)).trans
      (F.map_comp (funnyLeft A B f b) (funnyLeft A B f' b))

private def funnyRAdjInv {A B C : SmallCat} (G : CatFunctor A (unnatFunCat B C)) :
    CatFunctor (funnyProd A B) C :=
  funnyLift
    (fun a b => (G.obj a).obj b)
    (fun f b => G.map f b)
    (fun a g => (G.obj a).map g)
    (fun a b => by rw [G.map_id]; rfl)
    (fun f f' b => by rw [G.map_comp]; rfl)
    (fun a b => (G.obj a).map_id b)
    (fun a g g' => (G.obj a).map_comp g g')

private lemma funnyRAdjInv_left {A B C : SmallCat} (G : CatFunctor A (unnatFunCat B C))
    {a₁ a₂ : A.Obj} (f : A.Hom a₁ a₂) (b : B.Obj) :
    (funnyRAdjInv G).map (funnyLeft A B f b) = G.map f b :=
  funnyLift_left _ _ _ _ _ _ _ f b

private lemma funnyRAdjInv_right {A B C : SmallCat} (G : CatFunctor A (unnatFunCat B C))
    (a : A.Obj) {b₁ b₂ : B.Obj} (g : B.Hom b₁ b₂) :
    (funnyRAdjInv G).map (funnyRight A B a g) = (G.obj a).map g :=
  funnyLift_right _ _ _ _ _ _ _ a g

private def funnyRAdj (A B C : SmallCat) :
    CatFunctor (funnyProd A B) C ≃ CatFunctor A (unnatFunCat B C) where
  toFun := funnyRAdjTo
  invFun := funnyRAdjInv
  left_inv F := by
    apply funny_ext
    · intro p; rfl
    · intro a₁ a₂ f b
      exact heq_of_eq (funnyRAdjInv_left (funnyRAdjTo F) f b)
    · intro a b₁ b₂ g
      exact heq_of_eq (funnyRAdjInv_right (funnyRAdjTo F) a g)
  right_inv G := by
    have hobj : ∀ a, (funnyRAdjTo (funnyRAdjInv G)).obj a = G.obj a := by
      intro a
      apply catFunctor_ext
      · intro b; rfl
      · intro b₁ b₂ g
        exact heq_of_eq (funnyRAdjInv_right G a g)
    apply catFunctor_ext hobj
    intro a₁ a₂ f
    have h1 := hobj a₁
    have h2 := hobj a₂
    have heq : ∀ (X Y : CatFunctor B C) (hX : X = G.obj a₁) (hY : Y = G.obj a₂)
        (α : ∀ b, C.Hom (X.obj b) (Y.obj b))
        (β : ∀ b, C.Hom ((G.obj a₁).obj b) ((G.obj a₂).obj b)),
        (∀ b, HEq (α b) (β b)) → HEq α β := by
      rintro _ _ rfl rfl α β h
      exact heq_of_eq (funext fun b => eq_of_heq (h b))
    apply heq _ _ h1 h2
    intro b
    exact heq_of_eq (funnyRAdjInv_left G f b)

private lemma funnyRAdj_nat {A₁ A₂ B C : SmallCat}
    (f : CatFunctor A₁ A₂) (g : CatFunctor (funnyProd A₂ B) C) :
    funnyRAdj A₁ B C (CatFunctor.comp (funnyMap f (CatFunctor.id B)) g) =
      CatFunctor.comp f (funnyRAdj A₂ B C g) := by
  have hobj : ∀ a, (funnyRAdj A₁ B C (CatFunctor.comp (funnyMap f (CatFunctor.id B)) g)).obj a =
      (CatFunctor.comp f (funnyRAdj A₂ B C g)).obj a := by
    intro a
    apply catFunctor_ext
    · intro b; rfl
    · intro b₁ b₂ h
      exact heq_of_eq (congrArg (fun k => g.map k) (funnyMap_right f (CatFunctor.id B) a h))
  apply catFunctor_ext hobj
  intro a₁ a₂ k
  have h1 := hobj a₁
  have h2 := hobj a₂
  have heq : ∀ (X Y X' Y' : CatFunctor B C) (hX : X = X') (hY : Y = Y')
      (α : ∀ b, C.Hom (X.obj b) (Y.obj b)) (β : ∀ b, C.Hom (X'.obj b) (Y'.obj b)),
      (∀ b, HEq (α b) (β b)) → HEq α β := by
    rintro _ _ _ _ rfl rfl α β h
    exact heq_of_eq (funext fun b => eq_of_heq (h b))
  apply heq _ _ _ _ h1 h2
  intro b
  exact heq_of_eq (congrArg (fun m => g.map m) (funnyMap_left f (CatFunctor.id B) k b))

private def funnySwap (A B : SmallCat) : CatFunctor (funnyProd A B) (funnyProd B A) :=
  funnyLift
    (fun a b => (b, a))
    (fun f b => funnyRight B A b f)
    (fun a g => funnyLeft B A g a)
    (fun a b => funnyRight_id B A b a)
    (fun f f' b => funnyRight_comp B A b f f')
    (fun a b => funnyLeft_id B A b a)
    (fun a g g' => funnyLeft_comp B A g g' a)

private lemma funnySwap_left (A B : SmallCat) {a₁ a₂ : A.Obj} (f : A.Hom a₁ a₂) (b : B.Obj) :
    (funnySwap A B).map (funnyLeft A B f b) = funnyRight B A b f :=
  funnyLift_left _ _ _ _ _ _ _ f b

private lemma funnySwap_right (A B : SmallCat) (a : A.Obj) {b₁ b₂ : B.Obj} (g : B.Hom b₁ b₂) :
    (funnySwap A B).map (funnyRight A B a g) = funnyLeft B A g a :=
  funnyLift_right _ _ _ _ _ _ _ a g

private lemma funnySwap_comp_swap (A B : SmallCat) :
    CatFunctor.comp (funnySwap A B) (funnySwap B A) = CatFunctor.id (funnyProd A B) := by
  apply funny_ext
  · intro p; rfl
  · intro a₁ a₂ f b
    exact heq_of_eq
      ((congrArg (fun k => (funnySwap B A).map k) (funnySwap_left A B f b)).trans
        (funnySwap_right B A b f))
  · intro a b₁ b₂ g
    exact heq_of_eq
      ((congrArg (fun k => (funnySwap B A).map k) (funnySwap_right A B a g)).trans
        (funnySwap_left B A g a))

private def funnySwapEquiv (A B C : SmallCat) :
    CatFunctor (funnyProd A B) C ≃ CatFunctor (funnyProd B A) C where
  toFun F := CatFunctor.comp (funnySwap B A) F
  invFun G := CatFunctor.comp (funnySwap A B) G
  left_inv F := by
    change CatFunctor.comp (CatFunctor.comp (funnySwap A B) (funnySwap B A)) F = F
    rw [funnySwap_comp_swap, catFunctor_id_comp]
  right_inv G := by
    change CatFunctor.comp (CatFunctor.comp (funnySwap B A) (funnySwap A B)) G = G
    rw [funnySwap_comp_swap, catFunctor_id_comp]

private def funnyLAdj (A B C : SmallCat) :
    CatFunctor (funnyProd A B) C ≃ CatFunctor B (unnatFunCat A C) :=
  (funnySwapEquiv A B C).trans (funnyRAdj B A C)

private lemma funnyLAdj_nat {A B₁ B₂ C : SmallCat}
    (f : CatFunctor B₁ B₂) (g : CatFunctor (funnyProd A B₂) C) :
    funnyLAdj A B₁ C (CatFunctor.comp (funnyMap (CatFunctor.id A) f) g) =
      CatFunctor.comp f (funnyLAdj A B₂ C g) := by
  change funnyRAdj B₁ A C (CatFunctor.comp (funnySwap B₁ A)
      (CatFunctor.comp (funnyMap (CatFunctor.id A) f) g)) =
    CatFunctor.comp f (funnyRAdj B₂ A C (CatFunctor.comp (funnySwap B₂ A) g))
  have hsw : CatFunctor.comp (funnySwap B₁ A) (funnyMap (CatFunctor.id A) f) =
      CatFunctor.comp (funnyMap f (CatFunctor.id A)) (funnySwap B₂ A) := by
    apply funny_ext
    · intro p; rfl
    · intro b₁ b₂ u a
      apply heq_of_eq
      have h1 := congrArg (fun m => (funnyMap (CatFunctor.id A) f).map m) (funnySwap_left B₁ A u a)
      have h2 := funnyMap_right (CatFunctor.id A) f a u
      have h3 := (funnySwap_left B₂ A (f.map u) a).symm
      have h4 := congrArg (fun m => (funnySwap B₂ A).map m)
        (funnyMap_left f (CatFunctor.id A) u a).symm
      exact h1.trans (h2.trans (h3.trans h4))
    · intro b a₁ a₂ v
      apply heq_of_eq
      have h1 := congrArg (fun m => (funnyMap (CatFunctor.id A) f).map m) (funnySwap_right B₁ A b v)
      have h2 := funnyMap_left (CatFunctor.id A) f v b
      have h3 := (funnySwap_right B₂ A (f.obj b) v).symm
      have h4 := congrArg (fun m => (funnySwap B₂ A).map m)
        (funnyMap_right f (CatFunctor.id A) b v).symm
      exact h1.trans (h2.trans (h3.trans h4))
  have hcomp : CatFunctor.comp (funnySwap B₁ A) (CatFunctor.comp (funnyMap (CatFunctor.id A) f) g) =
      CatFunctor.comp (funnyMap f (CatFunctor.id A)) (CatFunctor.comp (funnySwap B₂ A) g) := by
    calc
      CatFunctor.comp (funnySwap B₁ A) (CatFunctor.comp (funnyMap (CatFunctor.id A) f) g)
        = CatFunctor.comp (CatFunctor.comp (funnySwap B₁ A) (funnyMap (CatFunctor.id A) f)) g := rfl
      _ = CatFunctor.comp (CatFunctor.comp (funnyMap f (CatFunctor.id A)) (funnySwap B₂ A)) g := by
          rw [hsw]
      _ = CatFunctor.comp (funnyMap f (CatFunctor.id A)) (CatFunctor.comp (funnySwap B₂ A) g) := rfl
  rw [hcomp]
  exact funnyRAdj_nat f (CatFunctor.comp (funnySwap B₂ A) g)

private def M_funny : MonoidalBiclosedCat where
  tensor := funnyProd
  tensorMap := funnyMap
  tensorMap_id := funnyMap_id
  tensorMap_comp := funnyMap_comp
  unit := terminalCat
  assoc := funnyAssoc
  assoc_nat := funnyAssoc_nat
  leftUnitor := funnyLeftUnitor
  leftUnitor_nat := funnyLeftUnitor_nat
  rightUnitor := funnyRightUnitor
  rightUnitor_nat := funnyRightUnitor_nat
  pentagon := funnyPentagon
  triangle := funnyTriangle
  rHom := unnatFunCat
  rAdj := funnyRAdj
  rAdj_nat := funnyRAdj_nat
  lHom := unnatFunCat
  lAdj := funnyLAdj
  lAdj_nat := funnyLAdj_nat

end OMA.Proof_mo_425328_R1_H2

theorem OMA.solution : OMA.R_mo_425328_R1.H2 :=
  ⟨OMA.Proof_mo_425328_R1_H2.M_cart, OMA.Proof_mo_425328_R1_H2.M_funny,
    fun _ _ => rfl, fun _ _ => rfl⟩
