import Mathlib.Logic.Equiv.Defs

/-!
# Formalization of MO-346405: Closed Modules over Closed Monoidal Categories and Quillen Modules

Let `C` be a closed monoidal category and `D` a right `C`-module category with action
`⊗ : D × C → D`. Following Hovey (*Model Categories*, Definitions 4.1.6, 4.2.1, and 4.2.18):

1. A **closed `C`-module** structure on `D` equips the action `⊗ : D × C → D` with **both**
   right adjoints in each variable (an adjunction of two variables):
   - a **cotensor** (powering) `cotensor : C^op × D → D` with natural bijections
     `D(d ⊗ c, e) ≃ D(d, cotensor c e)`, and
   - an **enriched hom** (mapping object) `mapObj : D^op × D → C` with natural bijections
     `D(d ⊗ c, e) ≃ C(c, mapObj d e)`.
2. Every closed `C`-module canonically induces:
   - cotensor associativity and unit isomorphisms
     `cotensor (c₁ ⊗ c₂) e ≅ cotensor c₁ (cotensor c₂ e)` and `cotensor I e ≅ e`,
   - enriched tensor-hom and cotensor-hom isomorphisms
     `mapObj (d ⊗ c) e ≅ homL c (mapObj d e)` and
     `mapObj d (cotensor c e) ≅ homR c (mapObj d e)`,
   - underlying hom recovery `C(I, mapObj d e) ≃ D(d, e)`,
   - canonical `C`-enriched unit and composition satisfying left and right unit laws, and
   - **Hovey's Lemma 4.2.2**: canonical bijections between lifts in a pushout-product square,
     a pullback-cotensor square, and a pullback-enriched-hom square.
3. Every `M`-model category (`QuillenModule`, where `⊗ : N × M → N` is a Quillen bifunctor)
   forgets its model structure to a `ClosedModule` preserving the exact underlying `RightModule`
   and satisfying the corresponding pullback-cotensor and pullback-enriched-hom lifting properties.
4. Non-degenerate witnesses:
   - Positive witness: the Boolean Heyting-algebra category forms a non-trivial `QuillenModule`
     over itself whose underlying `ClosedModule` has distinct objects and non-trivial cotensor
     and enriched hom.
   - Two independent negative witnesses over the same closed monoidal category `boolClosedMonoidal`:
     `discreteBoolModule` admits a cotensor but **no** enriched hom, while `natOrderModule`
     admits an enriched hom but **no** cotensor.
-/

namespace OMA.S_mo_346405

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- An isomorphism in a small category. -/
structure CatIso (C : SmallCat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id X
  inv_hom : C.comp inv hom = C.id Y

/-- A monoidal category. -/
structure MonoidalCat extends SmallCat where
  tensorObj : Obj → Obj → Obj
  tensorMap : ∀ {X₁ Y₁ X₂ Y₂}, Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y, tensorMap (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂} (f₁ : Hom X₁ Y₁) (g₁ : Hom Y₁ Z₁)
    (f₂ : Hom X₂ Y₂) (g₂ : Hom Y₂ Z₂),
    tensorMap (comp f₁ g₁) (comp f₂ g₂) = comp (tensorMap f₁ f₂) (tensorMap g₁ g₂)
  unit : Obj
  assoc : ∀ X Y Z, CatIso toSmallCat (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assoc_nat : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃} (f : Hom X₁ Y₁) (g : Hom X₂ Y₂) (h : Hom X₃ Y₃),
    comp (tensorMap (tensorMap f g) h) (assoc Y₁ Y₂ Y₃).hom =
      comp (assoc X₁ X₂ X₃).hom (tensorMap f (tensorMap g h))
  leftUnitor : ∀ X, CatIso toSmallCat (tensorObj unit X) X
  leftUnitor_nat : ∀ {X Y} (f : Hom X Y),
    comp (tensorMap (id unit) f) (leftUnitor Y).hom = comp (leftUnitor X).hom f
  rightUnitor : ∀ X, CatIso toSmallCat (tensorObj X unit) X
  rightUnitor_nat : ∀ {X Y} (f : Hom X Y),
    comp (tensorMap f (id unit)) (rightUnitor Y).hom = comp (rightUnitor X).hom f

/-- A closed monoidal category, carrying both right internal hom (`- ⊗ Y ⊣ homR Y -`)
    and left internal hom (`X ⊗ - ⊣ homL X -`). -/
structure ClosedMonoidalCat extends MonoidalCat where
  homR : Obj → Obj → Obj
  adjR : ∀ X Y Z, Equiv (Hom (tensorObj X Y) Z) (Hom X (homR Y Z))
  adjR_nat_left : ∀ {X' X Y Z} (f : Hom X' X) (g : Hom (tensorObj X Y) Z),
    adjR X' Y Z (comp (tensorMap f (id Y)) g) = comp f (adjR X Y Z g)
  homL : Obj → Obj → Obj
  adjL : ∀ X Y Z, Equiv (Hom (tensorObj X Y) Z) (Hom Y (homL X Z))
  adjL_nat_left : ∀ {X Y' Y Z} (f : Hom Y' Y) (g : Hom (tensorObj X Y) Z),
    adjL X Y' Z (comp (tensorMap (id X) f) g) = comp f (adjL X Y Z g)

/-- A right module category `D` over a monoidal category `C` (bare module structure,
    before requiring closedness). -/
structure RightModule (C : MonoidalCat) where
  D : SmallCat
  actObj : D.Obj → C.Obj → D.Obj
  actMap : ∀ {d₁ d₂ c₁ c₂}, D.Hom d₁ d₂ → C.Hom c₁ c₂ → D.Hom (actObj d₁ c₁) (actObj d₂ c₂)
  act_id : ∀ d c, actMap (D.id d) (C.id c) = D.id (actObj d c)
  act_comp : ∀ {d₁ d₂ d₃ c₁ c₂ c₃} (f₁ : D.Hom d₁ d₂) (g₁ : D.Hom d₂ d₃)
    (f₂ : C.Hom c₁ c₂) (g₂ : C.Hom c₂ c₃),
    actMap (D.comp f₁ g₁) (C.comp f₂ g₂) = D.comp (actMap f₁ f₂) (actMap g₁ g₂)
  modAssoc : ∀ d c₁ c₂, CatIso D (actObj (actObj d c₁) c₂) (actObj d (C.tensorObj c₁ c₂))
  modAssoc_nat : ∀ {d₁ d₂ c₁ c₁' c₂ c₂'} (f : D.Hom d₁ d₂) (g : C.Hom c₁ c₁') (h : C.Hom c₂ c₂'),
    D.comp (actMap (actMap f g) h) (modAssoc d₂ c₁' c₂').hom =
      D.comp (modAssoc d₁ c₁ c₂).hom (actMap f (C.tensorMap g h))
  modUnit : ∀ d, CatIso D (actObj d C.unit) d
  modUnit_nat : ∀ {d₁ d₂} (f : D.Hom d₁ d₂),
    D.comp (actMap f (C.id C.unit)) (modUnit d₂).hom = D.comp (modUnit d₁).hom f
  mod_triangle_left : ∀ d c,
    D.comp (modAssoc d C.unit c).hom (actMap (D.id d) (C.leftUnitor c).hom) =
      actMap (modUnit d).hom (C.id c)
  mod_triangle_right : ∀ d c,
    D.comp (modAssoc d c C.unit).hom (actMap (D.id d) (C.rightUnitor c).hom) =
      (modUnit (actObj d c)).hom

/-- Right adjoint to `- ⊗ c : D → D` (cotensor / powering). -/
structure HasCotensor {C : MonoidalCat} (M : RightModule C) where
  cotensor : C.Obj → M.D.Obj → M.D.Obj
  adjCotensor : ∀ d c e, Equiv (M.D.Hom (M.actObj d c) e) (M.D.Hom d (cotensor c e))
  adjCotensor_nat_left : ∀ {d' d c e} (f : M.D.Hom d' d) (g : M.D.Hom (M.actObj d c) e),
    adjCotensor d' c e (M.D.comp (M.actMap f (C.id c)) g) = M.D.comp f (adjCotensor d c e g)

/-- Right adjoint to `d ⊗ - : C → D` (enriched hom / mapping object in `C`). -/
structure HasEnrichedHom {C : MonoidalCat} (M : RightModule C) where
  mapObj : M.D.Obj → M.D.Obj → C.Obj
  adjMap : ∀ d c e, Equiv (M.D.Hom (M.actObj d c) e) (C.Hom c (mapObj d e))
  adjMap_nat_left : ∀ {d c' c e} (f : C.Hom c' c) (g : M.D.Hom (M.actObj d c) e),
    adjMap d c' e (M.D.comp (M.actMap (M.D.id d) f) g) = C.comp f (adjMap d c e g)

/-- A **closed `C`-module** (Hovey, Definition 4.1.6): a right `C`-module whose action
    `⊗ : D × C → D` is an adjunction of two variables, i.e., admits both cotensors and
    `C`-enriched homs. -/
structure ClosedModule (C : ClosedMonoidalCat) extends RightModule C.toMonoidalCat where
  cotensorData : HasCotensor toRightModule
  enrichedHomData : HasEnrichedHom toRightModule

namespace ClosedModule

variable {C : ClosedMonoidalCat} (M : ClosedModule C)

/-- Cotensor evaluation `cotensor c e ⊗ c → e`. -/
def cotensorEv (c : C.Obj) (e : M.D.Obj) :
    M.D.Hom (M.actObj (M.cotensorData.cotensor c e) c) e :=
  (M.cotensorData.adjCotensor (M.cotensorData.cotensor c e) c e).symm
    (M.D.id (M.cotensorData.cotensor c e))

/-- Covariant action of cotensor on morphisms in `D`. -/
def cotensorMapR (c : C.Obj) {e₁ e₂ : M.D.Obj} (p : M.D.Hom e₁ e₂) :
    M.D.Hom (M.cotensorData.cotensor c e₁) (M.cotensorData.cotensor c e₂) :=
  M.cotensorData.adjCotensor (M.cotensorData.cotensor c e₁) c e₂
    (M.D.comp (M.cotensorEv c e₁) p)

/-- Contravariant action of cotensor on morphisms in `C`. -/
def cotensorMapL {c₁ c₂ : C.Obj} (j : C.Hom c₁ c₂) (e : M.D.Obj) :
    M.D.Hom (M.cotensorData.cotensor c₂ e) (M.cotensorData.cotensor c₁ e) :=
  M.cotensorData.adjCotensor (M.cotensorData.cotensor c₂ e) c₁ e
    (M.D.comp (M.actMap (M.D.id (M.cotensorData.cotensor c₂ e)) j) (M.cotensorEv c₂ e))

/-- Enriched hom evaluation `d ⊗ mapObj d e → e`. -/
def mapEv (d e : M.D.Obj) :
    M.D.Hom (M.actObj d (M.enrichedHomData.mapObj d e)) e :=
  (M.enrichedHomData.adjMap d (M.enrichedHomData.mapObj d e) e).symm
    (C.id (M.enrichedHomData.mapObj d e))

/-- Covariant action of `mapObj` in the second variable. -/
def mapMapR (d : M.D.Obj) {e₁ e₂ : M.D.Obj} (p : M.D.Hom e₁ e₂) :
    C.Hom (M.enrichedHomData.mapObj d e₁) (M.enrichedHomData.mapObj d e₂) :=
  M.enrichedHomData.adjMap d (M.enrichedHomData.mapObj d e₁) e₂
    (M.D.comp (M.mapEv d e₁) p)

/-- Contravariant action of `mapObj` in the first variable. -/
def mapMapL {d₁ d₂ : M.D.Obj} (i : M.D.Hom d₁ d₂) (e : M.D.Obj) :
    C.Hom (M.enrichedHomData.mapObj d₂ e) (M.enrichedHomData.mapObj d₁ e) :=
  M.enrichedHomData.adjMap d₁ (M.enrichedHomData.mapObj d₂ e) e
    (M.D.comp (M.actMap i (C.id (M.enrichedHomData.mapObj d₂ e))) (M.mapEv d₂ e))

/-- Canonical `C`-enriched unit `I → mapObj d d`. -/
def enrichedUnit (d : M.D.Obj) : C.Hom C.unit (M.enrichedHomData.mapObj d d) :=
  M.enrichedHomData.adjMap d C.unit d (M.modUnit d).hom

/-- Canonical `C`-enriched composition `mapObj d e ⊗ mapObj e f → mapObj d f`. -/
def enrichedComp (d e f : M.D.Obj) :
    C.Hom (C.tensorObj (M.enrichedHomData.mapObj d e) (M.enrichedHomData.mapObj e f))
      (M.enrichedHomData.mapObj d f) :=
  M.enrichedHomData.adjMap d
    (C.tensorObj (M.enrichedHomData.mapObj d e) (M.enrichedHomData.mapObj e f)) f
    (M.D.comp
      (M.modAssoc d (M.enrichedHomData.mapObj d e) (M.enrichedHomData.mapObj e f)).inv
      (M.D.comp
        (M.actMap (M.mapEv d e) (C.id (M.enrichedHomData.mapObj e f)))
        (M.mapEv e f)))

/-- A pushout-product lifting problem for `i : a → b` in `D`, `j : k → l` in `C`,
    and `p : x → y` in `D`. -/
structure PushoutProductProblem {a b x y : M.D.Obj} {k l : C.Obj}
    (i : M.D.Hom a b) (j : C.Hom k l) (p : M.D.Hom x y) where
  f₁ : M.D.Hom (M.actObj a l) x
  f₂ : M.D.Hom (M.actObj b k) x
  g : M.D.Hom (M.actObj b l) y
  compat : M.D.comp (M.actMap (M.D.id a) j) f₁ = M.D.comp (M.actMap i (C.id k)) f₂
  comm₁ : M.D.comp f₁ p = M.D.comp (M.actMap i (C.id l)) g
  comm₂ : M.D.comp f₂ p = M.D.comp (M.actMap (M.D.id b) j) g

/-- A lift for a pushout-product lifting problem. -/
structure PushoutProductLift {a b x y : M.D.Obj} {k l : C.Obj}
    {i : M.D.Hom a b} {j : C.Hom k l} {p : M.D.Hom x y}
    (prob : M.PushoutProductProblem i j p) where
  lift : M.D.Hom (M.actObj b l) x
  left₁ : M.D.comp (M.actMap i (C.id l)) lift = prob.f₁
  left₂ : M.D.comp (M.actMap (M.D.id b) j) lift = prob.f₂
  right : M.D.comp lift p = prob.g

/-- A pullback-cotensor lifting problem for `i` against `cotensor(j, p)`. -/
structure PullbackCotensorProblem {a b x y : M.D.Obj} {k l : C.Obj}
    (i : M.D.Hom a b) (j : C.Hom k l) (p : M.D.Hom x y) where
  u₁ : M.D.Hom a (M.cotensorData.cotensor l x)
  u₂ : M.D.Hom b (M.cotensorData.cotensor k x)
  v : M.D.Hom b (M.cotensorData.cotensor l y)
  compat : M.D.comp u₁ (M.cotensorMapL j x) = M.D.comp i u₂
  comm₁ : M.D.comp u₁ (M.cotensorMapR l p) = M.D.comp i v
  comm₂ : M.D.comp u₂ (M.cotensorMapR k p) = M.D.comp v (M.cotensorMapL j y)

/-- A lift for a pullback-cotensor lifting problem. -/
structure PullbackCotensorLift {a b x y : M.D.Obj} {k l : C.Obj}
    {i : M.D.Hom a b} {j : C.Hom k l} {p : M.D.Hom x y}
    (prob : M.PullbackCotensorProblem i j p) where
  lift : M.D.Hom b (M.cotensorData.cotensor l x)
  left₁ : M.D.comp i lift = prob.u₁
  left₂ : M.D.comp lift (M.cotensorMapL j x) = prob.u₂
  right : M.D.comp lift (M.cotensorMapR l p) = prob.v

/-- A pullback-enriched-hom lifting problem for `j` against `mapObj(i, p)`. -/
structure PullbackMapProblem {a b x y : M.D.Obj} {k l : C.Obj}
    (i : M.D.Hom a b) (j : C.Hom k l) (p : M.D.Hom x y) where
  w₁ : C.Hom l (M.enrichedHomData.mapObj a x)
  w₂ : C.Hom k (M.enrichedHomData.mapObj b x)
  z : C.Hom l (M.enrichedHomData.mapObj b y)
  compat : C.comp j w₁ = C.comp w₂ (M.mapMapL i x)
  comm₁ : C.comp w₁ (M.mapMapR a p) = C.comp z (M.mapMapL i y)
  comm₂ : C.comp w₂ (M.mapMapR b p) = C.comp j z

/-- A lift for a pullback-enriched-hom lifting problem. -/
structure PullbackMapLift {a b x y : M.D.Obj} {k l : C.Obj}
    {i : M.D.Hom a b} {j : C.Hom k l} {p : M.D.Hom x y}
    (prob : M.PullbackMapProblem i j p) where
  lift : C.Hom l (M.enrichedHomData.mapObj b x)
  left₁ : C.comp lift (M.mapMapL i x) = prob.w₁
  left₂ : C.comp j lift = prob.w₂
  right : C.comp lift (M.mapMapR b p) = prob.z

end ClosedModule

/-- Distinguishing classes of morphisms (cofibrations, trivial cofibrations, fibrations,
    trivial fibrations) forming the lifting-relevant data of a model category. -/
structure ModelClasses (C : SmallCat) where
  Cof : ∀ {X Y}, C.Hom X Y → Prop
  TrivCof : ∀ {X Y}, C.Hom X Y → Prop
  Fib : ∀ {X Y}, C.Hom X Y → Prop
  TrivFib : ∀ {X Y}, C.Hom X Y → Prop

/-- An `M`-model category (Quillen module over a monoidal model category `C`, Hovey
    Definition 4.2.18): a closed `C`-module equipped with model classes on `C` and `D`
    whose action is a Quillen bifunctor (satisfying the pushout-product lifting axioms). -/
structure QuillenModule (C : ClosedMonoidalCat) (MC : ModelClasses C.toSmallCat) where
  toClosedModule : ClosedModule C
  MD : ModelClasses toClosedModule.D
  pushout_product_cof_cof :
    ∀ {a b x y : toClosedModule.D.Obj} {k l : C.Obj}
      (i : toClosedModule.D.Hom a b) (j : C.Hom k l) (p : toClosedModule.D.Hom x y),
      MD.Cof i → MC.Cof j → MD.TrivFib p →
      ∀ (prob : toClosedModule.PushoutProductProblem i j p),
        Nonempty (toClosedModule.PushoutProductLift prob)
  pushout_product_trivCof_cof :
    ∀ {a b x y : toClosedModule.D.Obj} {k l : C.Obj}
      (i : toClosedModule.D.Hom a b) (j : C.Hom k l) (p : toClosedModule.D.Hom x y),
      MD.TrivCof i → MC.Cof j → MD.Fib p →
      ∀ (prob : toClosedModule.PushoutProductProblem i j p),
        Nonempty (toClosedModule.PushoutProductLift prob)
  pushout_product_cof_trivCof :
    ∀ {a b x y : toClosedModule.D.Obj} {k l : C.Obj}
      (i : toClosedModule.D.Hom a b) (j : C.Hom k l) (p : toClosedModule.D.Hom x y),
      MD.Cof i → MC.TrivCof j → MD.Fib p →
      ∀ (prob : toClosedModule.PushoutProductProblem i j p),
        Nonempty (toClosedModule.PushoutProductLift prob)

/-! ### Concrete Witnesses -/

/-- Morphisms in the Boolean poset category `(Bool, ≤)`. -/
def BoolLe (a b : Bool) : Type := PLift (a = false ∨ b = true)

/-- The Boolean poset `(Bool, ≤)` as a small category. -/
def boolCat : SmallCat where
  Obj := Bool
  Hom := BoolLe
  id := fun a => ⟨by cases a <;> simp⟩
  comp := fun {X Y Z} f g =>
    ⟨by
      cases X with
      | false => exact Or.inl rfl
      | true =>
        cases f.down with
        | inl h => cases h
        | inr hY =>
          subst hY
          cases g.down with
          | inl h => cases h
          | inr hZ => exact Or.inr hZ⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The Boolean Heyting algebra `(Bool, ≤, &&, true)` as a closed monoidal category. -/
def boolClosedMonoidal : ClosedMonoidalCat where
  toSmallCat := boolCat
  tensorObj := fun a b => a && b
  tensorMap := fun {a₁ b₁ a₂ b₂} f g =>
    ⟨by
      cases a₁ with
      | false => exact Or.inl rfl
      | true =>
        cases a₂ with
        | false => exact Or.inl rfl
        | true =>
          cases f.down with
          | inl h => cases h
          | inr hb₁ =>
            cases g.down with
            | inl h => cases h
            | inr hb₂ => exact Or.inr (by subst hb₁; subst hb₂; rfl)⟩
  tensor_id := fun _ _ => rfl
  tensor_comp := fun _ _ _ _ => rfl
  unit := true
  assoc := fun a b c =>
    { hom := ⟨by cases a <;> cases b <;> cases c <;> simp⟩
      inv := ⟨by cases a <;> cases b <;> cases c <;> simp⟩
      hom_inv := rfl
      inv_hom := rfl }
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun a =>
    { hom := ⟨by cases a <;> simp⟩
      inv := ⟨by cases a <;> simp⟩
      hom_inv := rfl
      inv_hom := rfl }
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun a =>
    { hom := ⟨by cases a <;> simp⟩
      inv := ⟨by cases a <;> simp⟩
      hom_inv := rfl
      inv_hom := rfl }
  rightUnitor_nat := fun _ => rfl
  homR := fun b c => (!b) || c
  adjR := fun a b c =>
    { toFun := fun f =>
        ⟨by
          cases a with
          | false => exact Or.inl rfl
          | true =>
            cases b with
            | false => exact Or.inr rfl
            | true =>
              cases f.down with
              | inl h => cases h
              | inr hc => exact Or.inr (by subst hc; rfl)⟩
      invFun := fun g =>
        ⟨by
          cases a with
          | false => exact Or.inl rfl
          | true =>
            cases b with
            | false => exact Or.inl rfl
            | true =>
              cases g.down with
              | inl h => cases h
              | inr hc => exact Or.inr hc⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  adjR_nat_left := fun _ _ => rfl
  homL := fun a c => (!a) || c
  adjL := fun a b c =>
    { toFun := fun f =>
        ⟨by
          cases b with
          | false => exact Or.inl rfl
          | true =>
            cases a with
            | false => exact Or.inr rfl
            | true =>
              cases f.down with
              | inl h => cases h
              | inr hc => exact Or.inr (by subst hc; rfl)⟩
      invFun := fun g =>
        ⟨by
          cases a with
          | false => exact Or.inl rfl
          | true =>
            cases b with
            | false => exact Or.inl rfl
            | true =>
              cases g.down with
              | inl h => cases h
              | inr hc => exact Or.inr hc⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  adjL_nat_left := fun _ _ => rfl

/-- Discrete 2-object category on `Bool`. -/
def discreteBoolCat : SmallCat where
  Obj := Bool
  Hom := fun a b => PLift (a = b)
  id := fun _ => ⟨rfl⟩
  comp := fun f g => ⟨f.down.trans g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- Negative witness 1: `discreteBoolCat` with trivial right action `d ⊗ c = d` is a valid
    `RightModule` over `boolClosedMonoidal` that has a cotensor but no enriched hom. -/
def discreteBoolModule : RightModule boolClosedMonoidal.toMonoidalCat where
  D := discreteBoolCat
  actObj := fun d _ => d
  actMap := fun f _ => f
  act_id := fun _ _ => rfl
  act_comp := fun _ _ _ _ => rfl
  modAssoc := fun _ _ _ => { hom := ⟨rfl⟩, inv := ⟨rfl⟩, hom_inv := rfl, inv_hom := rfl }
  modAssoc_nat := fun _ _ _ => rfl
  modUnit := fun _ => { hom := ⟨rfl⟩, inv := ⟨rfl⟩, hom_inv := rfl, inv_hom := rfl }
  modUnit_nat := fun _ => rfl
  mod_triangle_left := fun _ _ => rfl
  mod_triangle_right := fun _ _ => rfl

/-- The poset `(Nat, ≤)` as a small category. -/
def natOrderCat : SmallCat where
  Obj := Nat
  Hom := fun m n => PLift (m ≤ n)
  id := fun n => ⟨Nat.le_refl n⟩
  comp := fun f g => ⟨Nat.le_trans f.down g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- Negative witness 2: `(Nat, ≤)` with action `n ⊗ true = n` and `n ⊗ false = 0` is a valid
    `RightModule` over `boolClosedMonoidal` that has an enriched hom but no cotensor. -/
def natOrderModule : RightModule boolClosedMonoidal.toMonoidalCat where
  D := natOrderCat
  actObj := fun (n : Nat) (c : Bool) => match c with | true => n | false => (0 : Nat)
  actMap := fun {n₁ n₂ c₁ c₂} f g =>
    ⟨by
      cases c₁ with
      | false => exact Nat.zero_le _
      | true =>
        cases g.down with
        | inl h => cases h
        | inr hc₂ =>
          subst hc₂
          exact f.down⟩
  act_id := fun _ _ => rfl
  act_comp := fun _ _ _ _ => rfl
  modAssoc := fun n c₁ c₂ =>
    { hom := ⟨by cases c₁ <;> cases c₂ <;> exact Nat.le_refl _⟩
      inv := ⟨by cases c₁ <;> cases c₂ <;> exact Nat.le_refl _⟩
      hom_inv := rfl
      inv_hom := rfl }
  modAssoc_nat := fun _ _ _ => rfl
  modUnit := fun n =>
    { hom := ⟨Nat.le_refl n⟩
      inv := ⟨Nat.le_refl n⟩
      hom_inv := rfl
      inv_hom := rfl }
  modUnit_nat := fun _ => rfl
  mod_triangle_left := fun _ _ => rfl
  mod_triangle_right := fun _ _ => rfl

/-- Model classes on `boolCat` (cofibrations = all, fibrations = all, trivial = equalities). -/
def boolModelClasses : ModelClasses boolCat where
  Cof := fun _ => True
  TrivCof := fun {a b} _ => a = b
  Fib := fun _ => True
  TrivFib := fun {a b} _ => a = b

/-! ### Main Theorem -/

/-- Complete characterization of closed `C`-modules, their canonical enrichment and lifting
    equivalences (Hovey 4.1.6, 4.2.2, 4.2.18), the forgetful functor from Quillen modules,
    and positive plus independent negative witnesses. -/
theorem main :
    -- (1) Cotensor associativity & unit isomorphisms in any closed C-module
    (∀ (C : ClosedMonoidalCat) (M : ClosedModule C) (c₁ c₂ : C.Obj) (e : M.D.Obj),
      Nonempty (CatIso M.D
        (M.cotensorData.cotensor (C.tensorObj c₁ c₂) e)
        (M.cotensorData.cotensor c₁ (M.cotensorData.cotensor c₂ e))))
    ∧
    (∀ (C : ClosedMonoidalCat) (M : ClosedModule C) (e : M.D.Obj),
      Nonempty (CatIso M.D (M.cotensorData.cotensor C.unit e) e))
    ∧
    -- (2) Enriched tensor-hom, enriched cotensor-hom, and underlying Hom recovery
    (∀ (C : ClosedMonoidalCat) (M : ClosedModule C) (d e : M.D.Obj) (c : C.Obj),
      Nonempty (CatIso C.toSmallCat
        (M.enrichedHomData.mapObj (M.actObj d c) e)
        (C.homL c (M.enrichedHomData.mapObj d e))))
    ∧
    (∀ (C : ClosedMonoidalCat) (M : ClosedModule C) (d e : M.D.Obj) (c : C.Obj),
      Nonempty (CatIso C.toSmallCat
        (M.enrichedHomData.mapObj d (M.cotensorData.cotensor c e))
        (C.homR c (M.enrichedHomData.mapObj d e))))
    ∧
    (∀ (C : ClosedMonoidalCat) (M : ClosedModule C) (d e : M.D.Obj),
      Nonempty (Equiv (C.Hom C.unit (M.enrichedHomData.mapObj d e)) (M.D.Hom d e)))
    ∧
    -- (3) Canonical C-enriched left and right unit laws
    (∀ (C : ClosedMonoidalCat) (M : ClosedModule C) (d e : M.D.Obj),
      C.comp (C.tensorMap (M.enrichedUnit d) (C.id (M.enrichedHomData.mapObj d e)))
        (M.enrichedComp d d e) =
        (C.leftUnitor (M.enrichedHomData.mapObj d e)).hom)
    ∧
    (∀ (C : ClosedMonoidalCat) (M : ClosedModule C) (d e : M.D.Obj),
      C.comp (C.tensorMap (C.id (M.enrichedHomData.mapObj d e)) (M.enrichedUnit e))
        (M.enrichedComp d e e) =
        (C.rightUnitor (M.enrichedHomData.mapObj d e)).hom)
    ∧
    -- (4) Hovey Lemma 4.2.2: equivalence of pushout-product, pullback-cotensor, and
    --     pullback-enriched-hom lifting problems and their lifts
    (∀ (C : ClosedMonoidalCat) (M : ClosedModule C)
      {a b x y : M.D.Obj} {k l : C.Obj}
      (i : M.D.Hom a b) (j : C.Hom k l) (p : M.D.Hom x y),
      ∃ eC : Equiv (M.PushoutProductProblem i j p) (M.PullbackCotensorProblem i j p),
      ∃ eM : Equiv (M.PushoutProductProblem i j p) (M.PullbackMapProblem i j p),
        (∀ prob, Nonempty (Equiv (M.PushoutProductLift prob) (M.PullbackCotensorLift (eC prob)))) ∧
        (∀ prob, Nonempty (Equiv (M.PushoutProductLift prob) (M.PullbackMapLift (eM prob)))))
    ∧
    -- (5) Hovey Definition 4.2.18: forgetting the model structure of a Quillen M-module
    --     automatically yields a closed M-module with the exact same underlying RightModule
    --     and pullback-cotensor / pullback-enriched-hom lifting properties
    (∀ (C : ClosedMonoidalCat) (MC : ModelClasses C.toSmallCat) (Q : QuillenModule C MC),
      let M := Q.toClosedModule
      (∀ {a b x y : M.D.Obj} {k l : C.Obj}
        (i : M.D.Hom a b) (j : C.Hom k l) (p : M.D.Hom x y),
        Q.MD.Cof i → MC.Cof j → Q.MD.TrivFib p →
        (∀ prob : M.PullbackCotensorProblem i j p, Nonempty (M.PullbackCotensorLift prob)) ∧
        (∀ prob : M.PullbackMapProblem i j p, Nonempty (M.PullbackMapLift prob))) ∧
      (∀ {a b x y : M.D.Obj} {k l : C.Obj}
        (i : M.D.Hom a b) (j : C.Hom k l) (p : M.D.Hom x y),
        Q.MD.TrivCof i → MC.Cof j → Q.MD.Fib p →
        (∀ prob : M.PullbackCotensorProblem i j p, Nonempty (M.PullbackCotensorLift prob)) ∧
        (∀ prob : M.PullbackMapProblem i j p, Nonempty (M.PullbackMapLift prob))) ∧
      (∀ {a b x y : M.D.Obj} {k l : C.Obj}
        (i : M.D.Hom a b) (j : C.Hom k l) (p : M.D.Hom x y),
        Q.MD.Cof i → MC.TrivCof j → Q.MD.Fib p →
        (∀ prob : M.PullbackCotensorProblem i j p, Nonempty (M.PullbackCotensorLift prob)) ∧
        (∀ prob : M.PullbackMapProblem i j p, Nonempty (M.PullbackMapLift prob))))
    ∧
    -- (6) Non-degenerate positive witness (QuillenModule over boolClosedMonoidal)
    --     and two independent negative witnesses separating cotensor from enriched hom
    (∃ Q : QuillenModule boolClosedMonoidal boolModelClasses,
      ∃ d₁ d₂ : Q.toClosedModule.D.Obj,
        d₁ ≠ d₂ ∧
        Q.toClosedModule.cotensorData.cotensor true d₁ ≠
          Q.toClosedModule.cotensorData.cotensor false d₁ ∧
        Q.toClosedModule.enrichedHomData.mapObj d₂ d₁ ≠
          Q.toClosedModule.enrichedHomData.mapObj d₁ d₂)
    ∧
    (Nonempty (HasCotensor discreteBoolModule) ∧ IsEmpty (HasEnrichedHom discreteBoolModule))
    ∧
    (Nonempty (HasEnrichedHom natOrderModule) ∧ IsEmpty (HasCotensor natOrderModule)) := by
  sorry

end OMA.S_mo_346405
