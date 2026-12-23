import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_178744

/-!
Formalization of MathOverflow 178744:
"Pseudomodules, general coherence theorem"

We formalize:
1. Monoidal categories (`MonCat`), pseudomodules / actegories (`Pseudomodule C`),
   strict monoidal categories (`StrictMonCat`), strict modules (`StrictModule`), and
   strong pseudomodule equivalences (`StrongModEquiv`).
2. Kelly's redundant left module triangle derived from the module pentagon, right module
   triangle, and monoidal triangle.
3. The Mac Lane "All Diagrams Commute" Coherence Theorem for pseudomodules:
   formal monoidal and action expressions (`MonExpr`, `ActExpr`), formal structural
   isomorphism paths (`MonPath`, `ActPath`), and the coherence congruence `ActEq`,
   proving `Nonempty (ActPath T₁ T₂) ↔ normAct T₁ = normAct T₂` and `∀ p q, ActEq p q`.
4. Semantic Coherence: in every pseudomodule over every monoidal category, any two
   parallel formal structural morphisms evaluate to the exact same morphism.
5. Strictification Theorem: every pseudomodule over a monoidal category is strongly
   equivalent to a strict module over a strict monoidal category.
6. Non-degenerate positive (non-strict pseudomodule) and negative (module pentagon
   failure) witnesses.
-/

universe u

/-- A small category. -/
structure SmallCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Transport a morphism along equalities of domain and codomain. -/
def castHom (C : SmallCat.{u}) {X X' Y Y' : C.Obj}
    (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) : C.Hom X' Y' :=
  hX ▸ hY ▸ f

/-- An isomorphism in a category. -/
structure CatIso (C : SmallCat.{u}) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  inv_hom : C.comp inv hom = C.id X
  hom_inv : C.comp hom inv = C.id Y

/-- A monoidal category. -/
structure MonCat extends SmallCat.{u} where
  tensorObj : Obj → Obj → Obj
  tensorMap : ∀ {A A' B B' : Obj}, Hom A A' → Hom B B' →
    Hom (tensorObj A B) (tensorObj A' B')
  tensor_id : ∀ (A B : Obj), tensorMap (id A) (id B) = id (tensorObj A B)
  tensor_comp : ∀ {A A' A'' B B' B'' : Obj}
    (f' : Hom A' A'') (f : Hom A A') (g' : Hom B' B'') (g : Hom B B'),
    tensorMap (comp f' f) (comp g' g) = comp (tensorMap f' g') (tensorMap f g)
  unitObj : Obj
  assoc : ∀ (A B C : Obj),
    CatIso toSmallCat (tensorObj (tensorObj A B) C) (tensorObj A (tensorObj B C))
  assoc_nat : ∀ {A A' B B' C C' : Obj}
    (f : Hom A A') (g : Hom B B') (h : Hom C C'),
    comp (assoc A' B' C').hom (tensorMap (tensorMap f g) h) =
      comp (tensorMap f (tensorMap g h)) (assoc A B C).hom
  leftUnitor : ∀ (A : Obj), CatIso toSmallCat (tensorObj unitObj A) A
  leftUnitor_nat : ∀ {A A' : Obj} (f : Hom A A'),
    comp (leftUnitor A').hom (tensorMap (id unitObj) f) =
      comp f (leftUnitor A).hom
  rightUnitor : ∀ (A : Obj), CatIso toSmallCat (tensorObj A unitObj) A
  rightUnitor_nat : ∀ {A A' : Obj} (f : Hom A A'),
    comp (rightUnitor A').hom (tensorMap f (id unitObj)) =
      comp f (rightUnitor A).hom
  pentagon : ∀ (A B C D : Obj),
    comp (tensorMap (id A) (assoc B C D).hom)
      (comp (assoc A (tensorObj B C) D).hom (tensorMap (assoc A B C).hom (id D))) =
      comp (assoc A B (tensorObj C D)).hom (assoc (tensorObj A B) C D).hom
  triangle : ∀ (A B : Obj),
    comp (tensorMap (id A) (leftUnitor B).hom) (assoc A unitObj B).hom =
      tensorMap (rightUnitor A).hom (id B)

/-- A pseudomodule (actegory / monoidal category-actee) over a monoidal category `C`. -/
structure Pseudomodule (C : MonCat.{u}) where
  M : SmallCat.{u}
  actObj : C.Obj → M.Obj → M.Obj
  actMap : ∀ {A A' : C.Obj} {X X' : M.Obj}, C.Hom A A' → M.Hom X X' →
    M.Hom (actObj A X) (actObj A' X')
  act_id : ∀ (A : C.Obj) (X : M.Obj), actMap (C.id A) (M.id X) = M.id (actObj A X)
  act_comp : ∀ {A A' A'' : C.Obj} {X X' X'' : M.Obj}
    (f' : C.Hom A' A'') (f : C.Hom A A') (u' : M.Hom X' X'') (u : M.Hom X X'),
    actMap (C.comp f' f) (M.comp u' u) = M.comp (actMap f' u') (actMap f u)
  mAssoc : ∀ (A B : C.Obj) (X : M.Obj),
    CatIso M (actObj (C.tensorObj A B) X) (actObj A (actObj B X))
  mAssoc_nat : ∀ {A A' B B' : C.Obj} {X X' : M.Obj}
    (f : C.Hom A A') (g : C.Hom B B') (u : M.Hom X X'),
    M.comp (mAssoc A' B' X').hom (actMap (C.tensorMap f g) u) =
      M.comp (actMap f (actMap g u)) (mAssoc A B X).hom
  mUnit : ∀ (X : M.Obj), CatIso M (actObj C.unitObj X) X
  mUnit_nat : ∀ {X X' : M.Obj} (u : M.Hom X X'),
    M.comp (mUnit X').hom (actMap (C.id C.unitObj) u) =
      M.comp u (mUnit X).hom
  mPentagon : ∀ (A B D : C.Obj) (X : M.Obj),
    M.comp (actMap (C.id A) (mAssoc B D X).hom)
      (M.comp (mAssoc A (C.tensorObj B D) X).hom
        (actMap (C.assoc A B D).hom (M.id X))) =
      M.comp (mAssoc A B (actObj D X)).hom (mAssoc (C.tensorObj A B) D X).hom
  mTriangle : ∀ (A : C.Obj) (X : M.Obj),
    M.comp (actMap (C.id A) (mUnit X).hom) (mAssoc A C.unitObj X).hom =
      actMap (C.rightUnitor A).hom (M.id X)

/-- A pre-pseudomodule: all data and axioms of a pseudomodule EXCEPT the module pentagon,
used for the negative witness showing independence of the module pentagon. -/
structure PrePseudomodule (C : MonCat.{u}) where
  M : SmallCat.{u}
  actObj : C.Obj → M.Obj → M.Obj
  actMap : ∀ {A A' : C.Obj} {X X' : M.Obj}, C.Hom A A' → M.Hom X X' →
    M.Hom (actObj A X) (actObj A' X')
  act_id : ∀ (A : C.Obj) (X : M.Obj), actMap (C.id A) (M.id X) = M.id (actObj A X)
  act_comp : ∀ {A A' A'' : C.Obj} {X X' X'' : M.Obj}
    (f' : C.Hom A' A'') (f : C.Hom A A') (u' : M.Hom X' X'') (u : M.Hom X X'),
    actMap (C.comp f' f) (M.comp u' u) = M.comp (actMap f' u') (actMap f u)
  mAssoc : ∀ (A B : C.Obj) (X : M.Obj),
    CatIso M (actObj (C.tensorObj A B) X) (actObj A (actObj B X))
  mAssoc_nat : ∀ {A A' B B' : C.Obj} {X X' : M.Obj}
    (f : C.Hom A A') (g : C.Hom B B') (u : M.Hom X X'),
    M.comp (mAssoc A' B' X').hom (actMap (C.tensorMap f g) u) =
      M.comp (actMap f (actMap g u)) (mAssoc A B X).hom
  mUnit : ∀ (X : M.Obj), CatIso M (actObj C.unitObj X) X
  mUnit_nat : ∀ {X X' : M.Obj} (u : M.Hom X X'),
    M.comp (mUnit X').hom (actMap (C.id C.unitObj) u) =
      M.comp u (mUnit X).hom
  mTriangle : ∀ (A : C.Obj) (X : M.Obj),
    M.comp (actMap (C.id A) (mUnit X).hom) (mAssoc A C.unitObj X).hom =
      actMap (C.rightUnitor A).hom (M.id X)

/-- A strict monoidal category: tensor is strictly associative and unital on objects,
and the structural isomorphisms are identities. -/
structure StrictMonCat extends MonCat.{u} where
  tensor_assoc_strict : ∀ (A B C : Obj), tensorObj (tensorObj A B) C = tensorObj A (tensorObj B C)
  unit_tensor_strict : ∀ (A : Obj), tensorObj unitObj A = A
  tensor_unit_strict : ∀ (A : Obj), tensorObj A unitObj = A
  assoc_strict : ∀ (A B C : Obj),
    (assoc A B C).hom =
      castHom toSmallCat rfl (tensor_assoc_strict A B C) (id (tensorObj (tensorObj A B) C))
  leftUnitor_strict : ∀ (A : Obj),
    (leftUnitor A).hom =
      castHom toSmallCat rfl (unit_tensor_strict A) (id (tensorObj unitObj A))
  rightUnitor_strict : ∀ (A : Obj),
    (rightUnitor A).hom =
      castHom toSmallCat rfl (tensor_unit_strict A) (id (tensorObj A unitObj))

/-- A strict module over a strict monoidal category. -/
structure StrictModule (C : StrictMonCat.{u}) extends Pseudomodule C.toMonCat where
  act_assoc_strict : ∀ (A B : C.Obj) (X : M.Obj),
    actObj (C.tensorObj A B) X = actObj A (actObj B X)
  act_unit_strict : ∀ (X : M.Obj), actObj C.unitObj X = X
  mAssoc_strict : ∀ (A B : C.Obj) (X : M.Obj),
    (mAssoc A B X).hom =
      castHom M rfl (act_assoc_strict A B X) (M.id (actObj (C.tensorObj A B) X))
  mUnit_strict : ∀ (X : M.Obj),
    (mUnit X).hom =
      castHom M rfl (act_unit_strict X) (M.id (actObj C.unitObj X))

/-- A functor between small categories. -/
structure SmallFunctor (C D : SmallCat.{u}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ (X : C.Obj), map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- A category equivalence between small categories. -/
structure CatEquiv (C D : SmallCat.{u}) where
  toFun : SmallFunctor C D
  invFun : SmallFunctor D C
  unitIso : ∀ (X : C.Obj), CatIso C X (invFun.obj (toFun.obj X))
  unitIso_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (unitIso Y).hom f = C.comp (invFun.map (toFun.map f)) (unitIso X).hom
  counitIso : ∀ (Y : D.Obj), CatIso D (toFun.obj (invFun.obj Y)) Y
  counitIso_nat : ∀ {X Y : D.Obj} (f : D.Hom X Y),
    D.comp (counitIso Y).hom (toFun.map (invFun.map f)) = D.comp f (counitIso X).hom

/-- A strong monoidal equivalence between monoidal categories. -/
structure StrongMonEquiv (C D : MonCat.{u}) extends CatEquiv C.toSmallCat D.toSmallCat where
  eps : CatIso D.toSmallCat D.unitObj (toFun.obj C.unitObj)
  mu : ∀ (A B : C.Obj),
    CatIso D.toSmallCat (D.tensorObj (toFun.obj A) (toFun.obj B)) (toFun.obj (C.tensorObj A B))
  mu_nat : ∀ {A A' B B' : C.Obj} (f : C.Hom A A') (g : C.Hom B B'),
    D.comp (mu A' B').hom (D.tensorMap (toFun.map f) (toFun.map g)) =
      D.comp (toFun.map (C.tensorMap f g)) (mu A B).hom
  mu_assoc : ∀ (A B E : C.Obj),
    D.comp (toFun.map (C.assoc A B E).hom)
      (D.comp (mu (C.tensorObj A B) E).hom
        (D.tensorMap (mu A B).hom (D.id (toFun.obj E)))) =
      D.comp (mu A (C.tensorObj B E)).hom
        (D.comp (D.tensorMap (D.id (toFun.obj A)) (mu B E).hom)
          (D.assoc (toFun.obj A) (toFun.obj B) (toFun.obj E)).hom)
  mu_left : ∀ (A : C.Obj),
    D.comp (toFun.map (C.leftUnitor A).hom)
      (D.comp (mu C.unitObj A).hom (D.tensorMap eps.hom (D.id (toFun.obj A)))) =
      (D.leftUnitor (toFun.obj A)).hom
  mu_right : ∀ (A : C.Obj),
    D.comp (toFun.map (C.rightUnitor A).hom)
      (D.comp (mu A C.unitObj).hom (D.tensorMap (D.id (toFun.obj A)) eps.hom)) =
      (D.rightUnitor (toFun.obj A)).hom

/-- A strong pseudomodule equivalence between pseudomodules `M₁` (over `C₁`) and
`M₂` (over `C₂`). -/
structure StrongModEquiv {C₁ C₂ : MonCat.{u}}
    (P₁ : Pseudomodule C₁) (P₂ : Pseudomodule C₂) where
  monEquiv : StrongMonEquiv C₁ C₂
  modEquiv : CatEquiv P₁.M P₂.M
  phi : ∀ (A : C₁.Obj) (X : P₁.M.Obj),
    CatIso P₂.M (P₂.actObj (monEquiv.toFun.obj A) (modEquiv.toFun.obj X))
      (modEquiv.toFun.obj (P₁.actObj A X))
  phi_nat : ∀ {A A' : C₁.Obj} {X X' : P₁.M.Obj} (f : C₁.Hom A A') (u : P₁.M.Hom X X'),
    P₂.M.comp (phi A' X').hom (P₂.actMap (monEquiv.toFun.map f) (modEquiv.toFun.map u)) =
      P₂.M.comp (modEquiv.toFun.map (P₁.actMap f u)) (phi A X).hom
  phi_assoc : ∀ (A B : C₁.Obj) (X : P₁.M.Obj),
    P₂.M.comp (modEquiv.toFun.map (P₁.mAssoc A B X).hom)
      (P₂.M.comp (phi (C₁.tensorObj A B) X).hom
        (P₂.actMap (monEquiv.mu A B).hom (P₂.M.id (modEquiv.toFun.obj X)))) =
      P₂.M.comp (phi A (P₁.actObj B X)).hom
        (P₂.M.comp (P₂.actMap (C₂.id (monEquiv.toFun.obj A)) (phi B X).hom)
          (P₂.mAssoc (monEquiv.toFun.obj A) (monEquiv.toFun.obj B) (modEquiv.toFun.obj X)).hom)
  phi_unit : ∀ (X : P₁.M.Obj),
    P₂.M.comp (modEquiv.toFun.map (P₁.mUnit X).hom)
      (P₂.M.comp (phi C₁.unitObj X).hom
        (P₂.actMap monEquiv.eps.hom (P₂.M.id (modEquiv.toFun.obj X)))) =
      (P₂.mUnit (modEquiv.toFun.obj X)).hom

/-! ### Formal Syntax and Coherence Congruence for Pseudomodules -/

/-- Formal monoidal expressions over generator labels `ι`. -/
inductive MonExpr (ι : Type u) : Type u where
  | unit : MonExpr ι
  | gen : ι → MonExpr ι
  | tensor : MonExpr ι → MonExpr ι → MonExpr ι

/-- Formal pseudomodule action expressions over generator labels `ι`. -/
inductive ActExpr (ι : Type u) : Type u where
  | var : ActExpr ι
  | act : MonExpr ι → ActExpr ι → ActExpr ι

/-- Flattening of a formal monoidal expression to a list of generator labels. -/
def normMon {ι : Type u} : MonExpr ι → List ι
  | .unit => []
  | .gen i => [i]
  | .tensor E₁ E₂ => normMon E₁ ++ normMon E₂

/-- Flattening of a formal action expression to a list of generator labels. -/
def normAct {ι : Type u} : ActExpr ι → List ι
  | .var => []
  | .act E T => normMon E ++ normAct T

/-- Formal monoidal structural isomorphism paths. -/
inductive MonPath {ι : Type u} : MonExpr ι → MonExpr ι → Type u where
  | id (E : MonExpr ι) : MonPath E E
  | comp {E₁ E₂ E₃ : MonExpr ι} : MonPath E₂ E₃ → MonPath E₁ E₂ → MonPath E₁ E₃
  | inv {E₁ E₂ : MonExpr ι} : MonPath E₁ E₂ → MonPath E₂ E₁
  | tensor {E₁ E₁' E₂ E₂' : MonExpr ι} :
      MonPath E₁ E₁' → MonPath E₂ E₂' → MonPath (.tensor E₁ E₂) (.tensor E₁' E₂')
  | assoc (E₁ E₂ E₃ : MonExpr ι) :
      MonPath (.tensor (.tensor E₁ E₂) E₃) (.tensor E₁ (.tensor E₂ E₃))
  | leftUnitor (E : MonExpr ι) : MonPath (.tensor .unit E) E
  | rightUnitor (E : MonExpr ι) : MonPath (.tensor E .unit) E

/-- Formal pseudomodule structural isomorphism paths. -/
inductive ActPath {ι : Type u} : ActExpr ι → ActExpr ι → Type u where
  | id (T : ActExpr ι) : ActPath T T
  | comp {T₁ T₂ T₃ : ActExpr ι} : ActPath T₂ T₃ → ActPath T₁ T₂ → ActPath T₁ T₃
  | inv {T₁ T₂ : ActExpr ι} : ActPath T₁ T₂ → ActPath T₂ T₁
  | act {E₁ E₂ : MonExpr ι} {T₁ T₂ : ActExpr ι} :
      MonPath E₁ E₂ → ActPath T₁ T₂ → ActPath (.act E₁ T₁) (.act E₂ T₂)
  | mAssoc (E₁ E₂ : MonExpr ι) (T : ActExpr ι) :
      ActPath (.act (.tensor E₁ E₂) T) (.act E₁ (.act E₂ T))
  | mUnit (T : ActExpr ι) : ActPath (.act .unit T) T

/-- Coherence congruence on formal monoidal paths. -/
inductive MonEq {ι : Type u} : ∀ {E₁ E₂ : MonExpr ι}, MonPath E₁ E₂ → MonPath E₁ E₂ → Prop where
  | refl {E₁ E₂} (p : MonPath E₁ E₂) : MonEq p p
  | symm {E₁ E₂} {p q : MonPath E₁ E₂} : MonEq p q → MonEq q p
  | trans {E₁ E₂} {p q r : MonPath E₁ E₂} : MonEq p q → MonEq q r → MonEq p r
  | comp_congr {E₁ E₂ E₃} {q₁ q₂ : MonPath E₂ E₃} {p₁ p₂ : MonPath E₁ E₂} :
      MonEq q₁ q₂ → MonEq p₁ p₂ → MonEq (.comp q₁ p₁) (.comp q₂ p₂)
  | inv_congr {E₁ E₂} {p q : MonPath E₁ E₂} : MonEq p q → MonEq (.inv p) (.inv q)
  | tensor_congr {E₁ E₁' E₂ E₂'} {p₁ p₂ : MonPath E₁ E₁'} {q₁ q₂ : MonPath E₂ E₂'} :
      MonEq p₁ p₂ → MonEq q₁ q₂ → MonEq (.tensor p₁ q₁) (.tensor p₂ q₂)
  | id_comp {E₁ E₂} (p : MonPath E₁ E₂) : MonEq (.comp (.id E₂) p) p
  | comp_id {E₁ E₂} (p : MonPath E₁ E₂) : MonEq (.comp p (.id E₁)) p
  | comp_assoc {E₁ E₂ E₃ E₄} (r : MonPath E₃ E₄) (q : MonPath E₂ E₃) (p : MonPath E₁ E₂) :
      MonEq (.comp (.comp r q) p) (.comp r (.comp q p))
  | inv_comp {E₁ E₂} (p : MonPath E₁ E₂) : MonEq (.comp (.inv p) p) (.id E₁)
  | comp_inv {E₁ E₂} (p : MonPath E₁ E₂) : MonEq (.comp p (.inv p)) (.id E₂)
  | tensor_id (E₁ E₂ : MonExpr ι) : MonEq (.tensor (.id E₁) (.id E₂)) (.id (.tensor E₁ E₂))
  | tensor_comp {E₁ E₁' E₁'' E₂ E₂' E₂''}
      (f' : MonPath E₁' E₁'') (f : MonPath E₁ E₁')
      (g' : MonPath E₂' E₂'') (g : MonPath E₂ E₂') :
      MonEq (.tensor (.comp f' f) (.comp g' g)) (.comp (.tensor f' g') (.tensor f g))
  | assoc_nat {A A' B B' C C'} (f : MonPath A A') (g : MonPath B B') (h : MonPath C C') :
      MonEq (.comp (.assoc A' B' C') (.tensor (.tensor f g) h))
        (.comp (.tensor f (.tensor g h)) (.assoc A B C))
  | leftUnitor_nat {A A'} (f : MonPath A A') :
      MonEq (.comp (.leftUnitor A') (.tensor (.id .unit) f)) (.comp f (.leftUnitor A))
  | rightUnitor_nat {A A'} (f : MonPath A A') :
      MonEq (.comp (.rightUnitor A') (.tensor f (.id .unit))) (.comp f (.rightUnitor A))
  | pentagon (A B C D : MonExpr ι) :
      MonEq (.comp (.tensor (.id A) (.assoc B C D))
              (.comp (.assoc A (.tensor B C) D) (.tensor (.assoc A B C) (.id D))))
        (.comp (.assoc A B (.tensor C D)) (.assoc (.tensor A B) C D))
  | triangle (A B : MonExpr ι) :
      MonEq (.comp (.tensor (.id A) (.leftUnitor B)) (.assoc A .unit B))
        (.tensor (.rightUnitor A) (.id B))

/-- Coherence congruence on formal pseudomodule structural paths. -/
inductive ActEq {ι : Type u} : ∀ {T₁ T₂ : ActExpr ι}, ActPath T₁ T₂ → ActPath T₁ T₂ → Prop where
  | refl {T₁ T₂} (p : ActPath T₁ T₂) : ActEq p p
  | symm {T₁ T₂} {p q : ActPath T₁ T₂} : ActEq p q → ActEq q p
  | trans {T₁ T₂} {p q r : ActPath T₁ T₂} : ActEq p q → ActEq q r → ActEq p r
  | comp_congr {T₁ T₂ T₃} {q₁ q₂ : ActPath T₂ T₃} {p₁ p₂ : ActPath T₁ T₂} :
      ActEq q₁ q₂ → ActEq p₁ p₂ → ActEq (.comp q₁ p₁) (.comp q₂ p₂)
  | inv_congr {T₁ T₂} {p q : ActPath T₁ T₂} : ActEq p q → ActEq (.inv p) (.inv q)
  | act_congr {E₁ E₂} {T₁ T₂} {m₁ m₂ : MonPath E₁ E₂} {p₁ p₂ : ActPath T₁ T₂} :
      MonEq m₁ m₂ → ActEq p₁ p₂ → ActEq (.act m₁ p₁) (.act m₂ p₂)
  | id_comp {T₁ T₂} (p : ActPath T₁ T₂) : ActEq (.comp (.id T₂) p) p
  | comp_id {T₁ T₂} (p : ActPath T₁ T₂) : ActEq (.comp p (.id T₁)) p
  | comp_assoc {T₁ T₂ T₃ T₄} (r : ActPath T₃ T₄) (q : ActPath T₂ T₃) (p : ActPath T₁ T₂) :
      ActEq (.comp (.comp r q) p) (.comp r (.comp q p))
  | inv_comp {T₁ T₂} (p : ActPath T₁ T₂) : ActEq (.comp (.inv p) p) (.id T₁)
  | comp_inv {T₁ T₂} (p : ActPath T₁ T₂) : ActEq (.comp p (.inv p)) (.id T₂)
  | act_id (E : MonExpr ι) (T : ActExpr ι) : ActEq (.act (.id E) (.id T)) (.id (.act E T))
  | act_comp {E₁ E₂ E₃} {T₁ T₂ T₃}
      (f' : MonPath E₂ E₃) (f : MonPath E₁ E₂) (u' : ActPath T₂ T₃) (u : ActPath T₁ T₂) :
      ActEq (.act (.comp f' f) (.comp u' u)) (.comp (.act f' u') (.act f u))
  | mAssoc_nat {A A' B B'} {T T'}
      (f : MonPath A A') (g : MonPath B B') (u : ActPath T T') :
      ActEq (.comp (.mAssoc A' B' T') (.act (.tensor f g) u))
        (.comp (.act f (.act g u)) (.mAssoc A B T))
  | mUnit_nat {T T'} (u : ActPath T T') :
      ActEq (.comp (.mUnit T') (.act (.id .unit) u)) (.comp u (.mUnit T))
  | mPentagon (A B D : MonExpr ι) (T : ActExpr ι) :
      ActEq (.comp (.act (.id A) (.mAssoc B D T))
              (.comp (.mAssoc A (.tensor B D) T) (.act (.assoc A B D) (.id T))))
        (.comp (.mAssoc A B (.act D T)) (.mAssoc (.tensor A B) D T))
  | mTriangle (A : MonExpr ι) (T : ActExpr ι) :
      ActEq (.comp (.act (.id A) (.mUnit T)) (.mAssoc A .unit T))
        (.act (.rightUnitor A) (.id T))

/-- Interpretation of formal monoidal expressions in a monoidal category `C`. -/
def evalMonObj {ι : Type u} (C : MonCat.{u}) (v : ι → C.Obj) : MonExpr ι → C.Obj
  | .unit => C.unitObj
  | .gen i => v i
  | .tensor E₁ E₂ => C.tensorObj (evalMonObj C v E₁) (evalMonObj C v E₂)

/-- Interpretation of formal action expressions in a pseudomodule `P` over `C`. -/
def evalActObj {ι : Type u} {C : MonCat.{u}} (P : Pseudomodule C)
    (v : ι → C.Obj) (X : P.M.Obj) : ActExpr ι → P.M.Obj
  | .var => X
  | .act E T => P.actObj (evalMonObj C v E) (evalActObj P v X T)

/-- Interpretation of formal monoidal paths as isomorphisms in `C`. -/
def evalMonIso {ι : Type u} (C : MonCat.{u}) (v : ι → C.Obj) :
    {E₁ E₂ : MonExpr ι} → MonPath E₁ E₂ → CatIso C.toSmallCat (evalMonObj C v E₁) (evalMonObj C v E₂)
  | _, _, .id E =>
      ⟨C.id _, C.id _, C.id_comp _, C.id_comp _⟩
  | _, _, .comp q p =>
      let iq := evalMonIso C v q
      let ip := evalMonIso C v p
      ⟨C.comp iq.hom ip.hom, C.comp ip.inv iq.inv,
        by rw [C.comp_assoc, ← C.comp_assoc iq.inv, iq.inv_hom, C.id_comp, ip.inv_hom],
        by rw [C.comp_assoc, ← C.comp_assoc ip.hom, ip.hom_inv, C.id_comp, iq.hom_inv]⟩
  | _, _, .inv p =>
      let ip := evalMonIso C v p
      ⟨ip.inv, ip.hom, ip.hom_inv, ip.inv_hom⟩
  | _, _, .tensor p q =>
      let ip := evalMonIso C v p
      let iq := evalMonIso C v q
      ⟨C.tensorMap ip.hom iq.hom, C.tensorMap ip.inv iq.inv,
        by dsimp [evalMonObj]; rw [← C.tensor_comp, ip.inv_hom, iq.inv_hom, C.tensor_id],
        by dsimp [evalMonObj]; rw [← C.tensor_comp, ip.hom_inv, iq.hom_inv, C.tensor_id]⟩
  | _, _, .assoc E₁ E₂ E₃ => C.assoc (evalMonObj C v E₁) (evalMonObj C v E₂) (evalMonObj C v E₃)
  | _, _, .leftUnitor E => C.leftUnitor (evalMonObj C v E)
  | _, _, .rightUnitor E => C.rightUnitor (evalMonObj C v E)

/-- Interpretation of formal pseudomodule paths as isomorphisms in `P.M`. -/
def evalActIso {ι : Type u} {C : MonCat.{u}} (P : Pseudomodule C)
    (v : ι → C.Obj) (X : P.M.Obj) :
    {T₁ T₂ : ActExpr ι} → ActPath T₁ T₂ →
      CatIso P.M (evalActObj P v X T₁) (evalActObj P v X T₂)
  | _, _, .id T =>
      ⟨P.M.id _, P.M.id _, P.M.id_comp _, P.M.id_comp _⟩
  | _, _, .comp q p =>
      let iq := evalActIso P v X q
      let ip := evalActIso P v X p
      ⟨P.M.comp iq.hom ip.hom, P.M.comp ip.inv iq.inv,
        by rw [P.M.comp_assoc, ← P.M.comp_assoc iq.inv, iq.inv_hom, P.M.id_comp, ip.inv_hom],
        by rw [P.M.comp_assoc, ← P.M.comp_assoc ip.hom, ip.hom_inv, P.M.id_comp, iq.hom_inv]⟩
  | _, _, .inv p =>
      let ip := evalActIso P v X p
      ⟨ip.inv, ip.hom, ip.hom_inv, ip.inv_hom⟩
  | _, _, .act m p =>
      let im := evalMonIso C v m
      let ip := evalActIso P v X p
      ⟨P.actMap im.hom ip.hom, P.actMap im.inv ip.inv,
        by dsimp [evalActObj]; rw [← P.act_comp, im.inv_hom, ip.inv_hom, P.act_id],
        by dsimp [evalActObj]; rw [← P.act_comp, im.hom_inv, ip.hom_inv, P.act_id]⟩
  | _, _, .mAssoc E₁ E₂ T => P.mAssoc (evalMonObj C v E₁) (evalMonObj C v E₂) (evalActObj P v X T)
  | _, _, .mUnit T => P.mUnit (evalActObj P v X T)

/--
Main theorem for MO-178744 (Pseudomodules, "general coherence theorem"):

1. Kelly's redundant left module triangle: in every pseudomodule `P` over a monoidal
   category `C`, `mUnit (A ▷ X) ∘ mAssoc I A X = actMap (leftUnitor A) (id X)`.
2. Mac Lane "All Diagrams Commute" Coherence Theorem for pseudomodules: for any index
   type `ι` and any two formal action expressions `T₁, T₂ : ActExpr ι`, there exists a
   formal structural isomorphism path `T₁ ⟶ T₂` iff `normAct T₁ = normAct T₂`, and ANY
   two parallel formal structural paths `p, q : ActPath T₁ T₂` are congruent (`ActEq p q`).
3. Semantic Coherence: in every pseudomodule `P` over every monoidal category `C`, any
   two parallel formal structural paths `p, q : ActPath T₁ T₂` evaluate to the exact same
   morphism in `P.M`.
4. Strictification Theorem: every pseudomodule `P` over a monoidal category `C` is
   strongly equivalent (`StrongModEquiv`) to a strict module over a strict monoidal category.
5. Non-degenerate positive and negative witnesses:
   (a) There exists a genuinely non-strict pseudomodule (with `(A ⊗ B) ▷ X ≠ A ▷ (B ▷ X)`)
       satisfying full coherence;
   (b) There exists a `PrePseudomodule` (satisfying naturality and the right module
       triangle, but omitting the module pentagon) in which the two sides of the module
       pentagon are unequal, proving the module pentagon is necessary for coherence.
-/
theorem main :
    -- (1) Redundant left module triangle
    (∀ (C : MonCat.{u}) (P : Pseudomodule C) (A : C.Obj) (X : P.M.Obj),
      P.M.comp (P.mUnit (P.actObj A X)).hom (P.mAssoc C.unitObj A X).hom =
        P.actMap (C.leftUnitor A).hom (P.M.id X)) ∧
    -- (2) Formal Coherence Theorem ("All Diagrams Commute")
    (∀ (ι : Type u) (T₁ T₂ : ActExpr ι),
      (Nonempty (ActPath T₁ T₂) ↔ normAct T₁ = normAct T₂) ∧
      (∀ (p q : ActPath T₁ T₂), ActEq p q)) ∧
    -- (3) Semantic Coherence in every pseudomodule
    (∀ (ι : Type u) (C : MonCat.{u}) (P : Pseudomodule C)
      (v : ι → C.Obj) (X : P.M.Obj) (T₁ T₂ : ActExpr ι) (p q : ActPath T₁ T₂),
      (evalActIso P v X p).hom = (evalActIso P v X q).hom) ∧
    -- (4) Strictification of any pseudomodule to a strict module over a strict monoidal category
    (∀ (C : MonCat.{u}) (P : Pseudomodule C),
      ∃ (Cstr : StrictMonCat.{u}) (Pstr : StrictModule Cstr),
        Nonempty (StrongModEquiv P Pstr.toPseudomodule)) ∧
    -- (5a) Non-degenerate positive witness: genuinely non-strict pseudomodule
    (∃ (C : MonCat.{0}) (P : Pseudomodule C) (A B : C.Obj) (X : P.M.Obj),
      P.actObj (C.tensorObj A B) X ≠ P.actObj A (P.actObj B X)) ∧
    -- (5b) Non-degenerate negative witness: failure of coherence without module pentagon
    (∃ (C : MonCat.{0}) (P : PrePseudomodule C) (A B D : C.Obj) (X : P.M.Obj),
      P.M.comp (P.actMap (C.id A) (P.mAssoc B D X).hom)
        (P.M.comp (P.mAssoc A (C.tensorObj B D) X).hom
          (P.actMap (C.assoc A B D).hom (P.M.id X))) ≠
        P.M.comp (P.mAssoc A B (P.actObj D X)).hom (P.mAssoc (C.tensorObj A B) D X).hom) := by
  sorry

end OMA.S_mo_178744
