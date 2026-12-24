import Mathlib.Logic.Basic

/-!
# Locally Presentable and Accessible Categories Without the Axiom of Choice (MathOverflow 459374)

We develop the constructive (choice-free) theory of the Ind-completion `Ind(C)` of a small
category `C` via flat presheaves (`PSh(C)` whose category of elements `El(X)` is filtered)
and prove the core results asked in MathOverflow 459374 without `Classical.choice` and
without anafunctors:

1. **Yoneda Lemma and Finite Presentability**: Every representable presheaf `y(c)` is flat
   (hence lies in `Ind(C)`) and is finitely presentable in `PSh(C)`: for every filtered
   diagram `D : I → PSh(C)` with colimit `L`, the canonical map
   `colim_{i ∈ I} Hom(y(c), D(i)) → Hom(y(c), L)` is bijective.
2. **Canonical Filtered Colimit Presentation**: For every `X ∈ Ind(C)`, its category of
   elements `El(X)` is filtered and `X` is canonically the filtered colimit of
   `y ∘ π : El(X) → Ind(C)`.
3. **Closure of `Ind(C)` under Filtered Colimits**: For every filtered diagram
   `D : I → Ind(C)`, the pointwise filtered colimit `colim D` in `PSh(C)` is flat,
   hence lies in `Ind(C)` and is the colimit of `D` in `Ind(C)`.
4. **Constructive Special Adjoint Functor Theorem for `Ind(C)`**: If `C` has finite
   colimits (initial object, binary coproducts, coequalizers) and `F : Ind(C) → E`
   preserves filtered colimits and finite colimits of representables (`F ∘ y`), then
   `F` admits a concrete right adjoint `R : E → Ind(C)` with a natural bijection
   `Hom_E(F(X), e) ≃ Hom_{Ind(C)}(X, R(e))`.
5. **Non-Vacuity**: There exists a concrete non-trivial finitely cocomplete small category
   `C` (with `y(c₀) ≠ y(c₁)` in `Ind(C)`) and a functor `F : Ind(C) → Ind(C)` satisfying
   all hypotheses of the constructive Special Adjoint Functor Theorem.
-/

namespace OMA.S_mo_459374

/-- A small category (`Obj : Type 0`, `Hom : Type 0`). -/
structure SmallCat where
  Obj : Type 0
  Hom : Obj → Obj → Type 0
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A locally small category (`Obj : Type 1`, `Hom : Type 0`). -/
structure LargeCat where
  Obj : Type 1
  Hom : Obj → Obj → Type 0
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor from a small category to a locally small category. -/
structure SmallToLargeFunctor (I : SmallCat) (E : LargeCat) where
  obj : I.Obj → E.Obj
  map : ∀ {X Y : I.Obj}, I.Hom X Y → E.Hom (obj X) (obj Y)
  map_id : ∀ X : I.Obj, map (I.id X) = E.id (obj X)
  map_comp : ∀ {X Y Z : I.Obj} (g : I.Hom Y Z) (f : I.Hom X Y),
    map (I.comp g f) = E.comp (map g) (map f)

/-- A functor between locally small categories. -/
structure LargeFunctor (E₁ E₂ : LargeCat) where
  obj : E₁.Obj → E₂.Obj
  map : ∀ {X Y : E₁.Obj}, E₁.Hom X Y → E₂.Hom (obj X) (obj Y)
  map_id : ∀ X : E₁.Obj, map (E₁.id X) = E₂.id (obj X)
  map_comp : ∀ {X Y Z : E₁.Obj} (g : E₁.Hom Y Z) (f : E₁.Hom X Y),
    map (E₁.comp g f) = E₂.comp (map g) (map f)

/-- Composition of `SmallToLargeFunctor` followed by `LargeFunctor`. -/
def compSL {I : SmallCat} {E₁ E₂ : LargeCat}
    (D : SmallToLargeFunctor I E₁) (F : LargeFunctor E₁ E₂) : SmallToLargeFunctor I E₂ where
  obj i := F.obj (D.obj i)
  map u := F.map (D.map u)
  map_id i := by rw [D.map_id, F.map_id]
  map_comp g f := by rw [D.map_comp, F.map_comp]

/-- Bijectivity of a function. -/
def IsBijective {α β : Type 0} (f : α → β) : Prop :=
  (∀ x y : α, f x = f y → x = y) ∧ (∀ b : β, ∃ a : α, f a = b)

/-- A small category `I` is filtered (constructively, without AC). -/
def IsFiltered (I : SmallCat) : Prop :=
  (∃ _ : I.Obj, True) ∧
  (∀ i j : I.Obj, ∃ (k : I.Obj) (_ : I.Hom i k) (_ : I.Hom j k), True) ∧
  (∀ {i j : I.Obj} (u v : I.Hom i j), ∃ (k : I.Obj) (w : I.Hom j k), I.comp w u = I.comp w v)

/-- Universal property of a colimit cocone `(L, cocone)` for a small diagram `D : I → E`. -/
def IsColimit {I : SmallCat} (E : LargeCat) (D : SmallToLargeFunctor I E)
    (L : E.Obj) (cocone : ∀ i : I.Obj, E.Hom (D.obj i) L) : Prop :=
  (∀ {i j : I.Obj} (u : I.Hom i j), E.comp (cocone j) (D.map u) = cocone i) ∧
  ∀ (Z : E.Obj) (h : ∀ i : I.Obj, E.Hom (D.obj i) Z),
    (∀ {i j : I.Obj} (u : I.Hom i j), E.comp (h j) (D.map u) = h i) →
    ∃ u : E.Hom L Z,
      (∀ i : I.Obj, E.comp u (cocone i) = h i) ∧
      ∀ u' : E.Hom L Z, (∀ i : I.Obj, E.comp u' (cocone i) = h i) → u' = u

/-- Filtered-colimit equivalence relation on `Σ i, E.Hom P (D.obj i)`. -/
def HomFiltRel {I : SmallCat} {E : LargeCat} (D : SmallToLargeFunctor I E) (P : E.Obj)
    (a b : Σ i : I.Obj, E.Hom P (D.obj i)) : Prop :=
  ∃ (k : I.Obj) (u : I.Hom a.1 k) (v : I.Hom b.1 k),
    E.comp (D.map u) a.2 = E.comp (D.map v) b.2

/-- Canonical comparison map `colim_i Hom(P, D(i)) → Hom(P, L)` for a cocone `(L, cocone)`. -/
def homFiltMap {I : SmallCat} {E : LargeCat} (D : SmallToLargeFunctor I E)
    (P L : E.Obj) (cocone : ∀ i : I.Obj, E.Hom (D.obj i) L)
    (hcomm : ∀ {i j : I.Obj} (u : I.Hom i j), E.comp (cocone j) (D.map u) = cocone i) :
    Quot (HomFiltRel D P) → E.Hom P L :=
  Quot.lift (fun a => E.comp (cocone a.1) a.2) (by
    intro a b ⟨k, u, v, huv⟩
    calc E.comp (cocone a.1) a.2
        = E.comp (E.comp (cocone k) (D.map u)) a.2 := by rw [hcomm u]
      _ = E.comp (cocone k) (E.comp (D.map u) a.2) := E.assoc _ _ _
      _ = E.comp (cocone k) (E.comp (D.map v) b.2) := by rw [huv]
      _ = E.comp (E.comp (cocone k) (D.map v)) b.2 := (E.assoc _ _ _).symm
      _ = E.comp (cocone b.1) b.2 := by rw [hcomm v])

/-- An object `P` in `E` is finitely (`ω`-)presentable if `Hom(P, -)` preserves all
    filtered colimits. -/
def IsFinPresentable (E : LargeCat) (P : E.Obj) : Prop :=
  ∀ (I : SmallCat), IsFiltered I →
    ∀ (D : SmallToLargeFunctor I E) (L : E.Obj) (cocone : ∀ i : I.Obj, E.Hom (D.obj i) L)
      (hcolim : IsColimit E D L cocone),
      IsBijective (homFiltMap D P L cocone hcolim.1)

/-- A presheaf `X : C^op → Set` on a small category `C`. -/
structure PSh (C : SmallCat) where
  obj : C.Obj → Type 0
  map : ∀ {A B : C.Obj}, C.Hom A B → obj B → obj A
  map_id : ∀ (A : C.Obj) (x : obj A), map (C.id A) x = x
  map_comp : ∀ {A B D : C.Obj} (g : C.Hom B D) (f : C.Hom A B) (x : obj D),
    map (C.comp g f) x = map f (map g x)

/-- Natural transformations between presheaves on `C`. -/
structure PShHom {C : SmallCat} (X Y : PSh C) where
  app : ∀ A : C.Obj, X.obj A → Y.obj A
  nat : ∀ {A B : C.Obj} (f : C.Hom A B) (x : X.obj B),
    app A (X.map f x) = Y.map f (app B x)

/-- The presheaf category `PSh(C)`. -/
def PShCat (C : SmallCat) : LargeCat where
  Obj := PSh C
  Hom := PShHom
  id _ := ⟨fun _ x => x, fun _ _ => rfl⟩
  comp β α := ⟨fun A x => β.app A (α.app A x), fun f x => by rw [α.nat, β.nat]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The category of elements `El(X)` of a presheaf `X : PSh(C)`. -/
def ElemCat (C : SmallCat) (X : PSh C) : SmallCat where
  Obj := Σ c : C.Obj, X.obj c
  Hom a b := { f : C.Hom a.1 b.1 // X.map f b.2 = a.2 }
  id a := ⟨C.id a.1, X.map_id a.1 a.2⟩
  comp g f := ⟨C.comp g.1 f.1, by rw [X.map_comp, g.2, f.2]⟩
  id_comp f := Subtype.ext (C.id_comp f.1)
  comp_id f := Subtype.ext (C.comp_id f.1)
  assoc h g f := Subtype.ext (C.assoc h.1 g.1 f.1)

/-- A presheaf `X : PSh(C)` is flat (i.e. lies in `Ind(C)`) iff its category of elements
    `El(X)` is filtered. -/
def IsFlat (C : SmallCat) (X : PSh C) : Prop :=
  IsFiltered (ElemCat C X)

/-- The concrete Ind-completion `Ind(C)`: the full subcategory of `PSh(C)` on flat presheaves. -/
def IndCat (C : SmallCat) : LargeCat where
  Obj := { X : PSh C // IsFlat C X }
  Hom X Y := PShHom X.1 Y.1
  id _ := ⟨fun _ x => x, fun _ _ => rfl⟩
  comp β α := ⟨fun A x => β.app A (α.app A x), fun f x => by rw [α.nat, β.nat]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The representable presheaf `y(c) = Hom_C(-, c)`. -/
def yonedaObj (C : SmallCat) (c : C.Obj) : PSh C where
  obj A := C.Hom A c
  map f g := C.comp g f
  map_id _ g := C.comp_id g
  map_comp g f h := (C.assoc h g f).symm

/-- The Yoneda embedding `y : C → PSh(C)`. -/
def yoneda (C : SmallCat) : SmallToLargeFunctor C (PShCat C) where
  obj := yonedaObj C
  map f := ⟨fun _ g => C.comp f g, fun h g => (C.assoc f g h).symm⟩
  map_id c := by
    show PShHom.mk (fun (A : C.Obj) (g : (yonedaObj C c).obj A) => C.comp (C.id c) g) _ =
      PShHom.mk (fun (A : C.Obj) (g : (yonedaObj C c).obj A) => g) _
    congr 1
    funext _ g
    exact C.id_comp g
  map_comp g f := by
    congr 1
    funext _ h
    exact C.assoc g f h

/-- Every representable presheaf `y(c)` is flat (its category of elements has terminal
    object `(c, id_c)`). -/
def yonedaInd (C : SmallCat) : SmallToLargeFunctor C (IndCat C) where
  obj c := ⟨yonedaObj C c,
    ⟨⟨⟨c, C.id c⟩, trivial⟩,
     fun a b => ⟨⟨c, C.id c⟩, ⟨a.2, C.id_comp a.2⟩, ⟨b.2, C.id_comp b.2⟩, trivial⟩,
     fun {a b} u v => ⟨⟨c, C.id c⟩, ⟨b.2, C.id_comp b.2⟩,
       Subtype.ext (by
         change C.comp b.2 u.1 = C.comp b.2 v.1
         exact u.2.trans v.2.symm)⟩⟩⟩
  map f := (yoneda C).map f
  map_id c := (yoneda C).map_id c
  map_comp g f := (yoneda C).map_comp g f

/-- The canonical diagram `El(X) → Ind(C)` sending `(c, x)` to `y(c)`. -/
def elemDiagram (C : SmallCat) (X : (IndCat C).Obj) :
    SmallToLargeFunctor (ElemCat C X.1) (IndCat C) where
  obj a := (yonedaInd C).obj a.1
  map f := (yonedaInd C).map f.1
  map_id a := (yonedaInd C).map_id a.1
  map_comp g f := (yonedaInd C).map_comp g.1 f.1

/-- The canonical Yoneda cocone `y(a.1) → X` indexed by `a ∈ El(X)`. -/
def elemCocone (C : SmallCat) (X : (IndCat C).Obj) (a : (ElemCat C X.1).Obj) :
    (IndCat C).Hom ((elemDiagram C X).obj a) X where
  app _ f := X.1.map f a.2
  nat g f := X.1.map_comp f g a.2

/-- Inclusion functor `Ind(C) ↪ PSh(C)`. -/
def indIncl (C : SmallCat) : LargeFunctor (IndCat C) (PShCat C) where
  obj X := X.1
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Filtered-colimit relation on `Σ i, (D.obj i).obj c` for a diagram `D : I → PSh(C)`. -/
def PShFiltRel {C I : SmallCat} (D : SmallToLargeFunctor I (PShCat C)) (c : C.Obj)
    (a b : Σ i : I.Obj, (D.obj i).obj c) : Prop :=
  ∃ (k : I.Obj) (u : I.Hom a.1 k) (v : I.Hom b.1 k),
    (D.map u).app c a.2 = (D.map v).app c b.2

/-- Pointwise filtered colimit presheaf `colim D : PSh(C)`. -/
def pshFiltColim {C I : SmallCat} (D : SmallToLargeFunctor I (PShCat C)) : PSh C where
  obj c := Quot (PShFiltRel D c)
  map f := Quot.lift (fun a => Quot.mk _ ⟨a.1, (D.obj a.1).map f a.2⟩) (by
    intro a b ⟨k, u, v, huv⟩
    apply Quot.sound
    refine ⟨k, u, v, ?_⟩
    rw [(D.map u).nat, (D.map v).nat, huv])
  map_id c q := Quot.inductionOn q (fun a => by
    change Quot.mk (PShFiltRel D c) (Sigma.mk a.1 ((D.obj a.1).map (C.id c) a.2)) =
      Quot.mk (PShFiltRel D c) a
    rw [(D.obj a.1).map_id])
  map_comp {A _ _} g f q := Quot.inductionOn q (fun a => by
    change Quot.mk (PShFiltRel D A) (Sigma.mk a.1 ((D.obj a.1).map (C.comp g f) a.2)) =
      Quot.mk (PShFiltRel D A) (Sigma.mk a.1 ((D.obj a.1).map f ((D.obj a.1).map g a.2)))
    rw [(D.obj a.1).map_comp])

/-- Colimit cocone morphisms `D(i) → pshFiltColim D`. -/
def pshFiltCocone {C I : SmallCat} (D : SmallToLargeFunctor I (PShCat C)) (i : I.Obj) :
    (PShCat C).Hom (D.obj i) (pshFiltColim D) where
  app c x := Quot.mk (PShFiltRel D c) ⟨i, x⟩
  nat _ _ := rfl

/-- Binary coproduct data in a small category `C`. -/
structure CoprodData (C : SmallCat) (X Y : C.Obj) where
  P : C.Obj
  inl : C.Hom X P
  inr : C.Hom Y P
  desc : ∀ {Z : C.Obj}, C.Hom X Z → C.Hom Y Z → C.Hom P Z
  desc_inl : ∀ {Z : C.Obj} (u : C.Hom X Z) (v : C.Hom Y Z), C.comp (desc u v) inl = u
  desc_inr : ∀ {Z : C.Obj} (u : C.Hom X Z) (v : C.Hom Y Z), C.comp (desc u v) inr = v
  uniq : ∀ {Z : C.Obj} {h₁ h₂ : C.Hom P Z},
    C.comp h₁ inl = C.comp h₂ inl → C.comp h₁ inr = C.comp h₂ inr → h₁ = h₂

/-- Coequalizer data for a parallel pair `f, g : X → Y` in a small category `C`. -/
structure CoeqData (C : SmallCat) {X Y : C.Obj} (f g : C.Hom X Y) where
  Q : C.Obj
  q : C.Hom Y Q
  comm : C.comp q f = C.comp q g
  desc : ∀ {Z : C.Obj} (h : C.Hom Y Z), C.comp h f = C.comp h g → C.Hom Q Z
  desc_q : ∀ {Z : C.Obj} (h : C.Hom Y Z) (hh : C.comp h f = C.comp h g),
    C.comp (desc h hh) q = h
  uniq : ∀ {Z : C.Obj} {u₁ u₂ : C.Hom Q Z},
    C.comp u₁ q = C.comp u₂ q → u₁ = u₂

/-- Chosen finite colimits (initial object, binary coproducts, coequalizers) in `C`. -/
structure HasFiniteColimits (C : SmallCat) where
  init : C.Obj
  fromInit : ∀ X : C.Obj, C.Hom init X
  fromInit_uniq : ∀ {X : C.Obj} (f : C.Hom init X), f = fromInit X
  coprod : ∀ X Y : C.Obj, CoprodData C X Y
  coeq : ∀ {X Y : C.Obj} (f g : C.Hom X Y), CoeqData C f g

/-- A functor `G : C → E` preserves the chosen finite colimits of `C`. -/
def PreservesFiniteColimits {C : SmallCat} (hC : HasFiniteColimits C)
    {E : LargeCat} (G : SmallToLargeFunctor C E) : Prop :=
  (∀ Z : E.Obj, ∃ u : E.Hom (G.obj hC.init) Z, ∀ u' : E.Hom (G.obj hC.init) Z, u' = u) ∧
  (∀ (X Y : C.Obj) (W : E.Obj) (u : E.Hom (G.obj X) W) (v : E.Hom (G.obj Y) W),
    ∃ h : E.Hom (G.obj (hC.coprod X Y).P) W,
      E.comp h (G.map (hC.coprod X Y).inl) = u ∧
      E.comp h (G.map (hC.coprod X Y).inr) = v ∧
      ∀ h' : E.Hom (G.obj (hC.coprod X Y).P) W,
        E.comp h' (G.map (hC.coprod X Y).inl) = u →
        E.comp h' (G.map (hC.coprod X Y).inr) = v → h' = h) ∧
  (∀ {X Y : C.Obj} (f g : C.Hom X Y) (W : E.Obj) (h : E.Hom (G.obj Y) W),
    E.comp h (G.map f) = E.comp h (G.map g) →
    ∃ u : E.Hom (G.obj (hC.coeq f g).Q) W,
      E.comp u (G.map (hC.coeq f g).q) = h ∧
      ∀ u' : E.Hom (G.obj (hC.coeq f g).Q) W,
        E.comp u' (G.map (hC.coeq f g).q) = h → u' = u)

/-- A functor `F : E₁ → E₂` preserves all filtered colimits. -/
def PreservesFilteredColimits {E₁ E₂ : LargeCat} (F : LargeFunctor E₁ E₂) : Prop :=
  ∀ (I : SmallCat), IsFiltered I →
    ∀ (D : SmallToLargeFunctor I E₁) (L : E₁.Obj) (cocone : ∀ i : I.Obj, E₁.Hom (D.obj i) L),
      IsColimit E₁ D L cocone →
      IsColimit E₂ (compSL D F) (F.obj L) (fun i => F.map (cocone i))

/-- Hom-set adjunction `F ⊣ R` given by a natural family of bijections
    `Hom_E(F(X), e) ≃ Hom_{E₁}(X, R(e))`. -/
def IsAdjunction {E₁ E₂ : LargeCat} (F : LargeFunctor E₁ E₂) (R : LargeFunctor E₂ E₁) : Prop :=
  ∃ (phi : ∀ (X : E₁.Obj) (e : E₂.Obj), E₂.Hom (F.obj X) e → E₁.Hom X (R.obj e)),
    (∀ (X : E₁.Obj) (e : E₂.Obj), IsBijective (phi X e)) ∧
    (∀ {X Y : E₁.Obj} (e : E₂.Obj) (α : E₁.Hom X Y) (f : E₂.Hom (F.obj Y) e),
      phi X e (E₂.comp f (F.map α)) = E₁.comp (phi Y e f) α) ∧
    (∀ (X : E₁.Obj) {e₁ e₂ : E₂.Obj} (g : E₂.Hom e₁ e₂) (f : E₂.Hom (F.obj X) e₁),
      phi X e₂ (E₂.comp g f) = E₁.comp (R.map g) (phi X e₁ f))

/--
Main Theorem for MathOverflow 459374 (Choice-Free Locally Presentable Categories and
Special Adjoint Functor Theorem for `Ind(C)`):

1. **Yoneda Lemma and Finite Presentability (Zero AC)**: For any small category `C` and
   `c ∈ C`, `y(c)` is finitely presentable in `PSh(C)` (and in `Ind(C)`), and
   `Hom_{PSh(C)}(y(c), X) ≃ X(c)` via evaluation at `id_c`.
2. **Canonical Filtered Colimit Presentation (Zero AC)**: For any small category `C` and
   `X ∈ Ind(C)`, `El(X)` is filtered and `(X, elemCocone C X)` is the colimit of
   `elemDiagram C X : El(X) → Ind(C)`.
3. **Closure of `Ind(C)` under Filtered Colimits (Zero AC)**: For any small category `C`,
   any filtered category `I`, and any diagram `D : I → Ind(C)`, `pshFiltColim (compSL D (indIncl C))`
   is flat and forms a colimit of `D` in `Ind(C)` (preserved by `indIncl C`).
4. **Constructive Special Adjoint Functor Theorem for `Ind(C)` (Zero AC, Zero Anafunctors)**:
   For any small category `C` with finite colimits `hC`, any locally small category `E`,
   and any functor `F : Ind(C) → E` preserving filtered colimits and finite colimits of
   representables (`F ∘ yonedaInd C`), there exists a right adjoint `R : E → Ind(C)` with
   `IsAdjunction F R`.
5. **Non-Vacuity**: There exists a concrete finitely cocomplete small category `C` with
   distinct representables `y(c₀) ≠ y(c₁)` in `Ind(C)`, and a functor `F : Ind(C) → Ind(C)`
   satisfying all hypotheses of Part 4.
-/
theorem main :
    (∀ (C : SmallCat) (c : C.Obj),
      IsFinPresentable (PShCat C) (yonedaObj C c) ∧
      ∀ (X : PSh C), IsBijective (fun (α : (PShCat C).Hom (yonedaObj C c) X) => α.app c (C.id c))) ∧
    (∀ (C : SmallCat) (X : (IndCat C).Obj),
      IsFiltered (ElemCat C X.1) ∧
      IsColimit (IndCat C) (elemDiagram C X) X (elemCocone C X)) ∧
    (∀ (C I : SmallCat), IsFiltered I →
      ∀ (D : SmallToLargeFunctor I (IndCat C)),
        ∃ (hflat : IsFlat C (pshFiltColim (compSL D (indIncl C)))),
          IsColimit (IndCat C) D ⟨pshFiltColim (compSL D (indIncl C)), hflat⟩
            (pshFiltCocone (compSL D (indIncl C))) ∧
          IsColimit (PShCat C) (compSL D (indIncl C)) (pshFiltColim (compSL D (indIncl C)))
            (pshFiltCocone (compSL D (indIncl C)))) ∧
    (∀ (C : SmallCat) (hC : HasFiniteColimits C) (E : LargeCat) (F : LargeFunctor (IndCat C) E),
      PreservesFilteredColimits F →
      PreservesFiniteColimits hC (compSL (yonedaInd C) F) →
      ∃ R : LargeFunctor E (IndCat C), IsAdjunction F R) ∧
    (∃ (C : SmallCat) (hC : HasFiniteColimits C) (c₀ c₁ : C.Obj)
       (F : LargeFunctor (IndCat C) (IndCat C)),
      (yonedaInd C).obj c₀ ≠ (yonedaInd C).obj c₁ ∧
      PreservesFilteredColimits F ∧
      PreservesFiniteColimits hC (compSL (yonedaInd C) F)) := by
  sorry

end OMA.S_mo_459374
