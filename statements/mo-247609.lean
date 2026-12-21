import Mathlib.Logic.Function.Basic

namespace OMA.S_mo_247609

/-!
# Left-induced model structure from Cat to RelCat along the homotopy category functor (`mo-247609`)

We formalize the adjunction `h : RelCat ⇄ Cat : i` between the category of small relative
categories and the category of small categories, where `i(C) = (C, Iso(C))` equips a category `C`
with its isomorphisms as weak equivalences and `h(R)` is the Gabriel-Zisman localization
(homotopy category) of `R` constructed explicitly as a quotient of zigzag paths.

In the left-induced model structure on `RelCat` transferred from the canonical (folk) model
structure on `Cat` along `h`:
- weak equivalences are relative functors `F` such that `h(F)` is an equivalence of categories;
- cofibrations are relative functors that are injective on objects;
- acyclic cofibrations are injective-on-objects relative functors inducing an equivalence on `h`;
- fibrant objects are relative categories having the right lifting property against all acyclic
  cofibrations.

We establish four results answering the questions of `mo-247609`:
1. **Quillen equivalence with `Cat`**: For every relative category `R` and category `C`, every
   relative functor `f : R → i(C)` factors uniquely through the unit `η_R : R → i(h(R))` as an
   adjunct `g : h(R) → C`, and `f` is a left-induced weak equivalence iff `g` is an equivalence
   of categories.
2. **Collapse to 1-categories**: For every relative category `R`, the unit `η_R : R → i(h(R))` is
   itself a weak equivalence in the left-induced model structure, so the model structure models
   1-categories (not `(∞,1)`-categories as in Barwick-Kan).
3. **Exact characterization of fibrant objects**: A relative category `X` is fibrant if and only
   if its weak equivalences are precisely the isomorphisms of its underlying category.
4. **Refutation of the saturation guess**: Every fibrant relative category is saturated, yet
   saturation is strictly weaker than fibrancy (there exists a saturated, non-fibrant relative
   category).
-/

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A morphism in a category is an isomorphism if it has a two-sided inverse. -/
def IsIso {C : SmallCat} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y

/-- A functor between small categories. -/
structure Functor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ (X : C.Obj), map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Identity functor. -/
def Functor.id (C : SmallCat) : Functor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors in diagram order (`F` followed by `G`). -/
def Functor.comp {C D E : SmallCat} (F : Functor C D) (G : Functor D E) : Functor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]

/-- A natural isomorphism between functors `F, G : C → D`. -/
structure NatIso {C D : SmallCat} (F G : Functor C D) where
  hom : (X : C.Obj) → D.Hom (F.obj X) (G.obj X)
  inv : (X : C.Obj) → D.Hom (G.obj X) (F.obj X)
  hom_inv_id : ∀ (X : C.Obj), D.comp (hom X) (inv X) = D.id (F.obj X)
  inv_hom_id : ∀ (X : C.Obj), D.comp (inv X) (hom X) = D.id (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (F.map f) (hom Y) = D.comp (hom X) (G.map f)

/-- A functor `F : C → D` is an equivalence of categories if it admits a quasi-inverse. -/
def IsEquiv {C D : SmallCat} (F : Functor C D) : Prop :=
  ∃ (G : Functor D C),
    Nonempty (NatIso (Functor.id C) (Functor.comp F G)) ∧
    Nonempty (NatIso (Functor.comp G F) (Functor.id D))

/-- A small relative category: a category equipped with a wide subcategory `W` of weak
equivalences. -/
structure RelCat where
  cat : SmallCat
  W : {X Y : cat.Obj} → cat.Hom X Y → Prop
  id_mem : ∀ (X : cat.Obj), W (cat.id X)
  comp_mem : ∀ {X Y Z : cat.Obj} {f : cat.Hom X Y} {g : cat.Hom Y Z},
    W f → W g → W (cat.comp f g)

/-- A relative functor between relative categories. -/
structure RelFunctor (A B : RelCat) where
  toFunctor : Functor A.cat B.cat
  map_W : ∀ {X Y : A.cat.Obj} {f : A.cat.Hom X Y}, A.W f → B.W (toFunctor.map f)

/-- Composition of relative functors in diagram order. -/
def RelFunctor.comp {A B C : RelCat} (F : RelFunctor A B) (G : RelFunctor B C) :
    RelFunctor A C where
  toFunctor := Functor.comp F.toFunctor G.toFunctor
  map_W hf := G.map_W (F.map_W hf)

/-- The right adjoint `i : Cat → RelCat`, equipping a category with its isomorphisms as weak
equivalences. -/
def isoRel (C : SmallCat) : RelCat where
  cat := C
  W f := IsIso f
  id_mem X := ⟨C.id X, C.id_comp _, C.id_comp _⟩
  comp_mem := by
    rintro X Y Z f g ⟨fi, hfi1, hfi2⟩ ⟨gi, hgi1, hgi2⟩
    refine ⟨C.comp gi fi, ?_, ?_⟩
    · rw [C.comp_assoc, ← C.comp_assoc g gi fi, hgi1, C.id_comp, hfi1]
    · rw [C.comp_assoc, ← C.comp_assoc fi f g, hfi2, C.id_comp, hgi2]

/-- Action of `i : Cat → RelCat` on functors. -/
def isoRelMap {C D : SmallCat} (F : Functor C D) : RelFunctor (isoRel C) (isoRel D) where
  toFunctor := F
  map_W := by
    rintro X Y f ⟨g, h1, h2⟩
    refine ⟨F.map g, ?_, ?_⟩
    · exact (F.map_comp f g).symm.trans ((congrArg F.map h1).trans (F.map_id X))
    · exact (F.map_comp g f).symm.trans ((congrArg F.map h2).trans (F.map_id Y))

/-- Formal zigzag paths in a relative category `R` with formal inverses of morphisms in `R.W`. -/
inductive ZigZag (R : RelCat) : R.cat.Obj → R.cat.Obj → Type where
  | nil (X : R.cat.Obj) : ZigZag R X X
  | fwd {X Y Z : R.cat.Obj} (f : R.cat.Hom X Y) (p : ZigZag R Y Z) : ZigZag R X Z
  | bwd {X Y Z : R.cat.Obj} (w : R.cat.Hom Y X) (hw : R.W w) (p : ZigZag R Y Z) : ZigZag R X Z

/-- Concatenation of zigzag paths. -/
def ZigZag.append {R : RelCat} {X Y Z : R.cat.Obj} :
    ZigZag R X Y → ZigZag R Y Z → ZigZag R X Z
  | .nil _, q => q
  | .fwd f p, q => .fwd f (p.append q)
  | .bwd w hw p, q => .bwd w hw (p.append q)

/-- Generating relations for the Gabriel-Zisman localization of `R`. -/
inductive LocStep (R : RelCat) : {X Y : R.cat.Obj} → ZigZag R X Y → ZigZag R X Y → Prop where
  | id_fwd {X Y : R.cat.Obj} (p : ZigZag R X Y) :
      LocStep R (.fwd (R.cat.id X) p) p
  | comp_fwd {X Y Z U : R.cat.Obj} (f : R.cat.Hom X Y) (g : R.cat.Hom Y Z) (p : ZigZag R Z U) :
      LocStep R (.fwd (R.cat.comp f g) p) (.fwd f (.fwd g p))
  | fwd_bwd {X Y Z : R.cat.Obj} (w : R.cat.Hom X Y) (hw : R.W w) (p : ZigZag R X Z) :
      LocStep R (.fwd w (.bwd w hw p)) p
  | bwd_fwd {X Y Z : R.cat.Obj} (w : R.cat.Hom Y X) (hw : R.W w) (p : ZigZag R X Z) :
      LocStep R (.bwd w hw (.fwd w p)) p
  | fwd_congr {X Y Z : R.cat.Obj} (f : R.cat.Hom X Y) {p q : ZigZag R Y Z} :
      LocStep R p q → LocStep R (.fwd f p) (.fwd f q)
  | bwd_congr {X Y Z : R.cat.Obj} (w : R.cat.Hom Y X) (hw : R.W w) {p q : ZigZag R Y Z} :
      LocStep R p q → LocStep R (.bwd w hw p) (.bwd w hw q)

/-- The homotopy category (Gabriel-Zisman localization) `h(R)` of a relative category `R`. -/
def hoCat (R : RelCat) : SmallCat where
  Obj := R.cat.Obj
  Hom X Y := Quot (LocStep R (X := X) (Y := Y))
  id X := Quot.mk _ (.nil X)
  comp {X Y Z} :=
    have append_right : ∀ {A B C : R.cat.Obj} (r : ZigZag R A B) {p q : ZigZag R B C},
        LocStep R p q → LocStep R (r.append p) (r.append q) := by
      intro A B C r
      induction r with
      | nil _ => intro _ _ h; exact h
      | fwd f r ih => intro _ _ h; exact LocStep.fwd_congr f (ih h)
      | bwd w hw r ih => intro _ _ h; exact LocStep.bwd_congr w hw (ih h)
    have append_left : ∀ {A B C : R.cat.Obj} {p q : ZigZag R A B},
        LocStep R p q → ∀ (r : ZigZag R B C), LocStep R (p.append r) (q.append r) := by
      intro A B C p q h
      induction h with
      | id_fwd p => intro r; exact LocStep.id_fwd (p.append r)
      | comp_fwd f g p => intro r; exact LocStep.comp_fwd f g (p.append r)
      | fwd_bwd w hw p => intro r; exact LocStep.fwd_bwd w hw (p.append r)
      | bwd_fwd w hw p => intro r; exact LocStep.bwd_fwd w hw (p.append r)
      | fwd_congr f _ ih => intro r; exact LocStep.fwd_congr f (ih r)
      | bwd_congr w hw _ ih => intro r; exact LocStep.bwd_congr w hw (ih r)
    Quot.lift
      (fun p => Quot.lift (fun q => Quot.mk _ (p.append q))
        (fun _ _ h => Quot.sound (append_right p h)))
      (fun _ _ h => by
        funext q
        induction q using Quot.ind with
        | _ q => exact Quot.sound (append_left h q))
  id_comp {X Y} f := by
    induction f using Quot.ind with
    | _ p => rfl
  comp_id {X Y} f := by
    have append_nil : ∀ {A B : R.cat.Obj} (p : ZigZag R A B), p.append (.nil B) = p := by
      intro A B p
      induction p with
      | nil _ => rfl
      | fwd f p ih => simp [ZigZag.append, ih]
      | bwd w hw p ih => simp [ZigZag.append, ih]
    induction f using Quot.ind with
    | _ p => exact congrArg (Quot.mk _) (append_nil p)
  comp_assoc {W X Y Z} f g h := by
    have append_assoc : ∀ {A B C D : R.cat.Obj}
        (p : ZigZag R A B) (q : ZigZag R B C) (r : ZigZag R C D),
        (p.append q).append r = p.append (q.append r) := by
      intro A B C D p
      induction p with
      | nil _ => intro _ _; rfl
      | fwd f p ih => intro q r; simp [ZigZag.append, ih]
      | bwd w hw p ih => intro q r; simp [ZigZag.append, ih]
    induction f using Quot.ind with
    | _ p =>
      induction g using Quot.ind with
      | _ q =>
        induction h using Quot.ind with
        | _ r => exact congrArg (Quot.mk _) (append_assoc p q r)

/-- Action of a relative functor on zigzag paths. -/
def zigZagMap {A B : RelCat} (F : RelFunctor A B) {X Y : A.cat.Obj} :
    ZigZag A X Y → ZigZag B (F.toFunctor.obj X) (F.toFunctor.obj Y)
  | .nil X => .nil (F.toFunctor.obj X)
  | .fwd f p => .fwd (F.toFunctor.map f) (zigZagMap F p)
  | .bwd w hw p => .bwd (F.toFunctor.map w) (F.map_W hw) (zigZagMap F p)

/-- The functorial action `h(F) : h(A) → h(B)` of the homotopy category functor `h`. -/
def hoMap {A B : RelCat} (F : RelFunctor A B) : Functor (hoCat A) (hoCat B) where
  obj := F.toFunctor.obj
  map {X Y} :=
    have map_step : ∀ {U V : A.cat.Obj} {p q : ZigZag A U V}, LocStep A p q →
        Quot.mk (LocStep B) (zigZagMap F p) = Quot.mk (LocStep B) (zigZagMap F q) := by
      intro U V p q h
      induction h with
      | id_fwd p =>
        change Quot.mk (LocStep B) (ZigZag.fwd (F.toFunctor.map (A.cat.id _)) (zigZagMap F p)) = _
        rw [F.toFunctor.map_id]
        exact Quot.sound (LocStep.id_fwd _)
      | comp_fwd f g p =>
        change Quot.mk (LocStep B)
          (ZigZag.fwd (F.toFunctor.map (A.cat.comp f g)) (zigZagMap F p)) = _
        rw [F.toFunctor.map_comp]
        exact Quot.sound (LocStep.comp_fwd _ _ _)
      | fwd_bwd w hw p =>
        exact Quot.sound (LocStep.fwd_bwd (F.toFunctor.map w) (F.map_W hw) (zigZagMap F p))
      | bwd_fwd w hw p =>
        exact Quot.sound (LocStep.bwd_fwd (F.toFunctor.map w) (F.map_W hw) (zigZagMap F p))
      | fwd_congr f _ ih =>
        exact congrArg ((hoCat B).comp (Quot.mk _ (ZigZag.fwd (F.toFunctor.map f) (.nil _)))) ih
      | bwd_congr w hw _ ih =>
        exact congrArg
          ((hoCat B).comp (Quot.mk _ (ZigZag.bwd (F.toFunctor.map w) (F.map_W hw) (.nil _)))) ih
    Quot.lift (fun p => Quot.mk (LocStep B) (zigZagMap F p)) (fun _ _ h => map_step h)
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    have map_append : ∀ {U V W : A.cat.Obj} (p : ZigZag A U V) (q : ZigZag A V W),
        zigZagMap F (p.append q) = (zigZagMap F p).append (zigZagMap F q) := by
      intro U V W p
      induction p with
      | nil _ => intro _; rfl
      | fwd f p ih => intro q; simp [ZigZag.append, zigZagMap, ih]
      | bwd w hw p ih => intro q; simp [ZigZag.append, zigZagMap, ih]
    induction f using Quot.ind with
    | _ p =>
      induction g using Quot.ind with
      | _ q =>
        exact congrArg (Quot.mk _) (map_append p q)

/-- The canonical localization functor `R.cat → h(R)`. -/
def locFunctor (R : RelCat) : Functor R.cat (hoCat R) where
  obj X := X
  map f := Quot.mk _ (.fwd f (.nil _))
  map_id X := Quot.sound (LocStep.id_fwd (.nil X))
  map_comp f g := Quot.sound (LocStep.comp_fwd f g (.nil _))

/-- The unit `η_R : R → i(h(R))` of the adjunction `h ⊣ i`. -/
def unitRel (R : RelCat) : RelFunctor R (isoRel (hoCat R)) where
  toFunctor := locFunctor R
  map_W {X Y} {w} hw := by
    refine ⟨Quot.mk _ (.bwd w hw (.nil X)), ?_, ?_⟩
    · exact Quot.sound (LocStep.fwd_bwd w hw (.nil X))
    · exact Quot.sound (LocStep.bwd_fwd w hw (.nil Y))

/-- Weak equivalences in the left-induced model structure on `RelCat`: relative functors inducing
an equivalence of homotopy categories. -/
def IsWeakEquiv {A B : RelCat} (F : RelFunctor A B) : Prop :=
  IsEquiv (hoMap F)

/-- Cofibrations in the left-induced model structure on `RelCat`: injective-on-objects relative
functors. -/
def IsCofib {A B : RelCat} (F : RelFunctor A B) : Prop :=
  Function.Injective F.toFunctor.obj

/-- Acyclic cofibrations in the left-induced model structure on `RelCat`. -/
def IsAcyclicCofib {A B : RelCat} (F : RelFunctor A B) : Prop :=
  IsCofib F ∧ IsWeakEquiv F

/-- A relative category `X` is fibrant in the left-induced model structure if it has the right
lifting property with respect to all acyclic cofibrations. -/
def IsFibrant (X : RelCat) : Prop :=
  ∀ {A B : RelCat} (j : RelFunctor A B), IsAcyclicCofib j →
    ∀ (f : RelFunctor A X), ∃ (l : RelFunctor B X), RelFunctor.comp j l = f

/-- A relative category `X` is saturated if every morphism inverted in `h(X)` belongs to `X.W`. -/
def IsSaturated (X : RelCat) : Prop :=
  ∀ {x y : X.cat.Obj} (f : X.cat.Hom x y), IsIso ((locFunctor X).map f) → X.W f

/-- Main theorem resolving the questions of `mo-247609` about the left-induced model structure
on `RelCat` transferred from the canonical model structure on `Cat` along `h : RelCat ⇄ Cat : i`:
1. `h ⊣ i` is a Quillen equivalence (`f : R → i(C)` corresponds uniquely to `g : h(R) → C`,
   and `f` is a weak equivalence iff `g` is an equivalence of categories).
2. Every relative category `R` is weakly equivalent via the unit `η_R` to `i(h(R))`, showing the
   model structure collapses to 1-categories rather than `(∞,1)`-categories.
3. A relative category `X` is fibrant iff its weak equivalences are precisely the isomorphisms of
   its underlying category.
4. Every fibrant relative category is saturated, but saturation does not imply fibrancy. -/
theorem main :
    (∀ (R : RelCat) (C : SmallCat) (f : RelFunctor R (isoRel C)),
      ∃ (g : Functor (hoCat R) C),
        RelFunctor.comp (unitRel R) (isoRelMap g) = f ∧
        (∀ (g' : Functor (hoCat R) C),
          RelFunctor.comp (unitRel R) (isoRelMap g') = f → g' = g) ∧
        (IsWeakEquiv f ↔ IsEquiv g)) ∧
    (∀ (R : RelCat), IsWeakEquiv (unitRel R)) ∧
    (∀ (X : RelCat),
      IsFibrant X ↔ (∀ {x y : X.cat.Obj} (f : X.cat.Hom x y), X.W f ↔ IsIso f)) ∧
    (∀ (X : RelCat), IsFibrant X → IsSaturated X) ∧
    (∃ (X : RelCat), IsSaturated X ∧ ¬ IsFibrant X) := by
  sorry

end OMA.S_mo_247609
