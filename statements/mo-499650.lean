import Mathlib.Init

/-!
# Alternative Set Theories and Elementary Topoi (MathOverflow 499650)

We formalize the classification of which alternative set theories yield an elementary topos:

1. **Lawvere–McLarty Categorical Obstruction**: In any category with finite products, an object
   `B` carrying a global-fixed-point-free endomorphism `s : B → B` cannot have an exponential
   `B^V` that is a retract of `V`.
2. **ZF, ZF₂, and the sets of NBG and MK**: Every extensional set universe with terminal set,
   two-element Boolean set, binary Cartesian products, separation, and function spaces forms
   an elementary topos (and this class of universes is non-empty).
3. **NBG and MK (Sets vs. Classes)**: In any class-set model with a universal class `V` and
   predicative class comprehension (covering both NBG and MK), the category of sets forms an
   elementary topos, whereas the category of all classes and class functions is neither
   Cartesian closed nor an elementary topos (the exponential `2^V` cannot exist).
4. **NF and NFU (McLarty 1992)**: In any universal-set model with stratified products and
   stratified piecewise retractions (covering Quine's NF and Jensen's NFU), the category of
   sets and set functions lacks an exponential `2^V`, hence is neither Cartesian closed nor
   an elementary topos.
-/

namespace OMA.S_mo_499650

/-! ## 1. Categories, Finite Limits, Cartesian Closedness, and Elementary Topoi -/

/-- A category with objects and morphisms in `Type`. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  id_comp : {X Y : Obj} → (f : Hom X Y) → comp (id X) f = f
  comp_id : {X Y : Obj} → (f : Hom X Y) → comp f (id Y) = f
  comp_assoc : {W X Y Z : Obj} → (f : Hom W X) → (g : Hom X Y) → (h : Hom Y Z) →
    comp (comp f g) h = comp f (comp g h)

/-- A morphism `m : A → B` is a monomorphism if it is left-cancellable. -/
def IsMono (C : Cat) {A B : C.Obj} (m : C.Hom A B) : Prop :=
  ∀ {Z : C.Obj} (f g : C.Hom Z A), C.comp f m = C.comp g m → f = g

/-- A terminal object in a category `C`. -/
structure HasTerminal (C : Cat) where
  term : C.Obj
  toTerm : (X : C.Obj) → C.Hom X term
  toTerm_unique : {X : C.Obj} → (f : C.Hom X term) → f = toTerm X

/-- Chosen binary products in a category `C`. -/
structure HasBinaryProducts (C : Cat) where
  prod : C.Obj → C.Obj → C.Obj
  fst : (X Y : C.Obj) → C.Hom (prod X Y) X
  snd : (X Y : C.Obj) → C.Hom (prod X Y) Y
  pair : {Z X Y : C.Obj} → C.Hom Z X → C.Hom Z Y → C.Hom Z (prod X Y)
  fst_pair : {Z X Y : C.Obj} → (f : C.Hom Z X) → (g : C.Hom Z Y) →
    C.comp (pair f g) (fst X Y) = f
  snd_pair : {Z X Y : C.Obj} → (f : C.Hom Z X) → (g : C.Hom Z Y) →
    C.comp (pair f g) (snd X Y) = g
  pair_unique : {Z X Y : C.Obj} → (f : C.Hom Z X) → (g : C.Hom Z Y) →
    (h : C.Hom Z (prod X Y)) →
    C.comp h (fst X Y) = f → C.comp h (snd X Y) = g → h = pair f g

/-- Chosen equalizers in a category `C`. -/
structure HasEqualizers (C : Cat) where
  eqObj : {X Y : C.Obj} → C.Hom X Y → C.Hom X Y → C.Obj
  eqHom : {X Y : C.Obj} → (f g : C.Hom X Y) → C.Hom (eqObj f g) X
  eq_cond : {X Y : C.Obj} → (f g : C.Hom X Y) →
    C.comp (eqHom f g) f = C.comp (eqHom f g) g
  eqLift : {Z X Y : C.Obj} → (f g : C.Hom X Y) → (h : C.Hom Z X) →
    C.comp h f = C.comp h g → C.Hom Z (eqObj f g)
  eqLift_fac : {Z X Y : C.Obj} → (f g : C.Hom X Y) → (h : C.Hom Z X) →
    (hh : C.comp h f = C.comp h g) →
    C.comp (eqLift f g h hh) (eqHom f g) = h
  eqLift_unique : {Z X Y : C.Obj} → (f g : C.Hom X Y) → (h : C.Hom Z X) →
    (hh : C.comp h f = C.comp h g) → (k : C.Hom Z (eqObj f g)) →
    C.comp k (eqHom f g) = h → k = eqLift f g h hh

/-- An exponential object `B^A` relative to chosen binary products `P`. -/
structure HasExp (C : Cat) (P : HasBinaryProducts C) (A B : C.Obj) where
  exp : C.Obj
  ev : C.Hom (P.prod exp A) B
  curry : {Z : C.Obj} → C.Hom (P.prod Z A) B → C.Hom Z exp
  ev_curry : {Z : C.Obj} → (f : C.Hom (P.prod Z A) B) →
    C.comp (P.pair (C.comp (P.fst Z A) (curry f)) (P.snd Z A)) ev = f
  curry_unique : {Z : C.Obj} → (f : C.Hom (P.prod Z A) B) → (g : C.Hom Z exp) →
    C.comp (P.pair (C.comp (P.fst Z A) g) (P.snd Z A)) ev = f → g = curry f

/-- A Cartesian closed category: terminal object, binary products, and all exponentials. -/
structure IsCartesianClosed (C : Cat) where
  term : HasTerminal C
  prod : HasBinaryProducts C
  exp : (A B : C.Obj) → HasExp C prod A B

/-- Pullback square predicate in a category `C`. -/
def IsPullback (C : Cat) {P A B D : C.Obj}
    (p1 : C.Hom P A) (p2 : C.Hom P B) (f : C.Hom A D) (g : C.Hom B D) : Prop :=
  C.comp p1 f = C.comp p2 g ∧
  ∀ {Z : C.Obj} (h1 : C.Hom Z A) (h2 : C.Hom Z B),
    C.comp h1 f = C.comp h2 g →
    ∃ u : C.Hom Z P, (C.comp u p1 = h1 ∧ C.comp u p2 = h2) ∧
      ∀ u' : C.Hom Z P, C.comp u' p1 = h1 → C.comp u' p2 = h2 → u' = u

/-- A subobject classifier `trueHom : 1 → Ω` in a category `C` with terminal object `T`. -/
structure HasSubobjectClassifier (C : Cat) (T : HasTerminal C) where
  Ω : C.Obj
  trueHom : C.Hom T.term Ω
  char : {A B : C.Obj} → (m : C.Hom A B) → IsMono C m → C.Hom B Ω
  char_pullback : {A B : C.Obj} → (m : C.Hom A B) → (hm : IsMono C m) →
    IsPullback C m (T.toTerm A) (char m hm) trueHom
  char_unique : {A B : C.Obj} → (m : C.Hom A B) → (hm : IsMono C m) →
    (χ : C.Hom B Ω) → IsPullback C m (T.toTerm A) χ trueHom → χ = char m hm

/-- An elementary topos: finite limits (terminal, binary products, equalizers),
exponentials, and a subobject classifier. -/
structure ElementaryTopos (C : Cat) where
  term : HasTerminal C
  prod : HasBinaryProducts C
  eq : HasEqualizers C
  exp : (A B : C.Obj) → HasExp C prod A B
  subobj : HasSubobjectClassifier C term

/-- `A` is a retract of `V` in `C`. -/
structure IsRetract (C : Cat) (A V : C.Obj) where
  incl : C.Hom A V
  retr : C.Hom V A
  retr_incl : C.comp incl retr = C.id A

/-! ## 2. Set Universes (ZF, ZF₂, and the Sets of NBG and MK) -/

/-- An extensional set universe modeling the sets of ZF, ZF₂, NBG, or MK:
terminal singleton, two-element Boolean set, Cartesian products, separation,
and function spaces. -/
structure SetUniverse where
  Obj : Type
  El : Obj → Type
  unitObj : Obj
  pt : El unitObj
  unit_uniq : (x : El unitObj) → x = pt
  boolObj : Obj
  ff : El boolObj
  tt : El boolObj
  ff_ne_tt : ff ≠ tt
  bool_elim : (x : El boolObj) → x = ff ∨ x = tt
  prodObj : Obj → Obj → Obj
  prodTo : {A B : Obj} → El (prodObj A B) → El A × El B
  prodFrom : {A B : Obj} → El A × El B → El (prodObj A B)
  prod_left : {A B : Obj} → (p : El (prodObj A B)) → prodFrom (prodTo p) = p
  prod_right : {A B : Obj} → (p : El A × El B) → prodTo (prodFrom p) = p
  sepObj : (A : Obj) → (El A → Prop) → Obj
  sepIncl : (A : Obj) → (P : El A → Prop) → El (sepObj A P) → El A
  sep_inj : (A : Obj) → (P : El A → Prop) →
    (x y : El (sepObj A P)) → sepIncl A P x = sepIncl A P y → x = y
  sep_mem : (A : Obj) → (P : El A → Prop) → (x : El A) →
    (∃ y : El (sepObj A P), sepIncl A P y = x) ↔ P x
  funObj : Obj → Obj → Obj
  funApp : {A B : Obj} → El (funObj A B) → El A → El B
  funAbs : {A B : Obj} → (El A → El B) → El (funObj A B)
  fun_beta : {A B : Obj} → (f : El A → El B) → (x : El A) → funApp (funAbs f) x = f x
  fun_eta : {A B : Obj} → (e : El (funObj A B)) → funAbs (funApp e) = e

/-- The category of sets and set functions of a `SetUniverse`. -/
def SetCat (U : SetUniverse) : Cat where
  Obj := U.Obj
  Hom A B := U.El A → U.El B
  id _ := fun x => x
  comp f g := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-! ## 3. Class-Set Models (NBG and MK) -/

/-- A class-set model of NBG or MK:
- `sets` is the underlying `SetUniverse` of sets (which forms an elementary topos);
- `SetVal` is the domain of sets forming the universal class `V`;
- `IsClass` is the collection of classes (subsets of `SetVal` definable in the model),
  containing `V`, `{v0}`, `{v0, v1}`, and closed under Cartesian products;
- `IsClassFunc` is the collection of class functions between classes, closed under
  identities, compositions, constants, Boolean negation, subset inclusion into `V`, and
  predicative piecewise retraction onto any inhabited class `E ⊆ V`. -/
structure ClassSetModel where
  sets : SetUniverse
  SetVal : Type
  v0 : SetVal
  v1 : SetVal
  v0_ne_v1 : v0 ≠ v1
  opair : SetVal → SetVal → SetVal
  ofst : SetVal → SetVal
  osnd : SetVal → SetVal
  ofst_opair : (a b : SetVal) → ofst (opair a b) = a
  osnd_opair : (a b : SetVal) → osnd (opair a b) = b
  IsClass : (SetVal → Prop) → Prop
  univ_isClass : IsClass (fun _ => True)
  unit_isClass : IsClass (fun x => x = v0)
  bool_isClass : IsClass (fun x => x = v0 ∨ x = v1)
  prod_isClass : {A B : SetVal → Prop} → IsClass A → IsClass B →
    IsClass (fun p => ∃ a b, A a ∧ B b ∧ p = opair a b)
  IsClassFunc : {A B : SetVal → Prop} → IsClass A → IsClass B →
    (Subtype A → Subtype B) → Prop
  id_isClassFunc : {A : SetVal → Prop} → (hA : IsClass A) →
    IsClassFunc hA hA (fun x => x)
  comp_isClassFunc : {A B C : SetVal → Prop} →
    {hA : IsClass A} → {hB : IsClass B} → {hC : IsClass C} →
    {f : Subtype A → Subtype B} → {g : Subtype B → Subtype C} →
    IsClassFunc hA hB f → IsClassFunc hB hC g →
    IsClassFunc hA hC (fun x => g (f x))
  const_isClassFunc : {A B : SetVal → Prop} → (hA : IsClass A) → (hB : IsClass B) →
    (b : Subtype B) → IsClassFunc hA hB (fun _ => b)
  incl_univ_isClassFunc : {A : SetVal → Prop} → (hA : IsClass A) →
    IsClassFunc hA univ_isClass (fun x => ⟨x.1, trivial⟩)
  retr_univ_isClassFunc : {A : SetVal → Prop} → (hA : IsClass A) →
    (a0 : Subtype A) →
    ∃ r : Subtype (fun _ : SetVal => True) → Subtype A,
      IsClassFunc univ_isClass hA r ∧ ∀ x : Subtype A, r ⟨x.1, trivial⟩ = x
  neg_isClassFunc :
    ∃ neg : Subtype (fun x => x = v0 ∨ x = v1) → Subtype (fun x => x = v0 ∨ x = v1),
      IsClassFunc bool_isClass bool_isClass neg ∧
      neg ⟨v0, Or.inl rfl⟩ = ⟨v1, Or.inr rfl⟩ ∧
      neg ⟨v1, Or.inr rfl⟩ = ⟨v0, Or.inl rfl⟩

/-- Objects of the category of classes in a `ClassSetModel`. -/
structure ClassObj (M : ClassSetModel) where
  pred : M.SetVal → Prop
  isClass : M.IsClass pred

/-- Morphisms (class functions) in a `ClassSetModel`. -/
structure ClassHom (M : ClassSetModel) (A B : ClassObj M) where
  fn : Subtype A.pred → Subtype B.pred
  isClassFunc : M.IsClassFunc A.isClass B.isClass fn

/-- The category of all classes and class functions of a `ClassSetModel` (NBG or MK). -/
def ClassCat (M : ClassSetModel) : Cat where
  Obj := ClassObj M
  Hom A B := ClassHom M A B
  id A := ⟨fun x => x, M.id_isClassFunc A.isClass⟩
  comp f g := ⟨fun x => g.fn (f.fn x), M.comp_isClassFunc f.isClassFunc g.isClassFunc⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-! ## 4. Universal-Set Models (Quine's NF and Jensen's NFU) -/

/-- A universal-set model of NF or NFU:
- `SetVal` is the domain of sets/individuals, with universal set `V = fun _ => True`;
- `IsSet` picks out the sets of the model (containing `V`, `{v0}`, `{v0, v1}`);
- `IsSetFunc` picks out the set functions (closed under identities, compositions, constants,
  Boolean negation, subset inclusion into `V`, and stratified piecewise retraction onto any
  inhabited set `E ⊆ V`). -/
structure UniversalSetModel where
  SetVal : Type
  v0 : SetVal
  v1 : SetVal
  v0_ne_v1 : v0 ≠ v1
  IsSet : (SetVal → Prop) → Prop
  univ_isSet : IsSet (fun _ => True)
  unit_isSet : IsSet (fun x => x = v0)
  bool_isSet : IsSet (fun x => x = v0 ∨ x = v1)
  IsSetFunc : {A B : SetVal → Prop} → IsSet A → IsSet B →
    (Subtype A → Subtype B) → Prop
  id_isSetFunc : {A : SetVal → Prop} → (hA : IsSet A) →
    IsSetFunc hA hA (fun x => x)
  comp_isSetFunc : {A B C : SetVal → Prop} →
    {hA : IsSet A} → {hB : IsSet B} → {hC : IsSet C} →
    {f : Subtype A → Subtype B} → {g : Subtype B → Subtype C} →
    IsSetFunc hA hB f → IsSetFunc hB hC g →
    IsSetFunc hA hC (fun x => g (f x))
  const_isSetFunc : {A B : SetVal → Prop} → (hA : IsSet A) → (hB : IsSet B) →
    (b : Subtype B) → IsSetFunc hA hB (fun _ => b)
  incl_univ_isSetFunc : {A : SetVal → Prop} → (hA : IsSet A) →
    IsSetFunc hA univ_isSet (fun x => ⟨x.1, trivial⟩)
  retr_univ_isSetFunc : {A : SetVal → Prop} → (hA : IsSet A) →
    (a0 : Subtype A) →
    ∃ r : Subtype (fun _ : SetVal => True) → Subtype A,
      IsSetFunc univ_isSet hA r ∧ ∀ x : Subtype A, r ⟨x.1, trivial⟩ = x
  neg_isSetFunc :
    ∃ neg : Subtype (fun x => x = v0 ∨ x = v1) → Subtype (fun x => x = v0 ∨ x = v1),
      IsSetFunc bool_isSet bool_isSet neg ∧
      neg ⟨v0, Or.inl rfl⟩ = ⟨v1, Or.inr rfl⟩ ∧
      neg ⟨v1, Or.inr rfl⟩ = ⟨v0, Or.inl rfl⟩

/-- Objects of the category of sets in a `UniversalSetModel` (NF / NFU). -/
structure NFObj (M : UniversalSetModel) where
  pred : M.SetVal → Prop
  isSet : M.IsSet pred

/-- Morphisms (set functions) in a `UniversalSetModel` (NF / NFU). -/
structure NFHom (M : UniversalSetModel) (A B : NFObj M) where
  fn : Subtype A.pred → Subtype B.pred
  isSetFunc : M.IsSetFunc A.isSet B.isSet fn

/-- The category of sets and set functions of a `UniversalSetModel` (NF or NFU). -/
def NFSetCat (M : UniversalSetModel) : Cat where
  Obj := NFObj M
  Hom A B := NFHom M A B
  id A := ⟨fun x => x, M.id_isSetFunc A.isSet⟩
  comp f g := ⟨fun x => g.fn (f.fn x), M.comp_isSetFunc f.isSetFunc g.isSetFunc⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The universal set `V` as an object of `NFSetCat M`. -/
def nfUniv (M : UniversalSetModel) : (NFSetCat M).Obj :=
  ⟨fun _ => True, M.univ_isSet⟩

/-- The two-element Boolean set `{v0, v1}` as an object of `NFSetCat M`. -/
def nfBool (M : UniversalSetModel) : (NFSetCat M).Obj :=
  ⟨fun x => x = M.v0 ∨ x = M.v1, M.bool_isSet⟩

/-! ## 5. Main Classification Theorem -/

/-- Complete classification for MathOverflow 499650:
1. **Lawvere–McLarty Obstruction**: In any category with terminal object and binary products,
   an object `B` with a global-fixed-point-free endomorphism cannot admit an exponential
   `B^V` that is a retract of `V`.
2. **ZF, ZF₂, and the sets of NBG/MK**: Every `SetUniverse` yields an elementary topos,
   and `SetUniverse` is non-empty.
3. **NBG and MK (Sets vs. Classes)**: In every `ClassSetModel`, the category of sets is an
   elementary topos while the category of classes is neither Cartesian closed nor an
   elementary topos, and `ClassSetModel` is non-empty.
4. **NF and NFU (McLarty 1992)**: In every `UniversalSetModel`, no binary-product structure
   admits an exponential `(nfBool M)^(nfUniv M)`, so `NFSetCat M` is neither Cartesian closed
   nor an elementary topos, and `UniversalSetModel` is non-empty. -/
theorem main :
    (∀ (C : Cat) (T : HasTerminal C) (P : HasBinaryProducts C)
        (V B : C.Obj) (s : C.Hom B B),
      (∀ b : C.Hom T.term B, C.comp b s ≠ b) →
      ∀ (E : HasExp C P V B), IsRetract C E.exp V → False) ∧
    ((∀ U : SetUniverse, Nonempty (ElementaryTopos (SetCat U))) ∧
      Nonempty SetUniverse) ∧
    ((∀ M : ClassSetModel,
        Nonempty (ElementaryTopos (SetCat M.sets)) ∧
        ¬ Nonempty (IsCartesianClosed (ClassCat M)) ∧
        ¬ Nonempty (ElementaryTopos (ClassCat M))) ∧
      Nonempty ClassSetModel) ∧
    ((∀ M : UniversalSetModel,
        (∀ (P : HasBinaryProducts (NFSetCat M)),
          ¬ Nonempty (HasExp (NFSetCat M) P (nfUniv M) (nfBool M))) ∧
        ¬ Nonempty (IsCartesianClosed (NFSetCat M)) ∧
        ¬ Nonempty (ElementaryTopos (NFSetCat M))) ∧
      Nonempty UniversalSetModel) := by
  sorry

end OMA.S_mo_499650
