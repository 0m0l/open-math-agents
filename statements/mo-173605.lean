import Mathlib.Logic.Basic

/-!
# MO-173605: How do you compute a homotopy colimit in a category of fibrant objects?

This formalization provides first-principles sufficient conditions ensuring that a
1-categorical colimiting cocone in an arbitrary Brown category of fibrant objects
`(C, W, F)` — without assuming any Quillen model structure — is a homotopy colimit,
together with a genuine non-model-category CFO (`FinGrpd`) showing that the hypotheses
are necessary:

1. **Cofibration Pushout Criterion (arbitrary Brown CFO)**:
   Let `i : A ⟶ B` be a cofibration (defined intrinsically by the left lifting property
   against all acyclic fibrations `F ∩ W`), and let `P = B ⊔_A D` be a 1-categorical
   pushout of `g : A ⟶ D` along `i`. Then:
   - (a) **Homotopy Extension Property (HEP)**: `i` extends right homotopies into every
     path object `PZ` of every object `Z`.
   - (b) **0-Cell Homotopy Pushout Lifting**: Every homotopy-commutative cocone
     `(u : B ⟶ Z, v : D ⟶ Z, H : A ⟶ PZ)` lifts to a morphism `w : P ⟶ Z` with
     `w ∘ inr = v` and `w ∘ inl` right-homotopic to `u` via a homotopy extending `H`.
   - (c) **Double Path Objects & 1-Cell Homotopy Uniqueness**: Every object `Z` in any
     Brown CFO admits a double path object `DoublePathObject cfo Z` (via Brown's
     factorization lemma), and any two morphisms `w0, w1 : P ⟶ Z` whose restrictions to
     `B` and `D` are connected by right homotopies `KB, KD` compatible via a 2-homotopy
     `M : A ⟶ P2Z` are right-homotopic via a homotopy `K : P ⟶ PZ` extending `KD`.

2. **Automatic Binary Homotopy Coproducts (arbitrary Brown CFO)**:
   Any 1-categorical binary coproduct `B ⊔ D` in any Brown CFO is automatically a
   homotopy coproduct: two maps `w0, w1 : B ⊔ D ⟶ Z` are right-homotopic if and only
   if their restrictions to `B` and `D` are right-homotopic.

3. **Homotopical Colimit Criterion (Derived Left Adjoint on Gabriel–Zisman Localization)**:
   For any Brown CFO `(C, W, F)`, any small indexing category `J`, and any 1-categorical
   colimit functor `colim : C^J ⟶ C` that is homotopical (preserves levelwise weak
   equivalences), `colim` descends to a genuine left adjoint to the localized constant
   diagram functor `Loc(const) : C[W⁻¹] ⟶ (C^J)[W_J⁻¹]`, commuting with the canonical
   localization functors.

4. **Non-Model-Category CFO (`FinGrpd`) & Failure Without Cofibration**:
   The category `FinGrpd` of finite groupoids with equivalences of groupoids (`W`) and
   isofibrations (`F`) is a genuine Brown CFO that is **not** cocomplete (it has no
   `ℕ`-indexed coproduct of the terminal groupoid `ptGrpd`, hence is not a Quillen
   model category), yet the strict pushout `ptGrpd ⊔_{twoPtGrpd} ptGrpd = ptGrpd`
   along the non-cofibration `twoPtGrpd ⟶ ptGrpd` fails to be a homotopy pushout
   (witnessed by `Z = B(ℤ/2)` for every path object of `B(ℤ/2)`).
-/

namespace OMA.S_mo_173605

universe u v

/-! ## 1. Categories, Limits, Colimits, and Brown Categories of Fibrant Objects -/

/-- A category with objects and morphisms in `Type u`. -/
structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- An isomorphism in a category `C`. -/
structure IsIso (C : Cat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop where
  exists_inv : ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y

/-- A terminal object in a category `C`. -/
structure IsTerminal (C : Cat.{u}) (t : C.Obj) where
  toTerm : ∀ X : C.Obj, C.Hom X t
  uniq : ∀ (X : C.Obj) (f : C.Hom X t), f = toTerm X

/-- A binary product of `X` and `Y` in `C`. -/
structure BinaryProd (C : Cat.{u}) (X Y : C.Obj) where
  obj : C.Obj
  fst : C.Hom obj X
  snd : C.Hom obj Y
  lift : ∀ {W : C.Obj}, C.Hom W X → C.Hom W Y → C.Hom W obj
  lift_fst : ∀ {W : C.Obj} (f : C.Hom W X) (g : C.Hom W Y), C.comp (lift f g) fst = f
  lift_snd : ∀ {W : C.Obj} (f : C.Hom W X) (g : C.Hom W Y), C.comp (lift f g) snd = g
  lift_uniq : ∀ {W : C.Obj} (f : C.Hom W X) (g : C.Hom W Y) (h : C.Hom W obj),
    C.comp h fst = f → C.comp h snd = g → h = lift f g

/-- A pullback square for `f : A ⟶ B` and `p : E ⟶ B` in `C`. -/
structure PullbackSquare (C : Cat.{u}) {A E B : C.Obj}
    (f : C.Hom A B) (p : C.Hom E B) where
  obj : C.Obj
  fst : C.Hom obj A
  snd : C.Hom obj E
  comm : C.comp fst f = C.comp snd p
  lift : ∀ {W : C.Obj} (u : C.Hom W A) (v : C.Hom W E),
    C.comp u f = C.comp v p → C.Hom W obj
  lift_fst : ∀ {W : C.Obj} (u : C.Hom W A) (v : C.Hom W E)
    (h : C.comp u f = C.comp v p), C.comp (lift u v h) fst = u
  lift_snd : ∀ {W : C.Obj} (u : C.Hom W A) (v : C.Hom W E)
    (h : C.comp u f = C.comp v p), C.comp (lift u v h) snd = v
  lift_uniq : ∀ {W : C.Obj} (u : C.Hom W A) (v : C.Hom W E)
    (h : C.comp u f = C.comp v p) (k : C.Hom W obj),
    C.comp k fst = u → C.comp k snd = v → k = lift u v h

/-- A pushout square for `i : A ⟶ B` and `g : A ⟶ D` in `C`. -/
structure PushoutSquare (C : Cat.{u}) {A B D : C.Obj}
    (i : C.Hom A B) (g : C.Hom A D) where
  obj : C.Obj
  inl : C.Hom B obj
  inr : C.Hom D obj
  comm : C.comp i inl = C.comp g inr
  desc : ∀ {Z : C.Obj} (u : C.Hom B Z) (v : C.Hom D Z),
    C.comp i u = C.comp g v → C.Hom obj Z
  inl_desc : ∀ {Z : C.Obj} (u : C.Hom B Z) (v : C.Hom D Z)
    (h : C.comp i u = C.comp g v), C.comp inl (desc u v h) = u
  inr_desc : ∀ {Z : C.Obj} (u : C.Hom B Z) (v : C.Hom D Z)
    (h : C.comp i u = C.comp g v), C.comp inr (desc u v h) = v
  desc_uniq : ∀ {Z : C.Obj} (u : C.Hom B Z) (v : C.Hom D Z)
    (h : C.comp i u = C.comp g v) (k : C.Hom obj Z),
    C.comp inl k = u → C.comp inr k = v → k = desc u v h

/-- A binary coproduct of `B` and `D` in `C`. -/
structure BinaryCoprod (C : Cat.{u}) (B D : C.Obj) where
  obj : C.Obj
  inl : C.Hom B obj
  inr : C.Hom D obj
  desc : ∀ {Z : C.Obj}, C.Hom B Z → C.Hom D Z → C.Hom obj Z
  inl_desc : ∀ {Z : C.Obj} (u : C.Hom B Z) (v : C.Hom D Z), C.comp inl (desc u v) = u
  inr_desc : ∀ {Z : C.Obj} (u : C.Hom B Z) (v : C.Hom D Z), C.comp inr (desc u v) = v
  desc_uniq : ∀ {Z : C.Obj} (u : C.Hom B Z) (v : C.Hom D Z) (k : C.Hom obj Z),
    C.comp inl k = u → C.comp inr k = v → k = desc u v

/-- A path object for `X` with respect to weak equivalences `W`, fibrations `F`,
    and a binary product `prod` of `X` with itself. -/
structure PathObject (C : Cat.{u})
    (W F : ∀ (X Y : C.Obj), C.Hom X Y → Prop)
    (X : C.Obj) (prod : BinaryProd C X X) where
  obj : C.Obj
  refl : C.Hom X obj
  d0 : C.Hom obj X
  d1 : C.Hom obj X
  refl_w : W X obj refl
  d0_refl : C.comp refl d0 = C.id X
  d1_refl : C.comp refl d1 = C.id X
  pair_f : F obj prod.obj (prod.lift d0 d1)

/-- A Brown Category of Fibrant Objects structure `(W, F)` on a category `C`. -/
structure BrownCFO (C : Cat.{u}) where
  W : ∀ (X Y : C.Obj), C.Hom X Y → Prop
  F : ∀ (X Y : C.Obj), C.Hom X Y → Prop
  W_iso : ∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso C f → W X Y f
  W_two_of_three_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    W X Y f → W Y Z g → W X Z (C.comp f g)
  W_two_of_three_left : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    W Y Z g → W X Z (C.comp f g) → W X Y f
  W_two_of_three_right : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    W X Y f → W X Z (C.comp f g) → W Y Z g
  F_iso : ∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso C f → F X Y f
  F_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    F X Y f → F Y Z g → F X Z (C.comp f g)
  term : C.Obj
  isTerm : IsTerminal C term
  all_fibrant : ∀ X : C.Obj, F X term (isTerm.toTerm X)
  pullback_of_fib : ∀ {A E B : C.Obj} (f : C.Hom A B) (p : C.Hom E B),
    F E B p → PullbackSquare C f p
  F_pullback : ∀ {A E B : C.Obj} (f : C.Hom A B) (p : C.Hom E B) (hp : F E B p),
    F (pullback_of_fib f p hp).obj A (pullback_of_fib f p hp).fst
  AF_pullback : ∀ {A E B : C.Obj} (f : C.Hom A B) (p : C.Hom E B) (hp : F E B p),
    W E B p → W (pullback_of_fib f p hp).obj A (pullback_of_fib f p hp).fst
  binProd : ∀ X Y : C.Obj, BinaryProd C X Y
  pathObj : ∀ X : C.Obj, PathObject C W F X (binProd X X)

/-- Acyclic fibrations `F ∩ W` in a Brown CFO. -/
def IsAcyclicFib {C : Cat.{u}} (cfo : BrownCFO C) {X Y : C.Obj} (p : C.Hom X Y) : Prop :=
  cfo.F X Y p ∧ cfo.W X Y p

/-- Intrinsic cofibrations in a Brown CFO: morphisms with the left lifting property
    against all acyclic fibrations `F ∩ W`. -/
def IsCofibration {C : Cat.{u}} (cfo : BrownCFO C) {A B : C.Obj} (i : C.Hom A B) : Prop :=
  ∀ {E X : C.Obj} (p : C.Hom E X), IsAcyclicFib cfo p →
    ∀ (u : C.Hom A E) (v : C.Hom B X),
      C.comp i v = C.comp u p →
      ∃ lift : C.Hom B E, C.comp i lift = u ∧ C.comp lift p = v

/-- A double path object for `Z` relative to `PZ := cfo.pathObj Z`: its projections
    `e0, e1 : obj ⟶ PZ` connect paths with identical endpoints and `e0` is an acyclic
    fibration. -/
structure DoublePathObject {C : Cat.{u}} (cfo : BrownCFO C) (Z : C.Obj) where
  obj : C.Obj
  s2 : C.Hom (cfo.pathObj Z).obj obj
  e0 : C.Hom obj (cfo.pathObj Z).obj
  e1 : C.Hom obj (cfo.pathObj Z).obj
  s2_w : cfo.W (cfo.pathObj Z).obj obj s2
  e0_s2 : C.comp s2 e0 = C.id (cfo.pathObj Z).obj
  e1_s2 : C.comp s2 e1 = C.id (cfo.pathObj Z).obj
  same_d0 : C.comp e0 (cfo.pathObj Z).d0 = C.comp e1 (cfo.pathObj Z).d0
  same_d1 : C.comp e0 (cfo.pathObj Z).d1 = C.comp e1 (cfo.pathObj Z).d1
  e0_af : IsAcyclicFib cfo e0

/-! ## 2. Functors, Diagrams, Gabriel–Zisman Localization, and Homotopical Colimits -/

/-- A functor between categories. -/
structure Functor (C : Cat.{u}) (D : Cat.{v}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- A natural transformation between functors. -/
structure NatTrans {C : Cat.{u}} {D : Cat.{v}} (F G : Functor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

/-- Functor category `J ⟶ C` for a small shape `J : Cat.{0}` and `C : Cat.{u}`. -/
def DiagramCat (C : Cat.{u}) (J : Cat.{0}) : Cat.{u} where
  Obj := Functor J C
  Hom F G := NatTrans F G
  id F :=
    { app := fun j => C.id (F.obj j)
      naturality := fun f => by rw [C.comp_id, C.id_comp] }
  comp η θ :=
    { app := fun j => C.comp (η.app j) (θ.app j)
      naturality := fun f => by
        rw [← C.assoc, η.naturality, C.assoc, θ.naturality, ← C.assoc] }
  id_comp η := by
    cases η with
    | mk a n =>
      have h : (fun j => C.comp (C.id _) (a j)) = a := funext (fun j => C.id_comp (a j))
      simp only [h]
  comp_id η := by
    cases η with
    | mk a n =>
      have h : (fun j => C.comp (a j) (C.id _)) = a := funext (fun j => C.comp_id (a j))
      simp only [h]
  assoc α β γ := by
    cases α with
    | mk a1 _ =>
      cases β with
      | mk a2 _ =>
        cases γ with
        | mk a3 _ =>
          have h : (fun j => C.comp (C.comp (a1 j) (a2 j)) (a3 j)) =
              (fun j => C.comp (a1 j) (C.comp (a2 j) (a3 j))) :=
            funext (fun j => C.assoc (a1 j) (a2 j) (a3 j))
          simp only [h]

/-- Constant diagram functor `C ⟶ DiagramCat C J`. -/
def constFunctor (C : Cat.{u}) (J : Cat.{0}) : Functor C (DiagramCat C J) where
  obj X :=
    { obj := fun _ => X
      map := fun _ => C.id X
      map_id := fun _ => rfl
      map_comp := fun _ _ => (C.id_comp (C.id X)).symm }
  map f :=
    { app := fun _ => f
      naturality := fun _ => (C.id_comp f).trans (C.comp_id f).symm }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Levelwise weak equivalences in `DiagramCat C J`. -/
def LevelwiseW {C : Cat.{u}} (cfo : BrownCFO C) (J : Cat.{0})
    (D₁ D₂ : (DiagramCat C J).Obj) (η : (DiagramCat C J).Hom D₁ D₂) : Prop :=
  ∀ j : J.Obj, cfo.W (D₁.obj j) (D₂.obj j) (η.app j)

/-- A 1-categorical colimit functor `colim : DiagramCat C J ⟶ C`, presented as a
    left adjoint to `constFunctor C J`. -/
structure ColimitAdjunction (C : Cat.{u}) (J : Cat.{0}) where
  colim : Functor (DiagramCat C J) C
  unit : ∀ D : (DiagramCat C J).Obj, (DiagramCat C J).Hom D ((constFunctor C J).obj (colim.obj D))
  counit : ∀ X : C.Obj, C.Hom (colim.obj ((constFunctor C J).obj X)) X
  unit_nat : ∀ {D₁ D₂ : (DiagramCat C J).Obj} (η : (DiagramCat C J).Hom D₁ D₂),
    (DiagramCat C J).comp η (unit D₂) =
      (DiagramCat C J).comp (unit D₁) ((constFunctor C J).map (colim.map η))
  counit_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (colim.map ((constFunctor C J).map f)) (counit Y) = C.comp (counit X) f
  triangle_left : ∀ D : (DiagramCat C J).Obj,
    C.comp (colim.map (unit D)) (counit (colim.obj D)) = C.id (colim.obj D)
  triangle_right : ∀ X : C.Obj,
    (DiagramCat C J).comp (unit ((constFunctor C J).obj X))
      ((constFunctor C J).map (counit X)) =
      (DiagramCat C J).id ((constFunctor C J).obj X)

/-- Formal zig-zags of morphisms in `C` and formal inverses of morphisms in `W`. -/
inductive LocZigZag (C : Cat.{u}) (W : ∀ (X Y : C.Obj), C.Hom X Y → Prop) :
    C.Obj → C.Obj → Type u where
  | nil (X : C.Obj) : LocZigZag C W X X
  | fwd {X Y Z : C.Obj} (f : C.Hom X Y) (rest : LocZigZag C W Y Z) : LocZigZag C W X Z
  | bwd {X Y Z : C.Obj} (w : C.Hom Y X) (hw : W Y X w) (rest : LocZigZag C W Y Z) :
      LocZigZag C W X Z

/-- Concatenation of formal zig-zags. -/
def LocZigZag.append {C : Cat.{u}} {W : ∀ (X Y : C.Obj), C.Hom X Y → Prop}
    {X Y Z : C.Obj} : LocZigZag C W X Y → LocZigZag C W Y Z → LocZigZag C W X Z
  | .nil _, q => q
  | .fwd f r, q => .fwd f (r.append q)
  | .bwd w hw r, q => .bwd w hw (r.append q)

/-- The Gabriel–Zisman localization congruence relation on formal zig-zags. -/
inductive LocRel (C : Cat.{u}) (W : ∀ (X Y : C.Obj), C.Hom X Y → Prop) :
    ∀ {X Y : C.Obj}, LocZigZag C W X Y → LocZigZag C W X Y → Prop where
  | refl {X Y : C.Obj} (p : LocZigZag C W X Y) : LocRel C W p p
  | symm {X Y : C.Obj} {p q : LocZigZag C W X Y} : LocRel C W p q → LocRel C W q p
  | trans {X Y : C.Obj} {p q r : LocZigZag C W X Y} :
      LocRel C W p q → LocRel C W q r → LocRel C W p r
  | id_eq {X : C.Obj} :
      LocRel C W (.fwd (C.id X) (.nil X)) (.nil X)
  | comp_eq {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
      LocRel C W (.fwd f (.fwd g (.nil Z))) (.fwd (C.comp f g) (.nil Z))
  | inv_right {X Y : C.Obj} (w : C.Hom X Y) (hw : W X Y w) :
      LocRel C W (.fwd w (.bwd w hw (.nil X))) (.nil X)
  | inv_left {X Y : C.Obj} (w : C.Hom X Y) (hw : W X Y w) :
      LocRel C W (.bwd w hw (.fwd w (.nil Y))) (.nil Y)
  | congr_append {X Y Z : C.Obj} {p₁ p₂ : LocZigZag C W X Y} {q₁ q₂ : LocZigZag C W Y Z} :
      LocRel C W p₁ p₂ → LocRel C W q₁ q₂ → LocRel C W (p₁.append q₁) (p₂.append q₂)

/-- Morphisms in the Gabriel–Zisman localization `C[W⁻¹]`. -/
def LocHom (C : Cat.{u}) (W : ∀ (X Y : C.Obj), C.Hom X Y → Prop) (X Y : C.Obj) : Type u :=
  Quot (@LocRel C W X Y)

/-- Composition of localized morphisms. -/
def LocHom.comp {C : Cat.{u}} {W : ∀ (X Y : C.Obj), C.Hom X Y → Prop}
    {X Y Z : C.Obj} (p : LocHom C W X Y) (q : LocHom C W Y Z) : LocHom C W X Z :=
  Quot.liftOn p
    (fun p' => Quot.liftOn q
      (fun q' => Quot.mk (@LocRel C W X Z) (p'.append q'))
      (fun _ _ hq => Quot.sound (LocRel.congr_append (LocRel.refl p') hq)))
    (fun _ _ hp => by
      refine Quot.inductionOn q (fun q' => ?_)
      exact Quot.sound (LocRel.congr_append hp (LocRel.refl q')))

/-- Canonical image of a morphism in `C[W⁻¹]`. -/
def LocHom.ofHom {C : Cat.{u}} {W : ∀ (X Y : C.Obj), C.Hom X Y → Prop}
    {X Y : C.Obj} (f : C.Hom X Y) : LocHom C W X Y :=
  Quot.mk (@LocRel C W X Y) (.fwd f (.nil Y))

/-- A genuine left adjoint `L ⊣ R` between localized categories `A[WA⁻¹]` and `B[WB⁻¹]`
    commuting with the canonical localization functors from `L : A ⟶ B` and `R : B ⟶ A`. -/
structure LocalizedAdjunction
    (A : Cat.{u}) (WA : ∀ (X Y : A.Obj), A.Hom X Y → Prop)
    (B : Cat.{u}) (WB : ∀ (X Y : B.Obj), B.Hom X Y → Prop)
    (L : Functor A B) (R : Functor B A) where
  L_map : ∀ {X Y : A.Obj}, LocHom A WA X Y → LocHom B WB (L.obj X) (L.obj Y)
  R_map : ∀ {X Y : B.Obj}, LocHom B WB X Y → LocHom A WA (R.obj X) (R.obj Y)
  L_ofHom : ∀ {X Y : A.Obj} (f : A.Hom X Y),
    L_map (LocHom.ofHom f) = LocHom.ofHom (L.map f)
  R_ofHom : ∀ {X Y : B.Obj} (g : B.Hom X Y),
    R_map (LocHom.ofHom g) = LocHom.ofHom (R.map g)
  L_id : ∀ X : A.Obj,
    L_map (Quot.mk (@LocRel A WA X X) (.nil X)) =
      Quot.mk (@LocRel B WB (L.obj X) (L.obj X)) (.nil (L.obj X))
  L_comp : ∀ {X Y Z : A.Obj} (p : LocHom A WA X Y) (q : LocHom A WA Y Z),
    L_map (LocHom.comp p q) = LocHom.comp (L_map p) (L_map q)
  R_id : ∀ X : B.Obj,
    R_map (Quot.mk (@LocRel B WB X X) (.nil X)) =
      Quot.mk (@LocRel A WA (R.obj X) (R.obj X)) (.nil (R.obj X))
  R_comp : ∀ {X Y Z : B.Obj} (p : LocHom B WB X Y) (q : LocHom B WB Y Z),
    R_map (LocHom.comp p q) = LocHom.comp (R_map p) (R_map q)
  unit : ∀ X : A.Obj, LocHom A WA X (R.obj (L.obj X))
  counit : ∀ Y : B.Obj, LocHom B WB (L.obj (R.obj Y)) Y
  unit_nat : ∀ {X₁ X₂ : A.Obj} (p : LocHom A WA X₁ X₂),
    LocHom.comp p (unit X₂) = LocHom.comp (unit X₁) (R_map (L_map p))
  counit_nat : ∀ {Y₁ Y₂ : B.Obj} (q : LocHom B WB Y₁ Y₂),
    LocHom.comp (L_map (R_map q)) (counit Y₂) = LocHom.comp (counit Y₁) q
  triangle_left : ∀ X : A.Obj,
    LocHom.comp (L_map (unit X)) (counit (L.obj X)) =
      Quot.mk (@LocRel B WB (L.obj X) (L.obj X)) (.nil (L.obj X))
  triangle_right : ∀ Y : B.Obj,
    LocHom.comp (unit (R.obj Y)) (R_map (counit Y)) =
      Quot.mk (@LocRel A WA (R.obj Y) (R.obj Y)) (.nil (R.obj Y))

/-! ## 3. Finite Groupoids (`FinGrpd`): A Non-Model-Category Brown CFO -/

/-- A finite groupoid whose objects are `Fin objCard` and whose Hom-sets are
    `Fin (homCard x y)`. -/
structure FinGrpdObj where
  objCard : Nat
  homCard : Fin objCard → Fin objCard → Nat
  id : ∀ x : Fin objCard, Fin (homCard x x)
  comp : ∀ {x y z : Fin objCard},
    Fin (homCard x y) → Fin (homCard y z) → Fin (homCard x z)
  inv : ∀ {x y : Fin objCard}, Fin (homCard x y) → Fin (homCard y x)
  id_comp : ∀ {x y : Fin objCard} (f : Fin (homCard x y)), comp (id x) f = f
  comp_id : ∀ {x y : Fin objCard} (f : Fin (homCard x y)), comp f (id y) = f
  assoc : ∀ {w x y z : Fin objCard}
    (f : Fin (homCard w x)) (g : Fin (homCard x y)) (h : Fin (homCard y z)),
    comp (comp f g) h = comp f (comp g h)
  inv_comp : ∀ {x y : Fin objCard} (f : Fin (homCard x y)), comp (inv f) f = id y
  comp_inv : ∀ {x y : Fin objCard} (f : Fin (homCard x y)), comp f (inv f) = id x

/-- A functor between finite groupoids. -/
structure FinGrpdFunctor (G H : FinGrpdObj) where
  onObj : Fin G.objCard → Fin H.objCard
  onHom : ∀ {x y : Fin G.objCard},
    Fin (G.homCard x y) → Fin (H.homCard (onObj x) (onObj y))
  map_id : ∀ x : Fin G.objCard, onHom (G.id x) = H.id (onObj x)
  map_comp : ∀ {x y z : Fin G.objCard}
    (f : Fin (G.homCard x y)) (g : Fin (G.homCard y z)),
    onHom (G.comp f g) = H.comp (onHom f) (onHom g)

/-- Composition of finite groupoid functors. -/
def FinGrpdFunctor.comp {G H K : FinGrpdObj}
    (F : FinGrpdFunctor G H) (E : FinGrpdFunctor H K) : FinGrpdFunctor G K where
  onObj x := E.onObj (F.onObj x)
  onHom f := E.onHom (F.onHom f)
  map_id x := by rw [F.map_id, E.map_id]
  map_comp f g := by rw [F.map_comp, E.map_comp]

/-- The category of finite groupoids (`Cat.{0}`). -/
def FinGrpdCat : Cat.{0} where
  Obj := FinGrpdObj
  Hom := FinGrpdFunctor
  id _ :=
    { onObj := fun x => x
      onHom := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  comp := FinGrpdFunctor.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Equivalence of groupoids: fully faithful and essentially surjective. -/
def IsGrpdEquiv {G H : FinGrpdObj} (F : FinGrpdFunctor G H) : Prop :=
  (∀ {x y : Fin G.objCard} (f₁ f₂ : Fin (G.homCard x y)), F.onHom f₁ = F.onHom f₂ → f₁ = f₂) ∧
  (∀ {x y : Fin G.objCard} (g : Fin (H.homCard (F.onObj x) (F.onObj y))),
    ∃ f : Fin (G.homCard x y), F.onHom f = g) ∧
  (∀ y : Fin H.objCard, ∃ x : Fin G.objCard, Nonempty (Fin (H.homCard (F.onObj x) y)))

/-- Isofibration of groupoids: every morphism starting at `F(x)` lifts to a morphism
    starting at `x`. -/
def IsIsofibration {G H : FinGrpdObj} (F : FinGrpdFunctor G H) : Prop :=
  ∀ (x : Fin G.objCard) (y : Fin H.objCard) (g : Fin (H.homCard (F.onObj x) y)),
    ∃ (x' : Fin G.objCard) (hObj : F.onObj x' = y) (f : Fin (G.homCard x x')),
      Eq.ndrec (motive := fun b => Fin (H.homCard (F.onObj x) b)) (F.onHom f) hObj = g

/-- Terminal groupoid `*` (1 object, 1 morphism). -/
def ptGrpd : FinGrpdObj where
  objCard := 1
  homCard _ _ := 1
  id _ := ⟨0, Nat.zero_lt_one⟩
  comp _ _ := ⟨0, Nat.zero_lt_one⟩
  inv _ := ⟨0, Nat.zero_lt_one⟩
  id_comp f := Fin.ext (Nat.lt_one_iff.mp f.isLt).symm
  comp_id f := Fin.ext (Nat.lt_one_iff.mp f.isLt).symm
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- Discrete 2-object groupoid `{0, 1}`. -/
def twoPtGrpd : FinGrpdObj where
  objCard := 2
  homCard x y := if x = y then 1 else 0
  id _ := ⟨0, by simp⟩
  comp {x y z} f g := ⟨0, by
    have hxy : x = y := by
      by_cases h : x = y
      · exact h
      · exfalso; have hf := f.isLt; simp only [if_neg h] at hf; exact Nat.not_lt_zero _ hf
    have hyz : y = z := by
      by_cases h : y = z
      · exact h
      · exfalso; have hg := g.isLt; simp only [if_neg h] at hg; exact Nat.not_lt_zero _ hg
    simp [hxy, hyz]⟩
  inv {x y} f := ⟨0, by
    have hxy : x = y := by
      by_cases h : x = y
      · exact h
      · exfalso; have hf := f.isLt; simp only [if_neg h] at hf; exact Nat.not_lt_zero _ hf
    simp [hxy]⟩
  id_comp {x y} f := by
    have hxy : x = y := by
      by_cases h : x = y
      · exact h
      · exfalso; have hf := f.isLt; simp only [if_neg h] at hf; exact Nat.not_lt_zero _ hf
    subst hxy
    apply Fin.ext
    have hf : f.val < 1 := by simpa using f.isLt
    exact (Nat.lt_one_iff.mp hf).symm
  comp_id {x y} f := by
    have hxy : x = y := by
      by_cases h : x = y
      · exact h
      · exfalso; have hf := f.isLt; simp only [if_neg h] at hf; exact Nat.not_lt_zero _ hf
    subst hxy
    apply Fin.ext
    have hf : f.val < 1 := by simpa using f.isLt
    exact (Nat.lt_one_iff.mp hf).symm
  assoc _ _ _ := Fin.ext rfl
  inv_comp _ := Fin.ext rfl
  comp_inv _ := Fin.ext rfl

/-- The delooping `B(ℤ/2)` as a finite groupoid (1 object, automorphism group `Fin 2`
    under addition modulo 2). -/
def bz2Grpd : FinGrpdObj where
  objCard := 1
  homCard _ _ := 2
  id _ := ⟨0, by decide⟩
  comp a b := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  inv a := a
  id_comp a := Fin.ext (by dsimp; omega)
  comp_id a := Fin.ext (by dsimp; omega)
  assoc a b c := Fin.ext (by dsimp; omega)
  inv_comp a := Fin.ext (by dsimp; omega)
  comp_inv a := Fin.ext (by dsimp; omega)

/-- The unique functor `twoPtGrpd ⟶ ptGrpd` (not injective on objects). -/
def twoPtToPt : FinGrpdFunctor twoPtGrpd ptGrpd where
  onObj _ := ⟨0, Nat.zero_lt_one⟩
  onHom _ := ⟨0, Nat.zero_lt_one⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The unique functor `ptGrpd ⟶ bz2Grpd`. -/
def ptToBz2 : FinGrpdFunctor ptGrpd bz2Grpd where
  onObj _ := ⟨0, Nat.zero_lt_one⟩
  onHom _ := ⟨0, by decide⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## 4. Main Theorem -/

/-- Complete answer to `mo-173605` (homotopy colimits in a category of fibrant objects):

1. **Cofibration Pushout Criterion (any Brown CFO, no model structure)**:
   If `i : A ⟶ B` is a cofibration (`LLP(F ∩ W)`) and `P = B ⊔_A D` is a strict pushout
   of `g : A ⟶ D` along `i`, then:
   - (a) `i` satisfies the Homotopy Extension Property against every path object `PZ`;
   - (b) Every homotopy-commutative cocone `(u : B ⟶ Z, v : D ⟶ Z, H : A ⟶ PZ)` lifts
     to `w : P ⟶ Z` with `w ∘ inr = v` and `w ∘ inl` right-homotopic to `u` via a
     homotopy `Htilde : B ⟶ PZ` extending `H`;
   - (c) Every object `Z` in any Brown CFO admits a double path object `DoublePathObject cfo Z`,
     and any two maps `w0, w1 : P ⟶ Z` whose restrictions to `B` and `D` are connected by
     right homotopies `KB, KD` compatible via a 2-homotopy `M : A ⟶ P2Z` are right-homotopic
     via `K : P ⟶ PZ` with `K ∘ inr = KD`.

2. **Automatic Binary Homotopy Coproducts (any Brown CFO)**:
   Every binary coproduct `B ⊔ D` in any Brown CFO automatically satisfies the homotopy
   coproduct universal property at the 1-cell (right homotopy) level.

3. **Homotopical Colimit Criterion (Gabriel–Zisman Localization)**:
   In any Brown CFO `(C, cfo)`, if a 1-categorical colimit functor `colim : C^J ⟶ C`
   preserves levelwise weak equivalences, then `colim` descends to a genuine left adjoint
   to the localized constant diagram functor `C[W⁻¹] ⟶ (C^J)[W_J⁻¹]`.

4. **Genuine Non-Model-Category CFO (`FinGrpd`) & Counterexample Without Cofibration**:
   - (a) `FinGrpdCat` equipped with `IsGrpdEquiv` and `IsIsofibration` is a Brown CFO;
   - (b) `FinGrpdCat` is not cocomplete (no `ℕ`-indexed coproduct of `ptGrpd` exists),
     hence is not a Quillen model category;
   - (c) `ptGrpd` is the strict pushout of `twoPtToPt` along `twoPtToPt` in `FinGrpdCat`,
     yet for every Brown CFO structure on `FinGrpdCat` with `W = IsGrpdEquiv` and
     `F = IsIsofibration`, there exists a homotopy-commutative cocone `(ptToBz2, ptToBz2, H)`
     into `bz2Grpd` that admits no homotopy extension `K : ptGrpd ⟶ (cfo.pathObj bz2Grpd).obj`
     restricting to `H` along `twoPtToPt` (and in fact no fixed-endpoint morphism in
     `(cfo.pathObj bz2Grpd).obj` connects `K ∘ twoPtToPt` to `H` on both points). -/
theorem main :
    -- Part 1(a)-(c): Cofibration Pushout Criterion & Double Path Objects in any Brown CFO
    (∀ (C : Cat.{u}) (cfo : BrownCFO C) {A B D : C.Obj}
      (i : C.Hom A B) (g : C.Hom A D)
      (P : PushoutSquare C i g),
      IsCofibration cfo i →
      (∀ (Z : C.Obj) (u : C.Hom B Z) (H : C.Hom A (cfo.pathObj Z).obj),
        C.comp H (cfo.pathObj Z).d0 = C.comp i u →
        ∃ Htilde : C.Hom B (cfo.pathObj Z).obj,
          C.comp i Htilde = H ∧
          C.comp Htilde (cfo.pathObj Z).d0 = u) ∧
      (∀ (Z : C.Obj) (u : C.Hom B Z) (v : C.Hom D Z)
        (H : C.Hom A (cfo.pathObj Z).obj),
        C.comp H (cfo.pathObj Z).d0 = C.comp i u →
        C.comp H (cfo.pathObj Z).d1 = C.comp g v →
        ∃ (w : C.Hom P.obj Z) (Htilde : C.Hom B (cfo.pathObj Z).obj),
          C.comp P.inr w = v ∧
          C.comp i Htilde = H ∧
          C.comp Htilde (cfo.pathObj Z).d0 = u ∧
          C.comp Htilde (cfo.pathObj Z).d1 = C.comp P.inl w) ∧
      (∀ (Z : C.Obj), Nonempty (DoublePathObject cfo Z)) ∧
      (∀ (Z : C.Obj) (P2Z : DoublePathObject cfo Z)
        (w0 w1 : C.Hom P.obj Z)
        (KB : C.Hom B (cfo.pathObj Z).obj)
        (KD : C.Hom D (cfo.pathObj Z).obj)
        (M : C.Hom A P2Z.obj),
        C.comp KB (cfo.pathObj Z).d0 = C.comp P.inl w0 →
        C.comp KB (cfo.pathObj Z).d1 = C.comp P.inl w1 →
        C.comp KD (cfo.pathObj Z).d0 = C.comp P.inr w0 →
        C.comp KD (cfo.pathObj Z).d1 = C.comp P.inr w1 →
        C.comp M P2Z.e0 = C.comp i KB →
        C.comp M P2Z.e1 = C.comp g KD →
        ∃ K : C.Hom P.obj (cfo.pathObj Z).obj,
          C.comp K (cfo.pathObj Z).d0 = w0 ∧
          C.comp K (cfo.pathObj Z).d1 = w1 ∧
          C.comp P.inr K = KD)) ∧
    -- Part 2: Binary coproducts in any Brown CFO are automatically homotopy coproducts
    (∀ (C : Cat.{u}) (cfo : BrownCFO C) {B D : C.Obj} (S : BinaryCoprod C B D)
      (Z : C.Obj) (w0 w1 : C.Hom S.obj Z),
      (∃ K : C.Hom S.obj (cfo.pathObj Z).obj,
        C.comp K (cfo.pathObj Z).d0 = w0 ∧ C.comp K (cfo.pathObj Z).d1 = w1) ↔
      ((∃ KB : C.Hom B (cfo.pathObj Z).obj,
        C.comp KB (cfo.pathObj Z).d0 = C.comp S.inl w0 ∧
        C.comp KB (cfo.pathObj Z).d1 = C.comp S.inl w1) ∧
       (∃ KD : C.Hom D (cfo.pathObj Z).obj,
        C.comp KD (cfo.pathObj Z).d0 = C.comp S.inr w0 ∧
        C.comp KD (cfo.pathObj Z).d1 = C.comp S.inr w1))) ∧
    -- Part 3: Homotopical colimit functor descends to a left adjoint on C[W⁻¹]
    (∀ (C : Cat.{u}) (cfo : BrownCFO C) (J : Cat.{0}) (adj : ColimitAdjunction C J),
      (∀ {D₁ D₂ : (DiagramCat C J).Obj} (η : (DiagramCat C J).Hom D₁ D₂),
        LevelwiseW cfo J D₁ D₂ η → cfo.W (adj.colim.obj D₁) (adj.colim.obj D₂) (adj.colim.map η)) →
      Nonempty (LocalizedAdjunction
        (DiagramCat C J) (LevelwiseW cfo J)
        C cfo.W
        adj.colim (constFunctor C J))) ∧
    -- Part 4: FinGrpd is a non-model-category Brown CFO with a non-homotopy strict pushout
    ((∃ cfo : BrownCFO FinGrpdCat,
        (∀ {X Y : FinGrpdObj} (F : FinGrpdFunctor X Y), cfo.W X Y F ↔ IsGrpdEquiv F) ∧
        (∀ {X Y : FinGrpdObj} (F : FinGrpdFunctor X Y), cfo.F X Y F ↔ IsIsofibration F)) ∧
     (¬ ∃ (S : FinGrpdObj) (inj : Nat → FinGrpdFunctor ptGrpd S),
        ∀ (Z : FinGrpdObj) (f : Nat → FinGrpdFunctor ptGrpd Z),
          ∃ desc : FinGrpdFunctor S Z,
            (∀ n : Nat, FinGrpdFunctor.comp (inj n) desc = f n) ∧
            (∀ desc' : FinGrpdFunctor S Z,
              (∀ n : Nat, FinGrpdFunctor.comp (inj n) desc' = f n) → desc' = desc)) ∧
     (∃ P : PushoutSquare FinGrpdCat twoPtToPt twoPtToPt, P.obj = ptGrpd) ∧
     (∀ (cfo : BrownCFO FinGrpdCat),
        (∀ {X Y : FinGrpdObj} (F : FinGrpdFunctor X Y), cfo.W X Y F ↔ IsGrpdEquiv F) →
        (∀ {X Y : FinGrpdObj} (F : FinGrpdFunctor X Y), cfo.F X Y F ↔ IsIsofibration F) →
        ∃ H : FinGrpdFunctor twoPtGrpd (cfo.pathObj bz2Grpd).obj,
          FinGrpdFunctor.comp H (cfo.pathObj bz2Grpd).d0 = FinGrpdFunctor.comp twoPtToPt ptToBz2 ∧
          FinGrpdFunctor.comp H (cfo.pathObj bz2Grpd).d1 = FinGrpdFunctor.comp twoPtToPt ptToBz2 ∧
          (∀ K : FinGrpdFunctor ptGrpd (cfo.pathObj bz2Grpd).obj,
            FinGrpdFunctor.comp twoPtToPt K ≠ H) ∧
          (∀ (K : FinGrpdFunctor ptGrpd (cfo.pathObj bz2Grpd).obj)
            (α : Fin ((cfo.pathObj bz2Grpd).obj.homCard
              ((FinGrpdFunctor.comp twoPtToPt K).onObj ⟨0, by decide⟩)
              (H.onObj ⟨0, by decide⟩)))
            (β : Fin ((cfo.pathObj bz2Grpd).obj.homCard
              ((FinGrpdFunctor.comp twoPtToPt K).onObj ⟨1, by decide⟩)
              (H.onObj ⟨1, by decide⟩))),
            ¬ (((cfo.pathObj bz2Grpd).d0.onHom α).val = 0 ∧
               ((cfo.pathObj bz2Grpd).d1.onHom α).val = 0 ∧
               ((cfo.pathObj bz2Grpd).d0.onHom β).val = 0 ∧
               ((cfo.pathObj bz2Grpd).d1.onHom β).val = 0)))) := by
  sorry

end OMA.S_mo_173605
