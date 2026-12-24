import Mathlib.Init

/-!
# Non-Enriched Bousfield Localizations (MathOverflow 395357)

We formalize the categorical and homotopical theory answering MathOverflow 395357:

1. **Adjunction–Reflection Equivalence**: For any adjunction `F ⊣ G : C ⇄ D`, the right
   adjoint `G` is fully faithful (a reflective localization) if and only if the counit
   `ε : F G ⇒ Id` is a natural isomorphism; dually, `F` is fully faithful (a coreflective
   localization) if and only if the unit `η : Id ⇒ G F` is a natural isomorphism.
2. **Non-Enriched Quillen Adjunctions and Bousfield Localizations**: For any Quillen
   adjunction `F ⊣ G : M ⇄ N` between arbitrary (not necessarily simplicial or enriched)
   homotopical categories equipped with localizations `LM`, `LN`:
   - `F ⊣ G` induces a derived adjunction `LF ⊣ RG : LM.Ho ⇄ LN.Ho`;
   - if `F ⊣ G` is a left Bousfield localization (derived counit is a weak equivalence on
     fibrant objects), then `RG` is fully faithful (a reflective localization);
   - dually, if `F ⊣ G` is a right Bousfield localization (derived unit is a weak
     equivalence on cofibrant objects), then `LF` is fully faithful (a coreflective
     localization).
3. **Separation from Simplicial Enrichment (Intermediate & Dugger Promotion Question)**:
   There exist simplicially cylinder-tensored homotopical categories `pairM`, `pairN`
   admitting localizations `pairLocM`, `pairLocN` and a Quillen left Bousfield localization
   `F ⊣ G : pairM ⇄ pairN` with `pairM.W ⊊ pairN.W` whose left Quillen functor does not
   preserve the simplicial cylinder tensoring, yet whose derived adjunction is nevertheless
   a genuine reflective localization.
-/

namespace OMA.S_mo_395357

/-! ## 1. Categories, Functors, Natural Transformations, and Adjunctions -/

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

/-- An isomorphism in a category `C`. -/
structure Iso (C : Cat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id X
  inv_hom : C.comp inv hom = C.id Y

/-- A two-sided inverse witness for a given morphism `f : X → Y` in `C`. -/
structure IsoInv (C : Cat) {X Y : C.Obj} (f : C.Hom X Y) where
  inv : C.Hom Y X
  hom_inv : C.comp f inv = C.id X
  inv_hom : C.comp inv f = C.id Y

/-- Predicate stating that a morphism `f : X → Y` in `C` is an isomorphism. -/
def IsIso (C : Cat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y

/-- A covariant functor `C → D`. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : (X : C.Obj) → map (C.id X) = D.id (obj X)
  map_comp : {X Y Z : C.Obj} → (f : C.Hom X Y) → (g : C.Hom Y Z) →
    map (C.comp f g) = D.comp (map f) (map g)

/-- Identity functor on `C`. -/
def idFunctor (C : Cat) : Functor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors `F : C → D` and `G : D → E`. -/
def compFunctor {C D E : Cat} (F : Functor C D) (G : Functor D E) : Functor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]

/-- A natural transformation `α : F ⇒ G`. -/
structure NatTrans {C D : Cat} (F G : Functor C D) where
  app : (X : C.Obj) → D.Hom (F.obj X) (G.obj X)
  natural : {X Y : C.Obj} → (f : C.Hom X Y) →
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

/-- A functor `F : C → D` is fully faithful if `F.map` is bijective on every hom-set. -/
def IsFullyFaithful {C D : Cat} (F : Functor C D) : Prop :=
  ∀ (X Y : C.Obj),
    (∀ f g : C.Hom X Y, F.map f = F.map g → f = g) ∧
    (∀ h : D.Hom (F.obj X) (F.obj Y), ∃ f : C.Hom X Y, F.map f = h)

/-- An adjunction `F ⊣ G` via unit, counit, and triangle identities. -/
structure Adjunction {C D : Cat} (F : Functor C D) (G : Functor D C) where
  unit : NatTrans (idFunctor C) (compFunctor F G)
  counit : NatTrans (compFunctor G F) (idFunctor D)
  left_triangle : (X : C.Obj) →
    D.comp (F.map (unit.app X)) (counit.app (F.obj X)) = D.id (F.obj X)
  right_triangle : (Y : D.Obj) →
    C.comp (unit.app (G.obj Y)) (G.map (counit.app Y)) = C.id (G.obj Y)

/-! ## 2. Homotopical Categories, Localizations, and Non-Enriched Quillen Adjunctions -/

/-- A homotopical category with weak equivalences satisfying 2-out-of-3 and functorial
cofibrant and fibrant replacements (with no simplicial enrichment assumed). -/
structure HomotopicalCat where
  C : Cat
  W : {X Y : C.Obj} → C.Hom X Y → Prop
  w_id : (X : C.Obj) → W (C.id X)
  w_comp : {X Y Z : C.Obj} → {f : C.Hom X Y} → {g : C.Hom Y Z} →
    W f → W g → W (C.comp f g)
  w_cancel_left : {X Y Z : C.Obj} → {f : C.Hom X Y} → {g : C.Hom Y Z} →
    W f → W (C.comp f g) → W g
  w_cancel_right : {X Y Z : C.Obj} → {f : C.Hom X Y} → {g : C.Hom Y Z} →
    W g → W (C.comp f g) → W f
  IsCof : C.Obj → Prop
  IsFib : C.Obj → Prop
  Q : Functor C C
  q : NatTrans Q (idFunctor C)
  q_cof : (X : C.Obj) → IsCof (Q.obj X)
  q_weq : (X : C.Obj) → W (q.app X)
  R : Functor C C
  r : NatTrans (idFunctor C) R
  r_fib : (X : C.Obj) → IsFib (R.obj X)
  r_weq : (X : C.Obj) → W (r.app X)

/-- A universal localization of a homotopical category `M` at its weak equivalences `M.W`. -/
structure Localization (M : HomotopicalCat) where
  Ho : Cat
  loc : Functor M.C Ho
  inverts : {X Y : M.C.Obj} → (f : M.C.Hom X Y) → M.W f → IsoInv Ho (loc.map f)
  lift : {D : Cat} → (H : Functor M.C D) →
    ({X Y : M.C.Obj} → (f : M.C.Hom X Y) → M.W f → IsoInv D (H.map f)) →
    Functor Ho D
  lift_fac : {D : Cat} → (H : Functor M.C D) →
    (hH : {X Y : M.C.Obj} → (f : M.C.Hom X Y) → M.W f → IsoInv D (H.map f)) →
    compFunctor loc (lift H hH) = H
  liftNat : {D : Cat} → {K L : Functor Ho D} →
    NatTrans (compFunctor loc K) (compFunctor loc L) → NatTrans K L
  liftNat_fac : {D : Cat} → {K L : Functor Ho D} →
    (α : NatTrans (compFunctor loc K) (compFunctor loc L)) →
    (X : M.C.Obj) → (liftNat α).app (loc.obj X) = α.app X
  liftNat_uniq : {D : Cat} → {K L : Functor Ho D} →
    (β₁ β₂ : NatTrans K L) →
    (∀ X : M.C.Obj, β₁.app (loc.obj X) = β₂.app (loc.obj X)) → β₁ = β₂
  ess_surj : (Z : Ho.Obj) → ∃ X : M.C.Obj, Nonempty (Iso Ho (loc.obj X) Z)

/-- A Quillen adjunction `F ⊣ G : M ⇄ N` between arbitrary (non-enriched) homotopical
categories: `F` preserves weak equivalences between cofibrant objects and `G` preserves
weak equivalences between fibrant objects. -/
structure QuillenAdj (M N : HomotopicalCat) where
  F : Functor M.C N.C
  G : Functor N.C M.C
  adj : Adjunction F G
  F_weq_cof : {X Y : M.C.Obj} → M.IsCof X → M.IsCof Y →
    (f : M.C.Hom X Y) → M.W f → N.W (F.map f)
  G_weq_fib : {X Y : N.C.Obj} → N.IsFib X → N.IsFib Y →
    (f : N.C.Hom X Y) → N.W f → M.W (G.map f)

/-- A Quillen adjunction `QA : QuillenAdj M N` is a left Bousfield localization if its
derived counit `F (Q (G Y)) → Y` is a weak equivalence in `N` for every fibrant `Y`. -/
def IsLeftBousfield {M N : HomotopicalCat} (QA : QuillenAdj M N) : Prop :=
  ∀ Y : N.C.Obj, N.IsFib Y →
    N.W (N.C.comp (QA.F.map (M.q.app (QA.G.obj Y))) (QA.adj.counit.app Y))

/-- A Quillen adjunction `QA : QuillenAdj M N` is a right Bousfield localization if its
derived unit `X → G (R (F X))` is a weak equivalence in `M` for every cofibrant `X`. -/
def IsRightBousfield {M N : HomotopicalCat} (QA : QuillenAdj M N) : Prop :=
  ∀ X : M.C.Obj, M.IsCof X →
    M.W (M.C.comp (QA.adj.unit.app X) (QA.G.map (N.r.app (QA.F.obj X))))

/-! ## 3. Simplicial Cylinder Tensoring (`X ⊗ Δ¹`) and Strict Preservation -/

/-- A simplicial cylinder tensoring `X ↦ X ⊗ Δ¹` on a homotopical category `M`:
endpoints `i0, i1 : X → X ⊗ Δ¹` and weak-equivalence projection `p : X ⊗ Δ¹ → X`
splitting both endpoints. -/
structure HasCylTensor (M : HomotopicalCat) where
  cyl : M.C.Obj → M.C.Obj
  i0 : (X : M.C.Obj) → M.C.Hom X (cyl X)
  i1 : (X : M.C.Obj) → M.C.Hom X (cyl X)
  proj : (X : M.C.Obj) → M.C.Hom (cyl X) X
  proj_i0 : (X : M.C.Obj) → M.C.comp (i0 X) (proj X) = M.C.id X
  proj_i1 : (X : M.C.Obj) → M.C.comp (i1 X) (proj X) = M.C.id X
  proj_weq : (X : M.C.Obj) → M.W (proj X)

/-- A functor `F : M.C → N.C` preserves the simplicial cylinder tensoring if `F(X ⊗ Δ¹)`
is isomorphic to `F(X) ⊗ Δ¹` in `N.C` for every `X`. -/
def PreservesCylTensor {M N : HomotopicalCat}
    (CM : HasCylTensor M) (CN : HasCylTensor N) (F : Functor M.C N.C) : Prop :=
  ∀ X : M.C.Obj, Nonempty (Iso N.C (F.obj (CM.cyl X)) (CN.cyl (F.obj X)))

/-! ## 4. Main Theorem (MathOverflow 395357) -/

/-- Complete formalization of MathOverflow 395357:
1. **Adjunction–Reflection Equivalence**: For any adjunction `F ⊣ G`, `G` is fully faithful
   iff the counit is a pointwise isomorphism, and `F` is fully faithful iff the unit is a
   pointwise isomorphism.
2. **Non-Enriched Quillen Bousfield Localizations Induce Reflective / Coreflective
   Localizations**: Every Quillen adjunction `QA : QuillenAdj M N` between arbitrary
   (non-enriched) homotopical categories induces a derived adjunction `LF ⊣ RG` between
   any localizations `LM`, `LN`; if `QA` is a left Bousfield localization then `RG` is
   fully faithful (reflective localization), and if `QA` is a right Bousfield localization
   then `LF` is fully faithful (coreflective localization).
3. **Non-Simplicial Quillen Bousfield Localization Between Simplicial Categories**:
   There exist homotopical categories `M`, `N` with simplicial cylinder tensorings `CM`,
   `CN`, localizations `LM`, `LN`, and a Quillen left Bousfield localization `QA` with
   `M.W ⊊ N.W` (strictly enlarging weak equivalences) whose left Quillen functor `QA.F`
   does not preserve the simplicial cylinder tensoring (`¬ PreservesCylTensor CM CN QA.F`),
   yet whose derived adjunction `LF ⊣ RG : LM.Ho ⇄ LN.Ho` is a reflective localization
   (`IsFullyFaithful RG`). -/
theorem main :
    (∀ {C D : Cat} {F : Functor C D} {G : Functor D C} (A : Adjunction F G),
      (IsFullyFaithful G ↔ ∀ Y : D.Obj, IsIso D (A.counit.app Y)) ∧
      (IsFullyFaithful F ↔ ∀ X : C.Obj, IsIso C (A.unit.app X))) ∧
    (∀ (M N : HomotopicalCat) (QA : QuillenAdj M N)
        (LM : Localization M) (LN : Localization N),
      ∃ (LF : Functor LM.Ho LN.Ho) (RG : Functor LN.Ho LM.Ho)
        (_ : Adjunction LF RG),
        (IsLeftBousfield QA → IsFullyFaithful RG) ∧
        (IsRightBousfield QA → IsFullyFaithful LF)) ∧
    (∃ (M N : HomotopicalCat) (CM : HasCylTensor M) (CN : HasCylTensor N)
        (LM : Localization M) (LN : Localization N)
        (QA : QuillenAdj M N)
        (LF : Functor LM.Ho LN.Ho) (RG : Functor LN.Ho LM.Ho)
        (_ : Adjunction LF RG),
      IsLeftBousfield QA ∧
      (∃ (X Y : M.C.Obj) (f : M.C.Hom X Y),
        N.W (QA.F.map f) ∧ ¬ M.W f) ∧
      ¬ PreservesCylTensor CM CN QA.F ∧
      IsFullyFaithful RG) := by
  sorry

end OMA.S_mo_395357
