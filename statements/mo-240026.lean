import Mathlib.Logic.Equiv.Defs

/-!
# Expressing the Stack of Sheaves with Strict 1-Limits (`mo-240026`)

Formalizes the categorical resolution of MathOverflow 240026
(*Expressing the stack of sheaves with 1-limits*, referencing Zhen Lin's
answer on MSE 455706):

1. **Joyal–Street Isofibration Theorem**: Whenever `F : A → C` is a cloven
   isofibration, the canonical inclusion from the strict 1-pullback
   `A ×_C^str B` into the pseudopullback (stack descent category) `A ×_C^ps B`
   is an equivalence of categories.
2. **Canonical Isofibration Replacement in `Cat`**: Every functor `F : A → C`
   factors strictly as `F = F̃ ∘ J` where `J : A → Ã` is an equivalence of
   categories and `F̃ : Ã → C` is a cloven isofibration.
3. **Pseudopullback as Strict 1-Pullback of a Same-Shape Equivalent Diagram**:
   For every cospan `A —F→ C ←G— B`, replacing `F` by `F̃` yields a cospan of
   the exact same shape (objectwise equivalent over `C`) whose strict
   1-pullback in `Cat` is strictly isomorphic to the pseudopullback
   `A ×_C^ps B`.
4. **General Multi-Index Stack Cocycle Descent as a Strict 1-Equalizer**:
   For any multi-index descent datum `(C_i, C_ij, C_ijk)` with restriction
   functors, the cocycle descent category `DescentCat D` is strictly
   isomorphic to the strict 1-equalizer in `Cat` of a parallel pair of
   functors `Φ₁, Φ₂ : E₁ ⇉ E₂`.
5. **Counterexample Showing Naive Strict 1-Limits Fail Without Replacement**:
   For the walking isomorphism `I` on `Bool` and the cospan `1 —false→ I ←true— 1`,
   the strict 1-pullback is empty whereas the pseudopullback is non-empty,
   so no equivalence exists without fibrant replacement.
-/

namespace OMA.S_mo_240026

/-! ## 1. Small Categories, Functors, Natural Isomorphisms, Equivalences -/

/-- A small category with composition in standard order `g ∘ f`. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom b c → Hom a b → Hom a c
  id_comp : ∀ {a b} (f : Hom a b), comp (id b) f = f
  comp_id : ∀ {a b} (f : Hom a b), comp f (id a) = f
  comp_assoc : ∀ {a b c d} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp (comp h g) f = comp h (comp g f)

/-- An isomorphism between two objects in a small category. -/
structure Iso (C : SmallCat) (a b : C.Obj) where
  hom : C.Hom a b
  inv : C.Hom b a
  inv_hom : C.comp inv hom = C.id a
  hom_inv : C.comp hom inv = C.id b

/-- Transporting a morphism along equalities of endpoints. -/
def castHom (C : SmallCat) {a a' b b' : C.Obj}
    (ha : a = a') (hb : b = b') (f : C.Hom a b) : C.Hom a' b' :=
  ha ▸ hb ▸ f

/-- The isomorphism induced by an equality of objects. -/
def eqToIso (C : SmallCat) {a b : C.Obj} (h : a = b) : Iso C a b where
  hom := castHom C rfl h (C.id a)
  inv := castHom C h rfl (C.id a)
  inv_hom := by subst h; exact C.id_comp (C.id a)
  hom_inv := by subst h; exact C.id_comp (C.id a)

/-- A functor between small categories. -/
structure Functor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : {a b : C.Obj} → C.Hom a b → D.Hom (obj a) (obj b)
  map_id : ∀ a, map (C.id a) = D.id (obj a)
  map_comp : ∀ {a b c} (g : C.Hom b c) (f : C.Hom a b),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor on a small category. -/
def idF (C : SmallCat) : Functor C C where
  obj a := a
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors `G ∘ F`. -/
def compF {C D E : SmallCat} (G : Functor D E) (F : Functor C D) : Functor C E where
  obj a := G.obj (F.obj a)
  map f := G.map (F.map f)
  map_id a := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- A natural isomorphism between parallel functors. -/
structure NatIso {C D : SmallCat} (F G : Functor C D) where
  app : (a : C.Obj) → Iso D (F.obj a) (G.obj a)
  naturality : ∀ {a b : C.Obj} (f : C.Hom a b),
    D.comp (app b).hom (F.map f) = D.comp (G.map f) (app a).hom

/-- A strict isomorphism of small categories. -/
structure StrictCatIso (C D : SmallCat) where
  toF : Functor C D
  invF : Functor D C
  inv_to : compF invF toF = idF C
  to_inv : compF toF invF = idF D

/-- A constructive equivalence of small categories. -/
structure CatEquiv (C D : SmallCat) where
  toF : Functor C D
  invF : Functor D C
  unitIso : NatIso (idF C) (compF invF toF)
  counitIso : NatIso (compF toF invF) (idF D)

/-! ## 2. Cloven Isofibrations, Strict 1-Pullbacks, and Pseudopullbacks -/

/-- A cloven isofibration `F : A → C` lifts every isomorphism `F(a) ≅ c`
    along `F` to an isomorphism `a ≅ a'` with `F(a') = c` and `F(lift) = θ`. -/
structure ClovenIsofibration {A C : SmallCat} (F : Functor A C) where
  liftObj : (a : A.Obj) → (c : C.Obj) → Iso C (F.obj a) c → A.Obj
  liftIso : (a : A.Obj) → (c : C.Obj) → (θ : Iso C (F.obj a) c) →
    Iso A a (liftObj a c θ)
  liftObj_eq : ∀ (a : A.Obj) (c : C.Obj) (θ : Iso C (F.obj a) c),
    F.obj (liftObj a c θ) = c
  liftHom_eq : ∀ (a : A.Obj) (c : C.Obj) (θ : Iso C (F.obj a) c),
    castHom C rfl (liftObj_eq a c θ) (F.map (liftIso a c θ).hom) = θ.hom

/-- Objects of the strict 1-pullback `A ×_C^str B` in `Cat`. -/
structure StrictPullbackObj {A B C : SmallCat}
    (F : Functor A C) (G : Functor B C) where
  fst : A.Obj
  snd : B.Obj
  eq : F.obj fst = G.obj snd

/-- Morphisms of the strict 1-pullback `A ×_C^str B`. -/
structure StrictPullbackHom {A B C : SmallCat}
    {F : Functor A C} {G : Functor B C}
    (x y : StrictPullbackObj F G) where
  fst : A.Hom x.fst y.fst
  snd : B.Hom x.snd y.snd
  compat : castHom C x.eq y.eq (F.map fst) = G.map snd

/-- The strict 1-pullback category `A ×_C^str B` in `Cat`. -/
def StrictPullback {A B C : SmallCat}
    (F : Functor A C) (G : Functor B C) : SmallCat where
  Obj := StrictPullbackObj F G
  Hom := StrictPullbackHom
  id x :=
    { fst := A.id x.fst
      snd := B.id x.snd
      compat := by
        rw [F.map_id, G.map_id]
        have aux : ∀ {u v : C.Obj} (h : u = v), castHom C h h (C.id u) = C.id v := by
          intro _ _ h; subst h; rfl
        exact aux x.eq }
  comp {x y z} g f :=
    { fst := A.comp g.fst f.fst
      snd := B.comp g.snd f.snd
      compat := by
        rw [F.map_comp, G.map_comp]
        have aux : ∀ {u1 v1 u2 v2 u3 v3 : C.Obj}
            (h1 : u1 = v1) (h2 : u2 = v2) (h3 : u3 = v3)
            (f1 : C.Hom u1 u2) (f2 : C.Hom v1 v2)
            (g1 : C.Hom u2 u3) (g2 : C.Hom v2 v3),
            castHom C h1 h2 f1 = f2 → castHom C h2 h3 g1 = g2 →
            castHom C h1 h3 (C.comp g1 f1) = C.comp g2 f2 := by
          intro _ _ _ _ _ _ h1 h2 h3 _ _ _ _ hf hg
          subst h1; subst h2; subst h3
          dsimp only [castHom] at hf hg ⊢
          rw [hf, hg]
        exact aux x.eq y.eq z.eq (F.map f.fst) (G.map f.snd)
          (F.map g.fst) (G.map g.snd) f.compat g.compat }
  id_comp f := by
    cases f
    simp only [A.id_comp, B.id_comp]
  comp_id f := by
    cases f
    simp only [A.comp_id, B.comp_id]
  comp_assoc h g f := by
    cases h; cases g; cases f
    simp only [A.comp_assoc, B.comp_assoc]

/-- Objects of the pseudopullback (stack descent category) `A ×_C^ps B`. -/
structure PseudoPullbackObj {A B C : SmallCat}
    (F : Functor A C) (G : Functor B C) where
  fst : A.Obj
  snd : B.Obj
  iso : Iso C (F.obj fst) (G.obj snd)

/-- Morphisms of the pseudopullback `A ×_C^ps B`. -/
structure PseudoPullbackHom {A B C : SmallCat}
    {F : Functor A C} {G : Functor B C}
    (x y : PseudoPullbackObj F G) where
  fst : A.Hom x.fst y.fst
  snd : B.Hom x.snd y.snd
  compat : C.comp (G.map snd) x.iso.hom = C.comp y.iso.hom (F.map fst)

/-- The pseudopullback (2-pullback / stack descent) category `A ×_C^ps B`. -/
def PseudoPullback {A B C : SmallCat}
    (F : Functor A C) (G : Functor B C) : SmallCat where
  Obj := PseudoPullbackObj F G
  Hom := PseudoPullbackHom
  id x :=
    { fst := A.id x.fst
      snd := B.id x.snd
      compat := by
        rw [F.map_id, G.map_id, C.id_comp, C.comp_id] }
  comp g f :=
    { fst := A.comp g.fst f.fst
      snd := B.comp g.snd f.snd
      compat := by
        rw [F.map_comp, G.map_comp, C.comp_assoc, f.compat,
          ← C.comp_assoc, g.compat, C.comp_assoc] }
  id_comp f := by
    cases f
    simp only [A.id_comp, B.id_comp]
  comp_id f := by
    cases f
    simp only [A.comp_id, B.comp_id]
  comp_assoc h g f := by
    cases h; cases g; cases f
    simp only [A.comp_assoc, B.comp_assoc]

/-- Canonical comparison functor `A ×_C^str B → A ×_C^ps B`. -/
def strictToPseudo {A B C : SmallCat}
    (F : Functor A C) (G : Functor B C) :
    Functor (StrictPullback F G) (PseudoPullback F G) where
  obj x :=
    { fst := x.fst
      snd := x.snd
      iso := eqToIso C x.eq }
  map {x y} f :=
    { fst := f.fst
      snd := f.snd
      compat := by
        have aux : ∀ {u1 v1 u2 v2 : C.Obj} (h1 : u1 = v1) (h2 : u2 = v2)
            (f1 : C.Hom u1 u2) (f2 : C.Hom v1 v2),
            castHom C h1 h2 f1 = f2 →
            C.comp f2 (eqToIso C h1).hom = C.comp (eqToIso C h2).hom f1 := by
          intro _ _ _ _ h1 h2 _ _ hf
          subst h1; subst h2
          dsimp only [eqToIso, castHom] at hf ⊢
          rw [C.comp_id, C.id_comp, hf]
        exact aux x.eq y.eq (F.map f.fst) (G.map f.snd) f.compat }
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## 3. Strict 1-Equalizers and Multi-Index Stack Cocycle Descent -/

/-- Objects of the strict 1-equalizer of `Φ₁, Φ₂ : E₁ ⇉ E₂` in `Cat`. -/
structure StrictEqObj {E1 E2 : SmallCat} (Φ1 Φ2 : Functor E1 E2) where
  val : E1.Obj
  eq : Φ1.obj val = Φ2.obj val

/-- Morphisms of the strict 1-equalizer of `Φ₁, Φ₂ : E₁ ⇉ E₂` in `Cat`. -/
structure StrictEqHom {E1 E2 : SmallCat} {Φ1 Φ2 : Functor E1 E2}
    (x y : StrictEqObj Φ1 Φ2) where
  val : E1.Hom x.val y.val
  eq : castHom E2 x.eq y.eq (Φ1.map val) = Φ2.map val

/-- The strict 1-equalizer category of `Φ₁, Φ₂ : E₁ ⇉ E₂` in `Cat`. -/
def StrictEqualizer {E1 E2 : SmallCat} (Φ1 Φ2 : Functor E1 E2) : SmallCat where
  Obj := StrictEqObj Φ1 Φ2
  Hom := StrictEqHom
  id x :=
    { val := E1.id x.val
      eq := by
        rw [Φ1.map_id, Φ2.map_id]
        have aux : ∀ {u v : E2.Obj} (h : u = v), castHom E2 h h (E2.id u) = E2.id v := by
          intro _ _ h; subst h; rfl
        exact aux x.eq }
  comp {x y z} g f :=
    { val := E1.comp g.val f.val
      eq := by
        rw [Φ1.map_comp, Φ2.map_comp]
        have aux : ∀ {u1 v1 u2 v2 u3 v3 : E2.Obj}
            (h1 : u1 = v1) (h2 : u2 = v2) (h3 : u3 = v3)
            (f1 : E2.Hom u1 u2) (f2 : E2.Hom v1 v2)
            (g1 : E2.Hom u2 u3) (g2 : E2.Hom v2 v3),
            castHom E2 h1 h2 f1 = f2 → castHom E2 h2 h3 g1 = g2 →
            castHom E2 h1 h3 (E2.comp g1 f1) = E2.comp g2 f2 := by
          intro _ _ _ _ _ _ h1 h2 h3 _ _ _ _ hf hg
          subst h1; subst h2; subst h3
          dsimp only [castHom] at hf hg ⊢
          rw [hf, hg]
        exact aux x.eq y.eq z.eq (Φ1.map f.val) (Φ2.map f.val)
          (Φ1.map g.val) (Φ2.map g.val) f.eq g.eq }
  id_comp f := by cases f; simp only [E1.id_comp]
  comp_id f := by cases f; simp only [E1.comp_id]
  comp_assoc h g f := by cases h; cases g; cases f; simp only [E1.comp_assoc]

/-- A multi-index strictified descent datum (e.g. sheaves on an open cover
    `{U_i}_{i ∈ I}` with pairwise `U_i ∩ U_j` and triple `U_i ∩ U_j ∩ U_k`
    restriction functors). -/
structure DescentDatum where
  I : Type
  C1 : I → SmallCat
  C2 : I → I → SmallCat
  C3 : I → I → I → SmallCat
  rL : (i j : I) → Functor (C1 i) (C2 i j)
  rR : (i j : I) → Functor (C1 j) (C2 i j)
  r12 : (i j k : I) → Functor (C2 i j) (C3 i j k)
  r23 : (i j k : I) → Functor (C2 j k) (C3 i j k)
  r13 : (i j k : I) → Functor (C2 i k) (C3 i j k)
  rL_diag : ∀ i, rL i i = rR i i
  r12_rL : ∀ i j k, compF (r12 i j k) (rL i j) = compF (r13 i j k) (rL i k)
  r12_rR : ∀ i j k, compF (r12 i j k) (rR i j) = compF (r23 i j k) (rL j k)
  r23_rR : ∀ i j k, compF (r23 i j k) (rR j k) = compF (r13 i j k) (rR i k)

/-- Objects of the cocycle descent category `DescentCat D`. -/
structure DescentObj (D : DescentDatum) where
  obj : (i : D.I) → (D.C1 i).Obj
  trans : (i j : D.I) →
    Iso (D.C2 i j) ((D.rL i j).obj (obj i)) ((D.rR i j).obj (obj j))
  diag_id : ∀ i,
    (trans i i).hom =
      castHom (D.C2 i i) rfl
        (congrArg (fun F => F.obj (obj i)) (D.rL_diag i))
        ((D.C2 i i).id ((D.rL i i).obj (obj i)))
  cocycle : ∀ i j k,
    (D.C3 i j k).comp
      (castHom (D.C3 i j k) rfl
        (congrArg (fun F => F.obj (obj k)) (D.r23_rR i j k))
        ((D.r23 i j k).map (trans j k).hom))
      (castHom (D.C3 i j k)
        (congrArg (fun F => F.obj (obj i)) (D.r12_rL i j k))
        (congrArg (fun F => F.obj (obj j)) (D.r12_rR i j k))
        ((D.r12 i j k).map (trans i j).hom)) =
      (D.r13 i j k).map (trans i k).hom

/-- Morphisms of the cocycle descent category `DescentCat D`. -/
structure DescentHom (D : DescentDatum) (x y : DescentObj D) where
  mor : (i : D.I) → (D.C1 i).Hom (x.obj i) (y.obj i)
  compat : ∀ i j,
    (D.C2 i j).comp ((D.rR i j).map (mor j)) (x.trans i j).hom =
      (D.C2 i j).comp (y.trans i j).hom ((D.rL i j).map (mor i))

/-- The cocycle descent category `DescentCat D`. -/
def DescentCat (D : DescentDatum) : SmallCat where
  Obj := DescentObj D
  Hom := DescentHom D
  id x :=
    { mor := fun i => (D.C1 i).id (x.obj i)
      compat := fun i j => by
        rw [(D.rR i j).map_id, (D.rL i j).map_id,
          (D.C2 i j).id_comp, (D.C2 i j).comp_id] }
  comp g f :=
    { mor := fun i => (D.C1 i).comp (g.mor i) (f.mor i)
      compat := fun i j => by
        rw [(D.rR i j).map_comp, (D.rL i j).map_comp,
          (D.C2 i j).comp_assoc, f.compat, ← (D.C2 i j).comp_assoc,
          g.compat, (D.C2 i j).comp_assoc] }
  id_comp f := by
    cases f
    congr
    funext i; exact (D.C1 i).id_comp _
  comp_id f := by
    cases f
    congr
    funext i; exact (D.C1 i).comp_id _
  comp_assoc h g f := by
    cases h; cases g; cases f
    congr
    funext i; exact (D.C1 i).comp_assoc _ _ _

/-- Main theorem resolving MathOverflow 240026:
    1. **Joyal–Street Isofibration Theorem**: If `F : A → C` is a cloven
       isofibration, then the canonical inclusion `A ×_C^str B → A ×_C^ps B`
       extends to a constructive equivalence of categories.
    2. **Canonical Isofibration Replacement**: Every functor `F : A → C`
       factors strictly as `F = F̃ ∘ J` with `J : A ≃ Ã` an equivalence and
       `F̃ : Ã → C` a cloven isofibration.
    3. **Same-Shape Strict 1-Pullback Realization**: For every cospan
       `A —F→ C ←G— B`, there exists a replaced cospan `Ã —F̃→ C ←G— B` of the
       same shape with an equivalence `J : A ≃ Ã` satisfying `F̃ ∘ J = F` whose
       strict 1-pullback `Ã ×_C^str B` is strictly isomorphic to the
       pseudopullback `A ×_C^ps B`.
    4. **Multi-Index Stack Descent as a Strict 1-Equalizer**: For every
       descent datum `D`, there exist categories `E₁, E₂` and parallel functors
       `Φ₁, Φ₂ : E₁ ⇉ E₂` whose strict 1-equalizer in `Cat` is strictly
       isomorphic to `DescentCat D`.
    5. **Non-Degenerate Counterexample**: There exists a cospan
       `A —F→ C ←G— B` (the walking isomorphism on `Bool`) whose naive strict
       1-pullback is empty while its pseudopullback is non-empty, so the
       two are not equivalent without fibrant replacement. -/
theorem main :
    (∀ {A B C : SmallCat} (F : Functor A C) (G : Functor B C),
      ClovenIsofibration F →
      ∃ (E : CatEquiv (StrictPullback F G) (PseudoPullback F G)),
        E.toF = strictToPseudo F G) ∧
    (∀ {A C : SmallCat} (F : Functor A C),
      ∃ (Atilde : SmallCat) (J : CatEquiv A Atilde) (Ftilde : Functor Atilde C),
        Nonempty (ClovenIsofibration Ftilde) ∧
        compF Ftilde J.toF = F) ∧
    (∀ {A B C : SmallCat} (F : Functor A C) (G : Functor B C),
      ∃ (Atilde : SmallCat) (J : CatEquiv A Atilde) (Ftilde : Functor Atilde C),
        Nonempty (ClovenIsofibration Ftilde) ∧
        compF Ftilde J.toF = F ∧
        Nonempty (StrictCatIso (StrictPullback Ftilde G) (PseudoPullback F G))) ∧
    (∀ (D : DescentDatum),
      ∃ (E1 E2 : SmallCat) (Φ1 Φ2 : Functor E1 E2),
        Nonempty (StrictCatIso (StrictEqualizer Φ1 Φ2) (DescentCat D))) ∧
    (∃ (A B C : SmallCat) (F : Functor A C) (G : Functor B C),
      IsEmpty (StrictPullback F G).Obj ∧
      Nonempty (PseudoPullback F G).Obj ∧
      ¬ Nonempty (CatEquiv (StrictPullback F G) (PseudoPullback F G))) := by
  sorry

end OMA.S_mo_240026
