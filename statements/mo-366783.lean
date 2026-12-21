import Mathlib.Init

/-!
# MathOverflow 366783: Coherence for Pseudomonads and Their Pseudoalgebras

MathOverflow 366783 asks two foundational questions in 2-category theory:
1. For a pseudomonad `T` on a bicategory/2-category `K`, can we strictify `T` to a strict
   2-monad `S` on a biequivalent 2-category `C` such that `PsAlg(T)` is biequivalent to
   `PsAlg(S)`?
2. Does the statement continue to hold for the 2-category of strict algebras `StrictAlg(S)`?

We formalize from first principles (pure `Mathlib.Init`, zero `Classical.choice`):
1. **General strict 2-monads, strict algebras, pseudoalgebras, and free resolutions**:
   Every strict algebra embeds canonically as a pseudoalgebra, and every pseudoalgebra
   `P = (A, a, ι, γ)` admits a canonical pseudomorphism from the free strict algebra
   `(S A, μ_A)` whose underlying 1-cell is `a` and which splits on underlying objects via `η_A`.
2. **Transport of 2-monads and pseudoalgebras**:
   Every strict 2-isomorphism `C ≅ D` transports any strict 2-monad `S` on `C` to a strict
   2-monad `S'` on `D` together with a correspondence between `PsAlg(S)` and `PsAlg(S')`
   (and similarly for strict algebras).
3. **Negative answer to Question 2 (cohomological obstruction to strictification)**:
   On the strict 2-category `GpdC2` of finite disjoint unions of `B(ℤ/2)` equipped with the
   strict 2-monad `C2GpdMonad` (`C₂ × (-)`), there exists a genuine pseudoalgebra `P` on `1`
   (carrying the non-trivial 2-cocycle `γ ∈ H²(C₂, ℤ/2)`) that is NOT equivalent in `PsAlg`
   to ANY strict algebra `(m, b)` — obstructing `StrictAlg(S) ↪ PsAlg(S)` from being a
   biequivalence.
4. **Ambient resolution in `Cat`**:
   In the full strict 2-category `CatTwoCat` of small categories with `C2CatMonad` (`C₂ × (-)`),
   a genuinely non-strict 2-cocycle pseudoalgebra on `B(ℤ/2)` DOES strictify to an equivalent
   strict `C₂`-algebra on the 2-object `ℤ/4`-groupoid, demonstrating how enlarging the ambient
   2-category resolves the strictification obstruction.
-/

namespace OMA.S_mo_366783

universe u

-- ============================================================================
-- Section 1: Strict 2-Categories, 2-Isomorphisms, and 2-Functors
-- ============================================================================

structure TwoCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id1 : (a : Obj) → Hom a a
  comp1 : {a b c : Obj} → Hom b c → Hom a b → Hom a c
  id1_comp1 : ∀ {a b : Obj} (f : Hom a b), comp1 (id1 b) f = f
  comp1_id1 : ∀ {a b : Obj} (f : Hom a b), comp1 f (id1 a) = f
  assoc1 : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  TwoCell : {a b : Obj} → Hom a b → Hom a b → Type u
  id2 : {a b : Obj} → (f : Hom a b) → TwoCell f f
  vcomp : {a b : Obj} → {f g h : Hom a b} → TwoCell g h → TwoCell f g → TwoCell f h
  id2_vcomp : ∀ {a b : Obj} {f g : Hom a b} (α : TwoCell f g), vcomp (id2 g) α = α
  vcomp_id2 : ∀ {a b : Obj} {f g : Hom a b} (α : TwoCell f g), vcomp α (id2 f) = α
  vassoc : ∀ {a b : Obj} {f g h k : Hom a b}
    (γ : TwoCell h k) (β : TwoCell g h) (α : TwoCell f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  hcomp : {a b c : Obj} → {g1 g2 : Hom b c} → {f1 f2 : Hom a b} →
    TwoCell g1 g2 → TwoCell f1 f2 → TwoCell (comp1 g1 f1) (comp1 g2 f2)
  hcomp_id2 : ∀ {a b c : Obj} (g : Hom b c) (f : Hom a b),
    hcomp (id2 g) (id2 f) = id2 (comp1 g f)
  interchange : ∀ {a b c : Obj} {g1 g2 g3 : Hom b c} {f1 f2 f3 : Hom a b}
    (β2 : TwoCell g2 g3) (β1 : TwoCell g1 g2) (α2 : TwoCell f2 f3) (α1 : TwoCell f1 f2),
    vcomp (hcomp β2 α2) (hcomp β1 α1) = hcomp (vcomp β2 β1) (vcomp α2 α1)

def eqToTwoCell (C : TwoCat.{u}) {a b : C.Obj} {f g : C.Hom a b} (h : f = g) :
    C.TwoCell f g :=
  h ▸ C.id2 f

structure TwoIso (C : TwoCat.{u}) {a b : C.Obj} (f g : C.Hom a b) where
  hom : C.TwoCell f g
  inv : C.TwoCell g f
  hom_inv : C.vcomp hom inv = C.id2 g
  inv_hom : C.vcomp inv hom = C.id2 f

def eqToTwoIso (C : TwoCat.{u}) {a b : C.Obj} {f g : C.Hom a b} (h : f = g) :
    TwoIso C f g := by
  subst h
  exact ⟨C.id2 f, C.id2 f, C.id2_vcomp _, C.id2_vcomp _⟩

structure TwoFunctor (C D : TwoCat.{u}) where
  obj : C.Obj → D.Obj
  map1 : {a b : C.Obj} → C.Hom a b → D.Hom (obj a) (obj b)
  map1_id : ∀ a : C.Obj, map1 (C.id1 a) = D.id1 (obj a)
  map1_comp : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b),
    map1 (C.comp1 g f) = D.comp1 (map1 g) (map1 f)
  map2 : {a b : C.Obj} → {f g : C.Hom a b} → C.TwoCell f g → D.TwoCell (map1 f) (map1 g)
  map2_id : ∀ {a b : C.Obj} (f : C.Hom a b), map2 (C.id2 f) = D.id2 (map1 f)
  map2_vcomp : ∀ {a b : C.Obj} {f g h : C.Hom a b} (β : C.TwoCell g h) (α : C.TwoCell f g),
    map2 (C.vcomp β α) = D.vcomp (map2 β) (map2 α)
  map2_hcomp : ∀ {a b c : C.Obj} {g1 g2 : C.Hom b c} {f1 f2 : C.Hom a b}
    (β : C.TwoCell g1 g2) (α : C.TwoCell f1 f2),
    D.vcomp (eqToTwoCell D (map1_comp g2 f2)) (map2 (C.hcomp β α)) =
      D.vcomp (D.hcomp (map2 β) (map2 α)) (eqToTwoCell D (map1_comp g1 f1))

structure StrictTwoIso (C D : TwoCat.{u}) where
  toFun : TwoFunctor C D
  invFun : TwoFunctor D C
  left_inv_obj : ∀ a : C.Obj, invFun.obj (toFun.obj a) = a
  right_inv_obj : ∀ b : D.Obj, toFun.obj (invFun.obj b) = b
  left_inv_map1 : ∀ {a b : C.Obj} (f : C.Hom a b),
    HEq (invFun.map1 (toFun.map1 f)) f
  right_inv_map1 : ∀ {a b : D.Obj} (f : D.Hom a b),
    HEq (toFun.map1 (invFun.map1 f)) f
  left_inv_map2 : ∀ {a b : C.Obj} {f g : C.Hom a b} (α : C.TwoCell f g),
    HEq (invFun.map2 (toFun.map2 α)) α
  right_inv_map2 : ∀ {a b : D.Obj} {f g : D.Hom a b} (α : D.TwoCell f g),
    HEq (toFun.map2 (invFun.map2 α)) α

-- ============================================================================
-- Section 2: Strict 2-Monads, Strict Algebras, Pseudoalgebras & Equivalences
-- ============================================================================

structure TwoMonad (C : TwoCat.{u}) where
  T : TwoFunctor C C
  η : (a : C.Obj) → C.Hom a (T.obj a)
  η_nat1 : ∀ {a b : C.Obj} (f : C.Hom a b),
    C.comp1 (T.map1 f) (η a) = C.comp1 (η b) f
  η_nat2 : ∀ {a b : C.Obj} {f g : C.Hom a b} (α : C.TwoCell f g),
    C.vcomp (eqToTwoCell C (η_nat1 g)) (C.hcomp (T.map2 α) (C.id2 (η a))) =
      C.vcomp (C.hcomp (C.id2 (η b)) α) (eqToTwoCell C (η_nat1 f))
  μ : (a : C.Obj) → C.Hom (T.obj (T.obj a)) (T.obj a)
  μ_nat1 : ∀ {a b : C.Obj} (f : C.Hom a b),
    C.comp1 (T.map1 f) (μ a) = C.comp1 (μ b) (T.map1 (T.map1 f))
  μ_nat2 : ∀ {a b : C.Obj} {f g : C.Hom a b} (α : C.TwoCell f g),
    C.vcomp (eqToTwoCell C (μ_nat1 g)) (C.hcomp (T.map2 α) (C.id2 (μ a))) =
      C.vcomp (C.hcomp (C.id2 (μ b)) (T.map2 (T.map2 α))) (eqToTwoCell C (μ_nat1 f))
  assoc : ∀ a : C.Obj, C.comp1 (μ a) (T.map1 (μ a)) = C.comp1 (μ a) (μ (T.obj a))
  left_unit : ∀ a : C.Obj, C.comp1 (μ a) (η (T.obj a)) = C.id1 (T.obj a)
  right_unit : ∀ a : C.Obj, C.comp1 (μ a) (T.map1 (η a)) = C.id1 (T.obj a)

/-- Strict algebra for a strict 2-monad `S`. -/
structure StrictAlg {C : TwoCat.{u}} (S : TwoMonad C) where
  carrier : C.Obj
  act : C.Hom (S.T.obj carrier) carrier
  unit_eq : C.comp1 act (S.η carrier) = C.id1 carrier
  mul_eq : C.comp1 act (S.T.map1 act) = C.comp1 act (S.μ carrier)

/-- Pseudoalgebra `(A, a, ι, γ)` for a strict 2-monad `S`. -/
structure PseudoAlg {C : TwoCat.{u}} (S : TwoMonad C) where
  carrier : C.Obj
  act : C.Hom (S.T.obj carrier) carrier
  ι : TwoIso C (C.id1 carrier) (C.comp1 act (S.η carrier))
  γ : TwoIso C (C.comp1 act (S.T.map1 act)) (C.comp1 act (S.μ carrier))
  unit_coh :
    let h1 : C.comp1 act (C.comp1 (S.μ carrier) (S.η (S.T.obj carrier))) = act := by
      rw [S.left_unit, C.comp1_id1]
    let h2 : C.comp1 (C.comp1 act (S.T.map1 act)) (S.η (S.T.obj carrier)) =
        C.comp1 (C.comp1 act (S.η carrier)) act := by
      rw [C.assoc1, S.η_nat1, ← C.assoc1]
    C.vcomp (eqToTwoCell C (C.id1_comp1 act))
      (C.vcomp (C.hcomp ι.inv (C.id2 act))
        (C.vcomp (eqToTwoCell C h2)
          (C.vcomp (C.hcomp γ.inv (C.id2 (S.η (S.T.obj carrier))))
            (C.vcomp (eqToTwoCell C (C.assoc1 act (S.μ carrier) (S.η (S.T.obj carrier))).symm)
              (eqToTwoCell C h1.symm))))) = C.id2 act
  assoc_coh :
    let a := act
    let Ta := S.T.map1 a
    let TTa := S.T.map1 Ta
    let μA := S.μ carrier
    let TμA := S.T.map1 μA
    let μTA := S.μ (S.T.obj carrier)
    let pTop : C.TwoCell (C.comp1 a (C.comp1 Ta TTa)) (C.comp1 a (C.comp1 μA μTA)) :=
      C.vcomp (eqToTwoCell C (by rw [S.assoc]))
        (C.vcomp (eqToTwoCell C (C.assoc1 a μA TμA))
          (C.vcomp (C.hcomp γ.hom (C.id2 TμA))
            (C.vcomp (eqToTwoCell C (C.assoc1 a Ta TμA).symm)
              (C.vcomp (C.hcomp (C.id2 a) (eqToTwoCell C (S.T.map1_comp a μA)))
                (C.vcomp (C.hcomp (C.id2 a) (S.T.map2 γ.hom))
                  (C.hcomp (C.id2 a) (eqToTwoCell C (S.T.map1_comp a Ta).symm)))))))
    let pBot : C.TwoCell (C.comp1 a (C.comp1 Ta TTa)) (C.comp1 a (C.comp1 μA μTA)) :=
      C.vcomp (eqToTwoCell C (C.assoc1 a μA μTA))
        (C.vcomp (C.hcomp γ.hom (C.id2 μTA))
          (C.vcomp (eqToTwoCell C (by rw [C.assoc1, ← S.μ_nat1, ← C.assoc1]))
            (C.vcomp (C.hcomp γ.hom (C.id2 TTa))
              (eqToTwoCell C (C.assoc1 a Ta TTa).symm))))
    pTop = pBot

/-- Canonical embedding of a strict algebra as a pseudoalgebra. -/
def StrictAlg.toPseudoAlg {C : TwoCat.{u}} {S : TwoMonad C} (A : StrictAlg S) :
    PseudoAlg S where
  carrier := A.carrier
  act := A.act
  ι := eqToTwoIso C A.unit_eq.symm
  γ := eqToTwoIso C A.mul_eq
  unit_coh := by
    have heq_hom : ∀ {x y : C.Obj} {f g : C.Hom x y} (e : f = g),
        (eqToTwoIso C e).inv = eqToTwoCell C e.symm := by
      intro x y f g e; subst e; rfl
    have hcomp_eq : ∀ {x y : C.Obj} {f g h : C.Hom x y} (e1 : f = g) (e2 : g = h),
        C.vcomp (eqToTwoCell C e2) (eqToTwoCell C e1) = eqToTwoCell C (e1.trans e2) := by
      intro x y f g h e1 e2; subst e1; subst e2; exact C.id2_vcomp _
    have hhid : ∀ {x y z : C.Obj} {f g : C.Hom y z} (e : f = g) (k : C.Hom x y),
        C.hcomp (eqToTwoCell C e) (C.id2 k) = eqToTwoCell C (congrArg (fun m => C.comp1 m k) e) := by
      intro x y z f g e k; subst e; exact C.hcomp_id2 f k
    dsimp only
    rw [heq_hom, heq_hom, hhid, hhid, hcomp_eq, hcomp_eq, hcomp_eq, hcomp_eq, hcomp_eq]
    rfl
  assoc_coh := by
    have heq_hom : ∀ {x y : C.Obj} {f g : C.Hom x y} (e : f = g),
        (eqToTwoIso C e).hom = eqToTwoCell C e := by
      intro x y f g e; subst e; rfl
    have hcomp_eq : ∀ {x y : C.Obj} {f g h : C.Hom x y} (e1 : f = g) (e2 : g = h),
        C.vcomp (eqToTwoCell C e2) (eqToTwoCell C e1) = eqToTwoCell C (e1.trans e2) := by
      intro x y f g h e1 e2; subst e1; subst e2; exact C.id2_vcomp _
    have hhidR : ∀ {x y z : C.Obj} {f g : C.Hom y z} (e : f = g) (k : C.Hom x y),
        C.hcomp (eqToTwoCell C e) (C.id2 k) = eqToTwoCell C (congrArg (fun m => C.comp1 m k) e) := by
      intro x y z f g e k; subst e; exact C.hcomp_id2 f k
    have hhidL : ∀ {x y z : C.Obj} (k : C.Hom y z) {f g : C.Hom x y} (e : f = g),
        C.hcomp (C.id2 k) (eqToTwoCell C e) = eqToTwoCell C (congrArg (C.comp1 k) e) := by
      intro x y z k f g e; subst e; exact C.hcomp_id2 k f
    have hmap2 : ∀ {x y : C.Obj} {f g : C.Hom x y} (e : f = g),
        S.T.map2 (eqToTwoCell C e) = eqToTwoCell C (congrArg S.T.map1 e) := by
      intro x y f g e; subst e; exact S.T.map2_id f
    dsimp only
    rw [heq_hom, hmap2, hhidL, hhidL, hhidL, hhidR, hhidR, hhidR,
        hcomp_eq, hcomp_eq, hcomp_eq, hcomp_eq, hcomp_eq, hcomp_eq,
        hcomp_eq, hcomp_eq, hcomp_eq, hcomp_eq]

/-- Free strict algebra `(S X, μ_X)` on an object `X : C.Obj`. -/
def freeStrictAlg {C : TwoCat.{u}} (S : TwoMonad C) (X : C.Obj) : StrictAlg S where
  carrier := S.T.obj X
  act := S.μ X
  unit_eq := S.left_unit X
  mul_eq := S.assoc X

/-- Pseudomorphism `(f, φ)` between pseudoalgebras `P` and `Q`. -/
structure PseudoAlgMor {C : TwoCat.{u}} {S : TwoMonad C} (P Q : PseudoAlg S) where
  mor : C.Hom P.carrier Q.carrier
  structIso : TwoIso C (C.comp1 Q.act (S.T.map1 mor)) (C.comp1 mor P.act)
  unit_coh :
    let h1 : C.comp1 (C.comp1 Q.act (S.T.map1 mor)) (S.η P.carrier) =
        C.comp1 (C.comp1 Q.act (S.η Q.carrier)) mor := by
      rw [C.assoc1, S.η_nat1, ← C.assoc1]
    C.vcomp (eqToTwoCell C (C.comp1_id1 mor).symm)
      (C.vcomp (eqToTwoCell C (C.id1_comp1 mor))
        (C.vcomp (C.hcomp Q.ι.inv (C.id2 mor))
          (C.vcomp (eqToTwoCell C h1)
            (C.vcomp (C.hcomp structIso.inv (C.id2 (S.η P.carrier)))
              (C.vcomp (eqToTwoCell C (C.assoc1 mor P.act (S.η P.carrier)).symm)
                (C.hcomp (C.id2 mor) P.ι.hom)))))) = C.id2 (C.comp1 mor (C.id1 P.carrier))
  mul_coh :
    let f := mor
    let Tf := S.T.map1 f
    let TTf := S.T.map1 Tf
    let path1 : C.TwoCell (C.comp1 Q.act (C.comp1 (S.T.map1 Q.act) TTf))
        (C.comp1 f (C.comp1 P.act (S.μ P.carrier))) :=
      C.vcomp (eqToTwoCell C (C.assoc1 f P.act (S.μ P.carrier)))
        (C.vcomp (C.hcomp structIso.hom (C.id2 (S.μ P.carrier)))
          (C.vcomp (eqToTwoCell C (by rw [C.assoc1, ← S.μ_nat1, ← C.assoc1]))
            (C.vcomp (C.hcomp Q.γ.hom (C.id2 TTf))
              (eqToTwoCell C (C.assoc1 Q.act (S.T.map1 Q.act) TTf).symm))))
    let path2 : C.TwoCell (C.comp1 Q.act (C.comp1 (S.T.map1 Q.act) TTf))
        (C.comp1 f (C.comp1 P.act (S.μ P.carrier))) :=
      C.vcomp (C.hcomp (C.id2 f) P.γ.hom)
        (C.vcomp (eqToTwoCell C (C.assoc1 f P.act (S.T.map1 P.act)))
          (C.vcomp (C.hcomp structIso.hom (C.id2 (S.T.map1 P.act)))
            (C.vcomp (eqToTwoCell C (C.assoc1 Q.act Tf (S.T.map1 P.act)).symm)
              (C.vcomp (C.hcomp (C.id2 Q.act) (eqToTwoCell C (S.T.map1_comp f P.act)))
                (C.vcomp (C.hcomp (C.id2 Q.act) (S.T.map2 structIso.hom))
                  (C.hcomp (C.id2 Q.act) (eqToTwoCell C (S.T.map1_comp Q.act Tf).symm)))))))
    path1 = path2

/-- Equivalence between pseudoalgebras `P` and `Q` in the 2-category `PsAlg(S)`. -/
structure PseudoAlgEquiv {C : TwoCat.{u}} {S : TwoMonad C} (P Q : PseudoAlg S) where
  toMor : PseudoAlgMor P Q
  invMor : PseudoAlgMor Q P
  unit : TwoIso C (C.id1 P.carrier) (C.comp1 invMor.mor toMor.mor)
  counit : TwoIso C (C.comp1 toMor.mor invMor.mor) (C.id1 Q.carrier)
  unit_coh :
    let hGF : C.comp1 P.act (S.T.map1 (C.comp1 invMor.mor toMor.mor)) =
        C.comp1 (C.comp1 P.act (S.T.map1 invMor.mor)) (S.T.map1 toMor.mor) := by
      rw [S.T.map1_comp, ← C.assoc1]
    let compStruct : C.TwoCell (C.comp1 P.act (S.T.map1 (C.comp1 invMor.mor toMor.mor)))
        (C.comp1 (C.comp1 invMor.mor toMor.mor) P.act) :=
      C.vcomp (eqToTwoCell C (C.assoc1 invMor.mor toMor.mor P.act).symm)
        (C.vcomp (C.hcomp (C.id2 invMor.mor) toMor.structIso.hom)
          (C.vcomp (eqToTwoCell C (C.assoc1 invMor.mor Q.act (S.T.map1 toMor.mor)))
            (C.vcomp (C.hcomp invMor.structIso.hom (C.id2 (S.T.map1 toMor.mor)))
              (eqToTwoCell C hGF))))
    let idStruct : C.TwoCell (C.comp1 P.act (S.T.map1 (C.id1 P.carrier)))
        (C.comp1 (C.id1 P.carrier) P.act) :=
      eqToTwoCell C (by rw [S.T.map1_id, C.comp1_id1, C.id1_comp1])
    C.vcomp (C.hcomp unit.hom (C.id2 P.act)) idStruct =
      C.vcomp compStruct (C.hcomp (C.id2 P.act) (S.T.map2 unit.hom))
  counit_coh :
    let hFG : C.comp1 Q.act (S.T.map1 (C.comp1 toMor.mor invMor.mor)) =
        C.comp1 (C.comp1 Q.act (S.T.map1 toMor.mor)) (S.T.map1 invMor.mor) := by
      rw [S.T.map1_comp, ← C.assoc1]
    let compStruct : C.TwoCell (C.comp1 Q.act (S.T.map1 (C.comp1 toMor.mor invMor.mor)))
        (C.comp1 (C.comp1 toMor.mor invMor.mor) Q.act) :=
      C.vcomp (eqToTwoCell C (C.assoc1 toMor.mor invMor.mor Q.act).symm)
        (C.vcomp (C.hcomp (C.id2 toMor.mor) invMor.structIso.hom)
          (C.vcomp (eqToTwoCell C (C.assoc1 toMor.mor P.act (S.T.map1 invMor.mor)))
            (C.vcomp (C.hcomp toMor.structIso.hom (C.id2 (S.T.map1 invMor.mor)))
              (eqToTwoCell C hFG))))
    let idStruct : C.TwoCell (C.comp1 Q.act (S.T.map1 (C.id1 Q.carrier)))
        (C.comp1 (C.id1 Q.carrier) Q.act) :=
      eqToTwoCell C (by rw [S.T.map1_id, C.comp1_id1, C.id1_comp1])
    C.vcomp (C.hcomp counit.hom (C.id2 Q.act)) compStruct =
      C.vcomp idStruct (C.hcomp (C.id2 Q.act) (S.T.map2 counit.hom))

-- ============================================================================
-- Section 3: Concrete 2-Category `GpdC2` (Finite Disjoint Unions of B(ℤ/2))
--            and Strict 2-Monad `C2GpdMonad` (`C₂ × (-)`)
-- ============================================================================

structure GpdC2Hom (m n : Nat) where
  fn : Fin m → Fin n
  act : Fin m → Bool

structure GpdC2Cell {m n : Nat} (f g : GpdC2Hom m n) where
  eq : f = g
  val : Fin m → Bool

def GpdC2 : TwoCat.{0} where
  Obj := Nat
  Hom := GpdC2Hom
  id1 := fun _ => ⟨fun i => i, fun _ => true⟩
  comp1 := fun g f => ⟨fun i => g.fn (f.fn i), fun i => g.act (f.fn i) && f.act i⟩
  id1_comp1 := fun f => by cases f; simp
  comp1_id1 := fun f => by cases f; simp
  assoc1 := fun h g f => by cases h; cases g; cases f; simp [Bool.and_assoc]
  TwoCell := GpdC2Cell
  id2 := fun _ => ⟨rfl, fun _ => false⟩
  vcomp := fun β α => ⟨α.eq.trans β.eq, fun i => xor (β.val i) (α.val i)⟩
  id2_vcomp := fun α => by cases α; simp
  vcomp_id2 := fun α => by cases α; simp
  vassoc := fun γ β α => by cases γ; cases β; cases α; simp
  hcomp := fun {a b c g1 g2 f1 f2} β α =>
    ⟨by rw [β.eq, α.eq], fun i => xor (β.val (f1.fn i)) (if g1.act (f1.fn i) then α.val i else false)⟩
  hcomp_id2 := fun _ _ => by simp
  interchange := fun {a b c g1 g2 g3 f1 f2 f3} β2 β1 α2 α1 => by
    rcases β1 with ⟨rfl, b1⟩
    rcases β2 with ⟨rfl, b2⟩
    rcases α1 with ⟨rfl, a1⟩
    rcases α2 with ⟨rfl, a2⟩
    simp only [GpdC2Cell.mk.injEq]
    funext i
    cases g1.act (f1.fn i) <;> cases b2 (f1.fn i) <;> cases b1 (f1.fn i) <;> cases a2 i <;> cases a1 i <;> rfl

def pairToFin {n : Nat} (b : Bool) (i : Fin n) : Fin (n + n) :=
  if b then ⟨n + i.val, Nat.add_lt_add_left i.isLt n⟩
  else ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n n)⟩

def finToBool {n : Nat} (k : Fin (n + n)) : Bool :=
  decide (n ≤ k.val)

def finToIdx {n : Nat} (k : Fin (n + n)) : Fin n :=
  if h : n ≤ k.val then ⟨k.val - n, by omega⟩ else ⟨k.val, by omega⟩

def C2GpdFunctor : TwoFunctor GpdC2 GpdC2 where
  obj := fun (n : Nat) => n + n
  map1 := fun {m n : Nat} f =>
    ⟨fun k => pairToFin (finToBool k) (f.fn (finToIdx k)),
     fun k => f.act (finToIdx k)⟩
  map1_id := fun (n : Nat) => by
    have hrec : ∀ k : Fin (n + n), pairToFin (finToBool k) (finToIdx k) = k := by
      intro k; unfold pairToFin finToBool finToIdx
      by_cases h : n ≤ k.val
      · simp [h, Nat.add_sub_of_le h]
      · simp [h]
    change GpdC2Hom.mk _ _ = GpdC2Hom.mk _ _
    congr 1
    funext k
    exact hrec k
  map1_comp := fun {a b c : Nat} g f => by
    have hpair : ∀ {m : Nat} (b0 : Bool) (j : Fin m),
        finToBool (pairToFin b0 j) = b0 ∧ finToIdx (pairToFin b0 j) = j := by
      intro m b0 j; unfold pairToFin finToBool finToIdx
      cases b0
      · have hnot : ¬ (m ≤ j.val) := Nat.not_le_of_lt j.isLt
        simp [hnot]
      · have hle : m ≤ m + j.val := Nat.le_add_right m _
        simp [hle]
    change GpdC2Hom.mk _ _ = GpdC2Hom.mk _ _
    congr 1
    · funext k
      dsimp only [GpdC2]
      rw [(hpair (finToBool k) (f.fn (finToIdx k))).1,
          (hpair (finToBool k) (f.fn (finToIdx k))).2]
    · funext k
      dsimp only [GpdC2]
      rw [(hpair (finToBool k) (f.fn (finToIdx k))).2]
  map2 := fun {m n : Nat} {f g} α =>
    ⟨by rw [α.eq], fun k => α.val (finToIdx k)⟩
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map2_hcomp := fun {a b c} {g1 g2 f1 f2} β α => by
    rcases β with ⟨rfl, bv⟩
    rcases α with ⟨rfl, av⟩
    have hpair : ∀ {m : Nat} (b0 : Bool) (j : Fin m), finToIdx (pairToFin b0 j) = j := by
      intro m b0 j; unfold pairToFin finToIdx
      cases b0
      · have hnot : ¬ (m ≤ j.val) := Nat.not_le_of_lt j.isLt
        simp [hnot]
      · have hle : m ≤ m + j.val := Nat.le_add_right m _
        simp [hle]
    have heq_val : ∀ {x y : GpdC2.Obj} {u v : GpdC2.Hom x y} (e : u = v) (k : Fin x),
        (eqToTwoCell GpdC2 e).val k = false := by
      intro x y u v e k; subst e; rfl
    have hcell : ∀ {x y : Nat} {u v : GpdC2Hom x y} (c1 c2 : GpdC2Cell u v),
        (∀ k, c1.val k = c2.val k) → c1 = c2 := by
      intro x y u v c1 c2 h
      cases c1; cases c2; congr 1; funext k; exact h k
    apply hcell
    intro k
    change xor ((eqToTwoCell GpdC2 _).val k)
             (xor (bv (f1.fn (finToIdx k)))
               (if g1.act (f1.fn (finToIdx k)) then av (finToIdx k) else false)) =
           xor (xor (bv (finToIdx (pairToFin (finToBool k) (f1.fn (finToIdx k)))))
               (if g1.act (finToIdx (pairToFin (finToBool k) (f1.fn (finToIdx k))))
                then av (finToIdx k) else false))
             ((eqToTwoCell GpdC2 _).val k)
    have h2 : finToIdx (pairToFin (finToBool k) (f1.fn (finToIdx k))) = f1.fn (finToIdx k) :=
      hpair (finToBool k) (f1.fn (finToIdx k))
    exact (congrArg (fun b0 => xor b0 _) (heq_val _ k)).trans
      ((Bool.false_xor _).trans
      ((congrArg (fun j => xor (bv j) (if g1.act j then av (finToIdx k) else false)) h2.symm).trans
      ((Bool.xor_false _).symm.trans (congrArg (xor _) (heq_val _ k).symm))))

def C2GpdMonad : TwoMonad GpdC2 where
  T := C2GpdFunctor
  η := fun (n : Nat) => ⟨fun i => pairToFin false i, fun _ => true⟩
  η_nat1 := fun {a b : Nat} f => by
    have hpair : ∀ {m : Nat} (b0 : Bool) (j : Fin m),
        finToBool (pairToFin b0 j) = b0 ∧ finToIdx (pairToFin b0 j) = j := by
      intro m b0 j; unfold pairToFin finToBool finToIdx
      cases b0
      · have hnot : ¬ (m ≤ j.val) := Nat.not_le_of_lt j.isLt
        simp [hnot]
      · have hle : m ≤ m + j.val := Nat.le_add_right m _
        simp [hle]
    change GpdC2Hom.mk _ _ = GpdC2Hom.mk _ _
    congr 1
    · funext i; dsimp only [C2GpdFunctor]; rw [(hpair false i).1, (hpair false i).2]
    · funext i; dsimp only [C2GpdFunctor]; rw [(hpair false i).2, Bool.and_true, Bool.true_and]
  η_nat2 := fun {a b} {f g} α => by
    rcases α with ⟨rfl, av⟩
    have hpair : ∀ {m : Nat} (b0 : Bool) (j : Fin m), finToIdx (pairToFin b0 j) = j := by
      intro m b0 j; unfold pairToFin finToIdx
      cases b0
      · have hnot : ¬ (m ≤ j.val) := Nat.not_le_of_lt j.isLt
        simp [hnot]
      · have hle : m ≤ m + j.val := Nat.le_add_right m _
        simp [hle]
    have heq_val : ∀ {x y : GpdC2.Obj} {u v : GpdC2.Hom x y} (e : u = v) (k : Fin x),
        (eqToTwoCell GpdC2 e).val k = false := by
      intro x y u v e k; subst e; rfl
    have hcell : ∀ {x y : Nat} {u v : GpdC2Hom x y} (c1 c2 : GpdC2Cell u v),
        (∀ k, c1.val k = c2.val k) → c1 = c2 := by
      intro x y u v c1 c2 h
      cases c1; cases c2; congr 1; funext k; exact h k
    apply hcell
    intro i
    change xor ((eqToTwoCell GpdC2 _).val i)
             (xor (av (finToIdx (pairToFin false i)))
               (if f.act (finToIdx (pairToFin false i)) then false else false)) =
           xor (xor false (if true then av i else false))
             ((eqToTwoCell GpdC2 _).val i)
    rw [heq_val]
    have hp : finToIdx (pairToFin false i) = i := hpair false i
    rw [hp]
    cases f.act i <;> simp
  μ := fun (n : Nat) =>
    ⟨fun k => pairToFin (xor (finToBool k) (finToBool (finToIdx k))) (finToIdx (finToIdx k)),
     fun _ => true⟩
  μ_nat1 := fun {a b : Nat} f => by
    have hpair : ∀ {m : Nat} (b0 : Bool) (j : Fin m),
        finToBool (pairToFin b0 j) = b0 ∧ finToIdx (pairToFin b0 j) = j := by
      intro m b0 j; unfold pairToFin finToBool finToIdx
      cases b0
      · have hnot : ¬ (m ≤ j.val) := Nat.not_le_of_lt j.isLt
        simp [hnot]
      · have hle : m ≤ m + j.val := Nat.le_add_right m _
        simp [hle]
    change GpdC2Hom.mk _ _ = GpdC2Hom.mk _ _
    congr 1
    · funext (k : Fin ((a + a) + (a + a)))
      have h1 := hpair (xor (finToBool k) (finToBool (finToIdx k))) (finToIdx (finToIdx k))
      have h2 := hpair (finToBool k) (pairToFin (finToBool (finToIdx k)) (f.fn (finToIdx (finToIdx k))))
      have h3 := hpair (finToBool (finToIdx k)) (f.fn (finToIdx (finToIdx k)))
      dsimp only [C2GpdFunctor]
      rw [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    · funext (k : Fin ((a + a) + (a + a)))
      have h1 := hpair (xor (finToBool k) (finToBool (finToIdx k))) (finToIdx (finToIdx k))
      have h2 := hpair (finToBool k) (pairToFin (finToBool (finToIdx k)) (f.fn (finToIdx (finToIdx k))))
      dsimp only [C2GpdFunctor]
      rw [h1.2, Bool.and_true, Bool.true_and]
  μ_nat2 := fun {a b} {f g} α => by
    rcases α with ⟨rfl, av⟩
    have hpair : ∀ {m : Nat} (b0 : Bool) (j : Fin m), finToIdx (pairToFin b0 j) = j := by
      intro m b0 j; unfold pairToFin finToIdx
      cases b0
      · have hnot : ¬ (m ≤ j.val) := Nat.not_le_of_lt j.isLt
        simp [hnot]
      · have hle : m ≤ m + j.val := Nat.le_add_right m _
        simp [hle]
    have heq_val : ∀ {x y : GpdC2.Obj} {u v : GpdC2.Hom x y} (e : u = v) (k : Fin x),
        (eqToTwoCell GpdC2 e).val k = false := by
      intro x y u v e k; subst e; rfl
    have hcell : ∀ {x y : Nat} {u v : GpdC2Hom x y} (c1 c2 : GpdC2Cell u v),
        (∀ k, c1.val k = c2.val k) → c1 = c2 := by
      intro x y u v c1 c2 h
      cases c1; cases c2; congr 1; funext k; exact h k
    apply hcell
    intro k
    change xor ((eqToTwoCell GpdC2 _).val k)
             (xor (av (finToIdx (pairToFin (xor (finToBool k) (finToBool (finToIdx k))) (finToIdx (finToIdx k)))))
               (if f.act (finToIdx (pairToFin (xor (finToBool k) (finToBool (finToIdx k))) (finToIdx (finToIdx k))))
                then false else false)) =
           xor (xor false (if true then av (finToIdx (finToIdx k)) else false))
             ((eqToTwoCell GpdC2 _).val k)
    rw [heq_val]
    have hp : finToIdx (pairToFin (xor (finToBool k) (finToBool (finToIdx k))) (finToIdx (finToIdx k))) =
        finToIdx (finToIdx k) := hpair _ _
    rw [hp]
    cases f.act (finToIdx (finToIdx k)) <;> simp
  assoc := fun (n : Nat) => by
    have hpair : ∀ {m : Nat} (b0 : Bool) (j : Fin m),
        finToBool (pairToFin b0 j) = b0 ∧ finToIdx (pairToFin b0 j) = j := by
      intro m b0 j; unfold pairToFin finToBool finToIdx
      cases b0
      · have hnot : ¬ (m ≤ j.val) := Nat.not_le_of_lt j.isLt
        simp [hnot]
      · have hle : m ≤ m + j.val := Nat.le_add_right m _
        simp [hle]
    change GpdC2Hom.mk _ _ = GpdC2Hom.mk _ _
    congr 1
    funext (k : Fin (((n + n) + (n + n)) + ((n + n) + (n + n))))
    dsimp only [C2GpdFunctor]
    rw [(hpair (finToBool k) _).1, (hpair (finToBool k) _).2,
        (hpair (xor (finToBool (finToIdx k)) (finToBool (finToIdx (finToIdx k)))) _).1,
        (hpair (xor (finToBool (finToIdx k)) (finToBool (finToIdx (finToIdx k)))) _).2,
        (hpair (xor (finToBool k) (finToBool (finToIdx k))) _).1,
        (hpair (xor (finToBool k) (finToBool (finToIdx k))) _).2,
        Bool.xor_assoc]
  left_unit := fun (n : Nat) => by
    have hpair : ∀ {m : Nat} (b0 : Bool) (j : Fin m),
        finToBool (pairToFin b0 j) = b0 ∧ finToIdx (pairToFin b0 j) = j := by
      intro m b0 j; unfold pairToFin finToBool finToIdx
      cases b0
      · have hnot : ¬ (m ≤ j.val) := Nat.not_le_of_lt j.isLt
        simp [hnot]
      · have hle : m ≤ m + j.val := Nat.le_add_right m _
        simp [hle]
    have hrec : ∀ k : Fin (n + n), pairToFin (finToBool k) (finToIdx k) = k := by
      intro k; unfold pairToFin finToBool finToIdx
      by_cases h : n ≤ k.val
      · simp [h, Nat.add_sub_of_le h]
      · simp [h]
    change GpdC2Hom.mk _ _ = GpdC2Hom.mk _ _
    congr 1
    funext (k : Fin (n + n))
    dsimp only [C2GpdFunctor]
    rw [(hpair false k).1, (hpair false k).2, Bool.false_xor, hrec k]
  right_unit := fun (n : Nat) => by
    have hpair : ∀ {m : Nat} (b0 : Bool) (j : Fin m),
        finToBool (pairToFin b0 j) = b0 ∧ finToIdx (pairToFin b0 j) = j := by
      intro m b0 j; unfold pairToFin finToBool finToIdx
      cases b0
      · have hnot : ¬ (m ≤ j.val) := Nat.not_le_of_lt j.isLt
        simp [hnot]
      · have hle : m ≤ m + j.val := Nat.le_add_right m _
        simp [hle]
    have hrec : ∀ k : Fin (n + n), pairToFin (finToBool k) (finToIdx k) = k := by
      intro k; unfold pairToFin finToBool finToIdx
      by_cases h : n ≤ k.val
      · simp [h, Nat.add_sub_of_le h]
      · simp [h]
    change GpdC2Hom.mk _ _ = GpdC2Hom.mk _ _
    congr 1
    funext (k : Fin (n + n))
    dsimp only [C2GpdFunctor]
    rw [(hpair (finToBool k) (pairToFin false (finToIdx k))).1,
        (hpair (finToBool k) (pairToFin false (finToIdx k))).2,
        (hpair false (finToIdx k)).1, (hpair false (finToIdx k)).2,
        Bool.xor_false, hrec k]

-- ============================================================================
-- Section 4: Strict 2-Category `CatTwoCat` of Small Categories and `C2CatMonad`
-- ============================================================================

structure SmallCat where
  Obj : Type 0
  Hom : Obj → Obj → Type 0
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  assoc : ∀ {x y z w : Obj} (h : Hom z w) (g : Hom y z) (f : Hom x y),
    comp (comp h g) f = comp h (comp g f)

structure SmallFunctor (X Y : SmallCat) where
  obj : X.Obj → Y.Obj
  map : {a b : X.Obj} → X.Hom a b → Y.Hom (obj a) (obj b)
  map_id : ∀ a : X.Obj, map (X.id a) = Y.id (obj a)
  map_comp : ∀ {a b c : X.Obj} (g : X.Hom b c) (f : X.Hom a b),
    map (X.comp g f) = Y.comp (map g) (map f)

structure SmallNatTrans {X Y : SmallCat} (F G : SmallFunctor X Y) where
  app : (a : X.Obj) → Y.Hom (F.obj a) (G.obj a)
  nat : ∀ {a b : X.Obj} (f : X.Hom a b), Y.comp (G.map f) (app a) = Y.comp (app b) (F.map f)

def CatTwoCat : TwoCat.{1} where
  Obj := SmallCat
  Hom := fun X Y => ULift.{1} (SmallFunctor X Y)
  id1 := fun X => ULift.up ⟨fun a => a, fun f => f, fun _ => rfl, fun _ _ => rfl⟩
  comp1 := fun G F =>
    ULift.up ⟨fun a => G.down.obj (F.down.obj a),
      fun f => G.down.map (F.down.map f),
      fun a => by rw [F.down.map_id, G.down.map_id],
      fun g f => by rw [F.down.map_comp, G.down.map_comp]⟩
  id1_comp1 := fun _ => rfl
  comp1_id1 := fun _ => rfl
  assoc1 := fun _ _ _ => rfl
  TwoCell := fun F G => ULift.{1} (SmallNatTrans F.down G.down)
  id2 := fun {X Y} F =>
    ULift.up ⟨fun a => Y.id (F.down.obj a),
      fun f => by rw [Y.comp_id, Y.id_comp]⟩
  vcomp := fun {X Y F G H} β α =>
    ULift.up ⟨fun a => Y.comp (β.down.app a) (α.down.app a),
      fun f => by rw [← Y.assoc, β.down.nat f, Y.assoc, α.down.nat f, ← Y.assoc]⟩
  id2_vcomp := fun {X Y F G} α => by
    rcases α with ⟨⟨app, nat⟩⟩
    simp [Y.id_comp]
  vcomp_id2 := fun {X Y F G} α => by
    rcases α with ⟨⟨app, nat⟩⟩
    simp [Y.comp_id]
  vassoc := fun {X Y F G H K} γ β α => by
    rcases γ with ⟨⟨_, _⟩⟩; rcases β with ⟨⟨_, _⟩⟩; rcases α with ⟨⟨_, _⟩⟩
    simp [Y.assoc]
  hcomp := fun {X Y Z G1 G2 F1 F2} β α =>
    ULift.up ⟨fun a => Z.comp (β.down.app (F2.down.obj a)) (G1.down.map (α.down.app a)),
      fun {a b} f => by
        show Z.comp (G2.down.map (F2.down.map f))
               (Z.comp (β.down.app (F2.down.obj a)) (G1.down.map (α.down.app a))) =
             Z.comp (Z.comp (β.down.app (F2.down.obj b)) (G1.down.map (α.down.app b)))
               (G1.down.map (F1.down.map f))
        rw [← Z.assoc, β.down.nat (F2.down.map f), Z.assoc, ← G1.down.map_comp,
            α.down.nat f, G1.down.map_comp, ← Z.assoc]⟩
  hcomp_id2 := fun {X Y Z} G F => by
    simp [G.down.map_id, Z.id_comp]
  interchange := fun {X Y Z G1 G2 G3 F1 F2 F3} β2 β1 α2 α1 => by
    simp only [ULift.up.injEq, SmallNatTrans.mk.injEq]
    funext a
    rw [Z.assoc, ← Z.assoc (G2.down.map (α2.down.app a)), β1.down.nat (α2.down.app a),
        Z.assoc, ← G1.down.map_comp, ← Z.assoc]

/-- Disjoint union `C₂ × X` of two copies of a small category `X`. -/
def C2ProdCat (X : SmallCat) : SmallCat where
  Obj := Bool × X.Obj
  Hom := fun p q => PLift (p.1 = q.1) × X.Hom p.2 q.2
  id := fun p => (PLift.up rfl, X.id p.2)
  comp := fun g f => (PLift.up (f.1.down.trans g.1.down), X.comp g.2 f.2)
  id_comp := fun f => by
    rcases f with ⟨⟨h⟩, m⟩
    simp [X.id_comp]
  comp_id := fun f => by
    rcases f with ⟨⟨h⟩, m⟩
    simp [X.comp_id]
  assoc := fun h g f => by
    rcases h with ⟨⟨_⟩, _⟩; rcases g with ⟨⟨_⟩, _⟩; rcases f with ⟨⟨_⟩, _⟩
    simp [X.assoc]

def C2CatFunctor : TwoFunctor CatTwoCat CatTwoCat where
  obj := fun (X : SmallCat) => C2ProdCat X
  map1 := fun {X Y : SmallCat} F =>
    ULift.up
      { obj := fun p => (p.1, F.down.obj p.2)
        map := fun f => (f.1, F.down.map f.2)
        map_id := fun p => by simp [C2ProdCat, F.down.map_id]
        map_comp := fun g f => by simp [C2ProdCat, F.down.map_comp] }
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2 := fun {X Y : SmallCat} {F G} α =>
    ULift.up
      { app := fun p => (PLift.up rfl, α.down.app p.2)
        nat := fun f => by
          rcases f with ⟨⟨h⟩, m⟩
          simp [C2ProdCat, α.down.nat] }
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map2_hcomp := fun {X Y Z : SmallCat} {G1 G2 F1 F2} β α => by
    apply congrArg ULift.up
    simp only [CatTwoCat, C2ProdCat, eqToTwoCell, SmallNatTrans.mk.injEq]
    funext p
    simp [Z.id_comp, Z.comp_id]

def C2CatMonad : TwoMonad CatTwoCat where
  T := C2CatFunctor
  η := fun (X : SmallCat) =>
    ULift.up
      { obj := fun x => (false, x)
        map := fun f => (PLift.up rfl, f)
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
  η_nat1 := fun _ => rfl
  η_nat2 := fun {X Y : SmallCat} {F G} α => by
    apply congrArg ULift.up
    simp only [CatTwoCat, C2CatFunctor, C2ProdCat, eqToTwoCell, SmallNatTrans.mk.injEq]
    funext x
    simp [F.down.map_id, Y.id_comp, Y.comp_id]
  μ := fun (X : SmallCat) =>
    ULift.up
      { obj := fun p => (xor p.1 p.2.1, p.2.2)
        map := fun f => (PLift.up (by rw [f.1.down, f.2.1.down]), f.2.2)
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
  μ_nat1 := fun _ => rfl
  μ_nat2 := fun {X Y : SmallCat} {F G} α => by
    apply congrArg ULift.up
    simp only [CatTwoCat, C2CatFunctor, C2ProdCat, eqToTwoCell, SmallNatTrans.mk.injEq]
    funext p
    simp [F.down.map_id, Y.id_comp, Y.comp_id]
  assoc := fun (X : SmallCat) => by
    apply congrArg ULift.up
    have hfun : ∀ {A B : SmallCat} {F G : SmallFunctor A B},
        F.obj = G.obj → (∀ {a b : A.Obj} (f : A.Hom a b), HEq (F.map f) (G.map f)) → F = G := by
      intro A B F G ho hm
      cases F; cases G; simp only at ho; subst ho
      congr 1; funext a b f; exact eq_of_heq (hm f)
    apply hfun
    · funext p; rcases p with ⟨b1, b2, b3, x⟩
      dsimp only [C2CatFunctor]
      cases b1 <;> cases b2 <;> cases b3 <;> rfl
    · intro p q f
      rcases p with ⟨b1, b2, b3, x⟩
      rcases q with ⟨c1, c2, c3, y⟩
      rcases f with ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩, m⟩
      cases b1 <;> cases c1
      · cases b2 <;> cases c2
        · cases b3 <;> cases c3
          · exact HEq.rfl
          · exact Bool.noConfusion e3
          · exact Bool.noConfusion e3
          · exact HEq.rfl
        · exact Bool.noConfusion e2
        · exact Bool.noConfusion e2
        · cases b3 <;> cases c3
          · exact HEq.rfl
          · exact Bool.noConfusion e3
          · exact Bool.noConfusion e3
          · exact HEq.rfl
      · exact Bool.noConfusion e1
      · exact Bool.noConfusion e1
      · cases b2 <;> cases c2
        · cases b3 <;> cases c3
          · exact HEq.rfl
          · exact Bool.noConfusion e3
          · exact Bool.noConfusion e3
          · exact HEq.rfl
        · exact Bool.noConfusion e2
        · exact Bool.noConfusion e2
        · cases b3 <;> cases c3
          · exact HEq.rfl
          · exact Bool.noConfusion e3
          · exact Bool.noConfusion e3
          · exact HEq.rfl
  left_unit := fun (X : SmallCat) => by
    apply congrArg ULift.up
    have hfun : ∀ {A B : SmallCat} {F G : SmallFunctor A B},
        F.obj = G.obj → (∀ {a b : A.Obj} (f : A.Hom a b), HEq (F.map f) (G.map f)) → F = G := by
      intro A B F G ho hm
      cases F; cases G; simp only at ho; subst ho
      congr 1; funext a b f; exact eq_of_heq (hm f)
    apply hfun
    · funext p; rcases p with ⟨b, x⟩; cases b <;> rfl
    · intro p q f
      rcases p with ⟨b, x⟩; rcases q with ⟨c, y⟩; rcases f with ⟨⟨e⟩, m⟩
      cases b <;> cases c
      · exact HEq.rfl
      · exact Bool.noConfusion e
      · exact Bool.noConfusion e
      · exact HEq.rfl
  right_unit := fun (X : SmallCat) => by
    apply congrArg ULift.up
    have hfun : ∀ {A B : SmallCat} {F G : SmallFunctor A B},
        F.obj = G.obj → (∀ {a b : A.Obj} (f : A.Hom a b), HEq (F.map f) (G.map f)) → F = G := by
      intro A B F G ho hm
      cases F; cases G; simp only at ho; subst ho
      congr 1; funext a b f; exact eq_of_heq (hm f)
    apply hfun
    · funext p; rcases p with ⟨b, x⟩; dsimp only [C2CatFunctor]; cases b <;> rfl
    · intro p q f
      rcases p with ⟨b, x⟩; rcases q with ⟨c, y⟩; rcases f with ⟨⟨e⟩, m⟩
      cases b <;> cases c
      · exact HEq.rfl
      · exact Bool.noConfusion e
      · exact Bool.noConfusion e
      · exact HEq.rfl

/-- The 1-object groupoid `B(ℤ/2)` in `CatTwoCat`. -/
def BZ2Cat : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun g f => xor g f
  id_comp := fun f => Bool.false_xor f
  comp_id := fun f => Bool.xor_false f
  assoc := fun h g f => Bool.xor_assoc h g f

-- ============================================================================
-- Section 5: Main Theorem (MathOverflow 366783)
-- ============================================================================

theorem main :
    -- Part 1: Canonical free resolution of any pseudoalgebra for any strict 2-monad
    (∀ (C : TwoCat.{u}) (S : TwoMonad C) (P : PseudoAlg S),
      ∃ F : PseudoAlgMor (StrictAlg.toPseudoAlg (freeStrictAlg S P.carrier)) P,
        F.mor = P.act ∧
        Nonempty (TwoIso C (C.id1 P.carrier) (C.comp1 F.mor (S.η P.carrier)))) ∧
    -- Part 2: Strict transport of 2-monads and pseudoalgebras across strict 2-isomorphisms
    (∀ (C D : TwoCat.{u}) (e : StrictTwoIso C D) (S : TwoMonad C),
      ∃ S' : TwoMonad D,
        (∀ d : D.Obj, S'.T.obj d = e.toFun.obj (S.T.obj (e.invFun.obj d))) ∧
        (∀ P : PseudoAlg S, ∃ P' : PseudoAlg S', P'.carrier = e.toFun.obj P.carrier) ∧
        (∀ A : StrictAlg S, ∃ A' : StrictAlg S', A'.carrier = e.toFun.obj A.carrier)) ∧
    -- Part 3: Negative answer to Question 2 of MO 366783 — on `GpdC2` with `C₂ × (-)`,
    -- there is a genuine 2-cocycle pseudoalgebra NOT equivalent to ANY strict algebra
    (∃ P : PseudoAlg C2GpdMonad,
      P.carrier = (1 : Nat) ∧
      ∀ A : StrictAlg C2GpdMonad, ¬ Nonempty (PseudoAlgEquiv P (StrictAlg.toPseudoAlg A))) ∧
    -- Part 4: Ambient resolution in `Cat` — a genuinely non-strict 2-cocycle pseudoalgebra
    -- on `B(ℤ/2)` DOES strictify to an equivalent strict `C₂`-algebra in `CatTwoCat`
    (∃ (P : PseudoAlg C2CatMonad) (A : StrictAlg C2CatMonad),
      P.carrier = BZ2Cat ∧
      (∀ h : CatTwoCat.comp1 P.act (C2CatMonad.T.map1 P.act) =
          CatTwoCat.comp1 P.act (C2CatMonad.μ P.carrier),
        P.γ.hom ≠ eqToTwoCell CatTwoCat h) ∧
      Nonempty (PseudoAlgEquiv P (StrictAlg.toPseudoAlg A))) := by
  sorry

end OMA.S_mo_366783
