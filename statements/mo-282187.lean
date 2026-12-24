import Mathlib.Logic.Equiv.Defs

/-!
# Restriction of Scalars in Fibered Linear Categories (mo-282187)

Given a fibered category `X` over a base category `B` (e.g. `Fields/k`, with extension-of-scalars
pullback functors `u^* : X(K) -> X(L)` along field extensions `u : K -> L`), the existence of
pushforward / restriction of scalars `u_* : X(L) -> X(K)` along a class `F` of finite morphisms
is axiomatized by requiring that `u^*` admit a right adjoint `u_*` (and in the bifibration /
left-pushforward variant, a left adjoint `u_!`) for every `u in F`.

This formalization establishes:
1. Canonical uniqueness: any two right pushforwards along `u` are naturally isomorphic.
2. Pseudofunctoriality: right pushforward sends `id_K` to `id_{X(K)}` and `v o u` to `u_* o v_*`
   up to canonical natural isomorphism.
3. Exactness / limit preservation: any right pushforward preserves zero objects and binary products.
4. Positive witness: a fibered category of modules over a degree-2 extension whose fibers have zero
   objects, binary products, kernels, and cokernels, admitting both right and left pushforwards.
5. Counterexample 1 (fixed-rank modules): restricting to fixed rank-1 modules over a degree-2
   extension violates existence of right pushforward.
6. Counterexample 2 (abelian fibers do not suffice): there exists a fibered category whose fibers
   all have zero objects, binary products, kernels, and cokernels and whose pullbacks preserve zero
   objects, binary products, and kernels, yet neither right nor left pushforward exists.
-/

namespace OMA.S_mo_282187

universe u v u' v' u'' v''

/-- A category with objects in `Type u` and morphisms in `Type v`. -/
structure SmallCat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom y z → Hom x y → Hom x z
  id_left : {x y : Obj} → (f : Hom x y) → comp (id y) f = f
  id_right : {x y : Obj} → (f : Hom x y) → comp f (id x) = f
  assoc : {w x y z : Obj} → (h : Hom y z) → (g : Hom x y) → (f : Hom w x) →
    comp (comp h g) f = comp h (comp g f)

/-- A functor between categories. -/
structure CatFunctor (C : SmallCat.{u, v}) (D : SmallCat.{u', v'}) where
  obj : C.Obj → D.Obj
  map : {x y : C.Obj} → C.Hom x y → D.Hom (obj x) (obj y)
  map_id : (x : C.Obj) → map (C.id x) = D.id (obj x)
  map_comp : {x y z : C.Obj} → (g : C.Hom y z) → (f : C.Hom x y) →
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor. -/
def CatFunctor.id (C : SmallCat.{u, v}) : CatFunctor C C where
  obj := fun x => x
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors. -/
def CatFunctor.comp {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}} {E : SmallCat.{u'', v''}}
    (G : CatFunctor D E) (F : CatFunctor C D) : CatFunctor C E where
  obj := fun x => G.obj (F.obj x)
  map := fun f => G.map (F.map f)
  map_id := fun x => by
    rw [F.map_id, G.map_id]
  map_comp := fun g f => by
    rw [F.map_comp, G.map_comp]

/-- A natural transformation between parallel functors. -/
structure NatTrans {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}}
    (F G : CatFunctor C D) where
  app : (x : C.Obj) → D.Hom (F.obj x) (G.obj x)
  naturality : {x y : C.Obj} → (f : C.Hom x y) →
    D.comp (G.map f) (app x) = D.comp (app y) (F.map f)

/-- Natural isomorphism between parallel functors. -/
structure NatIso {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}}
    (F G : CatFunctor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  inv_hom_id : ∀ x, D.comp (inv.app x) (hom.app x) = D.id (F.obj x)
  hom_inv_id : ∀ x, D.comp (hom.app x) (inv.app x) = D.id (G.obj x)

/-- An adjunction `L -| R` given by a natural bijection `Hom_D(L x, y) ≃ Hom_C(x, R y)`. -/
structure Adjunction {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}}
    (L : CatFunctor C D) (R : CatFunctor D C) where
  homEquiv : (x : C.Obj) → (y : D.Obj) → Equiv (D.Hom (L.obj x) y) (C.Hom x (R.obj y))
  naturality_left : {x x' : C.Obj} → {y : D.Obj} → (f : C.Hom x' x) → (g : D.Hom (L.obj x) y) →
    homEquiv x' y (D.comp g (L.map f)) = C.comp (homEquiv x y g) f
  naturality_right : {x : C.Obj} → {y y' : D.Obj} → (g : D.Hom (L.obj x) y) → (h : D.Hom y y') →
    homEquiv x y' (D.comp h g) = C.comp (R.map h) (homEquiv x y g)

/-- A fibered category (pseudofunctor) over a base category `B`, with pullback / extension-of-scalars
functors `u^* : X(K) -> X(L)` along base morphisms `u : K -> L`. -/
structure FiberedCat (B : SmallCat.{u, v}) where
  fiber : B.Obj → SmallCat.{u', v'}
  pullback : {K L : B.Obj} → B.Hom K L → CatFunctor (fiber K) (fiber L)
  pullback_id : (K : B.Obj) → NatIso (pullback (B.id K)) (CatFunctor.id (fiber K))
  pullback_comp : {K L M : B.Obj} → (v : B.Hom L M) → (u : B.Hom K L) →
    NatIso (pullback (B.comp v u)) (CatFunctor.comp (pullback v) (pullback u))

/-- A class of morphisms in `B` (such as finite field extensions) closed under identities and composition. -/
structure MorphClass (B : SmallCat.{u, v}) where
  mem : {K L : B.Obj} → B.Hom K L → Prop
  mem_id : (K : B.Obj) → mem (B.id K)
  mem_comp : {K L M : B.Obj} → {v : B.Hom L M} → {u : B.Hom K L} →
    mem v → mem u → mem (B.comp v u)

/-- Right pushforward (restriction of scalars as right adjoint `u^* -| u_*`) along `F`. -/
def HasRightPushforward {B : SmallCat.{u, v}} (X : FiberedCat.{u, v, u', v'} B)
    (F : MorphClass B) : Prop :=
  ∀ {K L : B.Obj} (u : B.Hom K L), F.mem u →
    ∃ R : CatFunctor (X.fiber L) (X.fiber K), Nonempty (Adjunction (X.pullback u) R)

/-- Left pushforward (bifibration / cocartesian lifts as left adjoint `u_! -| u^*`) along `F`. -/
def HasLeftPushforward {B : SmallCat.{u, v}} (X : FiberedCat.{u, v, u', v'} B)
    (F : MorphClass B) : Prop :=
  ∀ {K L : B.Obj} (u : B.Hom K L), F.mem u →
    ∃ Lf : CatFunctor (X.fiber L) (X.fiber K), Nonempty (Adjunction Lf (X.pullback u))

/-- Zero object predicate in a category `C`. -/
def IsZeroObj (C : SmallCat.{u, v}) (z : C.Obj) : Prop :=
  (∀ x : C.Obj, ∃ f : C.Hom x z, ∀ g : C.Hom x z, g = f) ∧
  (∀ x : C.Obj, ∃ f : C.Hom z x, ∀ g : C.Hom z x, g = f)

/-- A category has a zero object. -/
def HasZeroObj (C : SmallCat.{u, v}) : Prop :=
  ∃ z : C.Obj, IsZeroObj C z

/-- A binary product cone `(p, fst, snd)` for `x, y` in `C`. -/
def IsBinaryProduct (C : SmallCat.{u, v}) (x y p : C.Obj)
    (fst : C.Hom p x) (snd : C.Hom p y) : Prop :=
  ∀ (w : C.Obj) (f : C.Hom w x) (g : C.Hom w y),
    ∃ u : C.Hom w p,
      C.comp fst u = f ∧ C.comp snd u = g ∧
      ∀ u' : C.Hom w p, C.comp fst u' = f → C.comp snd u' = g → u' = u

/-- A category has all binary products. -/
def HasBinaryProducts (C : SmallCat.{u, v}) : Prop :=
  ∀ x y : C.Obj, ∃ (p : C.Obj) (fst : C.Hom p x) (snd : C.Hom p y),
    IsBinaryProduct C x y p fst snd

/-- A morphism factors through a zero object `z`. -/
def IsZeroMorph (C : SmallCat.{u, v}) (z : C.Obj) {x y : C.Obj} (f : C.Hom x y) : Prop :=
  ∃ (a : C.Hom x z) (b : C.Hom z y), f = C.comp b a

/-- Kernel universal property for a morphism `f : x -> y` relative to a zero object `z`. -/
def IsKernel (C : SmallCat.{u, v}) (z : C.Obj) {x y : C.Obj} (f : C.Hom x y)
    (k : C.Obj) (ι : C.Hom k x) : Prop :=
  IsZeroMorph C z (C.comp f ι) ∧
  ∀ (w : C.Obj) (h : C.Hom w x), IsZeroMorph C z (C.comp f h) →
    ∃ u : C.Hom w k, C.comp ι u = h ∧ ∀ u' : C.Hom w k, C.comp ι u' = h → u' = u

/-- Cokernel universal property for a morphism `f : x -> y` relative to a zero object `z`. -/
def IsCokernel (C : SmallCat.{u, v}) (z : C.Obj) {x y : C.Obj} (f : C.Hom x y)
    (q : C.Obj) (π : C.Hom y q) : Prop :=
  IsZeroMorph C z (C.comp π f) ∧
  ∀ (w : C.Obj) (h : C.Hom y w), IsZeroMorph C z (C.comp h f) →
    ∃ u : C.Hom q w, C.comp u π = h ∧ ∀ u' : C.Hom q w, C.comp u' π = h → u' = u

/-- A category has kernels and cokernels (together with a zero object and binary products). -/
def HasExactZeroLimits (C : SmallCat.{u, v}) : Prop :=
  ∃ z : C.Obj, IsZeroObj C z ∧
    HasBinaryProducts C ∧
    (∀ {x y : C.Obj} (f : C.Hom x y), ∃ (k : C.Obj) (ι : C.Hom k x), IsKernel C z f k ι) ∧
    (∀ {x y : C.Obj} (f : C.Hom x y), ∃ (q : C.Obj) (π : C.Hom y q), IsCokernel C z f q π)

/-- A functor preserves zero objects. -/
def PreservesZeroObj {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}}
    (F : CatFunctor C D) : Prop :=
  ∀ z : C.Obj, IsZeroObj C z → IsZeroObj D (F.obj z)

/-- A functor preserves binary products. -/
def PreservesBinaryProducts {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}}
    (F : CatFunctor C D) : Prop :=
  ∀ (x y p : C.Obj) (fst : C.Hom p x) (snd : C.Hom p y),
    IsBinaryProduct C x y p fst snd →
    IsBinaryProduct D (F.obj x) (F.obj y) (F.obj p) (F.map fst) (F.map snd)

/-- A functor preserves kernels relative to zero objects `zC`, `zD`. -/
def PreservesKernels {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}}
    (F : CatFunctor C D) : Prop :=
  ∀ (zC : C.Obj) (zD : D.Obj), IsZeroObj C zC → IsZeroObj D zD →
    ∀ {x y : C.Obj} (f : C.Hom x y) (k : C.Obj) (ι : C.Hom k x),
      IsKernel C zC f k ι → IsKernel D zD (F.map f) (F.obj k) (F.map ι)

/-- Complete axiomatization and obstruction theorem for restriction of scalars in fibered
categories (mo-282187). -/
theorem main :
    -- 1. Canonical uniqueness of right pushforward up to natural isomorphism
    (∀ (B : SmallCat.{u, v}) (X : FiberedCat.{u, v, u', v'} B)
       {K L : B.Obj} (u : B.Hom K L)
       (R₁ R₂ : CatFunctor (X.fiber L) (X.fiber K)),
      Nonempty (Adjunction (X.pullback u) R₁) →
      Nonempty (Adjunction (X.pullback u) R₂) →
      Nonempty (NatIso R₁ R₂)) ∧
    -- 2. Pseudofunctoriality of right pushforward along finite morphisms
    (∀ (B : SmallCat.{u, v}) (X : FiberedCat.{u, v, u', v'} B) (F : MorphClass B),
      HasRightPushforward X F →
      (∀ (K : B.Obj) (R_id : CatFunctor (X.fiber K) (X.fiber K)),
        Nonempty (Adjunction (X.pullback (B.id K)) R_id) →
        Nonempty (NatIso R_id (CatFunctor.id (X.fiber K)))) ∧
      (∀ {K L M : B.Obj} (v : B.Hom L M) (u : B.Hom K L)
         (R_u : CatFunctor (X.fiber L) (X.fiber K))
         (R_v : CatFunctor (X.fiber M) (X.fiber L))
         (R_vu : CatFunctor (X.fiber M) (X.fiber K)),
        Nonempty (Adjunction (X.pullback u) R_u) →
        Nonempty (Adjunction (X.pullback v) R_v) →
        Nonempty (Adjunction (X.pullback (B.comp v u)) R_vu) →
        Nonempty (NatIso R_vu (CatFunctor.comp R_u R_v)))) ∧
    -- 3. Any right pushforward automatically preserves zero objects (when C has a zero object) and binary products
    (∀ (C : SmallCat.{u, v}) (D : SmallCat.{u', v'})
       (L : CatFunctor C D) (R : CatFunctor D C),
      Nonempty (Adjunction L R) →
      (HasZeroObj C → PreservesZeroObj R) ∧ PreservesBinaryProducts R) ∧
    -- 4. Positive witness: modules over a degree-2 extension admit both right and left pushforward
    (∃ (B : SmallCat.{0, 0}) (F : MorphClass B) (X : FiberedCat.{0, 0, 1, 0} B),
      (∃ (K L : B.Obj) (u : B.Hom K L), K ≠ L ∧ F.mem u) ∧
      (∀ b : B.Obj, HasExactZeroLimits (X.fiber b)) ∧
      HasRightPushforward X F ∧ HasLeftPushforward X F) ∧
    -- 5. Counterexample 1 (prompt's fixed-rank modules): fails right pushforward
    (∃ (B : SmallCat.{0, 0}) (F : MorphClass B) (X : FiberedCat.{0, 0, 0, 0} B),
      (∃ (K L : B.Obj) (u : B.Hom K L), K ≠ L ∧ F.mem u) ∧
      ¬ HasRightPushforward X F) ∧
    -- 6. Counterexample 2: even exact zero-limit / abelian fibers and exact pullbacks do NOT imply pushforward
    (∃ (B : SmallCat.{0, 0}) (F : MorphClass B) (X : FiberedCat.{0, 0, 1, 0} B),
      (∃ (K L : B.Obj) (u : B.Hom K L), K ≠ L ∧ F.mem u) ∧
      (∀ b : B.Obj, HasExactZeroLimits (X.fiber b)) ∧
      (∀ {K L : B.Obj} (u : B.Hom K L),
        PreservesZeroObj (X.pullback u) ∧
        PreservesBinaryProducts (X.pullback u) ∧
        PreservesKernels (X.pullback u)) ∧
      ¬ HasRightPushforward X F ∧ ¬ HasLeftPushforward X F) := by
  sorry

end OMA.S_mo_282187
