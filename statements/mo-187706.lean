import Mathlib.Init

/-!
# Formalization of MathOverflow 187706: Straightening Functor for Right Fibrations

MathOverflow 187706 asks how Lurie's straightening functor `St(X)(s) = Map_M(s, infty)`
(with `M = C[S] coprod_{C[X]} C[X^triangleright]`) turns a right fibration `p : X -> S` into
a strict contravariant functor whose value at `s` is equivalent to the fiber `X_s`, even
though naive edge lifting is non-unique.

We formalize the categorical straightening-unstraightening theory from first principles
(`import Mathlib.Init`, zero `Classical.choice`) in four parts:
1. **Groupoid Fibers**: Every fiber `FiberCat rf.proj s` of a right fibration `rf : RightFib X S`
   is a groupoid.
2. **Strict Straightening Functor & Coreflective Deformation Retract**: For any functor
   `p : CatFunctor X S`, the straightening category `StCat p s` (objects `(x, g : s -> p(x))`,
   modeling cone morphisms `s -> p(x) -> infty`) is strictly contravariantly functorial in `s`
   via precomposition (`stPullback_id`, `stPullback_comp`). Whenever `p` is a right fibration,
   the fiber inclusion `fiberIncl p s : FiberCat p s -> StCat p s` is a left adjoint to a
   Cartesian-lift functor `R : StCat p s -> FiberCat p s` whose unit `Id => R o fiberIncl` is
   a natural isomorphism, inducing a canonical bijection on connected components `Pi0`.
3. **Unstraightening (Category of Elements)**: Every strict presheaf `Phi : Presheaf S`
   unstraightens to a right fibration `unstRightFib Phi : RightFib (UnStCat Phi) S` whose
   fiber and `Pi0(StCat)` at each `s` are in canonical bijection with `Phi.obj s`.
4. **Non-Unique Lifting & Necessity of Right Fibration**:
   - There exists a non-discrete right fibration (fiber `B(Z/2)` over the walking arrow)
     admitting two distinct Cartesian lifts of the same base arrow, showing naive transport
     is non-unique while straightening remains strictly functorial.
   - There exists a non-fibration functor `p : X -> S` with empty fiber `FiberObj p s` but
     non-empty straightening `StObj p s`, showing the right-fibration hypothesis is essential.
-/

namespace OMA.S_mo_187706

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom y z → Hom x y → Hom x z
  id_comp : {x y : Obj} → (f : Hom x y) → comp (id y) f = f
  comp_id : {x y : Obj} → (f : Hom x y) → comp f (id x) = f
  comp_assoc : {w x y z : Obj} → (h : Hom y z) → (g : Hom x y) → (f : Hom w x) →
    comp (comp h g) f = comp h (comp g f)

/-- Transport an equality of objects to a canonical isomorphism in a category. -/
def eqToHom (C : SmallCat) {a b : C.Obj} (h : a = b) : C.Hom a b :=
  h ▸ C.id a

/-- A functor between small categories. -/
structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : {x y : C.Obj} → C.Hom x y → D.Hom (obj x) (obj y)
  map_id : (x : C.Obj) → map (C.id x) = D.id (obj x)
  map_comp : {x y z : C.Obj} → (g : C.Hom y z) → (f : C.Hom x y) →
    map (C.comp g f) = D.comp (map g) (map f)

/-- The identity functor on a small category. -/
def idFunctor (C : SmallCat) : CatFunctor C C where
  obj := fun x => x
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors `G ∘ F`. -/
def compFunctor {C D E : SmallCat} (G : CatFunctor D E) (F : CatFunctor C D) : CatFunctor C E where
  obj := fun x => G.obj (F.obj x)
  map := fun f => G.map (F.map f)
  map_id := fun x => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

/-- A natural transformation between parallel functors. -/
structure NatTrans {C D : SmallCat} (F G : CatFunctor C D) where
  app : (x : C.Obj) → D.Hom (F.obj x) (G.obj x)
  nat : {x y : C.Obj} → (f : C.Hom x y) →
    D.comp (G.map f) (app x) = D.comp (app y) (F.map f)

/-- A natural isomorphism between parallel functors. -/
structure NatIso {C D : SmallCat} (F G : CatFunctor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  hom_inv : (x : C.Obj) → D.comp (hom.app x) (inv.app x) = D.id (G.obj x)
  inv_hom : (x : C.Obj) → D.comp (inv.app x) (hom.app x) = D.id (F.obj x)

/-- An adjunction `L ⊣ R` between functors `L : C -> D` and `R : D -> C`,
given by unit `η : Id_C => R ∘ L` and counit `ε : L ∘ R => Id_D` satisfying the triangle identities. -/
structure CatAdjunction {C D : SmallCat} (L : CatFunctor C D) (R : CatFunctor D C) where
  unit : NatTrans (idFunctor C) (compFunctor R L)
  counit : NatTrans (compFunctor L R) (idFunctor D)
  left_triangle : (x : C.Obj) →
    D.comp (counit.app (L.obj x)) (L.map (unit.app x)) = D.id (L.obj x)
  right_triangle : (y : D.Obj) →
    C.comp (R.map (counit.app y)) (unit.app (R.obj y)) = C.id (R.obj y)

/-- A category is a groupoid if every morphism is invertible. -/
def IsGroupoid (C : SmallCat) : Prop :=
  ∀ {x y : C.Obj} (f : C.Hom x y),
    ∃ g : C.Hom y x, C.comp g f = C.id x ∧ C.comp f g = C.id y

/-- Connected components `Pi0 C` of a small category, quotienting objects by morphisms. -/
def Pi0Rel (C : SmallCat) (x y : C.Obj) : Prop :=
  Nonempty (C.Hom x y)

/-- The set of connected components of a small category `C`. -/
def Pi0 (C : SmallCat) : Type :=
  Quot (Pi0Rel C)

/-- Action of a functor on connected components `Pi0`. -/
def pi0Map {C D : SmallCat} (F : CatFunctor C D) : Pi0 C → Pi0 D :=
  Quot.lift (fun x => Quot.mk (Pi0Rel D) (F.obj x)) (fun _ _ ⟨f⟩ =>
    Quot.sound ⟨F.map f⟩)

/-- A right fibration (cloven Grothendieck fibration in groupoids) `p : X -> S`:
every arrow `g : s -> p(x)` in `S` admits a lift into `X`, and every morphism in `X` is Cartesian. -/
structure RightFib (X S : SmallCat) where
  proj : CatFunctor X S
  liftObj : (x : X.Obj) → (s : S.Obj) → S.Hom s (proj.obj x) → X.Obj
  liftOver : (x : X.Obj) → (s : S.Obj) → (g : S.Hom s (proj.obj x)) →
    proj.obj (liftObj x s g) = s
  liftHom : (x : X.Obj) → (s : S.Obj) → (g : S.Hom s (proj.obj x)) →
    X.Hom (liftObj x s g) x
  liftMap : (x : X.Obj) → (s : S.Obj) → (g : S.Hom s (proj.obj x)) →
    S.comp (proj.map (liftHom x s g)) (eqToHom S (liftOver x s g).symm) = g
  cartHom : {x y z : X.Obj} → (u : X.Hom y x) → (v : X.Hom z x) →
    (h : S.Hom (proj.obj z) (proj.obj y)) →
    S.comp (proj.map u) h = proj.map v → X.Hom z y
  cartComp : {x y z : X.Obj} → (u : X.Hom y x) → (v : X.Hom z x) →
    (h : S.Hom (proj.obj z) (proj.obj y)) →
    (hc : S.comp (proj.map u) h = proj.map v) →
    X.comp u (cartHom u v h hc) = v
  cartMap : {x y z : X.Obj} → (u : X.Hom y x) → (v : X.Hom z x) →
    (h : S.Hom (proj.obj z) (proj.obj y)) →
    (hc : S.comp (proj.map u) h = proj.map v) →
    proj.map (cartHom u v h hc) = h
  cartUniq : {x y z : X.Obj} → (u : X.Hom y x) → (w₁ w₂ : X.Hom z y) →
    X.comp u w₁ = X.comp u w₂ → proj.map w₁ = proj.map w₂ → w₁ = w₂

/-- Objects of the fiber of `p : X -> S` over `s : S.Obj`. -/
structure FiberObj {X S : SmallCat} (p : CatFunctor X S) (s : S.Obj) where
  obj : X.Obj
  over : p.obj obj = s

/-- Morphisms in the fiber of `p : X -> S` over `s : S.Obj`. -/
structure FiberHom {X S : SmallCat} (p : CatFunctor X S) (s : S.Obj)
    (a b : FiberObj p s) where
  hom : X.Hom a.obj b.obj
  over_eq : p.map hom = eqToHom S (a.over.trans b.over.symm)

/-- The fiber category `FiberCat p s` over `s : S.Obj`. -/
def FiberCat {X S : SmallCat} (p : CatFunctor X S) (s : S.Obj) : SmallCat where
  Obj := FiberObj p s
  Hom := FiberHom p s
  id := fun a => ⟨X.id a.obj, by
    rcases a with ⟨xa, ha⟩
    rw [p.map_id]
    cases ha
    rfl⟩
  comp := fun {a b c} g f => ⟨X.comp g.hom f.hom, by
    rw [p.map_comp, g.over_eq, f.over_eq]
    have hcomp : ∀ {u v w : S.Obj} (h1 : u = v) (h2 : v = w),
        S.comp (eqToHom S h2) (eqToHom S h1) = eqToHom S (h1.trans h2) := by
      intro u v w h1 h2; cases h1; cases h2; exact S.id_comp (S.id u)
    exact hcomp (a.over.trans b.over.symm) (b.over.trans c.over.symm)⟩
  id_comp := fun f => by
    cases f
    simp only [X.id_comp]
  comp_id := fun f => by
    cases f
    simp only [X.comp_id]
  comp_assoc := fun h g f => by
    cases h; cases g; cases f
    simp only [X.comp_assoc]

/-- Objects of the straightening category `StCat p s`, modeling pairs `(x, g : s -> p(x))`
representing cone morphisms `s -> p(x) -> infty` in `S coprod_X X^triangleright`. -/
structure StObj {X S : SmallCat} (p : CatFunctor X S) (s : S.Obj) where
  obj : X.Obj
  mor : S.Hom s (p.obj obj)

/-- Morphisms in the straightening category `StCat p s`. -/
structure StHom {X S : SmallCat} (p : CatFunctor X S) (s : S.Obj)
    (a b : StObj p s) where
  hom : X.Hom a.obj b.obj
  comm : S.comp (p.map hom) a.mor = b.mor

/-- The straightening category `StCat p s` at `s : S.Obj`. -/
def StCat {X S : SmallCat} (p : CatFunctor X S) (s : S.Obj) : SmallCat where
  Obj := StObj p s
  Hom := StHom p s
  id := fun a => ⟨X.id a.obj, by rw [p.map_id, S.id_comp]⟩
  comp := fun g f => ⟨X.comp g.hom f.hom, by
    rw [p.map_comp, S.comp_assoc, f.comm, g.comm]⟩
  id_comp := fun f => by
    cases f
    simp only [X.id_comp]
  comp_id := fun f => by
    cases f
    simp only [X.comp_id]
  comp_assoc := fun h g f => by
    cases h; cases g; cases f
    simp only [X.comp_assoc]

/-- Strict contravariant action of `f : S.Hom s₁ s₂` on `StCat p` by precomposition. -/
def stPullback {X S : SmallCat} (p : CatFunctor X S) {s₁ s₂ : S.Obj}
    (f : S.Hom s₁ s₂) : CatFunctor (StCat p s₂) (StCat p s₁) where
  obj := fun a => ⟨a.obj, S.comp a.mor f⟩
  map := fun u => ⟨u.hom, by rw [← S.comp_assoc, u.comm]⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Canonical inclusion of the fiber `FiberCat p s` into the straightening `StCat p s`. -/
def fiberIncl {X S : SmallCat} (p : CatFunctor X S) (s : S.Obj) :
    CatFunctor (FiberCat p s) (StCat p s) where
  obj := fun a => ⟨a.obj, eqToHom S a.over.symm⟩
  map := fun {a b} u => ⟨u.hom, by
    rw [u.over_eq]
    have hcomp : ∀ {u v w : S.Obj} (h1 : u = v) (h2 : v = w),
        S.comp (eqToHom S h2) (eqToHom S h1) = eqToHom S (h1.trans h2) := by
      intro u v w h1 h2; cases h1; cases h2; exact S.id_comp (S.id u)
    exact hcomp a.over.symm (a.over.trans b.over.symm)⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- A strict contravariant functor (presheaf) `S^op -> Type`. -/
structure Presheaf (S : SmallCat) where
  obj : S.Obj → Type
  map : {s₁ s₂ : S.Obj} → S.Hom s₁ s₂ → obj s₂ → obj s₁
  map_id : (s : S.Obj) → (a : obj s) → map (S.id s) a = a
  map_comp : {s₁ s₂ s₃ : S.Obj} → (g : S.Hom s₂ s₃) → (f : S.Hom s₁ s₂) → (a : obj s₃) →
    map (S.comp g f) a = map f (map g a)

/-- Objects of the unstraightening (category of elements) of a presheaf `Phi`. -/
structure UnStObj {S : SmallCat} (Phi : Presheaf S) where
  base : S.Obj
  elem : Phi.obj base

/-- Morphisms in the unstraightening (category of elements) of a presheaf `Phi`. -/
structure UnStHom {S : SmallCat} (Phi : Presheaf S) (a b : UnStObj Phi) where
  baseHom : S.Hom a.base b.base
  pres : Phi.map baseHom b.elem = a.elem

/-- The unstraightening (category of elements) `UnStCat Phi` of a presheaf `Phi`. -/
def UnStCat {S : SmallCat} (Phi : Presheaf S) : SmallCat where
  Obj := UnStObj Phi
  Hom := UnStHom Phi
  id := fun a => ⟨S.id a.base, Phi.map_id a.base a.elem⟩
  comp := fun g f => ⟨S.comp g.baseHom f.baseHom, by
    rw [Phi.map_comp, g.pres, f.pres]⟩
  id_comp := fun f => by
    cases f
    simp only [S.id_comp]
  comp_id := fun f => by
    cases f
    simp only [S.comp_id]
  comp_assoc := fun h g f => by
    cases h; cases g; cases f
    simp only [S.comp_assoc]

/-- Projection functor `UnStCat Phi -> S`. -/
def unstProj {S : SmallCat} (Phi : Presheaf S) : CatFunctor (UnStCat Phi) S where
  obj := fun a => a.base
  map := fun u => u.baseHom
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Main theorem establishing the straightening-unstraightening theory for right fibrations:
1. Every fiber `FiberCat rf.proj s` of a right fibration is a groupoid.
2. `stPullback p` is strictly contravariantly functorial (`stPullback_id`, `stPullback_comp`),
   and for every right fibration `rf : RightFib X S` and object `s : S.Obj`, `fiberIncl rf.proj s`
   admits a right adjoint `R : StCat rf.proj s -> FiberCat rf.proj s` whose unit is a natural
   isomorphism, inducing mutually inverse bijections on `Pi0`.
3. Every strict presheaf `Phi : Presheaf S` unstraightens to a right fibration over `S`
   whose fiber and `Pi0(StCat)` at each `s` are in canonical bijection with `Phi.obj s`.
4. Non-unique lifting & necessity:
   - There exists a right fibration with two distinct Cartesian lifts of the same base arrow.
   - There exists a functor `p : X -> S` with empty fiber `FiberObj p s` and non-empty
     straightening `StObj p s`. -/
theorem main :
    (∀ (X S : SmallCat) (rf : RightFib X S) (s : S.Obj),
      IsGroupoid (FiberCat rf.proj s)) ∧
    ((∀ (X S : SmallCat) (p : CatFunctor X S) (s : S.Obj),
        stPullback p (S.id s) = idFunctor (StCat p s)) ∧
     (∀ (X S : SmallCat) (p : CatFunctor X S) (s₁ s₂ s₃ : S.Obj)
        (f : S.Hom s₁ s₂) (g : S.Hom s₂ s₃),
        stPullback p (S.comp g f) = compFunctor (stPullback p f) (stPullback p g)) ∧
     (∀ (X S : SmallCat) (rf : RightFib X S) (s : S.Obj),
        ∃ (R : CatFunctor (StCat rf.proj s) (FiberCat rf.proj s)),
          Nonempty (CatAdjunction (fiberIncl rf.proj s) R) ∧
          Nonempty (NatIso (idFunctor (FiberCat rf.proj s))
            (compFunctor R (fiberIncl rf.proj s))) ∧
          (∀ c : Pi0 (FiberCat rf.proj s), pi0Map R (pi0Map (fiberIncl rf.proj s) c) = c) ∧
          (∀ d : Pi0 (StCat rf.proj s), pi0Map (fiberIncl rf.proj s) (pi0Map R d) = d))) ∧
    (∀ (S : SmallCat) (Phi : Presheaf S),
      ∃ rf : RightFib (UnStCat Phi) S,
        rf.proj = unstProj Phi ∧
        ∀ s : S.Obj,
          ∃ (toF : Phi.obj s → FiberObj (unstProj Phi) s)
            (fromF : FiberObj (unstProj Phi) s → Phi.obj s),
            (∀ a, fromF (toF a) = a) ∧ (∀ b, toF (fromF b) = b)) ∧
    ((∃ (X S : SmallCat) (rf : RightFib X S) (x y : X.Obj)
        (s₁ s₂ : S.Obj) (g : S.Hom s₁ s₂) (hx : rf.proj.obj x = s₂) (hy : rf.proj.obj y = s₁)
        (u₁ u₂ : X.Hom y x),
        u₁ ≠ u₂ ∧
        S.comp (eqToHom S hx) (S.comp (rf.proj.map u₁) (eqToHom S hy.symm)) = g ∧
        S.comp (eqToHom S hx) (S.comp (rf.proj.map u₂) (eqToHom S hy.symm)) = g) ∧
     (∃ (X S : SmallCat) (p : CatFunctor X S) (s : S.Obj),
        (FiberObj p s → False) ∧ Nonempty (StObj p s))) := by
  sorry

end OMA.S_mo_187706
