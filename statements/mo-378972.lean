import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 378972: Bipullback of Lax Functors (Category of Elements & Icons)

Formalization of the strict 2-pullback / bipullback of an identity-lax functor
$N^\sharp : F \to \mathsf{Span}$ (constant on objects with fixed set $S$, strict on
composition, and lax on identities via a possibly non-invertible unitor) along the
forgetful functor $U : \mathsf{Span}_* \to \mathsf{Span}$ in the 2-category of bicategories,
lax functors, and icons (Lack 2010):

1. **Category of Elements $\int N^\sharp$ & Strict Pullback Cone**:
   Given a small category $F$, a set $S$, and an identity-lax functor $N^\sharp : F \to \mathsf{Span}(S)$,
   the category of elements $\int N^\sharp$ (objects $(a, x \in S)$, morphisms $(f, e)$ with
   $e \in E_f$ and $\mathrm{src}(e) = x, \mathrm{tgt}(e) = y$) forms a genuine category with a
   strictly commuting cone $(\pi_F : \int N^\sharp \to F,\; \pi_* : \int N^\sharp \to \mathsf{Span}_*)$.

2. **1-Dimensional & 2-Dimensional (Icon) Universal Property**:
   - *(1-dim UP)* Every strictly commuting cone $(R : C \to F,\; L : C \to \mathsf{Span}_*)$
     from a category $C$ induces a **unique strict functor** $G : C \to \int N^\sharp$ factoring
     the cone.
   - *(2-dim Icon UP)* For any two cones $(R, L)$ and $(R', L')$ agreeing on objects, every
     compatible pair of icons $(\rho : R \Rightarrow R',\; \lambda : L \Rightarrow L')$ induces
     a **unique icon** $\langle \lambda, \rho \rangle : G \Rightarrow G'$ projecting to $\rho$ and $\lambda$.

3. **Uniqueness up to Strict Isomorphism ($F_B \cong \int N^\sharp$)**:
   Any category $F_B$ equipped with a strictly commuting cone $(H : F_B \to F,\; K : F_B \to \mathsf{Span}_*)$
   satisfying the same 1-dimensional universal property is **strictly isomorphic** as a category
   to $\int N^\sharp$ via mutually inverse strict functors commuting with the cones.

4. **Concrete Non-Degenerate Positive & Negative Witnesses**:
   - *(Positive)* A concrete identity-lax functor $N^\sharp$ with a **strictly non-invertible unitor**
     ($\mathrm{un}_a$ is not surjective), where $\int N^\sharp$ is a valid category and satisfies
     the universal property.
   - *(Negative)* A pre-cone that preserves source, target, and composition on morphisms but fails
     to respect the unitor on identities admits **no** strict functor $G : C \to \int N^\sharp$
     factoring it.
-/

namespace OMA.S_mo_378972

/-- Minimal small category structure. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom b c → Hom a b → Hom a c
  id_comp : ∀ {a b} (f : Hom a b), comp (id b) f = f
  comp_id : ∀ {a b} (f : Hom a b), comp f (id a) = f
  assoc : ∀ {a b c d} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp (comp h g) f = comp h (comp g f)

/-- Strict functor between small categories. -/
structure StrictFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : {a b : C.Obj} → C.Hom a b → D.Hom (obj a) (obj b)
  map_id : ∀ a, map (C.id a) = D.id (obj a)
  map_comp : ∀ {a b c} (g : C.Hom b c) (f : C.Hom a b),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Equality of strict functors (extensional on objects and morphisms). -/
def StrictFunctorEq {C D : SmallCat} (F G : StrictFunctor C D) : Prop :=
  F.obj = G.obj ∧ ∀ {a b : C.Obj} (f : C.Hom a b), HEq (F.map f) (G.map f)

/-- Strict composition of strict functors. -/
def StrictFunctor.comp {C D E : SmallCat} (G : StrictFunctor D E) (F : StrictFunctor C D) :
    StrictFunctor C E where
  obj a := G.obj (F.obj a)
  map f := G.map (F.map f)
  map_id a := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- Identity strict functor. -/
def StrictFunctor.id (C : SmallCat) : StrictFunctor C C where
  obj a := a
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Strict isomorphism of small categories: mutually inverse strict functors. -/
structure CatIso (C D : SmallCat) where
  toFun : StrictFunctor C D
  invFun : StrictFunctor D C
  left_inv : StrictFunctorEq (StrictFunctor.comp invFun toFun) (StrictFunctor.id C)
  right_inv : StrictFunctorEq (StrictFunctor.comp toFun invFun) (StrictFunctor.id D)

/-- An identity-lax functor $N^\sharp : F \to \mathsf{Span}$ constant on objects (value `S`),
    strict on composition, and lax on identities via a (possibly non-invertible) unitor `un`. -/
structure IdLaxSpanFunctor (F : SmallCat) (S : Type) where
  summit : {a b : F.Obj} → F.Hom a b → Type
  src : {a b : F.Obj} → {f : F.Hom a b} → summit f → S
  tgt : {a b : F.Obj} → {f : F.Hom a b} → summit f → S
  un : (a : F.Obj) → S → summit (F.id a)
  un_src : ∀ a x, src (un a x) = x
  un_tgt : ∀ a x, tgt (un a x) = x
  mcomp : {a b c : F.Obj} → {f : F.Hom a b} → {g : F.Hom b c} →
    (e1 : summit f) → (e2 : summit g) → tgt e1 = src e2 → summit (F.comp g f)
  mcomp_src : ∀ {a b c : F.Obj} {f : F.Hom a b} {g : F.Hom b c}
    (e1 : summit f) (e2 : summit g) (h : tgt e1 = src e2),
    src (mcomp e1 e2 h) = src e1
  mcomp_tgt : ∀ {a b c : F.Obj} {f : F.Hom a b} {g : F.Hom b c}
    (e1 : summit f) (e2 : summit g) (h : tgt e1 = src e2),
    tgt (mcomp e1 e2 h) = tgt e2
  mcomp_un_left : ∀ {a b : F.Obj} {f : F.Hom a b} (e : summit f),
    HEq (mcomp (un a (src e)) e (un_tgt a (src e))) e
  mcomp_un_right : ∀ {a b : F.Obj} {f : F.Hom a b} (e : summit f),
    HEq (mcomp e (un b (tgt e)) (un_src b (tgt e)).symm) e
  mcomp_assoc : ∀ {a b c d : F.Obj} {f : F.Hom a b} {g : F.Hom b c} {h : F.Hom c d}
    (e1 : summit f) (e2 : summit g) (e3 : summit h)
    (h12 : tgt e1 = src e2) (h23 : tgt e2 = src e3),
    HEq (mcomp (mcomp e1 e2 h12) e3 (by rw [mcomp_tgt]; exact h23))
        (mcomp e1 (mcomp e2 e3 h23) (by rw [mcomp_src]; exact h12))

/-- Morphism in the category of elements $\int N^\sharp$. -/
structure ElHom {F : SmallCat} {S : Type} (N : IdLaxSpanFunctor F S)
    (p q : F.Obj × S) where
  mor : F.Hom p.1 q.1
  elem : N.summit mor
  src_eq : N.src elem = p.2
  tgt_eq : N.tgt elem = q.2

/-- The category of elements $\int N^\sharp$. -/
def catOfElements {F : SmallCat} {S : Type} (N : IdLaxSpanFunctor F S) : SmallCat where
  Obj := F.Obj × S
  Hom := ElHom N
  id p := ⟨F.id p.1, N.un p.1 p.2, N.un_src p.1 p.2, N.un_tgt p.1 p.2⟩
  comp g f :=
    ⟨F.comp g.mor f.mor,
     N.mcomp f.elem g.elem (f.tgt_eq.trans g.src_eq.symm),
     (N.mcomp_src _ _ _).trans f.src_eq,
     (N.mcomp_tgt _ _ _).trans g.tgt_eq⟩
  id_comp := by
    intro p q f
    have hExt : ∀ {u v : ElHom N p q}, u.mor = v.mor → HEq u.elem v.elem → u = v := by
      intro u v hm he; cases u; cases v; dsimp only at hm he; subst hm; cases he; rfl
    apply hExt (F.id_comp f.mor)
    have aux : ∀ (x : S) (hx : N.tgt f.elem = x) (h : N.tgt f.elem = N.src (N.un q.1 x)),
        HEq (N.mcomp f.elem (N.un q.1 x) h) f.elem := by
      intro x hx; subst hx; intro _; exact N.mcomp_un_right f.elem
    exact aux q.2 f.tgt_eq _
  comp_id := by
    intro p q f
    have hExt : ∀ {u v : ElHom N p q}, u.mor = v.mor → HEq u.elem v.elem → u = v := by
      intro u v hm he; cases u; cases v; dsimp only at hm he; subst hm; cases he; rfl
    apply hExt (F.comp_id f.mor)
    have aux : ∀ (x : S) (hx : N.src f.elem = x) (h : N.tgt (N.un p.1 x) = N.src f.elem),
        HEq (N.mcomp (N.un p.1 x) f.elem h) f.elem := by
      intro x hx; subst hx; intro _; exact N.mcomp_un_left f.elem
    exact aux p.2 f.src_eq _
  assoc := by
    intro p q r s h g f
    have hExt : ∀ {u v : ElHom N p s}, u.mor = v.mor → HEq u.elem v.elem → u = v := by
      intro u v hm he; cases u; cases v; dsimp only at hm he; subst hm; cases he; rfl
    apply hExt (F.assoc h.mor g.mor f.mor)
    exact (N.mcomp_assoc f.elem g.elem h.elem
      (f.tgt_eq.trans g.src_eq.symm) (g.tgt_eq.trans h.src_eq.symm)).symm

/-- A strictly commuting cone $(R : C \to F,\; L : C \to \mathsf{Span}_*)$ over
    $(F \xrightarrow{N^\sharp} \mathsf{Span} \xleftarrow{U} \mathsf{Span}_*)$:
    `L` assigns to each object `c` a basepoint `pt c ∈ S` and to each morphism `u : c → c'`
    a basepoint `elem u ∈ N.summit (R.map u)` with matching source/target, preserving
    composition and the unitor on identities. -/
structure StrictPullbackCone {F : SmallCat} {S : Type} (N : IdLaxSpanFunctor F S)
    (C : SmallCat) where
  R : StrictFunctor C F
  pt : C.Obj → S
  elem : {a b : C.Obj} → (u : C.Hom a b) → N.summit (R.map u)
  elem_src : ∀ {a b : C.Obj} (u : C.Hom a b), N.src (elem u) = pt a
  elem_tgt : ∀ {a b : C.Obj} (u : C.Hom a b), N.tgt (elem u) = pt b
  elem_id : ∀ a, HEq (elem (C.id a)) (N.un (R.obj a) (pt a))
  elem_comp : ∀ {a b c : C.Obj} (v : C.Hom b c) (u : C.Hom a b),
    HEq (elem (C.comp v u))
        (N.mcomp (elem u) (elem v) ((elem_tgt u).trans (elem_src v).symm))

/-- The canonical projection cone on $\int N^\sharp$. -/
def elCone {F : SmallCat} {S : Type} (N : IdLaxSpanFunctor F S) :
    StrictPullbackCone N (catOfElements N) where
  R :=
    { obj := fun p => p.1
      map := fun f => f.mor
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  pt := fun p => p.2
  elem := fun f => f.elem
  elem_src := fun f => f.src_eq
  elem_tgt := fun f => f.tgt_eq
  elem_id := fun _ => HEq.rfl
  elem_comp := fun _ _ => HEq.rfl

/-- Whiskering a strict pullback cone `K` on `D` along a strict functor `G : C → D`. -/
def StrictPullbackCone.whisker {F : SmallCat} {S : Type} {N : IdLaxSpanFunctor F S}
    {C D : SmallCat} (K : StrictPullbackCone N D) (G : StrictFunctor C D) :
    StrictPullbackCone N C where
  R := StrictFunctor.comp K.R G
  pt a := K.pt (G.obj a)
  elem u := K.elem (G.map u)
  elem_src u := K.elem_src (G.map u)
  elem_tgt u := K.elem_tgt (G.map u)
  elem_id a := by
    dsimp only [StrictFunctor.comp]
    rw [G.map_id]
    exact K.elem_id (G.obj a)
  elem_comp v u := by
    dsimp only [StrictFunctor.comp]
    rw [G.map_comp]
    exact K.elem_comp (G.map v) (G.map u)

/-- Strict equality of two cones over the same base `C`. -/
def ConeEq {F : SmallCat} {S : Type} {N : IdLaxSpanFunctor F S} {C : SmallCat}
    (K1 K2 : StrictPullbackCone N C) : Prop :=
  StrictFunctorEq K1.R K2.R ∧
  K1.pt = K2.pt ∧
  ∀ {a b : C.Obj} (u : C.Hom a b), HEq (K1.elem u) (K2.elem u)

/-- Universal property of a strict pullback cone `K` on `B` over `N`:
    for every category `C` and strictly commuting cone `L` on `C`, there exists a
    unique strict functor `G : C → B` whose whiskering of `K` equals `L`. -/
def IsStrictPullback {F : SmallCat} {S : Type} (N : IdLaxSpanFunctor F S)
    (B : SmallCat) (K : StrictPullbackCone N B) : Prop :=
  ∀ (C : SmallCat) (L : StrictPullbackCone N C),
    ∃ G : StrictFunctor C B,
      ConeEq (K.whisker G) L ∧
      ∀ G' : StrictFunctor C B, ConeEq (K.whisker G') L → StrictFunctorEq G' G

/-- A 2-cell (icon) between two cones `(R, pt, elem)` and `(R', pt', elem')` agreeing on
    objects (`R.obj = R'.obj`, `pt = pt'`): a family of compatible basepoint-preserving
    2-cells on morphisms. -/
structure ConeIcon {F : SmallCat} {S : Type} {N : IdLaxSpanFunctor F S} {C : SmallCat}
    (K1 K2 : StrictPullbackCone N C) where
  obj_eq : K1.R.obj = K2.R.obj
  pt_eq : K1.pt = K2.pt
  mor_eq : ∀ {a b : C.Obj} (u : C.Hom a b), HEq (K1.R.map u) (K2.R.map u)
  elem_eq : ∀ {a b : C.Obj} (u : C.Hom a b), HEq (K1.elem u) (K2.elem u)

/--
Main theorem for MathOverflow 378972 (Bipullback of lax functors):

1. **1-Dimensional Universal Property of $\int N^\sharp$**:
   For every small category $F$, set $S$, and identity-lax functor $N^\sharp : F \to \mathsf{Span}(S)$,
   the canonical cone `elCone N` on `catOfElements N` satisfies `IsStrictPullback N (catOfElements N) (elCone N)`.

2. **2-Dimensional (Icon) Universal Property**:
   For any two cones $K_1, K_2$ on $C$ with induced strict functors $G_1, G_2 : C \to \int N^\sharp$,
   every compatible `ConeIcon K1 K2` induces a unique strict functor equality (icon) `StrictFunctorEq G1 G2`.

3. **Uniqueness up to Strict Isomorphism ($F_B \cong \int N^\sharp$)**:
   If $F_B$ is any category with a cone $K_B$ satisfying `IsStrictPullback N F_B K_B`,
   then there exists a strict isomorphism of categories `CatIso F_B (catOfElements N)`
   intertwining the cones.

4. **Concrete Non-Degenerate Positive & Negative Witnesses**:
   - *(Positive)* There exist a category $F$, set $S$, and identity-lax functor $N^\sharp$
     whose unitor `N.un` is **strictly non-invertible** (not surjective), yet `catOfElements N`
     satisfies `IsStrictPullback`.
   - *(Negative)* For that same $N^\sharp$, there exists a pre-cone `(R, pt, elem)` preserving
     source, target, and composition on morphisms that violates `elem_id` on an identity morphism,
     and **no** strict functor $G : C \to \int N^\sharp$ can factor it.
-/
theorem main :
    (∀ (F : SmallCat) (S : Type) (N : IdLaxSpanFunctor F S),
      IsStrictPullback N (catOfElements N) (elCone N)) ∧
    (∀ (F : SmallCat) (S : Type) (N : IdLaxSpanFunctor F S) (C : SmallCat)
        (K1 K2 : StrictPullbackCone N C) (G1 G2 : StrictFunctor C (catOfElements N)),
      ConeEq ((elCone N).whisker G1) K1 →
      ConeEq ((elCone N).whisker G2) K2 →
      ConeIcon K1 K2 →
      StrictFunctorEq G1 G2) ∧
    (∀ (F : SmallCat) (S : Type) (N : IdLaxSpanFunctor F S)
        (FB : SmallCat) (KB : StrictPullbackCone N FB),
      IsStrictPullback N FB KB →
      ∃ iso : CatIso FB (catOfElements N),
        ConeEq ((elCone N).whisker iso.toFun) KB ∧
        ConeEq (KB.whisker iso.invFun) (elCone N)) ∧
    (∃ (F : SmallCat) (S : Type) (N : IdLaxSpanFunctor F S)
        (a0 : F.Obj) (eExtra : N.summit (F.id a0)),
      (∀ x : S, N.un a0 x ≠ eExtra) ∧
      IsStrictPullback N (catOfElements N) (elCone N) ∧
      (∃ (C : SmallCat) (R : StrictFunctor C F) (pt : C.Obj → S)
          (elem : {a b : C.Obj} → (u : C.Hom a b) → N.summit (R.map u)) (c0 : C.Obj),
        (∀ {a b : C.Obj} (u : C.Hom a b), N.src (elem u) = pt a) ∧
        (∀ {a b : C.Obj} (u : C.Hom a b), N.tgt (elem u) = pt b) ∧
        (∀ {a b c : C.Obj} (v : C.Hom b c) (u : C.Hom a b)
            (h : N.tgt (elem u) = N.src (elem v)),
          HEq (elem (C.comp v u)) (N.mcomp (elem u) (elem v) h)) ∧
        (¬ HEq (elem (C.id c0)) (N.un (R.obj c0) (pt c0))) ∧
        (∀ G : StrictFunctor C (catOfElements N),
          ¬ (G.obj c0 = (R.obj c0, pt c0) ∧
             HEq (G.map (C.id c0)).elem (elem (C.id c0)))))) := by
  sorry

end OMA.S_mo_378972
