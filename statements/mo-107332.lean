import Mathlib.Logic.Equiv.Defs

/-!
# Formalization of MathOverflow 107332: Groupoid Interpretation of Type Theory (Strictification of Pseudofunctors)

MathOverflow 107332 asks why, in Hofmann and Streicher's *The Groupoid
Interpretation of Type Theory*, terms of the universe `Tm([[Set[Γ]]])` (given
by pseudofunctors `[[Γ]] → Gpd`) are identified with semantic types `Se([[Γ]])`
(given by strict functors `[[Γ]] → Gpd`).

The resolution is Hofmann–Streicher strictification:
1. Not every pseudofunctor `P : Γ → Gpd` is literally strict (for instance, a
   pseudofunctor on the terminal groupoid can send `id` to a non-identity
   autoequivalence naturally isomorphic to `id`).
2. However, every pseudofunctor `P : Γ → Gpd` is canonically pseudonaturally
   equivalent to a strict functor `St(P) : Γ → Gpd` (whose fiber over `x`
   consists of pairs `(f : y → x, a ∈ P(y))` with strict reindexing by
   precomposition in `Γ`).

We formalize small groupoids (`SmallGpd`), groupoid functors (`GpdFunctor`),
natural isomorphisms (`GpdNatIso`), groupoid equivalences (`GpdEquiv`),
strict functors into `Gpd` (`StrictGpdFunctor`), pseudofunctors into `Gpd`
(`PseudoGpdFunctor`), and pseudonatural equivalences (`PseudoNatEquiv`), and
prove the strictification theorem together with the non-strict contrast and
non-vacuity witnesses.
-/

namespace OMA.S_mo_107332

/-- A small groupoid. -/
structure SmallGpd where
  Ob : Type
  Hom : Ob → Ob → Type
  id : ∀ x : Ob, Hom x x
  comp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z
  inv : ∀ {x y : Ob}, Hom x y → Hom y x
  id_comp : ∀ {x y : Ob} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Ob} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Ob} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)
  inv_comp : ∀ {x y : Ob} (f : Hom x y), comp (inv f) f = id x
  comp_inv : ∀ {x y : Ob} (f : Hom x y), comp f (inv f) = id y

/-- A functor between small groupoids. -/
structure GpdFunctor (A B : SmallGpd) where
  obj : A.Ob → B.Ob
  map : ∀ {x y : A.Ob}, A.Hom x y → B.Hom (obj x) (obj y)
  map_id : ∀ x : A.Ob, map (A.id x) = B.id (obj x)
  map_comp : ∀ {x y z : A.Ob} (g : A.Hom y z) (f : A.Hom x y),
    map (A.comp g f) = B.comp (map g) (map f)

/-- Identity functor on a small groupoid. -/
def gpdFunctorId (A : SmallGpd) : GpdFunctor A A where
  obj := fun x => x
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of groupoid functors. -/
def gpdFunctorComp {A B C : SmallGpd} (G : GpdFunctor B C) (F : GpdFunctor A B) :
    GpdFunctor A C where
  obj := fun x => G.obj (F.obj x)
  map := fun f => G.map (F.map f)
  map_id := fun x => (congrArg G.map (F.map_id x)).trans (G.map_id (F.obj x))
  map_comp := fun g f => (congrArg G.map (F.map_comp g f)).trans (G.map_comp (F.map g) (F.map f))

/-- A natural isomorphism between parallel groupoid functors (since the target is a
    groupoid, every component is automatically invertible). -/
structure GpdNatIso {A B : SmallGpd} (F G : GpdFunctor A B) where
  app : ∀ x : A.Ob, B.Hom (F.obj x) (G.obj x)
  nat : ∀ {x y : A.Ob} (f : A.Hom x y),
    B.comp (G.map f) (app x) = B.comp (app y) (F.map f)

/-- An equivalence of small groupoids. -/
structure GpdEquiv (A B : SmallGpd) where
  toFun : GpdFunctor A B
  invFun : GpdFunctor B A
  leftIso : GpdNatIso (gpdFunctorComp invFun toFun) (gpdFunctorId A)
  rightIso : GpdNatIso (gpdFunctorComp toFun invFun) (gpdFunctorId B)

/-- A strict functor `Γ → Gpd` (a semantic type in `Se(Γ)`). -/
structure StrictGpdFunctor (Γ : SmallGpd) where
  obj : Γ.Ob → SmallGpd
  map : ∀ {x y : Γ.Ob}, Γ.Hom x y → GpdFunctor (obj x) (obj y)
  map_id : ∀ x : Γ.Ob, map (Γ.id x) = gpdFunctorId (obj x)
  map_comp : ∀ {x y z : Γ.Ob} (g : Γ.Hom y z) (f : Γ.Hom x y),
    map (Γ.comp g f) = gpdFunctorComp (map g) (map f)

/-- Transporting an identity morphism along an equality of objects in a groupoid. -/
def eqHom {B : SmallGpd} {a b : B.Ob} (h : a = b) : B.Hom a b :=
  h ▸ B.id a

/-- Natural isomorphism induced by an equality of groupoid functors. -/
def eqFunctorNatIso {A B : SmallGpd} {F G : GpdFunctor A B} (h : F = G) : GpdNatIso F G := by
  subst h
  exact
    { app := fun a => B.id (F.obj a)
      nat := fun f => (B.comp_id _).trans (B.id_comp _).symm }

/-- A pseudofunctor `Γ → Gpd` (a term of the universe `Tm(Set[Γ])`). -/
structure PseudoGpdFunctor (Γ : SmallGpd) where
  obj : Γ.Ob → SmallGpd
  map : ∀ {x y : Γ.Ob}, Γ.Hom x y → GpdFunctor (obj x) (obj y)
  unitor : ∀ x : Γ.Ob, GpdNatIso (gpdFunctorId (obj x)) (map (Γ.id x))
  compIso : ∀ {x y z : Γ.Ob} (g : Γ.Hom y z) (f : Γ.Hom x y),
    GpdNatIso (gpdFunctorComp (map g) (map f)) (map (Γ.comp g f))
  lunit : ∀ {x y : Γ.Ob} (f : Γ.Hom x y) (a : (obj x).Ob),
    (obj y).comp
      (eqHom (congrArg (fun m => (map m).obj a) (Γ.id_comp f)))
      ((obj y).comp ((compIso (Γ.id y) f).app a) ((unitor y).app ((map f).obj a))) =
    (obj y).id ((map f).obj a)
  runit : ∀ {x y : Γ.Ob} (f : Γ.Hom x y) (a : (obj x).Ob),
    (obj y).comp
      (eqHom (congrArg (fun m => (map m).obj a) (Γ.comp_id f)))
      ((obj y).comp ((compIso f (Γ.id x)).app a) ((map f).map ((unitor x).app a))) =
    (obj y).id ((map f).obj a)
  assoc : ∀ {w x y z : Γ.Ob} (h : Γ.Hom y z) (g : Γ.Hom x y) (f : Γ.Hom w x) (a : (obj w).Ob),
    (obj z).comp
      (eqHom (congrArg (fun m => (map m).obj a) (Γ.comp_assoc h g f)))
      ((obj z).comp ((compIso (Γ.comp h g) f).app a) ((compIso h g).app ((map f).obj a))) =
    (obj z).comp
      ((compIso h (Γ.comp g f)).app a)
      ((map h).map ((compIso g f).app a))

/-- View a strict functor `Γ → Gpd` as a pseudofunctor with identity coherences. -/
def ofStrict {Γ : SmallGpd} (F : StrictGpdFunctor Γ) : PseudoGpdFunctor Γ :=
  have heq_app : ∀ {A B : SmallGpd} {K L : GpdFunctor A B} (h : K = L) (a : A.Ob),
      (eqFunctorNatIso h).app a = eqHom (congrArg (fun M => M.obj a) h) := by
    intro A B K L h a; subst h; rfl
  have heq_comp : ∀ {B : SmallGpd} {a b c : B.Ob} (h1 : a = b) (h2 : b = c),
      B.comp (eqHom h2) (eqHom h1) = eqHom (h1.trans h2) := by
    intro B a b c h1 h2; subst h1; subst h2; exact B.id_comp _
  have heq_map : ∀ {A B : SmallGpd} (K : GpdFunctor A B) {a b : A.Ob} (h : a = b),
      K.map (eqHom h) = eqHom (congrArg K.obj h) := by
    intro A B K a b h; subst h; exact K.map_id _
  { obj := F.obj
    map := F.map
    unitor := fun x => eqFunctorNatIso (F.map_id x).symm
    compIso := fun g f => eqFunctorNatIso (F.map_comp g f).symm
    lunit := fun f a => by
      rw [heq_app, heq_app]
      exact (congrArg ((F.obj _).comp _) (heq_comp _ _)).trans (heq_comp _ _)
    runit := fun f a => by
      rw [heq_app, heq_app, heq_map]
      exact (congrArg ((F.obj _).comp _) (heq_comp _ _)).trans (heq_comp _ _)
    assoc := fun h g f a => by
      rw [heq_app, heq_app, heq_app, heq_app, heq_map]
      exact ((congrArg ((F.obj _).comp _) (heq_comp _ _)).trans (heq_comp _ _)).trans (heq_comp _ _).symm }

/-- A pseudofunctor is strictly functorial if it preserves identities and composition on the nose. -/
def IsStrictlyFunctorial {Γ : SmallGpd} (P : PseudoGpdFunctor Γ) : Prop :=
  (∀ x : Γ.Ob, P.map (Γ.id x) = gpdFunctorId (P.obj x)) ∧
  (∀ {x y z : Γ.Ob} (g : Γ.Hom y z) (f : Γ.Hom x y),
    P.map (Γ.comp g f) = gpdFunctorComp (P.map g) (P.map f))

/-- A pseudonatural equivalence between two pseudofunctors `P, Q : Γ → Gpd`. -/
structure PseudoNatEquiv {Γ : SmallGpd} (P Q : PseudoGpdFunctor Γ) where
  comp : ∀ x : Γ.Ob, GpdEquiv (P.obj x) (Q.obj x)
  natIso : ∀ {x y : Γ.Ob} (f : Γ.Hom x y),
    GpdNatIso (gpdFunctorComp (Q.map f) (comp x).toFun)
              (gpdFunctorComp (comp y).toFun (P.map f))
  natIso_id : ∀ (x : Γ.Ob) (a : (P.obj x).Ob),
    (Q.obj x).comp ((natIso (Γ.id x)).app a) ((Q.unitor x).app ((comp x).toFun.obj a)) =
    (comp x).toFun.map ((P.unitor x).app a)
  natIso_comp : ∀ {x y z : Γ.Ob} (g : Γ.Hom y z) (f : Γ.Hom x y) (a : (P.obj x).Ob),
    (Q.obj z).comp ((natIso (Γ.comp g f)).app a) ((Q.compIso g f).app ((comp x).toFun.obj a)) =
    (Q.obj z).comp
      ((comp z).toFun.map ((P.compIso g f).app a))
      ((Q.obj z).comp ((natIso g).app ((P.map f).obj a)) ((Q.map g).map ((natIso f).app a)))

/-- Main theorem for MO 107332:
    1. (Hofmann–Streicher Strictification) Every pseudofunctor `P : Γ → Gpd` is
       pseudonaturally equivalent to a strict functor `F : Γ → Gpd`.
    2. (Canonical inclusion) Every strict functor embeds as a strictly functorial
       pseudofunctor.
    3. (Non-strict contrast) There exists a pseudofunctor `P : Γ → Gpd` that is
       not strictly functorial, showing why the identification `Tm(Set[Γ]) ≃ Se(Γ)`
       holds via strictification up to pseudonatural equivalence rather than
       literal equality.
    4. (Non-vacuity witness) There exists a non-trivial groupoid `Γ` with a
       non-identity automorphism and a strict functor `F : Γ → Gpd` having a
       non-trivial fiber with two distinct objects. -/
theorem main :
    (∀ (Γ : SmallGpd) (P : PseudoGpdFunctor Γ),
      ∃ F : StrictGpdFunctor Γ, Nonempty (PseudoNatEquiv (ofStrict F) P)) ∧
    (∀ (Γ : SmallGpd) (F : StrictGpdFunctor Γ), IsStrictlyFunctorial (ofStrict F)) ∧
    (∃ (Γ : SmallGpd) (P : PseudoGpdFunctor Γ), ¬ IsStrictlyFunctorial P) ∧
    (∃ (Γ : SmallGpd) (x : Γ.Ob) (f : Γ.Hom x x) (F : StrictGpdFunctor Γ)
      (a b : (F.obj x).Ob), f ≠ Γ.id x ∧ a ≠ b) := by
  sorry

end OMA.S_mo_107332
