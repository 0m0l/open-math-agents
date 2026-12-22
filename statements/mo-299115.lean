import Mathlib.Logic.Equiv.Defs

/-
Formalization of MathOverflow 299115:
"What good is a cofibration of categories?"
Reference: https://mathoverflow.net/questions/299115

Let V = Gpd be the category of small groupoids with its canonical (folk)
model structure (where all objects are fibrant and cofibrant, fibrations are
isofibrations, trivial fibrations are surjective-on-objects fully faithful
functors, and mapping spaces Map_{[B,Gpd]}(X, Y) are functor groupoids whose
nerves are the simplicial mapping spaces in the projective model structure).

We establish:
(1) Universal right Quillen property: for every functor f : A -> B of small
    categories, restriction f* : [B, Gpd] -> [A, Gpd] preserves projective
    fibrations and projective trivial fibrations.
(2) Negative answer to Question (1): there exists a cofibration of small
    categories f : A -> B in the folk model structure (injective on objects)
    and projective bifibrant diagrams X, Y in [B, Gpd] (with at least two
    distinct morphisms X -> Y) such that the induced restriction functor on
    mapping groupoids Map_{[B,Gpd]}(X, Y) -> Map_{[A,Gpd]}(f* X, f* Y) is NOT
    an isofibration.
(3) Positive characterization for Question (2) (Full Sieve Theorem): for every
    small category B, every decidable full sieve S of B (whose inclusion
    i_S : FullSubcat B S -> B is a folk cofibration), every projective
    cofibrant diagram X in [B, Gpd], and every diagram Y in [B, Gpd], the
    restriction functor Map_{[B,Gpd]}(X, Y) -> Map_{[S,Gpd]}(i_S* X, i_S* Y)
    IS an isofibration.
(4) Non-degenerate positive witness: there exist a small category B, a proper
    non-empty decidable full sieve S of B, and projective bifibrant diagrams
    X, Y in [B, Gpd] with at least two distinct morphisms X -> Y such that
    i_S is a folk cofibration and restriction on mapping groupoids is an
    isofibration.
-/

namespace OMA.S_mo_299115

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom b c → Hom a b → Hom a c
  id_comp : ∀ {a b} (u : Hom a b), comp (id b) u = u
  comp_id : ∀ {a b} (u : Hom a b), comp u (id a) = u
  comp_assoc : ∀ {a b c d} (w : Hom c d) (v : Hom b c) (u : Hom a b),
    comp (comp w v) u = comp w (comp v u)

/-- A functor between small categories. -/
structure CatFunctor (A B : SmallCat) where
  obj : A.Obj → B.Obj
  map : {a b : A.Obj} → A.Hom a b → B.Hom (obj a) (obj b)
  map_id : ∀ a, map (A.id a) = B.id (obj a)
  map_comp : ∀ {a b c} (v : A.Hom b c) (u : A.Hom a b),
    map (A.comp v u) = B.comp (map v) (map u)

/-- Identity functor on a small category. -/
def CatFunctor.id (A : SmallCat) : CatFunctor A A where
  obj := fun a => a
  map := fun u => u
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors between small categories. -/
def CatFunctor.comp {A B C : SmallCat} (G : CatFunctor B C) (F : CatFunctor A B) :
    CatFunctor A C where
  obj := fun a => G.obj (F.obj a)
  map := fun u => G.map (F.map u)
  map_id := fun a => by rw [F.map_id, G.map_id]
  map_comp := fun v u => by rw [F.map_comp, G.map_comp]

/-- A cofibration in the canonical (folk) model structure on Cat is a functor
    that is injective on objects. -/
def IsFolkCofibration {A B : SmallCat} (f : CatFunctor A B) : Prop :=
  ∀ a₁ a₂ : A.Obj, f.obj a₁ = f.obj a₂ → a₁ = a₂

/-- A small groupoid. -/
structure SmallGpd where
  toCat : SmallCat
  inv : {a b : toCat.Obj} → toCat.Hom a b → toCat.Hom b a
  inv_comp : ∀ {a b} (u : toCat.Hom a b), toCat.comp (inv u) u = toCat.id a
  comp_inv : ∀ {a b} (u : toCat.Hom a b), toCat.comp u (inv u) = toCat.id b

/-- A functor between small groupoids. -/
abbrev GpdFunctor (G H : SmallGpd) : Type := CatFunctor G.toCat H.toCat

/-- Transport of a morphism along endpoint equalities. -/
def homCast {C : SmallCat} {a₁ a₂ b₁ b₂ : C.Obj}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (u : C.Hom a₁ b₁) : C.Hom a₂ b₂ :=
  ha ▸ hb ▸ u

/-- A functor of groupoids is an isofibration (fibration in the folk model
    structure on Gpd, equivalently a Kan fibration on nerves) if every
    morphism in the target with domain in the image lifts to the source. -/
def IsIsofibration {G H : SmallGpd} (p : GpdFunctor G H) : Prop :=
  ∀ (x : G.toCat.Obj) (y : H.toCat.Obj) (u : H.toCat.Hom (p.obj x) y),
    ∃ (x' : G.toCat.Obj) (hx : p.obj x' = y) (v : G.toCat.Hom x x'),
      homCast rfl hx (p.map v) = u

/-- A functor of groupoids is a trivial fibration in the folk model structure
    on Gpd iff it is surjective on objects and fully faithful. -/
structure IsTrivFibration {G H : SmallGpd} (p : GpdFunctor G H) : Prop where
  surjObj : ∀ y : H.toCat.Obj, ∃ x : G.toCat.Obj, p.obj x = y
  full : ∀ (x₁ x₂ : G.toCat.Obj) (u : H.toCat.Hom (p.obj x₁) (p.obj x₂)),
    ∃ v : G.toCat.Hom x₁ x₂, p.map v = u
  faithful : ∀ (x₁ x₂ : G.toCat.Obj) (v₁ v₂ : G.toCat.Hom x₁ x₂),
    p.map v₁ = p.map v₂ → v₁ = v₂

/-- A diagram (covariant presheaf) B -> Gpd valued in small groupoids. -/
structure GpdDiagram (B : SmallCat) where
  obj : B.Obj → SmallGpd
  map : {b₁ b₂ : B.Obj} → B.Hom b₁ b₂ → GpdFunctor (obj b₁) (obj b₂)
  map_id : ∀ b, map (B.id b) = CatFunctor.id (obj b).toCat
  map_comp : ∀ {b₁ b₂ b₃} (v : B.Hom b₂ b₃) (u : B.Hom b₁ b₂),
    map (B.comp v u) = CatFunctor.comp (map v) (map u)

/-- A natural transformation between groupoid-valued diagrams on B. -/
structure DiagramNatTrans {B : SmallCat} (X Y : GpdDiagram B) where
  app : (b : B.Obj) → GpdFunctor (X.obj b) (Y.obj b)
  naturality : ∀ {b₁ b₂} (u : B.Hom b₁ b₂),
    CatFunctor.comp (Y.map u) (app b₁) = CatFunctor.comp (app b₂) (X.map u)

/-- Composition of natural transformations between diagrams on B. -/
def DiagramNatTrans.comp {B : SmallCat} {X Y Z : GpdDiagram B}
    (β : DiagramNatTrans Y Z) (α : DiagramNatTrans X Y) : DiagramNatTrans X Z where
  app := fun b => CatFunctor.comp (β.app b) (α.app b)
  naturality := fun {b₁ b₂} u => by
    calc CatFunctor.comp (Z.map u) (CatFunctor.comp (β.app b₁) (α.app b₁))
        = CatFunctor.comp (CatFunctor.comp (Z.map u) (β.app b₁)) (α.app b₁) := rfl
      _ = CatFunctor.comp (CatFunctor.comp (β.app b₂) (Y.map u)) (α.app b₁) := by rw [β.naturality u]
      _ = CatFunctor.comp (β.app b₂) (CatFunctor.comp (Y.map u) (α.app b₁)) := rfl
      _ = CatFunctor.comp (β.app b₂) (CatFunctor.comp (α.app b₂) (X.map u)) := by rw [α.naturality u]
      _ = CatFunctor.comp (CatFunctor.comp (β.app b₂) (α.app b₂)) (X.map u) := rfl

/-- A projective fibration in [B, Gpd] is an objectwise isofibration. -/
def IsProjFibration {B : SmallCat} {E D : GpdDiagram B} (p : DiagramNatTrans E D) : Prop :=
  ∀ b : B.Obj, IsIsofibration (p.app b)

/-- A projective trivial fibration in [B, Gpd] is an objectwise trivial fibration. -/
def IsProjTrivFibration {B : SmallCat} {E D : GpdDiagram B} (p : DiagramNatTrans E D) : Prop :=
  ∀ b : B.Obj, IsTrivFibration (p.app b)

/-- A diagram X in [B, Gpd] is projective cofibrant if it has the left lifting
    property with respect to all projective trivial fibrations (equivalently,
    the unique map from the initial diagram to X is a projective cofibration). -/
def IsProjCofibrant {B : SmallCat} (X : GpdDiagram B) : Prop :=
  ∀ (E D : GpdDiagram B) (p : DiagramNatTrans E D),
    IsProjTrivFibration p →
    ∀ (g : DiagramNatTrans X D),
      ∃ (ℓ : DiagramNatTrans X E), DiagramNatTrans.comp p ℓ = g

/-- A modification (natural isomorphism) between two natural transformations
    of groupoid-valued diagrams on B. -/
structure DiagramModif {B : SmallCat} {X Y : GpdDiagram B}
    (η₁ η₂ : DiagramNatTrans X Y) where
  comp : (b : B.Obj) → (x : (X.obj b).toCat.Obj) →
    (Y.obj b).toCat.Hom ((η₁.app b).obj x) ((η₂.app b).obj x)
  nat_gpd : ∀ (b : B.Obj) {x₁ x₂ : (X.obj b).toCat.Obj}
    (m : (X.obj b).toCat.Hom x₁ x₂),
    (Y.obj b).toCat.comp (comp b x₂) ((η₁.app b).map m) =
    (Y.obj b).toCat.comp ((η₂.app b).map m) (comp b x₁)
  nat_base : ∀ {b₁ b₂ : B.Obj} (u : B.Hom b₁ b₂) (x : (X.obj b₁).toCat.Obj),
    homCast
      (congrFun (congrArg CatFunctor.obj (η₁.naturality u)) x)
      (congrFun (congrArg CatFunctor.obj (η₂.naturality u)) x)
      ((Y.map u).map (comp b₁ x))
    = comp b₂ ((X.map u).obj x)

/-- The mapping groupoid Map_{[B, Gpd]}(X, Y) of natural transformations and
    modifications between two groupoid-valued diagrams on B. -/
def MappingGpd {B : SmallCat} (X Y : GpdDiagram B) : SmallGpd where
  toCat := {
    Obj := DiagramNatTrans X Y
    Hom := fun η₁ η₂ => DiagramModif η₁ η₂
    id := fun η => {
      comp := fun b x => (Y.obj b).toCat.id ((η.app b).obj x)
      nat_gpd := fun b {x₁ x₂} m => by
        rw [(Y.obj b).toCat.id_comp, (Y.obj b).toCat.comp_id]
      nat_base := fun {b₁ b₂} u x => by
        have hcast : ∀ {C : SmallCat} {a₁ a₂ : C.Obj} (ha : a₁ = a₂),
            homCast ha ha (C.id a₁) = C.id a₂ := fun ha => by cases ha; rfl
        rw [(Y.map u).map_id]
        exact hcast (congrFun (congrArg CatFunctor.obj (η.naturality u)) x)
    }
    comp := fun {η₁ η₂ η₃} θ₂ θ₁ => {
      comp := fun b x => (Y.obj b).toCat.comp (θ₂.comp b x) (θ₁.comp b x)
      nat_gpd := fun b {x₁ x₂} m => by
        rw [(Y.obj b).toCat.comp_assoc, θ₁.nat_gpd b m,
            ← (Y.obj b).toCat.comp_assoc, θ₂.nat_gpd b m,
            (Y.obj b).toCat.comp_assoc]
      nat_base := fun {b₁ b₂} u x => by
        have hcomp : ∀ {C : SmallCat} {a₁ a₂ c₁ c₂ d₁ d₂ : C.Obj}
            (ha : a₁ = a₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
            (v : C.Hom c₁ d₁) (w : C.Hom a₁ c₁),
            homCast ha hd (C.comp v w) = C.comp (homCast hc hd v) (homCast ha hc w) := by
          intro C a₁ a₂ c₁ c₂ d₁ d₂ ha hc hd v w
          cases ha; cases hc; cases hd; rfl
        rw [(Y.map u).map_comp]
        refine Eq.trans (hcomp
              (congrFun (congrArg CatFunctor.obj (η₁.naturality u)) x)
              (congrFun (congrArg CatFunctor.obj (η₂.naturality u)) x)
              (congrFun (congrArg CatFunctor.obj (η₃.naturality u)) x)
              ((Y.map u).map (θ₂.comp b₁ x)) ((Y.map u).map (θ₁.comp b₁ x))) ?_
        rw [θ₂.nat_base u x, θ₁.nat_base u x]; rfl
    }
    id_comp := fun θ => by
      cases θ
      simp only [DiagramModif.mk.injEq]
      funext b x
      exact (Y.obj b).toCat.id_comp _
    comp_id := fun θ => by
      cases θ
      simp only [DiagramModif.mk.injEq]
      funext b x
      exact (Y.obj b).toCat.comp_id _
    comp_assoc := fun θ₃ θ₂ θ₁ => by
      cases θ₃; cases θ₂; cases θ₁
      simp only [DiagramModif.mk.injEq]
      funext b x
      exact (Y.obj b).toCat.comp_assoc _ _ _
  }
  inv := fun {η₁ η₂} θ => {
    comp := fun b x => (Y.obj b).inv (θ.comp b x)
    nat_gpd := fun b {x₁ x₂} m => by
      have h := θ.nat_gpd b m
      have h1 : (Y.obj b).toCat.comp ((Y.obj b).inv (θ.comp b x₂))
          ((Y.obj b).toCat.comp (θ.comp b x₂) ((η₁.app b).map m)) =
          (Y.obj b).toCat.comp ((Y.obj b).inv (θ.comp b x₂))
          ((Y.obj b).toCat.comp ((η₂.app b).map m) (θ.comp b x₁)) := by rw [h]
      rw [← (Y.obj b).toCat.comp_assoc, (Y.obj b).inv_comp, (Y.obj b).toCat.id_comp] at h1
      have h2 := congrArg (fun z => (Y.obj b).toCat.comp z ((Y.obj b).inv (θ.comp b x₁))) h1
      rw [(Y.obj b).toCat.comp_assoc, (Y.obj b).toCat.comp_assoc,
          (Y.obj b).comp_inv, (Y.obj b).toCat.comp_id] at h2
      exact h2.symm
    nat_base := fun {b₁ b₂} u x => by
      have hmapinv : ∀ {G H : SmallGpd} (F : GpdFunctor G H)
          {a b : G.toCat.Obj} (w : G.toCat.Hom a b),
          F.map (G.inv w) = H.inv (F.map w) := by
        intro G H F a b w
        have hi : H.toCat.comp (F.map (G.inv w)) (F.map w) = H.toCat.id (F.obj a) := by
          rw [← F.map_comp, G.inv_comp, F.map_id]
        calc F.map (G.inv w)
            = H.toCat.comp (F.map (G.inv w)) (H.toCat.id (F.obj b)) := (H.toCat.comp_id _).symm
          _ = H.toCat.comp (F.map (G.inv w)) (H.toCat.comp (F.map w) (H.inv (F.map w))) := by
                rw [H.comp_inv]
          _ = H.toCat.comp (H.toCat.comp (F.map (G.inv w)) (F.map w)) (H.inv (F.map w)) :=
                (H.toCat.comp_assoc _ _ _).symm
          _ = H.toCat.comp (H.toCat.id (F.obj a)) (H.inv (F.map w)) := by rw [hi]
          _ = H.inv (F.map w) := H.toCat.id_comp _
      have hcastinv : ∀ {G : SmallGpd} {a₁ a₂ b₁ b₂ : G.toCat.Obj}
          (ha : a₁ = a₂) (hb : b₁ = b₂) (w : G.toCat.Hom a₁ b₁),
          homCast hb ha (G.inv w) = G.inv (homCast ha hb w) := by
        intro G a₁ a₂ b₁ b₂ ha hb w
        cases ha; cases hb; rfl
      rw [hmapinv (Y.map u)]
      refine Eq.trans (hcastinv
            (congrFun (congrArg CatFunctor.obj (η₁.naturality u)) x)
            (congrFun (congrArg CatFunctor.obj (η₂.naturality u)) x)
            ((Y.map u).map (θ.comp b₁ x))) ?_
      rw [θ.nat_base u x]; rfl
  }
  inv_comp := fun θ => by
    cases θ
    simp only [DiagramModif.mk.injEq]
    funext b x
    exact (Y.obj b).inv_comp _
  comp_inv := fun θ => by
    cases θ
    simp only [DiagramModif.mk.injEq]
    funext b x
    exact (Y.obj b).comp_inv _

/-- Restriction of a diagram X : B -> Gpd along a functor f : A -> B. -/
def restrictDiagram {A B : SmallCat} (f : CatFunctor A B) (X : GpdDiagram B) :
    GpdDiagram A where
  obj := fun a => X.obj (f.obj a)
  map := fun u => X.map (f.map u)
  map_id := fun a => by rw [f.map_id, X.map_id]
  map_comp := fun v u => by rw [f.map_comp, X.map_comp]

/-- Restriction of a natural transformation along f : A -> B. -/
def restrictNatTrans {A B : SmallCat} (f : CatFunctor A B)
    {X Y : GpdDiagram B} (η : DiagramNatTrans X Y) :
    DiagramNatTrans (restrictDiagram f X) (restrictDiagram f Y) where
  app := fun a => η.app (f.obj a)
  naturality := fun u => η.naturality (f.map u)

/-- Induced restriction functor on mapping groupoids:
    f* : Map_{[B, Gpd]}(X, Y) -> Map_{[A, Gpd]}(f* X, f* Y). -/
def restrictMap {A B : SmallCat} (f : CatFunctor A B) (X Y : GpdDiagram B) :
    GpdFunctor (MappingGpd X Y) (MappingGpd (restrictDiagram f X) (restrictDiagram f Y)) where
  obj := fun η => restrictNatTrans f η
  map := fun θ => {
    comp := fun a x => θ.comp (f.obj a) x
    nat_gpd := fun a {_ _} m => θ.nat_gpd (f.obj a) m
    nat_base := fun u x => θ.nat_base (f.map u) x
  }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- A decidable full sieve of a small category B: a decidable set of objects
    closed under precomposition (no morphisms from outside the sieve into it). -/
structure DecidableSieve (B : SmallCat) where
  mem : B.Obj → Bool
  closed : ∀ {b₁ b₂ : B.Obj}, B.Hom b₁ b₂ → mem b₂ = true → mem b₁ = true

/-- The full subcategory determined by a decidable sieve S of B. -/
def FullSubcat {B : SmallCat} (S : DecidableSieve B) : SmallCat where
  Obj := { b : B.Obj // S.mem b = true }
  Hom := fun a₁ a₂ => B.Hom a₁.1 a₂.1
  id := fun a => B.id a.1
  comp := fun v u => B.comp v u
  id_comp := fun u => B.id_comp u
  comp_id := fun u => B.comp_id u
  comp_assoc := fun w v u => B.comp_assoc w v u

/-- The full inclusion functor FullSubcat S -> B (always a folk cofibration). -/
def sieveIncl {B : SmallCat} (S : DecidableSieve B) :
    CatFunctor (FullSubcat S) B where
  obj := fun a => a.1
  map := fun u => u
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Main theorem for MathOverflow 299115:
    (1) Universal right Quillen property of restriction f* for all functors f;
    (2) Refutation of the general mapping-space fibration claim for folk
        cofibrations f : A -> B on projective bifibrant diagrams X, Y;
    (3) General Full Sieve Theorem: every decidable full sieve inclusion
        induces an isofibration on mapping groupoids for all projective
        cofibrant X and all Y;
    (4) Non-degenerate positive witness of a proper non-empty full sieve with
        bifibrant diagrams X, Y having distinct morphisms. -/
theorem main :
    -- (1) Universal right Quillen property
    (∀ (A B : SmallCat) (f : CatFunctor A B) (E D : GpdDiagram B)
        (p : DiagramNatTrans E D),
      (IsProjFibration p → IsProjFibration (restrictNatTrans f p)) ∧
      (IsProjTrivFibration p → IsProjTrivFibration (restrictNatTrans f p)))
    ∧
    -- (2) Counterexample to Question (1) for a folk cofibration
    (∃ (A B : SmallCat) (f : CatFunctor A B) (X Y : GpdDiagram B),
      IsFolkCofibration f ∧
      IsProjCofibrant X ∧
      IsProjCofibrant Y ∧
      (∃ η₁ η₂ : DiagramNatTrans X Y, η₁ ≠ η₂) ∧
      ¬ IsIsofibration (restrictMap f X Y))
    ∧
    -- (3) Positive characterization (Full Sieve Theorem)
    (∀ (B : SmallCat) (S : DecidableSieve B),
      IsFolkCofibration (sieveIncl S) ∧
      ∀ (X Y : GpdDiagram B),
        IsProjCofibrant X →
        IsIsofibration (restrictMap (sieveIncl S) X Y))
    ∧
    -- (4) Non-degenerate positive witness
    (∃ (B : SmallCat) (S : DecidableSieve B) (X Y : GpdDiagram B),
      (∃ b₁ b₂ : B.Obj, S.mem b₁ = true ∧ S.mem b₂ = false) ∧
      IsFolkCofibration (sieveIncl S) ∧
      IsProjCofibrant X ∧
      IsProjCofibrant Y ∧
      (∃ η₁ η₂ : DiagramNatTrans X Y, η₁ ≠ η₂) ∧
      IsIsofibration (restrictMap (sieveIncl S) X Y)) := by
  sorry

end OMA.S_mo_299115
