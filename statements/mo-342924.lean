import Mathlib.Init

/-!
# Holonomy as a right adjoint, monodromy as a left adjoint (MO 342924)

Formalizes the categorical setting of Ronnie Brown's remark (Aof-Brown 1992,
Brown-Mucuk 1995):
1. `Monodromy` (`monodromyGrpd`) is the **left adjoint** to the forgetful functor
   `forgetGrpd : Grpd X -> LocGrpd X` from global groupoids to local groupoids.
2. `Holonomy` (`holonomyGrpd`) is the **right adjoint** to the embedding functor
   `embedGerm : GermGrpd X -> LocGerm X` from germ-acting global groupoids to
   germ-represented local groupoids.
3. The canonical full quotient functor `monToHol : Mon(L) ->> Hol(L)` identifies
   two monodromy paths iff they induce the same germ bijection, is bijective on
   hom-sets when the germ action is faithful, and strictly separates `Mon` from
   `Hol` on a concrete 3-cycle local groupoid `cycleLocGerm`.
-/

namespace OMA.S_mo_342924

/-- Computable bijection between types (stalk germ equivalence). -/
structure Bij (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

def Bij.id (α : Type) : Bij α α where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl

def Bij.trans {α β γ : Type} (f : Bij α β) (g : Bij β γ) : Bij α γ where
  toFun a := g.toFun (f.toFun a)
  invFun c := f.invFun (g.invFun c)
  left_inv a := by rw [g.left_inv, f.left_inv]
  right_inv c := by rw [f.right_inv, g.right_inv]

def Bij.symm {α β : Type} (f : Bij α β) : Bij β α where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv

/-- A global groupoid over a fixed object set `X`. -/
structure Grpd (X : Type) where
  Hom : X → X → Type
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  inv : ∀ {x y}, Hom x y → Hom y x
  id_comp : ∀ {x y} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id y) = f
  comp_assoc : ∀ {w x y z} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)
  inv_comp : ∀ {x y} (f : Hom x y), comp (inv f) f = id y
  comp_inv : ∀ {x y} (f : Hom x y), comp f (inv f) = id x

/-- Identity-on-objects groupoid functor. -/
structure GrpdHom {X : Type} (G H : Grpd X) where
  map : ∀ {x y}, G.Hom x y → H.Hom x y
  map_id : ∀ x, map (G.id x) = H.id x
  map_comp : ∀ {x y z} (f : G.Hom x y) (g : G.Hom y z),
    map (G.comp f g) = H.comp (map f) (map g)

def GrpdHom.comp {X : Type} {G H K : Grpd X}
    (Φ : GrpdHom G H) (Ψ : GrpdHom H K) : GrpdHom G K where
  map f := Ψ.map (Φ.map f)
  map_id x := by rw [Φ.map_id, Ψ.map_id]
  map_comp f g := by rw [Φ.map_comp, Ψ.map_comp]

/-- A local groupoid over `X` with partial multiplication `pmul`. -/
structure LocGrpd (X : Type) where
  Hom : X → X → Type
  id : ∀ x, Hom x x
  inv : ∀ {x y}, Hom x y → Hom y x
  pmul : ∀ {x y z}, Hom x y → Hom y z → Option (Hom x z)
  inv_id : ∀ x, inv (id x) = id x
  inv_inv : ∀ {x y} (a : Hom x y), inv (inv a) = a
  pmul_id_left : ∀ {x y} (a : Hom x y), pmul (id x) a = some a
  pmul_id_right : ∀ {x y} (a : Hom x y), pmul a (id y) = some a
  pmul_inv_left : ∀ {x y} (a : Hom x y), pmul (inv a) a = some (id y)
  pmul_inv_right : ∀ {x y} (a : Hom x y), pmul a (inv a) = some (id x)
  pmul_assoc : ∀ {w x y z} (a : Hom w x) (b : Hom x y) (c : Hom y z)
    (ab : Hom w y) (bc : Hom x z),
    pmul a b = some ab → pmul b c = some bc → pmul ab c = pmul a bc

/-- A morphism of local groupoids preserving identities, inverses, and defined products. -/
structure LocHom {X : Type} (L₁ L₂ : LocGrpd X) where
  map : ∀ {x y}, L₁.Hom x y → L₂.Hom x y
  map_id : ∀ x, map (L₁.id x) = L₂.id x
  map_inv : ∀ {x y} (a : L₁.Hom x y), map (L₁.inv a) = L₂.inv (map a)
  map_pmul : ∀ {x y z} {a : L₁.Hom x y} {b : L₁.Hom y z} {c : L₁.Hom x z},
    L₁.pmul a b = some c → L₂.pmul (map a) (map b) = some (map c)

def LocHom.comp {X : Type} {L₁ L₂ L₃ : LocGrpd X}
    (f : LocHom L₁ L₂) (g : LocHom L₂ L₃) : LocHom L₁ L₃ where
  map a := g.map (f.map a)
  map_id x := by rw [f.map_id, g.map_id]
  map_inv a := by rw [f.map_inv, g.map_inv]
  map_pmul h := g.map_pmul (f.map_pmul h)

/-- Forgetful functor `U : Grpd X -> LocGrpd X`. -/
def forgetGrpd {X : Type} (G : Grpd X) : LocGrpd X where
  Hom := G.Hom
  id := G.id
  inv := G.inv
  pmul a b := some (G.comp a b)
  inv_id x := by
    have h1 := G.comp_inv (G.id x)
    rw [G.id_comp] at h1
    exact h1
  inv_inv a := by
    have h1 : G.comp (G.inv (G.inv a)) (G.comp (G.inv a) a) = G.comp (G.inv (G.inv a)) (G.id _) :=
      congrArg (G.comp (G.inv (G.inv a))) (G.inv_comp a)
    rw [G.comp_id, ← G.comp_assoc, G.inv_comp, G.id_comp] at h1
    exact h1.symm
  pmul_id_left a := congrArg some (G.id_comp a)
  pmul_id_right a := congrArg some (G.comp_id a)
  pmul_inv_left a := congrArg some (G.inv_comp a)
  pmul_inv_right a := congrArg some (G.comp_inv a)
  pmul_assoc a b c ab bc hab hbc := by
    injection hab with hab
    injection hbc with hbc
    subst hab; subst hbc
    exact congrArg some (G.comp_assoc a b c)

/-- Action of `forgetGrpd` on groupoid functors. -/
def forgetGrpdMap {X : Type} {G H : Grpd X} (Φ : GrpdHom G H) :
    LocHom (forgetGrpd G) (forgetGrpd H) where
  map := Φ.map
  map_id := Φ.map_id
  map_inv := fun {x y} (a : G.Hom x y) => by
    change Φ.map (G.inv a) = H.inv (Φ.map a)
    have h1 : H.comp (Φ.map (G.inv a)) (Φ.map a) = H.id y := by
      rw [← Φ.map_comp, G.inv_comp, Φ.map_id]
    have h2 : H.comp (H.comp (Φ.map (G.inv a)) (Φ.map a)) (H.inv (Φ.map a)) =
        H.comp (H.id y) (H.inv (Φ.map a)) := congrArg (fun u => H.comp u (H.inv (Φ.map a))) h1
    rw [H.comp_assoc, H.comp_inv, H.comp_id, H.id_comp] at h2
    exact h2
  map_pmul := fun {x y z} {a : G.Hom x y} {b : G.Hom y z} {c : G.Hom x z} h => by
    injection h with h
    subst h
    exact congrArg some (Φ.map_comp a b).symm

/-- Composable finite paths in a local groupoid `L`. -/
inductive LocPath {X : Type} (L : LocGrpd X) : X → X → Type
  | nil (x : X) : LocPath L x x
  | cons {x y z : X} (a : L.Hom x y) (p : LocPath L y z) : LocPath L x z

/-- Congruence on `LocPath L` generated by identity deletion and defined local products. -/
inductive MonRel {X : Type} (L : LocGrpd X) : ∀ {x y}, LocPath L x y → LocPath L x y → Prop
  | refl {x y} (p : LocPath L x y) : MonRel L p p
  | symm {x y} {p q : LocPath L x y} : MonRel L p q → MonRel L q p
  | trans {x y} {p q r : LocPath L x y} : MonRel L p q → MonRel L q r → MonRel L p r
  | cons_congr {x y z} (a : L.Hom x y) {p q : LocPath L y z} :
      MonRel L p q → MonRel L (.cons a p) (.cons a q)
  | id_step {x y} (p : LocPath L x y) :
      MonRel L (.cons (L.id x) p) p
  | mul_step {x y z w} {a : L.Hom x y} {b : L.Hom y z} {c : L.Hom x z}
      (h : L.pmul a b = some c) (p : LocPath L z w) :
      MonRel L (.cons a (.cons b p)) (.cons c p)

/-- Arrows of the monodromy groupoid `Mon(L)` as `MonRel`-equivalence classes of paths. -/
def MonHom {X : Type} (L : LocGrpd X) (x y : X) : Type :=
  Quot (@MonRel X L x y)

/-- Evaluate a local path into a global groupoid via a local morphism. -/
def evalLocPath {X : Type} {L : LocGrpd X} {H : Grpd X}
    (f : LocHom L (forgetGrpd H)) {x y : X} : LocPath L x y → H.Hom x y
  | .nil x => H.id x
  | .cons a p => H.comp (f.map a) (evalLocPath f p)

/-- The groupoid of stalk bijections `Iso(E)` over `X`. -/
def isoGrpd {X : Type} (E : X → Type) : Grpd X where
  Hom x y := Bij (E x) (E y)
  id x := Bij.id (E x)
  comp f g := Bij.trans f g
  inv f := Bij.symm f
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  comp_assoc f g h := by cases f; cases g; cases h; rfl
  inv_comp f := by
    cases f with
    | mk toF invF li ri =>
      change Bij.mk (fun a => toF (invF a)) (fun b => toF (invF b)) _ _ = Bij.id _
      simp only [Bij.id]
      congr 1 <;> exact funext ri
  comp_inv f := by
    cases f with
    | mk toF invF li ri =>
      change Bij.mk (fun a => invF (toF a)) (fun b => invF (toF b)) _ _ = Bij.id _
      simp only [Bij.id]
      congr 1 <;> exact funext li

/-- A global groupoid equipped with a germ-of-local-bisections action on stalks `E`. -/
structure GermGrpd (X : Type) where
  grpd : Grpd X
  stalk : X → Type
  act : GrpdHom grpd (isoGrpd stalk)

/-- Morphism of germ-acting global groupoids. -/
structure GermGrpdHom {X : Type} (G₁ G₂ : GermGrpd X) where
  grpdMap : GrpdHom G₁.grpd G₂.grpd
  stalkEquiv : ∀ x, Bij (G₁.stalk x) (G₂.stalk x)
  intertwine : ∀ {x y} (f : G₁.grpd.Hom x y),
    G₂.act.map (grpdMap.map f) =
      Bij.trans (Bij.symm (stalkEquiv x)) (Bij.trans (G₁.act.map f) (stalkEquiv y))

def GermGrpdHom.comp {X : Type} {G₁ G₂ G₃ : GermGrpd X}
    (Φ : GermGrpdHom G₁ G₂) (Ψ : GermGrpdHom G₂ G₃) : GermGrpdHom G₁ G₃ where
  grpdMap := GrpdHom.comp Φ.grpdMap Ψ.grpdMap
  stalkEquiv x := Bij.trans (Φ.stalkEquiv x) (Ψ.stalkEquiv x)
  intertwine f := by
    change G₃.act.map (Ψ.grpdMap.map (Φ.grpdMap.map f)) = _
    rw [Ψ.intertwine, Φ.intertwine]
    cases Φ.stalkEquiv _
    cases Ψ.stalkEquiv _
    cases Φ.stalkEquiv _
    cases Ψ.stalkEquiv _
    cases G₁.act.map f
    rfl

/-- A local groupoid equipped with a germ-of-local-bisections representation on stalks `E`. -/
structure LocGerm (X : Type) where
  loc : LocGrpd X
  stalk : X → Type
  rep : LocHom loc (forgetGrpd (isoGrpd stalk))

/-- Germs reachable as finite compositions of local bisections of `L`. -/
def HolReach {X : Type} (L : LocGerm X) {x y : X} (g : Bij (L.stalk x) (L.stalk y)) : Prop :=
  ∃ p : LocPath L.loc x y, evalLocPath L.rep p = g

/-- Morphism in `LocGerm X`: stalk equivalence preserving holonomy-realizable germs. -/
structure LocGermHom {X : Type} (L₁ L₂ : LocGerm X) where
  stalkEquiv : ∀ x, Bij (L₁.stalk x) (L₂.stalk x)
  germ_compat : ∀ {x y} (a : L₁.loc.Hom x y),
    HolReach L₂ (Bij.trans (Bij.symm (stalkEquiv x)) (Bij.trans (L₁.rep.map a) (stalkEquiv y)))

/-- Embedding functor `J : GermGrpd X -> LocGerm X`. -/
def embedGerm {X : Type} (G : GermGrpd X) : LocGerm X where
  loc := forgetGrpd G.grpd
  stalk := G.stalk
  rep := forgetGrpdMap G.act

/-- Action of `embedGerm` on morphisms. -/
def embedGermMap {X : Type} {G₁ G₂ : GermGrpd X} (Φ : GermGrpdHom G₁ G₂) :
    LocGermHom (embedGerm G₁) (embedGerm G₂) where
  stalkEquiv := Φ.stalkEquiv
  germ_compat := fun {x y} (a : G₁.grpd.Hom x y) => by
    refine ⟨.cons (Φ.grpdMap.map a) (.nil y), ?_⟩
    change Bij.trans (G₂.act.map (Φ.grpdMap.map a)) (Bij.id (G₂.stalk y)) =
      Bij.trans (Bij.symm (Φ.stalkEquiv x)) (Bij.trans (G₁.act.map a) (Φ.stalkEquiv y))
    rw [Φ.intertwine a]
    cases Φ.stalkEquiv x
    cases Φ.stalkEquiv y
    cases G₁.act.map a
    rfl

/-- Arrows of the concrete 3-cycle local groupoid over `Fin 3`. -/
inductive CycleHom : Fin 3 → Fin 3 → Type
  | id (x : Fin 3) : CycleHom x x
  | step01 : CycleHom 0 1
  | step10 : CycleHom 1 0
  | step12 : CycleHom 1 2
  | step21 : CycleHom 2 1
  | step20 : CycleHom 2 0
  | step02 : CycleHom 0 2

def CycleHom.inv : ∀ {x y}, CycleHom x y → CycleHom y x
  | _, _, .id x => .id x
  | _, _, .step01 => .step10
  | _, _, .step10 => .step01
  | _, _, .step12 => .step21
  | _, _, .step21 => .step12
  | _, _, .step20 => .step02
  | _, _, .step02 => .step20

def CycleHom.pmul : ∀ {x y z}, CycleHom x y → CycleHom y z → Option (CycleHom x z)
  | _, _, _, .id _, b => some b
  | _, _, _, a, .id _ => some a
  | _, _, _, .step01, .step10 => some (.id 0)
  | _, _, _, .step10, .step01 => some (.id 1)
  | _, _, _, .step12, .step21 => some (.id 1)
  | _, _, _, .step21, .step12 => some (.id 2)
  | _, _, _, .step20, .step02 => some (.id 2)
  | _, _, _, .step02, .step20 => some (.id 0)
  | _, _, _, _, _ => none

/-- Concrete 3-cycle local groupoid where adjacent non-inverse edges do not locally compose. -/
def cycleLocGrpd : LocGrpd (Fin 3) where
  Hom := CycleHom
  id := CycleHom.id
  inv := CycleHom.inv
  pmul := CycleHom.pmul
  inv_id _ := rfl
  inv_inv a := by cases a <;> rfl
  pmul_id_left a := by cases a <;> rfl
  pmul_id_right a := by cases a <;> rfl
  pmul_inv_left a := by cases a <;> rfl
  pmul_inv_right a := by cases a <;> rfl
  pmul_assoc a b c ab bc hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [CycleHom.pmul] at hab hbc ⊢ <;> subst hab <;> subst hbc <;> rfl

/-- The 3-cycle local groupoid equipped with the trivial stalk representation. -/
def cycleLocGerm : LocGerm (Fin 3) where
  loc := cycleLocGrpd
  stalk _ := Unit
  rep := {
    map := fun _ => Bij.id Unit
    map_id := fun _ => rfl
    map_inv := fun _ => rfl
    map_pmul := fun _ => rfl
  }

/--
**Main Theorem (MO 342924: Holonomy as a right adjoint, monodromy as a left adjoint).**

For every object set `X`:
1. **Monodromy is a left adjoint (`Mon ⊣ U`)**: there exists a functor
   `Mon : LocGrpd X -> Grpd X` (with hom-sets `MonHom L`) and a natural bijection
   `GrpdHom (Mon L) H ≃ LocHom L (forgetGrpd H)` for all `L : LocGrpd X` and `H : Grpd X`.
2. **Holonomy is a right adjoint (`J ⊣ Hol`)**: there exists a functor
   `Hol : LocGerm X -> GermGrpd X` (with hom-sets `{ g : Bij (L.stalk x) (L.stalk y) // HolReach L g }`)
   and a natural bijection `GermGrpdHom G (Hol L) ≃ LocGermHom (embedGerm G) L`
   for all `G : GermGrpd X` and `L : LocGerm X`, where `LocGermHom` composes via stalk
   equivalences.
3. **Comparison & separation (`Mon ->> Hol`)**: for every `L : LocGerm X`, there is a
   canonical full (hom-surjective) groupoid functor `q : Mon L.loc -> (Hol L).grpd`
   identifying two monodromy arrows iff they have the same germ evaluation, which is
   hom-bijective when the germ evaluation is faithful, yet strictly non-injective on
   `cycleLocGerm` (where `Mon` has a nontrivial loop over `0 : Fin 3` while `Hol` is trivial).
-/
theorem main :
    (∀ (X : Type),
      ∃ (Mon : LocGrpd X → Grpd X)
        (MonMap : ∀ {L₁ L₂ : LocGrpd X}, LocHom L₁ L₂ → GrpdHom (Mon L₁) (Mon L₂))
        (toLoc : ∀ (L : LocGrpd X) (H : Grpd X), GrpdHom (Mon L) H → LocHom L (forgetGrpd H))
        (fromLoc : ∀ (L : LocGrpd X) (H : Grpd X), LocHom L (forgetGrpd H) → GrpdHom (Mon L) H),
        (∀ L x y, (Mon L).Hom x y = MonHom L x y) ∧
        (∀ L H Φ, fromLoc L H (toLoc L H Φ) = Φ) ∧
        (∀ L H f, toLoc L H (fromLoc L H f) = f) ∧
        (∀ {L₁ L₂ : LocGrpd X} (u : LocHom L₁ L₂) {H₁ H₂ : Grpd X} (v : GrpdHom H₁ H₂)
           (Φ : GrpdHom (Mon L₂) H₁),
          toLoc L₁ H₂ (GrpdHom.comp (GrpdHom.comp (MonMap u) Φ) v) =
            LocHom.comp (LocHom.comp u (toLoc L₂ H₁ Φ)) (forgetGrpdMap v))) ∧
    (∀ (X : Type),
      ∃ (Hol : LocGerm X → GermGrpd X)
        (HolMap : ∀ {L₁ L₂ : LocGerm X}, LocGermHom L₁ L₂ → GermGrpdHom (Hol L₁) (Hol L₂))
        (locComp : ∀ {L₁ L₂ L₃ : LocGerm X}, LocGermHom L₁ L₂ → LocGermHom L₂ L₃ → LocGermHom L₁ L₃)
        (toGerm : ∀ (G : GermGrpd X) (L : LocGerm X), GermGrpdHom G (Hol L) → LocGermHom (embedGerm G) L)
        (fromGerm : ∀ (G : GermGrpd X) (L : LocGerm X), LocGermHom (embedGerm G) L → GermGrpdHom G (Hol L)),
        (∀ L x y, (Hol L).grpd.Hom x y = { g : Bij (L.stalk x) (L.stalk y) // HolReach L g }) ∧
        (∀ G L Φ, fromGerm G L (toGerm G L Φ) = Φ) ∧
        (∀ G L f, toGerm G L (fromGerm G L f) = f) ∧
        (∀ {G₁ G₂ : GermGrpd X} (u : GermGrpdHom G₁ G₂) {L₁ L₂ : LocGerm X} (v : LocGermHom L₁ L₂)
           (Φ : GermGrpdHom G₂ (Hol L₁)),
          toGerm G₁ L₂ (GermGrpdHom.comp (GermGrpdHom.comp u Φ) (HolMap v)) =
            locComp (locComp (embedGermMap u) (toGerm G₂ L₁ Φ)) v) ∧
        (∀ L : LocGerm X,
          ∃ (M : Grpd X) (q : GrpdHom M (Hol L).grpd) (ev : GrpdHom M (isoGrpd L.stalk)),
            (∀ x y, M.Hom x y = MonHom L.loc x y) ∧
            (∀ {x y} (h : (Hol L).grpd.Hom x y), ∃ m : M.Hom x y, q.map m = h) ∧
            (∀ {x y} (m₁ m₂ : M.Hom x y), q.map m₁ = q.map m₂ ↔ ev.map m₁ = ev.map m₂) ∧
            ((∀ {x y} (m₁ m₂ : M.Hom x y), ev.map m₁ = ev.map m₂ → m₁ = m₂) →
              ∀ {x y} (m₁ m₂ : M.Hom x y), q.map m₁ = q.map m₂ → m₁ = m₂))) ∧
    (∃ (M : Grpd (Fin 3)) (H : GermGrpd (Fin 3)) (q : GrpdHom M H.grpd) (γ : M.Hom 0 0),
      (∀ x y, M.Hom x y = MonHom cycleLocGerm.loc x y) ∧
      (∀ x y, H.grpd.Hom x y = { g : Bij (cycleLocGerm.stalk x) (cycleLocGerm.stalk y) // HolReach cycleLocGerm g }) ∧
      γ ≠ M.id 0 ∧
      q.map γ = q.map (M.id 0)) := by
  sorry

end OMA.S_mo_342924
