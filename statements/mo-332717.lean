import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_332717

/-!
# 2-Categorical Yoneda Embedding and Limits (`mo-332717`)

We formalize the 2-categorical Yoneda embedding `y : C → PSh₂(C)` for any strict
2-category `C` (the strict 2-categorical instance of Gaitsgory–Rozenblyum,
*A Study in Derived Algebraic Geometry*, A.2 Section 5) and establish:
1. The 2-categorical Yoneda lemma (explicit `Equiv` bijections on 2-natural
   transformations and modifications) and 2-full-faithfulness of `y`.
2. Equivalence between global 2-limits and pointwise 2-limits in `PSh₂(C)`.
3. Preservation and reflection of all small conical 2-limits by `y`: a cone `π`
   over a diagram `D` in `C` is a 2-limit cone iff `y(π)` is a 2-limit cone in `PSh₂(C)`.
4. Non-degenerate positive and negative witnesses in the non-discrete strict
   2-category `finSetBool2Cat`:
   - Positive: `finSetBool2Cat` has distinct parallel 2-cells and a binary
     2-product `2 × 2 ≅ 4` preserved by `y` as a 2-limit in `PSh₂(finSetBool2Cat)`.
   - Negative: `y` does not preserve 2-colimits in general (`1 + 1 = 2` is a binary
     2-coproduct in `finSetBool2Cat`, yet `y(2)` is not a 2-coproduct of `y(1)` and
     `y(1)` in `PSh₂(finSetBool2Cat)`).
-/

/-! ## Part 1: Strict 2-Categories and Conical 2-Limits / 2-Colimits -/

/-- Transporting a morphism/2-cell along equalities of its source and target. -/
def hom2Cast {A : Type} {H : A → A → Type} {f f' g g' : A}
    (hf : f = f') (hg : g = g') (α : H f g) : H f' g' :=
  hf ▸ hg ▸ α

/-- A strict 2-category. -/
structure Strict2Cat where
  Obj : Type
  Hom1 : Obj → Obj → Type
  Hom2 : ∀ {x y : Obj}, Hom1 x y → Hom1 x y → Type
  id1 : ∀ x : Obj, Hom1 x x
  comp1 : ∀ {x y z : Obj}, Hom1 y z → Hom1 x y → Hom1 x z
  id1_comp1 : ∀ {x y : Obj} (f : Hom1 x y), comp1 (id1 y) f = f
  comp1_id1 : ∀ {x y : Obj} (f : Hom1 x y), comp1 f (id1 x) = f
  comp1_assoc : ∀ {w x y z : Obj} (h : Hom1 y z) (g : Hom1 x y) (f : Hom1 w x),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  id2 : ∀ {x y : Obj} (f : Hom1 x y), Hom2 f f
  vcomp : ∀ {x y : Obj} {f g h : Hom1 x y}, Hom2 g h → Hom2 f g → Hom2 f h
  id2_vcomp : ∀ {x y : Obj} {f g : Hom1 x y} (α : Hom2 f g), vcomp (id2 g) α = α
  vcomp_id2 : ∀ {x y : Obj} {f g : Hom1 x y} (α : Hom2 f g), vcomp α (id2 f) = α
  vcomp_assoc : ∀ {x y : Obj} {f g h k : Hom1 x y}
    (γ : Hom2 h k) (β : Hom2 g h) (α : Hom2 f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  lwhisker : ∀ {x y z : Obj} (g : Hom1 y z) {f₁ f₂ : Hom1 x y},
    Hom2 f₁ f₂ → Hom2 (comp1 g f₁) (comp1 g f₂)
  rwhisker : ∀ {x y z : Obj} {g₁ g₂ : Hom1 y z},
    Hom2 g₁ g₂ → (f : Hom1 x y) → Hom2 (comp1 g₁ f) (comp1 g₂ f)
  lwhisker_id2 : ∀ {x y z : Obj} (g : Hom1 y z) (f : Hom1 x y),
    lwhisker g (id2 f) = id2 (comp1 g f)
  lwhisker_vcomp : ∀ {x y z : Obj} (g : Hom1 y z) {f₁ f₂ f₃ : Hom1 x y}
    (β : Hom2 f₂ f₃) (α : Hom2 f₁ f₂),
    lwhisker g (vcomp β α) = vcomp (lwhisker g β) (lwhisker g α)
  rwhisker_id2 : ∀ {x y z : Obj} (g : Hom1 y z) (f : Hom1 x y),
    rwhisker (id2 g) f = id2 (comp1 g f)
  rwhisker_vcomp : ∀ {x y z : Obj} {g₁ g₂ g₃ : Hom1 y z}
    (β : Hom2 g₂ g₃) (α : Hom2 g₁ g₂) (f : Hom1 x y),
    rwhisker (vcomp β α) f = vcomp (rwhisker β f) (rwhisker α f)
  lwhisker_id1 : ∀ {x y : Obj} {f₁ f₂ : Hom1 x y} (α : Hom2 f₁ f₂),
    hom2Cast (id1_comp1 f₁) (id1_comp1 f₂) (lwhisker (id1 y) α) = α
  lwhisker_comp1 : ∀ {w x y z : Obj} (h : Hom1 y z) (g : Hom1 x y)
    {f₁ f₂ : Hom1 w x} (α : Hom2 f₁ f₂),
    hom2Cast (comp1_assoc h g f₁) (comp1_assoc h g f₂) (lwhisker (comp1 h g) α) =
    lwhisker h (lwhisker g α)
  rwhisker_id1 : ∀ {x y : Obj} {g₁ g₂ : Hom1 x y} (β : Hom2 g₁ g₂),
    hom2Cast (comp1_id1 g₁) (comp1_id1 g₂) (rwhisker β (id1 x)) = β
  rwhisker_comp1 : ∀ {w x y z : Obj} {h₁ h₂ : Hom1 y z} (γ : Hom2 h₁ h₂)
    (g : Hom1 x y) (f : Hom1 w x),
    hom2Cast (comp1_assoc h₁ g f).symm (comp1_assoc h₂ g f).symm
      (rwhisker γ (comp1 g f)) =
    rwhisker (rwhisker γ g) f
  whisker_assoc : ∀ {w x y z : Obj} (h : Hom1 y z) {g₁ g₂ : Hom1 x y}
    (β : Hom2 g₁ g₂) (f : Hom1 w x),
    hom2Cast (comp1_assoc h g₁ f).symm (comp1_assoc h g₂ f).symm
      (lwhisker h (rwhisker β f)) =
    rwhisker (lwhisker h β) f
  interchange : ∀ {x y z : Obj} {g₁ g₂ : Hom1 y z} {f₁ f₂ : Hom1 x y}
    (β : Hom2 g₁ g₂) (α : Hom2 f₁ f₂),
    vcomp (lwhisker g₂ α) (rwhisker β f₁) = vcomp (rwhisker β f₂) (lwhisker g₁ α)

/-- A small indexing quiver for diagrams. -/
structure Quiver where
  V : Type
  E : V → V → Type

/-- A diagram of shape `Q` in a strict 2-category `C`. -/
structure Diagram2 (Q : Quiver) (C : Strict2Cat) where
  obj : Q.V → C.Obj
  map : ∀ {i j : Q.V}, Q.E i j → C.Hom1 (obj i) (obj j)

/-- A 1-cone over a diagram `D` with apex `X`. -/
structure Cone1 {Q : Quiver} {C : Strict2Cat} (D : Diagram2 Q C) (X : C.Obj) where
  leg : ∀ i : Q.V, C.Hom1 X (D.obj i)
  comm : ∀ {i j : Q.V} (e : Q.E i j), C.comp1 (D.map e) (leg i) = leg j

/-- A 2-cone between two 1-cones with apex `X`. -/
structure Cone2 {Q : Quiver} {C : Strict2Cat} {D : Diagram2 Q C} {X : C.Obj}
    (c₁ c₂ : Cone1 D X) where
  cell : ∀ i : Q.V, C.Hom2 (c₁.leg i) (c₂.leg i)
  comm : ∀ {i j : Q.V} (e : Q.E i j),
    hom2Cast (c₁.comm e) (c₂.comm e) (C.lwhisker (D.map e) (cell i)) = cell j

/-- Precomposing a 1-cone `π` by a 1-cell `u : X → L`. -/
def Cone1.precomp {Q : Quiver} {C : Strict2Cat} {D : Diagram2 Q C} {L X : C.Obj}
    (π : Cone1 D L) (u : C.Hom1 X L) : Cone1 D X where
  leg i := C.comp1 (π.leg i) u
  comm e := (C.comp1_assoc (D.map e) (π.leg _) u).symm.trans
    (congrArg (fun t => C.comp1 t u) (π.comm e))

/-- A conical 2-limit cone in a strict 2-category `C`. -/
def Is2LimitCone {Q : Quiver} (C : Strict2Cat) (D : Diagram2 Q C)
    (L : C.Obj) (π : Cone1 D L) : Prop :=
  (∀ (X : C.Obj) (c : Cone1 D X),
    ∃! u : C.Hom1 X L, ∀ i : Q.V, C.comp1 (π.leg i) u = c.leg i) ∧
  (∀ (X : C.Obj) (u₁ u₂ : C.Hom1 X L) (α : Cone2 (π.precomp u₁) (π.precomp u₂)),
    ∃! γ : C.Hom2 u₁ u₂, ∀ i : Q.V, C.lwhisker (π.leg i) γ = α.cell i)

/-- A 1-cocone under a diagram `D` with nadir `X`. -/
structure Cocone1 {Q : Quiver} {C : Strict2Cat} (D : Diagram2 Q C) (X : C.Obj) where
  leg : ∀ i : Q.V, C.Hom1 (D.obj i) X
  comm : ∀ {i j : Q.V} (e : Q.E i j), C.comp1 (leg j) (D.map e) = leg i

/-- A 2-cocone between two 1-cocones with nadir `X`. -/
structure Cocone2 {Q : Quiver} {C : Strict2Cat} {D : Diagram2 Q C} {X : C.Obj}
    (k₁ k₂ : Cocone1 D X) where
  cell : ∀ i : Q.V, C.Hom2 (k₁.leg i) (k₂.leg i)
  comm : ∀ {i j : Q.V} (e : Q.E i j),
    hom2Cast (k₁.comm e) (k₂.comm e) (C.rwhisker (cell j) (D.map e)) = cell i

/-- Postcomposing a 1-cocone `ι` by a 1-cell `u : K → X`. -/
def Cocone1.postcomp {Q : Quiver} {C : Strict2Cat} {D : Diagram2 Q C} {K X : C.Obj}
    (ι : Cocone1 D K) (u : C.Hom1 K X) : Cocone1 D X where
  leg i := C.comp1 u (ι.leg i)
  comm e := (C.comp1_assoc u (ι.leg _) (D.map e)).trans
    (congrArg (C.comp1 u) (ι.comm e))

/-- A conical 2-colimit cocone in a strict 2-category `C`. -/
def Is2ColimitCone {Q : Quiver} (C : Strict2Cat) (D : Diagram2 Q C)
    (K : C.Obj) (ι : Cocone1 D K) : Prop :=
  (∀ (X : C.Obj) (k : Cocone1 D X),
    ∃! u : C.Hom1 K X, ∀ i : Q.V, C.comp1 u (ι.leg i) = k.leg i) ∧
  (∀ (X : C.Obj) (u₁ u₂ : C.Hom1 K X) (α : Cocone2 (ι.postcomp u₁) (ι.postcomp u₂)),
    ∃! γ : C.Hom2 u₁ u₂, ∀ i : Q.V, C.rwhisker γ (ι.leg i) = α.cell i)

/-! ## Part 2: Strict 2-Presheaves, 2-Natural Transformations, Modifications, and 2-Yoneda -/

/-- A strict 2-presheaf `F : Cᵒᵖ → Cat` on a strict 2-category `C`. -/
structure Presheaf2 (C : Strict2Cat) where
  obj : C.Obj → Type
  hom : ∀ {c : C.Obj}, obj c → obj c → Type
  fid : ∀ {c : C.Obj} (a : obj c), hom a a
  fcomp : ∀ {c : C.Obj} {a b d : obj c}, hom b d → hom a b → hom a d
  fid_fcomp : ∀ {c : C.Obj} {a b : obj c} (φ : hom a b), fcomp (fid b) φ = φ
  fcomp_fid : ∀ {c : C.Obj} {a b : obj c} (φ : hom a b), fcomp φ (fid a) = φ
  fcomp_assoc : ∀ {c : C.Obj} {a b d e : obj c}
    (ψ : hom d e) (φ : hom b d) (χ : hom a b),
    fcomp (fcomp ψ φ) χ = fcomp ψ (fcomp φ χ)
  map1 : ∀ {x y : C.Obj}, C.Hom1 x y → obj y → obj x
  map1_id : ∀ {x : C.Obj} (a : obj x), map1 (C.id1 x) a = a
  map1_comp : ∀ {x y z : C.Obj} (g : C.Hom1 y z) (f : C.Hom1 x y) (a : obj z),
    map1 (C.comp1 g f) a = map1 f (map1 g a)
  map1Hom : ∀ {x y : C.Obj} (f : C.Hom1 x y) {a b : obj y},
    hom a b → hom (map1 f a) (map1 f b)
  map1Hom_fid : ∀ {x y : C.Obj} (f : C.Hom1 x y) (a : obj y),
    map1Hom f (fid a) = fid (map1 f a)
  map1Hom_fcomp : ∀ {x y : C.Obj} (f : C.Hom1 x y) {a b d : obj y}
    (ψ : hom b d) (φ : hom a b),
    map1Hom f (fcomp ψ φ) = fcomp (map1Hom f ψ) (map1Hom f φ)
  map1Hom_id1 : ∀ {x : C.Obj} {a b : obj x} (φ : hom a b),
    hom2Cast (map1_id a) (map1_id b) (map1Hom (C.id1 x) φ) = φ
  map1Hom_comp1 : ∀ {x y z : C.Obj} (g : C.Hom1 y z) (f : C.Hom1 x y)
    {a b : obj z} (φ : hom a b),
    hom2Cast (map1_comp g f a) (map1_comp g f b) (map1Hom (C.comp1 g f) φ) =
    map1Hom f (map1Hom g φ)
  map2 : ∀ {x y : C.Obj} {f g : C.Hom1 x y},
    C.Hom2 f g → ∀ (a : obj y), hom (map1 f a) (map1 g a)
  map2_nat : ∀ {x y : C.Obj} {f g : C.Hom1 x y} (α : C.Hom2 f g)
    {a b : obj y} (φ : hom a b),
    fcomp (map2 α b) (map1Hom f φ) = fcomp (map1Hom g φ) (map2 α a)
  map2_id2 : ∀ {x y : C.Obj} (f : C.Hom1 x y) (a : obj y),
    map2 (C.id2 f) a = fid (map1 f a)
  map2_vcomp : ∀ {x y : C.Obj} {f g h : C.Hom1 x y}
    (β : C.Hom2 g h) (α : C.Hom2 f g) (a : obj y),
    map2 (C.vcomp β α) a = fcomp (map2 β a) (map2 α a)
  map2_rwhisker : ∀ {x y z : C.Obj} {g₁ g₂ : C.Hom1 y z} (β : C.Hom2 g₁ g₂)
    (f : C.Hom1 x y) (a : obj z),
    hom2Cast (map1_comp g₁ f a) (map1_comp g₂ f a) (map2 (C.rwhisker β f) a) =
    map1Hom f (map2 β a)
  map2_lwhisker : ∀ {x y z : C.Obj} (g : C.Hom1 y z) {f₁ f₂ : C.Hom1 x y}
    (α : C.Hom2 f₁ f₂) (a : obj z),
    hom2Cast (map1_comp g f₁ a) (map1_comp g f₂ a) (map2 (C.lwhisker g α) a) =
    map2 α (map1 g a)

/-- A strict 2-natural transformation between 2-presheaves. -/
structure NatTrans2 {C : Strict2Cat} (F G : Presheaf2 C) where
  app : ∀ (c : C.Obj), F.obj c → G.obj c
  appHom : ∀ {c : C.Obj} {a b : F.obj c}, F.hom a b → G.hom (app c a) (app c b)
  appHom_fid : ∀ {c : C.Obj} (a : F.obj c), appHom (F.fid a) = G.fid (app c a)
  appHom_fcomp : ∀ {c : C.Obj} {a b d : F.obj c} (ψ : F.hom b d) (φ : F.hom a b),
    appHom (F.fcomp ψ φ) = G.fcomp (appHom ψ) (appHom φ)
  nat1 : ∀ {x y : C.Obj} (f : C.Hom1 x y) (a : F.obj y),
    app x (F.map1 f a) = G.map1 f (app y a)
  nat1Hom : ∀ {x y : C.Obj} (f : C.Hom1 x y) {a b : F.obj y} (φ : F.hom a b),
    hom2Cast (nat1 f a) (nat1 f b) (appHom (F.map1Hom f φ)) =
    G.map1Hom f (appHom φ)
  nat2 : ∀ {x y : C.Obj} {f g : C.Hom1 x y} (α : C.Hom2 f g) (a : F.obj y),
    hom2Cast (nat1 f a) (nat1 g a) (appHom (F.map2 α a)) =
    G.map2 α (app y a)

/-- Identity 2-natural transformation. -/
def NatTrans2.id {C : Strict2Cat} (F : Presheaf2 C) : NatTrans2 F F where
  app _ a := a
  appHom {_ _ _} φ := φ
  appHom_fid {_} _ := rfl
  appHom_fcomp {_ _ _ _} _ _ := rfl
  nat1 {_ _} _ _ := rfl
  nat1Hom {_ _} _ {_ _} _ := rfl
  nat2 {_ _ _ _} _ _ := rfl

/-- Composition of 2-natural transformations. -/
def NatTrans2.comp {C : Strict2Cat} {F G H : Presheaf2 C}
    (η : NatTrans2 G H) (θ : NatTrans2 F G) : NatTrans2 F H where
  app c a := η.app c (θ.app c a)
  appHom {_ _ _} φ := η.appHom (θ.appHom φ)
  appHom_fid {_} a := (congrArg η.appHom (θ.appHom_fid a)).trans (η.appHom_fid (θ.app _ a))
  appHom_fcomp {_ _ _ _} ψ φ := (congrArg η.appHom (θ.appHom_fcomp ψ φ)).trans
    (η.appHom_fcomp (θ.appHom ψ) (θ.appHom φ))
  nat1 {_ _} f a := (congrArg (η.app _) (θ.nat1 f a)).trans (η.nat1 f (θ.app _ a))
  nat1Hom {x y} f {a b} φ := by
    have htrans : ∀ {A : Type} {M : A → A → Type} {u₁ u₂ u₃ v₁ v₂ v₃ : A}
        (hu₁ : u₁ = u₂) (hu₂ : u₂ = u₃) (hv₁ : v₁ = v₂) (hv₂ : v₂ = v₃) (m : M u₁ v₁),
        hom2Cast (hu₁.trans hu₂) (hv₁.trans hv₂) m =
        hom2Cast hu₂ hv₂ (hom2Cast hu₁ hv₁ m) := by
      intro A M u₁ u₂ u₃ v₁ v₂ v₃ hu₁ hu₂ hv₁ hv₂ m
      cases hu₁; cases hv₁; rfl
    have hmap : ∀ {u₁ u₂ v₁ v₂ : G.obj x} (hu : u₁ = u₂) (hv : v₁ = v₂) (m : G.hom u₁ v₁),
        hom2Cast (congrArg (η.app x) hu) (congrArg (η.app x) hv) (η.appHom m) =
        η.appHom (hom2Cast hu hv m) := by
      intro u₁ u₂ v₁ v₂ hu hv m
      cases hu; cases hv; rfl
    rw [htrans (congrArg (η.app x) (θ.nat1 f a)) (η.nat1 f (θ.app y a)) (congrArg (η.app x) (θ.nat1 f b)) (η.nat1 f (θ.app y b)),
      hmap (θ.nat1 f a) (θ.nat1 f b), θ.nat1Hom f φ, η.nat1Hom f (θ.appHom φ)]
  nat2 {x y f g} α a := by
    have htrans : ∀ {A : Type} {M : A → A → Type} {u₁ u₂ u₃ v₁ v₂ v₃ : A}
        (hu₁ : u₁ = u₂) (hu₂ : u₂ = u₃) (hv₁ : v₁ = v₂) (hv₂ : v₂ = v₃) (m : M u₁ v₁),
        hom2Cast (hu₁.trans hu₂) (hv₁.trans hv₂) m =
        hom2Cast hu₂ hv₂ (hom2Cast hu₁ hv₁ m) := by
      intro A M u₁ u₂ u₃ v₁ v₂ v₃ hu₁ hu₂ hv₁ hv₂ m
      cases hu₁; cases hv₁; rfl
    have hmap : ∀ {u₁ u₂ v₁ v₂ : G.obj x} (hu : u₁ = u₂) (hv : v₁ = v₂) (m : G.hom u₁ v₁),
        hom2Cast (congrArg (η.app x) hu) (congrArg (η.app x) hv) (η.appHom m) =
        η.appHom (hom2Cast hu hv m) := by
      intro u₁ u₂ v₁ v₂ hu hv m
      cases hu; cases hv; rfl
    rw [htrans (congrArg (η.app x) (θ.nat1 f a)) (η.nat1 f (θ.app y a)) (congrArg (η.app x) (θ.nat1 g a)) (η.nat1 g (θ.app y a)),
      hmap (θ.nat1 f a) (θ.nat1 g a), θ.nat2 α a, η.nat2 α (θ.app y a)]

/-- A modification (2-cell in `PSh₂(C)`) between 2-natural transformations `η` and `θ`. -/
structure Modification {C : Strict2Cat} {F G : Presheaf2 C} (η θ : NatTrans2 F G) where
  mod : ∀ (c : C.Obj) (a : F.obj c), G.hom (η.app c a) (θ.app c a)
  natHom : ∀ {c : C.Obj} {a b : F.obj c} (φ : F.hom a b),
    G.fcomp (mod c b) (η.appHom φ) = G.fcomp (θ.appHom φ) (mod c a)
  nat1 : ∀ {x y : C.Obj} (f : C.Hom1 x y) (a : F.obj y),
    hom2Cast (η.nat1 f a) (θ.nat1 f a) (mod x (F.map1 f a)) =
    G.map1Hom f (mod y a)

/-- Left whiskering of a modification by a 2-natural transformation. -/
def Modification.lwhisker {C : Strict2Cat} {F G H : Presheaf2 C}
    (π : NatTrans2 G H) {η θ : NatTrans2 F G} (m : Modification η θ) :
    Modification (π.comp η) (π.comp θ) where
  mod c a := π.appHom (m.mod c a)
  natHom {_ _ _} φ := by
    have h := congrArg π.appHom (m.natHom φ)
    rw [π.appHom_fcomp, π.appHom_fcomp] at h
    exact h
  nat1 {x y} f a := by
    have htrans : ∀ {A : Type} {M : A → A → Type} {u₁ u₂ u₃ v₁ v₂ v₃ : A}
        (hu₁ : u₁ = u₂) (hu₂ : u₂ = u₃) (hv₁ : v₁ = v₂) (hv₂ : v₂ = v₃) (m : M u₁ v₁),
        hom2Cast (hu₁.trans hu₂) (hv₁.trans hv₂) m =
        hom2Cast hu₂ hv₂ (hom2Cast hu₁ hv₁ m) := by
      intro A M u₁ u₂ u₃ v₁ v₂ v₃ hu₁ hu₂ hv₁ hv₂ m
      cases hu₁; cases hv₁; rfl
    have hmap : ∀ {u₁ u₂ v₁ v₂ : G.obj x} (hu : u₁ = u₂) (hv : v₁ = v₂) (k : G.hom u₁ v₁),
        hom2Cast (congrArg (π.app x) hu) (congrArg (π.app x) hv) (π.appHom k) =
        π.appHom (hom2Cast hu hv k) := by
      intro u₁ u₂ v₁ v₂ hu hv k
      cases hu; cases hv; rfl
    dsimp [NatTrans2.comp]
    rw [htrans (congrArg (π.app x) (η.nat1 f a)) (π.nat1 f (η.app y a)) (congrArg (π.app x) (θ.nat1 f a)) (π.nat1 f (θ.app y a)),
      hmap (η.nat1 f a) (θ.nat1 f a), m.nat1 f a, π.nat1Hom f (m.mod y a)]

/-- Right whiskering of a modification by a 2-natural transformation. -/
def Modification.rwhisker {C : Strict2Cat} {F G H : Presheaf2 C}
    {η θ : NatTrans2 G H} (m : Modification η θ) (ι : NatTrans2 F G) :
    Modification (η.comp ι) (θ.comp ι) where
  mod c a := m.mod c (ι.app c a)
  natHom {_ _ _} φ := m.natHom (ι.appHom φ)
  nat1 {x y} f a := by
    have htrans : ∀ {A : Type} {M : A → A → Type} {u₁ u₂ u₃ v₁ v₂ v₃ : A}
        (hu₁ : u₁ = u₂) (hu₂ : u₂ = u₃) (hv₁ : v₁ = v₂) (hv₂ : v₂ = v₃) (k : M u₁ v₁),
        hom2Cast (hu₁.trans hu₂) (hv₁.trans hv₂) k =
        hom2Cast hu₂ hv₂ (hom2Cast hu₁ hv₁ k) := by
      intro A M u₁ u₂ u₃ v₁ v₂ v₃ hu₁ hu₂ hv₁ hv₂ k
      cases hu₁; cases hv₁; rfl
    have hdep : ∀ {u₁ u₂ : G.obj x} (hu : u₁ = u₂),
        hom2Cast (congrArg (η.app x) hu) (congrArg (θ.app x) hu) (m.mod x u₁) =
        m.mod x u₂ := by
      intro u₁ u₂ hu
      cases hu; rfl
    dsimp [NatTrans2.comp]
    rw [htrans (congrArg (η.app x) (ι.nat1 f a)) (η.nat1 f (ι.app y a)) (congrArg (θ.app x) (ι.nat1 f a)) (θ.nat1 f (ι.app y a)),
      hdep (ι.nat1 f a), m.nat1 f (ι.app y a)]

/-- The representable 2-presheaf `y(X) = Hom_C(-, X)`. -/
def yoneda2Obj (C : Strict2Cat) (X : C.Obj) : Presheaf2 C where
  obj c := C.Hom1 c X
  hom {_} f g := C.Hom2 f g
  fid {_} f := C.id2 f
  fcomp {_ _ _ _} β α := C.vcomp β α
  fid_fcomp {_ _ _} α := C.id2_vcomp α
  fcomp_fid {_ _ _} α := C.vcomp_id2 α
  fcomp_assoc {_ _ _ _ _} γ β α := C.vcomp_assoc γ β α
  map1 {_ _} f g := C.comp1 g f
  map1_id {_} g := C.comp1_id1 g
  map1_comp {_ _ _} g f h := (C.comp1_assoc h g f).symm
  map1Hom {_ _} f {_ _} α := C.rwhisker α f
  map1Hom_fid {_ _} f g := C.rwhisker_id2 g f
  map1Hom_fcomp {_ _} f {_ _ _} β α := C.rwhisker_vcomp β α f
  map1Hom_id1 {_ _ _} α := C.rwhisker_id1 α
  map1Hom_comp1 {_ _ _} g f {_ _} α := C.rwhisker_comp1 α g f
  map2 {_ _ _ _} α g := C.lwhisker g α
  map2_nat {_ _ _ _} α {_ _} φ := C.interchange φ α
  map2_id2 {_ _} f g := C.lwhisker_id2 g f
  map2_vcomp {_ _ _ _ _} β α g := C.lwhisker_vcomp g β α
  map2_rwhisker {_ _ _ _ _} β f g := C.whisker_assoc g β f
  map2_lwhisker {_ _ _} g {_ _} α h := by
    have hsymm : ∀ {A : Type} {M : A → A → Type} {u₁ u₂ v₁ v₂ : A}
        (hu : u₁ = u₂) (hv : v₁ = v₂) {x : M u₁ v₁} {y : M u₂ v₂},
        hom2Cast hu hv x = y → hom2Cast hu.symm hv.symm y = x := by
      intro A M u₁ u₂ v₁ v₂ hu hv x y h
      cases hu; cases hv; exact h.symm
    exact hsymm (C.comp1_assoc h g _) (C.comp1_assoc h g _) (C.lwhisker_comp1 h g α)

/-- Action of the 2-Yoneda embedding on 1-cells. -/
def yoneda2Hom1 (C : Strict2Cat) {X Y : C.Obj} (u : C.Hom1 X Y) :
    NatTrans2 (yoneda2Obj C X) (yoneda2Obj C Y) where
  app _ f := C.comp1 u f
  appHom {_ _ _} α := C.lwhisker u α
  appHom_fid {_} f := C.lwhisker_id2 u f
  appHom_fcomp {_ _ _ _} β α := C.lwhisker_vcomp u β α
  nat1 {_ _} f g := (C.comp1_assoc u g f).symm
  nat1Hom {_ _} f {_ _} α := C.whisker_assoc u α f
  nat2 {_ _ _ _} α g := by
    have hsymm : ∀ {A : Type} {M : A → A → Type} {u₁ u₂ v₁ v₂ : A}
        (hu : u₁ = u₂) (hv : v₁ = v₂) {x : M u₁ v₁} {y : M u₂ v₂},
        hom2Cast hu hv x = y → hom2Cast hu.symm hv.symm y = x := by
      intro A M u₁ u₂ v₁ v₂ hu hv x y h
      cases hu; cases hv; exact h.symm
    exact hsymm (C.comp1_assoc u g _) (C.comp1_assoc u g _) (C.lwhisker_comp1 u g α)

/-- Action of the 2-Yoneda embedding on 2-cells. -/
def yoneda2Hom2 (C : Strict2Cat) {X Y : C.Obj} {u v : C.Hom1 X Y} (γ : C.Hom2 u v) :
    Modification (yoneda2Hom1 C u) (yoneda2Hom1 C v) where
  mod _ f := C.rwhisker γ f
  natHom {_ _ _} φ := (C.interchange γ φ).symm
  nat1 {_ _} f g := C.rwhisker_comp1 γ g f

/-! ## Part 3: 2-Limits and 2-Colimits in `PSh₂(C)` (Global vs Pointwise) -/

/-- A diagram of shape `Q` in `PSh₂(C)`. -/
structure PSh2Diagram (Q : Quiver) (C : Strict2Cat) where
  obj : Q.V → Presheaf2 C
  map : ∀ {i j : Q.V}, Q.E i j → NatTrans2 (obj i) (obj j)

/-- A 1-cone over a diagram in `PSh₂(C)`. -/
structure PSh2Cone1 {Q : Quiver} {C : Strict2Cat}
    (D : PSh2Diagram Q C) (F : Presheaf2 C) where
  leg : ∀ i : Q.V, NatTrans2 F (D.obj i)
  comm : ∀ {i j : Q.V} (e : Q.E i j), (D.map e).comp (leg i) = leg j

/-- Precomposing a 1-cone in `PSh₂(C)` by a 2-natural transformation `U : F → L`. -/
def PSh2Cone1.precomp {Q : Quiver} {C : Strict2Cat} {D : PSh2Diagram Q C}
    {L F : Presheaf2 C} (P : PSh2Cone1 D L) (U : NatTrans2 F L) : PSh2Cone1 D F where
  leg i := (P.leg i).comp U
  comm {i j} e := by
    have h := P.comm e
    have hassoc : ∀ {A B E K : Presheaf2 C} (a : NatTrans2 E K) (b : NatTrans2 B E)
        (c : NatTrans2 A B), (a.comp b).comp c = a.comp (b.comp c) := by
      intro A B E K a b c
      cases a; cases b; cases c; rfl
    rw [← hassoc, h]

/-- A 2-cone (compatible family of modifications) between two 1-cones in `PSh₂(C)`. -/
structure PSh2Cone2 {Q : Quiver} {C : Strict2Cat} {D : PSh2Diagram Q C}
    {F : Presheaf2 C} (L₁ L₂ : PSh2Cone1 D F) where
  cell : ∀ i : Q.V, Modification (L₁.leg i) (L₂.leg i)
  comm : ∀ {i j : Q.V} (e : Q.E i j),
    hom2Cast (L₁.comm e) (L₂.comm e) ((cell i).lwhisker (D.map e)) = cell j

/-- Global 2-limit cone in `PSh₂(C)`. -/
def IsPSh2Limit {Q : Quiver} (C : Strict2Cat) (D : PSh2Diagram Q C)
    (L : Presheaf2 C) (P : PSh2Cone1 D L) : Prop :=
  (∀ (F : Presheaf2 C) (Λ : PSh2Cone1 D F),
    ∃! U : NatTrans2 F L, ∀ i : Q.V, (P.leg i).comp U = Λ.leg i) ∧
  (∀ (F : Presheaf2 C) (U₁ U₂ : NatTrans2 F L)
    (M : PSh2Cone2 (P.precomp U₁) (P.precomp U₂)),
    ∃! Γ : Modification U₁ U₂, ∀ i : Q.V, Γ.lwhisker (P.leg i) = M.cell i)

/-- Pointwise 2-limit cone in `PSh₂(C)` (evaluated fiberwise at every `c : C.Obj`). -/
def IsPointwise2Limit {Q : Quiver} (C : Strict2Cat) (D : PSh2Diagram Q C)
    (L : Presheaf2 C) (P : PSh2Cone1 D L) : Prop :=
  ∀ c : C.Obj,
    (∀ (x : ∀ i : Q.V, (D.obj i).obj c),
      (∀ {i j : Q.V} (e : Q.E i j), (D.map e).app c (x i) = x j) →
      ∃! a : L.obj c, ∀ i : Q.V, (P.leg i).app c a = x i) ∧
    (∀ (a b : L.obj c)
      (m : ∀ i : Q.V, (D.obj i).hom ((P.leg i).app c a) ((P.leg i).app c b)),
      (∀ {i j : Q.V} (e : Q.E i j),
        hom2Cast (congrFun (congrArg (fun η => η.app c) (P.comm e)) a)
                 (congrFun (congrArg (fun η => η.app c) (P.comm e)) b)
                 ((D.map e).appHom (m i)) = m j) →
      ∃! φ : L.hom a b, ∀ i : Q.V, (P.leg i).appHom φ = m i)

/-- A 1-cocone under a diagram in `PSh₂(C)`. -/
structure PSh2Cocone1 {Q : Quiver} {C : Strict2Cat}
    (D : PSh2Diagram Q C) (F : Presheaf2 C) where
  leg : ∀ i : Q.V, NatTrans2 (D.obj i) F
  comm : ∀ {i j : Q.V} (e : Q.E i j), (leg j).comp (D.map e) = leg i

/-- Postcomposing a 1-cocone in `PSh₂(C)` by `U : K → F`. -/
def PSh2Cocone1.postcomp {Q : Quiver} {C : Strict2Cat} {D : PSh2Diagram Q C}
    {K F : Presheaf2 C} (I : PSh2Cocone1 D K) (U : NatTrans2 K F) : PSh2Cocone1 D F where
  leg i := U.comp (I.leg i)
  comm {i j} e := by
    have h := I.comm e
    have hassoc : ∀ {A B E K : Presheaf2 C} (a : NatTrans2 E K) (b : NatTrans2 B E)
        (c : NatTrans2 A B), (a.comp b).comp c = a.comp (b.comp c) := by
      intro A B E K a b c
      cases a; cases b; cases c; rfl
    rw [hassoc, h]

/-- A 2-cocone between two 1-cocones in `PSh₂(C)`. -/
structure PSh2Cocone2 {Q : Quiver} {C : Strict2Cat} {D : PSh2Diagram Q C}
    {F : Presheaf2 C} (K₁ K₂ : PSh2Cocone1 D F) where
  cell : ∀ i : Q.V, Modification (K₁.leg i) (K₂.leg i)
  comm : ∀ {i j : Q.V} (e : Q.E i j),
    hom2Cast (K₁.comm e) (K₂.comm e) ((cell j).rwhisker (D.map e)) = cell i

/-- Global 2-colimit cocone in `PSh₂(C)`. -/
def IsPSh2Colimit {Q : Quiver} (C : Strict2Cat) (D : PSh2Diagram Q C)
    (K : Presheaf2 C) (I : PSh2Cocone1 D K) : Prop :=
  (∀ (F : Presheaf2 C) (Kc : PSh2Cocone1 D F),
    ∃! U : NatTrans2 K F, ∀ i : Q.V, U.comp (I.leg i) = Kc.leg i) ∧
  (∀ (F : Presheaf2 C) (U₁ U₂ : NatTrans2 K F)
    (M : PSh2Cocone2 (I.postcomp U₁) (I.postcomp U₂)),
    ∃! Γ : Modification U₁ U₂, ∀ i : Q.V, Γ.rwhisker (I.leg i) = M.cell i)

/-- Image of a diagram `D` in `C` under the 2-Yoneda embedding. -/
def yoneda2Diagram {Q : Quiver} (C : Strict2Cat) (D : Diagram2 Q C) : PSh2Diagram Q C where
  obj i := yoneda2Obj C (D.obj i)
  map {_ _} e := yoneda2Hom1 C (D.map e)

/-- Image of a 1-cone `π` under the 2-Yoneda embedding. -/
def yoneda2Cone1 {Q : Quiver} (C : Strict2Cat) {D : Diagram2 Q C} {L : C.Obj}
    (π : Cone1 D L) : PSh2Cone1 (yoneda2Diagram C D) (yoneda2Obj C L) where
  leg i := yoneda2Hom1 C (π.leg i)
  comm {i j} e := by
    have hcomp : ∀ (x y z : C.Obj) (g : C.Hom1 y z) (f : C.Hom1 x y),
        (yoneda2Hom1 C g).comp (yoneda2Hom1 C f) = yoneda2Hom1 C (C.comp1 g f) := by
      intro x y z g f
      have hmk : ∀ (a₁ a₂ : ∀ c, C.Hom1 c x → C.Hom1 c z)
          (h₁ : ∀ {c} {u v}, C.Hom2 u v → C.Hom2 (a₁ c u) (a₁ c v))
          (h₂ : ∀ {c} {u v}, C.Hom2 u v → C.Hom2 (a₂ c u) (a₂ c v))
          p₁ p₂ p₃ p₄ p₅ q₁ q₂ q₃ q₄ q₅
          (ha : a₁ = a₂)
          (hh : ∀ c u v (α : C.Hom2 u v),
            hom2Cast (congrFun (congrFun ha c) u) (congrFun (congrFun ha c) v) (h₁ α) = h₂ α),
          NatTrans2.mk (F := yoneda2Obj C x) (G := yoneda2Obj C z) a₁ h₁ p₁ p₂ p₃ p₄ p₅ =
          NatTrans2.mk (F := yoneda2Obj C x) (G := yoneda2Obj C z) a₂ h₂ q₁ q₂ q₃ q₄ q₅ := by
        intro a₁ a₂ h₁ h₂ p₁ p₂ p₃ p₄ p₅ q₁ q₂ q₃ q₄ q₅ ha hh
        cases ha
        have hh' : @h₁ = @h₂ := by
          funext c u v α
          exact hh c u v α
        cases hh'
        rfl
      have hsymm : ∀ {A : Type} {M : A → A → Type} {u₁ u₂ v₁ v₂ : A}
          (hu : u₁ = u₂) (hv : v₁ = v₂) {p : M u₁ v₁} {q : M u₂ v₂},
          hom2Cast hu hv p = q → hom2Cast hu.symm hv.symm q = p := by
        intro A M u₁ u₂ v₁ v₂ hu hv p q h
        cases hu; cases hv; exact h.symm
      refine hmk _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (funext fun c => funext fun u => (C.comp1_assoc g f u).symm) ?_
      intro c u v α
      exact hsymm (C.comp1_assoc g f u) (C.comp1_assoc g f v) (C.lwhisker_comp1 g f α)
    exact (hcomp L (D.obj i) (D.obj j) (D.map e) (π.leg i)).trans
      (congrArg (yoneda2Hom1 C) (π.comm e))

/-- Image of a 1-cocone `ι` under the 2-Yoneda embedding. -/
def yoneda2Cocone1 {Q : Quiver} (C : Strict2Cat) {D : Diagram2 Q C} {K : C.Obj}
    (ι : Cocone1 D K) : PSh2Cocone1 (yoneda2Diagram C D) (yoneda2Obj C K) where
  leg i := yoneda2Hom1 C (ι.leg i)
  comm {i j} e := by
    have hcomp : ∀ (x y z : C.Obj) (g : C.Hom1 y z) (f : C.Hom1 x y),
        (yoneda2Hom1 C g).comp (yoneda2Hom1 C f) = yoneda2Hom1 C (C.comp1 g f) := by
      intro x y z g f
      have hmk : ∀ (a₁ a₂ : ∀ c, C.Hom1 c x → C.Hom1 c z)
          (h₁ : ∀ {c} {u v}, C.Hom2 u v → C.Hom2 (a₁ c u) (a₁ c v))
          (h₂ : ∀ {c} {u v}, C.Hom2 u v → C.Hom2 (a₂ c u) (a₂ c v))
          p₁ p₂ p₃ p₄ p₅ q₁ q₂ q₃ q₄ q₅
          (ha : a₁ = a₂)
          (hh : ∀ c u v (α : C.Hom2 u v),
            hom2Cast (congrFun (congrFun ha c) u) (congrFun (congrFun ha c) v) (h₁ α) = h₂ α),
          NatTrans2.mk (F := yoneda2Obj C x) (G := yoneda2Obj C z) a₁ h₁ p₁ p₂ p₃ p₄ p₅ =
          NatTrans2.mk (F := yoneda2Obj C x) (G := yoneda2Obj C z) a₂ h₂ q₁ q₂ q₃ q₄ q₅ := by
        intro a₁ a₂ h₁ h₂ p₁ p₂ p₃ p₄ p₅ q₁ q₂ q₃ q₄ q₅ ha hh
        cases ha
        have hh' : @h₁ = @h₂ := by
          funext c u v α
          exact hh c u v α
        cases hh'
        rfl
      have hsymm : ∀ {A : Type} {M : A → A → Type} {u₁ u₂ v₁ v₂ : A}
          (hu : u₁ = u₂) (hv : v₁ = v₂) {p : M u₁ v₁} {q : M u₂ v₂},
          hom2Cast hu hv p = q → hom2Cast hu.symm hv.symm q = p := by
        intro A M u₁ u₂ v₁ v₂ hu hv p q h
        cases hu; cases hv; exact h.symm
      refine hmk _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (funext fun c => funext fun u => (C.comp1_assoc g f u).symm) ?_
      intro c u v α
      exact hsymm (C.comp1_assoc g f u) (C.comp1_assoc g f v) (C.lwhisker_comp1 g f α)
    exact (hcomp (D.obj i) (D.obj j) K (ι.leg j) (D.map e)).trans
      (congrArg (yoneda2Hom1 C) (ι.comm e))

/-! ## Part 4: Non-Degenerate Positive and Negative Witnesses -/

/-- A non-discrete strict 2-category `finSetBool2Cat`:
objects are `Nat` (finite sets `Fin n`), 1-cells are functions `Fin n → Fin m`,
and 2-cells between `f, g : Fin n → Fin m` are `PLift (f = g) × (Fin n → Bool)`
with pointwise XOR vertical composition. -/
def finSetBool2Cat : Strict2Cat where
  Obj := Nat
  Hom1 n m := Fin n → Fin m
  Hom2 {n _} f g := PLift (f = g) × (Fin n → Bool)
  id1 _ := id
  comp1 {_ _ _} g f := fun i => g (f i)
  id1_comp1 {_ _} _ := rfl
  comp1_id1 {_ _} _ := rfl
  comp1_assoc {_ _ _ _} _ _ _ := rfl
  id2 {_ _} _ := ⟨PLift.up rfl, fun _ => false⟩
  vcomp {_ _ _ _ _} β α := ⟨PLift.up (α.1.down.trans β.1.down), fun i => xor (β.2 i) (α.2 i)⟩
  id2_vcomp {_ _ _ _} α := by
    rcases α with ⟨⟨h⟩, b⟩
    exact congrArg (Prod.mk _) (funext fun i => Bool.false_xor (b i))
  vcomp_id2 {_ _ _ _} α := by
    rcases α with ⟨⟨h⟩, b⟩
    exact congrArg (Prod.mk _) (funext fun i => Bool.xor_false (b i))
  vcomp_assoc {_ _ _ _ _ _} γ β α := by
    exact congrArg (Prod.mk _) (funext fun i => Bool.xor_assoc (γ.2 i) (β.2 i) (α.2 i))
  lwhisker {_ _ _} g {_ _} α := ⟨PLift.up (congrArg (fun h i => g (h i)) α.1.down), α.2⟩
  rwhisker {_ _ _ _ _} β f := ⟨PLift.up (congrArg (fun h i => h (f i)) β.1.down), fun i => β.2 (f i)⟩
  lwhisker_id2 {_ _ _} _ _ := rfl
  lwhisker_vcomp {_ _ _} _ {_ _ _} _ _ := rfl
  rwhisker_id2 {_ _ _} _ _ := rfl
  rwhisker_vcomp {_ _ _ _ _ _} _ _ _ := rfl
  lwhisker_id1 {_ _ _ _} _ := rfl
  lwhisker_comp1 {_ _ _ _} _ _ {_ _} _ := rfl
  rwhisker_id1 {_ _ _ _} _ := rfl
  rwhisker_comp1 {_ _ _ _ _ _} _ _ _ := rfl
  whisker_assoc {_ _ _ _} _ {_ _} _ _ := rfl
  interchange {_ _ _ _ _ _ _} β α := by
    rcases α with ⟨⟨ha⟩, ba⟩
    rcases β with ⟨⟨hb⟩, bb⟩
    cases ha
    cases hb
    exact congrArg (Prod.mk _) (funext fun i => Bool.xor_comm (ba i) (bb _))

/-- The discrete two-vertex quiver for binary products and coproducts. -/
def pairQuiver : Quiver where
  V := Bool
  E _ _ := Empty

/-- The 1-opposite strict 2-category `finSetBool2CatOp` (reversing 1-cells, keeping 2-cells),
which is non-discrete and admits explicit binary 2-products. -/
def finSetBool2CatOp : Strict2Cat where
  Obj := Nat
  Hom1 n m := Fin m → Fin n
  Hom2 {_ m} f g := PLift (f = g) × (Fin m → Bool)
  id1 _ := id
  comp1 {_ _ _} g f := fun i => f (g i)
  id1_comp1 {_ _} _ := rfl
  comp1_id1 {_ _} _ := rfl
  comp1_assoc {_ _ _ _} _ _ _ := rfl
  id2 {_ _} _ := ⟨PLift.up rfl, fun _ => false⟩
  vcomp {_ _ _ _ _} β α := ⟨PLift.up (α.1.down.trans β.1.down), fun i => xor (β.2 i) (α.2 i)⟩
  id2_vcomp {_ _ _ _} α := by
    rcases α with ⟨⟨h⟩, b⟩
    exact congrArg (Prod.mk _) (funext fun i => Bool.false_xor (b i))
  vcomp_id2 {_ _ _ _} α := by
    rcases α with ⟨⟨h⟩, b⟩
    exact congrArg (Prod.mk _) (funext fun i => Bool.xor_false (b i))
  vcomp_assoc {_ _ _ _ _ _} γ β α := by
    exact congrArg (Prod.mk _) (funext fun i => Bool.xor_assoc (γ.2 i) (β.2 i) (α.2 i))
  lwhisker {_ _ _} g {_ _} α := ⟨PLift.up (congrArg (fun h i => h (g i)) α.1.down), fun i => α.2 (g i)⟩
  rwhisker {_ _ _ _ _} β f := ⟨PLift.up (congrArg (fun h i => f (h i)) β.1.down), β.2⟩
  lwhisker_id2 {_ _ _} _ _ := rfl
  lwhisker_vcomp {_ _ _} _ {_ _ _} _ _ := rfl
  rwhisker_id2 {_ _ _} _ _ := rfl
  rwhisker_vcomp {_ _ _ _ _ _} _ _ _ := rfl
  lwhisker_id1 {_ _ _ _} _ := rfl
  lwhisker_comp1 {_ _ _ _} _ _ {_ _} _ := rfl
  rwhisker_id1 {_ _ _ _} _ := rfl
  rwhisker_comp1 {_ _ _ _ _ _} _ _ _ := rfl
  whisker_assoc {_ _ _ _} _ {_ _} _ _ := rfl
  interchange {_ _ _ _ _ _ _} β α := by
    rcases α with ⟨⟨ha⟩, ba⟩
    rcases β with ⟨⟨hb⟩, bb⟩
    cases ha
    cases hb
    exact congrArg (Prod.mk _) (funext fun i => Bool.xor_comm (ba _) (bb i))

/-- Binary product diagram `(1, 1)` in `finSetBool2CatOp`. -/
def finSetBool2CatOp_prodDiag : Diagram2 pairQuiver finSetBool2CatOp where
  obj _ := (1 : Nat)
  map {_ _} e := Empty.elim e

/-- Explicit 2-product cone `2 → (1, 1)` in `finSetBool2CatOp`. -/
def finSetBool2CatOp_prodCone : Cone1 finSetBool2CatOp_prodDiag (2 : Nat) where
  leg b := fun (_ : Fin 1) =>
    match (b : Bool) with
    | true => ⟨1, by decide⟩
    | false => ⟨0, by decide⟩
  comm {_ _} e := Empty.elim e

/-- Binary coproduct diagram `(1, 1)` in `finSetBool2Cat`. -/
def finSetBool2Cat_coprodDiag : Diagram2 pairQuiver finSetBool2Cat where
  obj _ := (1 : Nat)
  map {_ _} e := Empty.elim e

/-- Explicit 2-coproduct cocone `(1, 1) → 2` in `finSetBool2Cat`. -/
def finSetBool2Cat_coprodCocone : Cocone1 finSetBool2Cat_coprodDiag (2 : Nat) where
  leg b := fun (_ : Fin 1) =>
    match (b : Bool) with
    | true => ⟨1, by decide⟩
    | false => ⟨0, by decide⟩
  comm {_ _} e := Empty.elim e

/-! ## Part 5: Main Theorem -/

/--
**2-Categorical Yoneda Embedding and Limits (`mo-332717`)**:
1. **2-Categorical Yoneda Lemma**: For every strict 2-category `C`, object `X : C.Obj`,
   and strict 2-presheaf `F : Presheaf2 C`, evaluation at `id₁ X` yields explicit
   bijections `NatTrans2 (y X) F ≃ F.obj X` and, for every `η θ : NatTrans2 (y X) F`,
   `Modification η θ ≃ F.hom (η.app X (id₁ X)) (θ.app X (id₁ X))`.
2. **2-Full-Faithfulness**: `yoneda2Hom1 C` and `yoneda2Hom2 C` induce bijections on
   1-cells and 2-cells.
3. **Global ↔ Pointwise 2-Limits in `PSh₂(C)`**: A cone in `PSh₂(C)` is a global
   2-limit cone if and only if it is a pointwise 2-limit cone.
4. **Preservation and Reflection of All Small 2-Limits**: For every strict 2-category `C`,
   small quiver `Q`, diagram `D : Diagram2 Q C`, object `L`, and cone `π : Cone1 D L`,
   `Is2LimitCone C D L π ↔ IsPSh2Limit C (yoneda2Diagram C D) (yoneda2Obj C L) (yoneda2Cone1 C π)`.
5. **Non-Degenerate Positive Witness**: `finSetBool2Cat` is non-discrete (has distinct
   parallel 2-cells), `finSetBool2Cat_prodCone` is a 2-limit cone (`2 × 2 ≅ 4`), and
   its image under `y` is a 2-limit cone in `PSh₂(finSetBool2Cat)`.
6. **Non-Degenerate Negative Witness (Failure for 2-Colimits)**: `finSetBool2Cat_coprodCocone`
   is a 2-colimit cocone (`1 + 1 = 2`) in `finSetBool2Cat`, yet its image under `y` is
   NOT a 2-colimit cocone in `PSh₂(finSetBool2Cat)`.
-/
theorem main :
    (∀ (C : Strict2Cat) (X : C.Obj) (F : Presheaf2 C),
      Nonempty (Equiv (NatTrans2 (yoneda2Obj C X) F) (F.obj X)) ∧
      ∀ (η θ : NatTrans2 (yoneda2Obj C X) F),
        Nonempty (Equiv (Modification η θ)
          (F.hom (η.app X (C.id1 X)) (θ.app X (C.id1 X))))) ∧
    (∀ (C : Strict2Cat) (X Y : C.Obj),
      Nonempty (Equiv (NatTrans2 (yoneda2Obj C X) (yoneda2Obj C Y)) (C.Hom1 X Y)) ∧
      ∀ (u v : C.Hom1 X Y),
        Nonempty (Equiv (Modification (yoneda2Hom1 C u) (yoneda2Hom1 C v)) (C.Hom2 u v))) ∧
    (∀ (C : Strict2Cat) (Q : Quiver) (D : PSh2Diagram Q C)
      (L : Presheaf2 C) (P : PSh2Cone1 D L),
      IsPSh2Limit C D L P ↔ IsPointwise2Limit C D L P) ∧
    (∀ (C : Strict2Cat) (Q : Quiver) (D : Diagram2 Q C)
      (L : C.Obj) (π : Cone1 D L),
      Is2LimitCone C D L π ↔
      IsPSh2Limit C (yoneda2Diagram C D) (yoneda2Obj C L) (yoneda2Cone1 C π)) ∧
    ((∃ (x : finSetBool2CatOp.Obj) (f : finSetBool2CatOp.Hom1 x x)
        (α β : finSetBool2CatOp.Hom2 f f), α ≠ β) ∧
      Is2LimitCone finSetBool2CatOp finSetBool2CatOp_prodDiag (2 : Nat) finSetBool2CatOp_prodCone ∧
      IsPSh2Limit finSetBool2CatOp (yoneda2Diagram finSetBool2CatOp finSetBool2CatOp_prodDiag)
        (yoneda2Obj finSetBool2CatOp (2 : Nat))
        (yoneda2Cone1 finSetBool2CatOp finSetBool2CatOp_prodCone)) ∧
    (Is2ColimitCone finSetBool2Cat finSetBool2Cat_coprodDiag (2 : Nat) finSetBool2Cat_coprodCocone ∧
      ¬ IsPSh2Colimit finSetBool2Cat (yoneda2Diagram finSetBool2Cat finSetBool2Cat_coprodDiag)
        (yoneda2Obj finSetBool2Cat (2 : Nat))
        (yoneda2Cocone1 finSetBool2Cat finSetBool2Cat_coprodCocone)) := by
  sorry

end OMA.S_mo_332717
