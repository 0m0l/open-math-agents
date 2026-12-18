import Mathlib.Logic.Basic

/-!
# Recognition Principle for 2-Categories via Makkai Anafunctors (`mo-160690`)

First-principles, choice-free formalization of the anafunctor recognition principle for
2-truncated quasicategories (weak Kan complexes with unique inner 3-horn fillers and
inner 4-horn fillers):

1. Every 2-truncated quasicategory `X` canonically equips the 1-arrows `Arrow1 X x y`
   and right-degenerate 2-cells `Cell2 X f f'` with a category structure `H x y`
   (vertical composition via unique `Λ³₂`-horn filling).
2. Without invoking `Classical.choice` to pick composites, the span of 2-simplices
   `H(y, z) × H(x, y) ← |Comp(x, y, z)| → H(x, z)` is a genuine **Makkai anafunctor**:
   the specification objects are `CompSpec X x y z`, the left leg `p` sends `σ ↦ (d₀ σ, d₂ σ)`
   and is a fully faithful, surjective-on-objects functor, and the right leg `q` sends
   `σ ↦ d₁ σ` and is a functor.
3. **Choice-Free Associator & Independence of Splitting**:
   - Any left-associated witness `(τ₁, τ₂)` and right-associated witness `(σ₁, σ₂)` over the
     same composable triple `(f, g, h)` yield canonically isomorphic composites
     `τ₂.edge02 ≅ σ₂.edge02` in `H x w`.
   - Any two splittings (sections `s₁, s₂` of `p`) induce naturally isomorphic composition
     functors `q ∘ s₁ ≅ q ∘ s₂`.
4. **Converse (Anafunctor Nerve)**: Every choice-free anafunctor composition system
   produces a 2-skeleton satisfying inner 2-horn filling, with any two fillers of the same
   inner 2-horn having canonically isomorphic composite edges.
-/

namespace OMA.S_mo_160690

/-! ### Section 1: First-Principles Categories, Functors, Natural Isomorphisms, and Anafunctors -/

/-- A small category in first-principles form. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Category operations on fixed object and morphism types `Obj` and `Hom`. -/
structure CatOps (Obj : Type) (Hom : Obj → Obj → Type) where
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Package `CatOps Obj Hom` as a `Cat` with definitionally fixed `Obj` and `Hom`. -/
def CatOps.toCat {Obj : Type} {Hom : Obj → Obj → Type} (ops : CatOps Obj Hom) : Cat where
  Obj := Obj
  Hom := Hom
  id := ops.id
  comp := ops.comp
  id_comp := ops.id_comp
  comp_id := ops.comp_id
  comp_assoc := ops.comp_assoc

/-- Product of two categories `C × D`. -/
def prodCat (C D : Cat) : Cat where
  Obj := C.Obj × D.Obj
  Hom A B := C.Hom A.1 B.1 × D.Hom A.2 B.2
  id A := (C.id A.1, D.id A.2)
  comp g f := (C.comp g.1 f.1, D.comp g.2 f.2)
  id_comp _ := Prod.ext (C.id_comp _) (D.id_comp _)
  comp_id _ := Prod.ext (C.comp_id _) (D.comp_id _)
  comp_assoc _ _ _ := Prod.ext (C.comp_assoc _ _ _) (D.comp_assoc _ _ _)

/-- A functor `F : C → D`. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Composition of functors `G ∘ F`. -/
def compFunctor {C D E : Cat} (G : Functor D E) (F : Functor C D) : Functor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- An isomorphism `X ≅ Y` in a category `C`. -/
structure Iso (C : Cat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id Y
  inv_hom : C.comp inv hom = C.id X

/-- A natural isomorphism `F ≅ G` between parallel functors `F, G : C → D`. -/
structure NatIso {C D : Cat} (F G : Functor C D) where
  app : ∀ X, Iso D (F.obj X) (G.obj X)
  naturality : ∀ {X Y} (f : C.Hom X Y),
    D.comp (app Y).hom (F.map f) = D.comp (G.map f) (app X).hom

/-- A functor `p : S → A` is fully faithful and surjective on objects (a Makkai weak equivalence). -/
structure IsFFSurj {S A : Cat} (p : Functor S A) : Prop where
  surj_obj : ∀ a : A.Obj, ∃ s : S.Obj, p.obj s = a
  full : ∀ {s₁ s₂ : S.Obj} (f : A.Hom (p.obj s₁) (p.obj s₂)),
    ∃ g : S.Hom s₁ s₂, p.map g = f
  faithful : ∀ {s₁ s₂ : S.Obj} (g₁ g₂ : S.Hom s₁ s₂),
    p.map g₁ = p.map g₂ → g₁ = g₂

/-- A Makkai anafunctor `A ↛ B`: a span `A ← S → B` with `p` fully faithful and surjective on objects. -/
structure Anafunctor (A B : Cat) where
  Spec : Cat
  p : Functor Spec A
  q : Functor Spec B
  p_ffsurj : IsFFSurj p

/-- A splitting (section) of an anafunctor `F : A ↛ B` is a functor `s : A → F.Spec` with `p ∘ s = id`. -/
structure AnafunctorSplitting {A B : Cat} (F : Anafunctor A B) where
  sect : Functor A F.Spec
  p_sect_obj : ∀ a, F.p.obj (sect.obj a) = a
  p_sect_map : ∀ {a₁ a₂} (f : A.Hom a₁ a₂),
    p_sect_obj a₁ ▸ p_sect_obj a₂ ▸ F.p.map (sect.map f) = f

/-! ### Section 2: First-Principles 2-Truncated Quasicategories (Simplicial 3-Skeleton + Horn Fillers) -/

/--
A simplicial 3-skeleton with face maps `d₀..dₙ` and degeneracy maps `s₀..sₙ` satisfying the
standard simplicial identities up to dimension 3.
-/
structure Simplicial3Skel where
  S0 : Type
  S1 : Type
  S2 : Type
  S3 : Type
  -- Dimension 1
  d1_0 : S1 → S0
  d1_1 : S1 → S0
  s0_0 : S0 → S1
  d1_0_s0_0 : ∀ x, d1_0 (s0_0 x) = x
  d1_1_s0_0 : ∀ x, d1_1 (s0_0 x) = x
  -- Dimension 2
  d2_0 : S2 → S1
  d2_1 : S2 → S1
  d2_2 : S2 → S1
  s1_0 : S1 → S2
  s1_1 : S1 → S2
  d1_0_d2_1 : ∀ σ, d1_0 (d2_1 σ) = d1_0 (d2_0 σ)
  d1_1_d2_1 : ∀ σ, d1_1 (d2_1 σ) = d1_1 (d2_2 σ)
  d1_0_d2_2 : ∀ σ, d1_0 (d2_2 σ) = d1_1 (d2_0 σ)
  d2_0_s1_0 : ∀ f, d2_0 (s1_0 f) = f
  d2_1_s1_0 : ∀ f, d2_1 (s1_0 f) = f
  d2_2_s1_0 : ∀ f, d2_2 (s1_0 f) = s0_0 (d1_1 f)
  d2_0_s1_1 : ∀ f, d2_0 (s1_1 f) = s0_0 (d1_0 f)
  d2_1_s1_1 : ∀ f, d2_1 (s1_1 f) = f
  d2_2_s1_1 : ∀ f, d2_2 (s1_1 f) = f
  s1_1_s0_0 : ∀ x, s1_1 (s0_0 x) = s1_0 (s0_0 x)
  -- Dimension 3
  d3_0 : S3 → S2
  d3_1 : S3 → S2
  d3_2 : S3 → S2
  d3_3 : S3 → S2
  s2_0 : S2 → S3
  s2_1 : S2 → S3
  s2_2 : S2 → S3
  d2_0_d3_1 : ∀ θ, d2_0 (d3_1 θ) = d2_0 (d3_0 θ)
  d2_0_d3_2 : ∀ θ, d2_0 (d3_2 θ) = d2_1 (d3_0 θ)
  d2_0_d3_3 : ∀ θ, d2_0 (d3_3 θ) = d2_2 (d3_0 θ)
  d2_1_d3_2 : ∀ θ, d2_1 (d3_2 θ) = d2_1 (d3_1 θ)
  d2_1_d3_3 : ∀ θ, d2_1 (d3_3 θ) = d2_2 (d3_1 θ)
  d2_2_d3_3 : ∀ θ, d2_2 (d3_3 θ) = d2_2 (d3_2 θ)
  -- Degeneracy identities in dimension 3
  d3_0_s2_0 : ∀ σ, d3_0 (s2_0 σ) = σ
  d3_1_s2_0 : ∀ σ, d3_1 (s2_0 σ) = σ
  d3_2_s2_0 : ∀ σ, d3_2 (s2_0 σ) = s1_0 (d2_1 σ)
  d3_3_s2_0 : ∀ σ, d3_3 (s2_0 σ) = s1_0 (d2_2 σ)
  d3_0_s2_1 : ∀ σ, d3_0 (s2_1 σ) = s1_0 (d2_0 σ)
  d3_1_s2_1 : ∀ σ, d3_1 (s2_1 σ) = σ
  d3_2_s2_1 : ∀ σ, d3_2 (s2_1 σ) = σ
  d3_3_s2_1 : ∀ σ, d3_3 (s2_1 σ) = s1_1 (d2_2 σ)
  d3_0_s2_2 : ∀ σ, d3_0 (s2_2 σ) = s1_1 (d2_0 σ)
  d3_1_s2_2 : ∀ σ, d3_1 (s2_2 σ) = s1_1 (d2_1 σ)
  d3_2_s2_2 : ∀ σ, d3_2 (s2_2 σ) = σ
  d3_3_s2_2 : ∀ σ, d3_3 (s2_2 σ) = σ

/--
A **2-truncated quasicategory** (Duskin nerve of a `(2,1)`-category):
- Every inner 2-horn `Λ²₁` has a filler (existence only; no choice function assumed!).
- Every inner 3-horn `Λ³₁` and `Λ³₂` has a **unique** filler (constructive data `fill` + `uniq`).
- Inner 4-horns `Λ⁴₁` and `Λ⁴₂` have fillers (3-coskeletality / coherence of 3-simplices).
-/
structure TwoTruncatedQuasicat extends Simplicial3Skel where
  /-- Inner 2-horn `Λ²₁` filling (existence only, without choosing a filler). -/
  horn2_1_exists : ∀ (f g : S1), d1_0 f = d1_1 g →
    ∃ σ : S2, d2_2 σ = f ∧ d2_0 σ = g
  /-- Unique inner 3-horn `Λ³₁` filler (given faces `d₀, d₂, d₃`). -/
  fill3_1 : ∀ (σ0 σ2 σ3 : S2),
    d2_0 σ2 = d2_1 σ0 → d2_0 σ3 = d2_2 σ0 → d2_2 σ3 = d2_2 σ2 → S3
  fill3_1_d0 : ∀ σ0 σ2 σ3 h1 h2 h3, d3_0 (fill3_1 σ0 σ2 σ3 h1 h2 h3) = σ0
  fill3_1_d2 : ∀ σ0 σ2 σ3 h1 h2 h3, d3_2 (fill3_1 σ0 σ2 σ3 h1 h2 h3) = σ2
  fill3_1_d3 : ∀ σ0 σ2 σ3 h1 h2 h3, d3_3 (fill3_1 σ0 σ2 σ3 h1 h2 h3) = σ3
  fill3_1_uniq : ∀ (θ₁ θ₂ : S3),
    d3_0 θ₁ = d3_0 θ₂ → d3_2 θ₁ = d3_2 θ₂ → d3_3 θ₁ = d3_3 θ₂ → θ₁ = θ₂
  /-- Unique inner 3-horn `Λ³₂` filler (given faces `d₀, d₁, d₃`). -/
  fill3_2 : ∀ (σ0 σ1 σ3 : S2),
    d2_0 σ1 = d2_0 σ0 → d2_0 σ3 = d2_2 σ0 → d2_1 σ3 = d2_2 σ1 → S3
  fill3_2_d0 : ∀ σ0 σ1 σ3 h1 h2 h3, d3_0 (fill3_2 σ0 σ1 σ3 h1 h2 h3) = σ0
  fill3_2_d1 : ∀ σ0 σ1 σ3 h1 h2 h3, d3_1 (fill3_2 σ0 σ1 σ3 h1 h2 h3) = σ1
  fill3_2_d3 : ∀ σ0 σ1 σ3 h1 h2 h3, d3_3 (fill3_2 σ0 σ1 σ3 h1 h2 h3) = σ3
  fill3_2_uniq : ∀ (θ₁ θ₂ : S3),
    d3_0 θ₁ = d3_0 θ₂ → d3_1 θ₁ = d3_1 θ₂ → d3_3 θ₁ = d3_3 θ₂ → θ₁ = θ₂
  /-- Inner 4-horn `Λ⁴₁` filling (producing the missing 3-face `θ₁`). -/
  horn4_1_fill : ∀ (θ0 θ2 θ3 θ4 : S3),
    d3_0 θ2 = d3_1 θ0 → d3_0 θ3 = d3_2 θ0 → d3_0 θ4 = d3_3 θ0 →
    d3_2 θ3 = d3_2 θ2 → d3_2 θ4 = d3_3 θ2 → d3_3 θ4 = d3_3 θ3 →
    ∃ θ1 : S3,
      d3_0 θ1 = d3_0 θ0 ∧ d3_1 θ1 = d3_1 θ2 ∧ d3_2 θ1 = d3_1 θ3 ∧ d3_3 θ1 = d3_1 θ4
  /-- Inner 4-horn `Λ⁴₂` filling (producing the missing 3-face `θ₂`). -/
  horn4_2_fill : ∀ (θ0 θ1 θ3 θ4 : S3),
    d3_0 θ1 = d3_0 θ0 → d3_0 θ3 = d3_2 θ0 → d3_0 θ4 = d3_3 θ0 →
    d3_1 θ3 = d3_2 θ1 → d3_1 θ4 = d3_3 θ1 → d3_3 θ4 = d3_3 θ3 →
    ∃ θ2 : S3,
      d3_0 θ2 = d3_1 θ0 ∧ d3_1 θ2 = d3_1 θ1 ∧ d3_2 θ2 = d3_2 θ3 ∧ d3_3 θ2 = d3_2 θ4

/-! ### Section 3: Hom-Objects, 2-Cells, and Anafunctor Composition Systems -/

/-- A 1-arrow `f : x → y` in `X`. -/
structure Arrow1 (X : TwoTruncatedQuasicat) (x y : X.S0) where
  edge : X.S1
  src : X.d1_1 edge = x
  tgt : X.d1_0 edge = y

/-- A 2-morphism `α : f ⇒ f'` in `H(x, y)` (right-degenerate 2-simplex). -/
structure Cell2 (X : TwoTruncatedQuasicat) {x y : X.S0} (f f' : Arrow1 X x y) where
  simp : X.S2
  src_edge : X.d2_2 simp = f.edge
  tgt_edge : X.d2_1 simp = f'.edge
  deg_edge : X.d2_0 simp = X.s0_0 y

/-- A 2-simplex `σ` with vertices `(x, y, z)`, serving as an object of `|Comp(x, y, z)|`. -/
structure CompSpec (X : TwoTruncatedQuasicat) (x y z : X.S0) where
  simp : X.S2
  v0 : X.d1_1 (X.d2_2 simp) = x
  v1 : X.d1_0 (X.d2_2 simp) = y
  v2 : X.d1_0 (X.d2_0 simp) = z

/-- The right-hand edge `d₂(σ) : x → y` of a composition witness `σ`. -/
def CompSpec.edge01 {X : TwoTruncatedQuasicat} {x y z : X.S0}
    (σ : CompSpec X x y z) : Arrow1 X x y :=
  ⟨X.d2_2 σ.simp, σ.v0, σ.v1⟩

/-- The left-hand edge `d₀(σ) : y → z` of a composition witness `σ`. -/
def CompSpec.edge12 {X : TwoTruncatedQuasicat} {x y z : X.S0}
    (σ : CompSpec X x y z) : Arrow1 X y z :=
  ⟨X.d2_0 σ.simp, (X.d1_0_d2_2 σ.simp).symm.trans σ.v1, σ.v2⟩

/-- The composite edge `d₁(σ) : x → z` of a composition witness `σ`. -/
def CompSpec.edge02 {X : TwoTruncatedQuasicat} {x y z : X.S0}
    (σ : CompSpec X x y z) : Arrow1 X x z :=
  ⟨X.d2_1 σ.simp, (X.d1_1_d2_1 σ.simp).trans σ.v0, (X.d1_0_d2_1 σ.simp).trans σ.v2⟩

/--
A choice-free anafunctor composition system: a type of objects `Obj`, hom-categories `H x y`,
and Makkai composition anafunctors `Comp x y z : H y z × H x y ↛ H x z`.
-/
structure AnaCompSystem where
  Obj : Type
  H : Obj → Obj → Cat
  Comp : ∀ x y z, Anafunctor (prodCat (H y z) (H x y)) (H x z)

/-! ### Main Theorem -/

/--
Main theorem for `mo-160690` (Recognition Principle for 2-Categories via Makkai Anafunctors):

1. **Choice-Free Hom-Categories & Composition Anafunctors**: For every 2-truncated
   quasicategory `X`, there exist hom-category operations `H x y` on `(Arrow1 X x y, Cell2 X)`
   and Makkai composition anafunctors `C x y z : H y z × H x y ↛ H x z` whose specification
   objects are `CompSpec X x y z` (with `p(σ) = (d₀ σ, d₂ σ)` and `q(σ) = d₁ σ`), satisfying:
   - (Associator) Given any composable triple `(f, g, h)` and any left-associated witness
     pair `(τ₁, τ₂)` and right-associated witness pair `(σ₁, σ₂)` over `(f, g, h)`, there is
     an isomorphism `τ₂.edge02 ≅ σ₂.edge02` in `(H x w).toCat`.
   - (Splitting Independence) For any two splittings `s₁, s₂` of `C x y z`, the induced
     composition functors `C.q ∘ s₁.sect` and `C.q ∘ s₂.sect` are naturally isomorphic.
2. **Converse (Anafunctor Nerve Inner 2-Horn Filling)**: For every `AnaCompSystem` `A`,
   every composable pair `(g, f)` in `(A.H y z).Obj × (A.H x y).Obj` admits a 2-simplex filler
   `σ : (A.Comp x y z).Spec.Obj` with `(A.Comp x y z).p.obj σ = (g, f)`, and any two fillers
   `σ₁, σ₂` over `(g, f)` have isomorphic composites `(A.Comp x y z).q.obj σ₁ ≅ (A.Comp x y z).q.obj σ₂`
   in `A.H x z`.
-/
theorem main :
    (∀ X : TwoTruncatedQuasicat,
      ∃ (H : ∀ x y : X.S0, CatOps (Arrow1 X x y) (Cell2 X))
        (C : ∀ x y z : X.S0,
          Anafunctor (prodCat (H y z).toCat (H x y).toCat) (H x z).toCat),
        (∀ x y z, ∃ (specOps : CatOps (CompSpec X x y z)
            (fun σ₁ σ₂ => Cell2 X σ₁.edge12 σ₂.edge12 × Cell2 X σ₁.edge01 σ₂.edge01)),
          (C x y z).Spec = specOps.toCat) ∧
        (∀ (x y z : X.S0) (σ : CompSpec X x y z)
           (hEq : (C x y z).Spec.Obj = CompSpec X x y z),
          (C x y z).p.obj (hEq.symm ▸ σ) = (σ.edge12, σ.edge01) ∧
          (C x y z).q.obj (hEq.symm ▸ σ) = σ.edge02) ∧
        (∀ (x y z w : X.S0)
           (τ₁ : CompSpec X x y z) (τ₂ : CompSpec X x z w)
           (σ₁ : CompSpec X y z w) (σ₂ : CompSpec X x y w),
           τ₁.edge01 = σ₂.edge01 →
           τ₁.edge12 = σ₁.edge01 →
           τ₂.edge12 = σ₁.edge12 →
           τ₂.edge01 = τ₁.edge02 →
           σ₂.edge12 = σ₁.edge02 →
           Nonempty (Iso (H x w).toCat τ₂.edge02 σ₂.edge02)) ∧
        (∀ (x y z : X.S0) (s₁ s₂ : AnafunctorSplitting (C x y z)),
          Nonempty (NatIso (compFunctor (C x y z).q s₁.sect)
            (compFunctor (C x y z).q s₂.sect)))) ∧
    (∀ (A : AnaCompSystem) (x y z : A.Obj) (g : (A.H y z).Obj) (f : (A.H x y).Obj),
      (∃ σ : (A.Comp x y z).Spec.Obj, (A.Comp x y z).p.obj σ = (g, f)) ∧
      (∀ σ₁ σ₂ : (A.Comp x y z).Spec.Obj,
        (A.Comp x y z).p.obj σ₁ = (g, f) →
        (A.Comp x y z).p.obj σ₂ = (g, f) →
        Nonempty (Iso (A.H x z) ((A.Comp x y z).q.obj σ₁) ((A.Comp x y z).q.obj σ₂)))) := by
  sorry

end OMA.S_mo_160690
