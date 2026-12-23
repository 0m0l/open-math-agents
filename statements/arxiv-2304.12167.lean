import Mathlib

/-!
# Mating equivalences for adjunctible 1-morphisms in a Cat-enriched bicategory

Source: https://arxiv.org/abs/2304.12167, unlabelled `Proposition` following the
definition of `f \simdual g` (Section 2, just before `Definition \ref{def:mates}`).

For a `k`-morphism `f : x → y` in an `n`-category with right adjoint `(f^R, ε, η)` and
any `k`-morphisms `g : z → x`, `h : z → y`, the mating functor
`Φ^f_{g,h} : Hom(f ∘ g, h) → Hom(g, f^R ∘ h)`, `N ↦ (id_{f^R} ∘ N) • (η ∘ id_g)`,
is an equivalence of `(n - k - 1)`-categories, with inverse
`M ↦ (ε ∘ id_h) • (id_f ∘ M)`.
Similarly, for any `g : x → z`, `h : y → z`, the mating functor
`Ψ^f_{g,h} : Hom(g ∘ f^R, h) → Hom(g, h ∘ f)`, `N ↦ (N ∘ id_f) • (id_g ∘ η)`,
is an equivalence of `(n - k - 1)`-categories, with inverse
`M ↦ (id_h ∘ ε) • (M ∘ id_{f^R})`.

Conventions:
- We formalize the `n = 3, k = 1` case (where `Hom`-categories are genuine 1-categories,
  not sets as in Mathlib's `CategoryTheory.Bicategory.Adjunction`) as a `Cat`-enriched
  bicategory: a `CategoryTheory.Bicategory C` equipped with a `Category` structure on
  each 2-morphism type `f ⟶ g` (representing 3-morphisms), functorial vertical
  composition `hcomp` and whiskerings `whiskerL3`, `whiskerR3`, and naturality of the
  associator, unitors, interchange law, and 2-cell composition/whiskering laws with
  respect to 3-morphisms.
- Mathlib's `Bicategory` uses diagram-order composition `g ≫ f` for the paper's `f ∘ g`.
  For `f : x ⟶ y`, a right adjoint `(fR : y ⟶ x, η : 𝟙 x ⟶ f ≫ fR, ε : fR ≫ f ⟶ 𝟙 y)`
  satisfies the two snake identities up to invertible 3-morphisms `sL` and `sR` (NOT
  equalities of 2-morphisms).
- `theorem main` exhibits BOTH `Φ^f_{g,h}` and `Ψ^f_{g,h}` as explicit
  `CategoryTheory.Equivalence`s of `Hom`-categories whose forward functors and inverse
  functors are given by the exact mating formulas from the proposition and its proof.

Note on minor typo in the paper's proof: for `(Ψ^f_{g,h})^{-1}` the paper writes
`(id_g ∘ ε) • (- ∘ id_{f^R})`; the codomain is `Hom(g ∘ f^R, h)`, so the identity is
`id_h` rather than `id_g`, giving `(id_h ∘ ε) • (M ∘ id_{f^R})`.

Not stated: higher `n > 3` weak `n`-categories (tricategories/∞-categories),
`prop:coherenceDualiz`, and `propRedundancyDD`.

Credit: @yhay81
-/

open CategoryTheory Bicategory

namespace OMA.S_arxiv_2304_12167

/-- A `Cat`-enriched bicategory (model of a 3-category with strict 2-cell coherence
equations and arbitrary 3-morphisms between 2-morphisms): a `Bicategory` whose 2-morphism
types carry `Category` structures with functorial composition and whiskering satisfying
naturality of the bicategory coherence laws with respect to 3-morphisms. -/
class CatBicategory.{t, w, v, u} (C : Type u) extends Bicategory.{w, v, u} C where
  hom2Cat : ∀ {a b : C} (f g : a ⟶ b), Category.{t} (f ⟶ g)
  hcomp : ∀ {a b : C} {f g h : a ⟶ b} {η η' : f ⟶ g} {θ θ' : g ⟶ h},
    letI := hom2Cat f g; letI := hom2Cat g h; letI := hom2Cat f h
    (η ⟶ η') → (θ ⟶ θ') → ((η ≫ θ) ⟶ (η' ≫ θ'))
  whiskerL3 : ∀ {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} {η η' : g ⟶ h},
    letI := hom2Cat g h; letI := hom2Cat (f ≫ g) (f ≫ h)
    (η ⟶ η') → ((f ◁ η) ⟶ (f ◁ η'))
  whiskerR3 : ∀ {a b c : C} {f g : a ⟶ b} (h : b ⟶ c) {η η' : f ⟶ g},
    letI := hom2Cat f g; letI := hom2Cat (f ≫ h) (g ≫ h)
    (η ⟶ η') → ((η ▷ h) ⟶ (η' ▷ h))
  hcomp_id : ∀ {a b : C} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h),
    letI := hom2Cat f g; letI := hom2Cat g h; letI := hom2Cat f h
    hcomp (𝟙 η) (𝟙 θ) = 𝟙 (η ≫ θ)
  hcomp_comp : ∀ {a b : C} {f g h : a ⟶ b} {η₁ η₂ η₃ : f ⟶ g} {θ₁ θ₂ θ₃ : g ⟶ h},
    letI := hom2Cat f g; letI := hom2Cat g h; letI := hom2Cat f h
    ∀ (σ₁ : η₁ ⟶ η₂) (σ₂ : η₂ ⟶ η₃) (τ₁ : θ₁ ⟶ θ₂) (τ₂ : θ₂ ⟶ θ₃),
      hcomp (σ₁ ≫ σ₂) (τ₁ ≫ τ₂) = hcomp σ₁ τ₁ ≫ hcomp σ₂ τ₂
  whiskerL3_id : ∀ {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h),
    letI := hom2Cat g h; letI := hom2Cat (f ≫ g) (f ≫ h)
    whiskerL3 f (𝟙 η) = 𝟙 (f ◁ η)
  whiskerL3_comp : ∀ {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} {η₁ η₂ η₃ : g ⟶ h},
    letI := hom2Cat g h; letI := hom2Cat (f ≫ g) (f ≫ h)
    ∀ (σ₁ : η₁ ⟶ η₂) (σ₂ : η₂ ⟶ η₃),
      whiskerL3 f (σ₁ ≫ σ₂) = whiskerL3 f σ₁ ≫ whiskerL3 f σ₂
  whiskerR3_id : ∀ {a b c : C} {f g : a ⟶ b} (h : b ⟶ c) (η : f ⟶ g),
    letI := hom2Cat f g; letI := hom2Cat (f ≫ h) (g ≫ h)
    whiskerR3 h (𝟙 η) = 𝟙 (η ▷ h)
  whiskerR3_comp : ∀ {a b c : C} {f g : a ⟶ b} (h : b ⟶ c) {η₁ η₂ η₃ : f ⟶ g},
    letI := hom2Cat f g; letI := hom2Cat (f ≫ h) (g ≫ h)
    ∀ (σ₁ : η₁ ⟶ η₂) (σ₂ : η₂ ⟶ η₃),
      whiskerR3 h (σ₁ ≫ σ₂) = whiskerR3 h σ₁ ≫ whiskerR3 h σ₂
  hcomp_assoc_nat : ∀ {a b : C} {f g h k : a ⟶ b}
    {η η' : f ⟶ g} {θ θ' : g ⟶ h} {ζ ζ' : h ⟶ k},
    letI := hom2Cat f g; letI := hom2Cat g h; letI := hom2Cat h k
    letI := hom2Cat f h; letI := hom2Cat g k; letI := hom2Cat f k
    ∀ (σ : η ⟶ η') (τ : θ ⟶ θ') (υ : ζ ⟶ ζ'),
      hcomp (hcomp σ τ) υ ≫ eqToHom (Category.assoc η' θ' ζ') =
        eqToHom (Category.assoc η θ ζ) ≫ hcomp σ (hcomp τ υ)
  hcomp_id_comp_nat : ∀ {a b : C} {f g : a ⟶ b} {η η' : f ⟶ g},
    letI := hom2Cat f f; letI := hom2Cat f g
    ∀ (σ : η ⟶ η'),
      hcomp (𝟙 (𝟙 f)) σ ≫ eqToHom (Category.id_comp η') =
        eqToHom (Category.id_comp η) ≫ σ
  hcomp_comp_id_nat : ∀ {a b : C} {f g : a ⟶ b} {η η' : f ⟶ g},
    letI := hom2Cat g g; letI := hom2Cat f g
    ∀ (σ : η ⟶ η'),
      hcomp σ (𝟙 (𝟙 g)) ≫ eqToHom (Category.comp_id η') =
        eqToHom (Category.comp_id η) ≫ σ
  whiskerL3_hcomp_nat : ∀ {a b c : C} (f : a ⟶ b) {g h k : b ⟶ c}
    {η η' : g ⟶ h} {θ θ' : h ⟶ k},
    letI := hom2Cat g h; letI := hom2Cat h k; letI := hom2Cat g k
    letI := hom2Cat (f ≫ g) (f ≫ h); letI := hom2Cat (f ≫ h) (f ≫ k); letI := hom2Cat (f ≫ g) (f ≫ k)
    ∀ (σ : η ⟶ η') (τ : θ ⟶ θ'),
      whiskerL3 f (hcomp σ τ) ≫ eqToHom (Bicategory.whiskerLeft_comp f η' θ') =
        eqToHom (Bicategory.whiskerLeft_comp f η θ) ≫ hcomp (whiskerL3 f σ) (whiskerL3 f τ)
  whiskerR3_hcomp_nat : ∀ {a b c : C} {f g h : a ⟶ b} (k : b ⟶ c)
    {η η' : f ⟶ g} {θ θ' : g ⟶ h},
    letI := hom2Cat f g; letI := hom2Cat g h; letI := hom2Cat f h
    letI := hom2Cat (f ≫ k) (g ≫ k); letI := hom2Cat (g ≫ k) (h ≫ k); letI := hom2Cat (f ≫ k) (h ≫ k)
    ∀ (σ : η ⟶ η') (τ : θ ⟶ θ'),
      whiskerR3 k (hcomp σ τ) ≫ eqToHom (Bicategory.comp_whiskerRight η' θ' k) =
        eqToHom (Bicategory.comp_whiskerRight η θ k) ≫ hcomp (whiskerR3 k σ) (whiskerR3 k τ)
  whisker_exchange_nat : ∀ {a b c : C} {f g : a ⟶ b} {h k : b ⟶ c}
    {η η' : f ⟶ g} {θ θ' : h ⟶ k},
    letI := hom2Cat f g; letI := hom2Cat h k
    letI := hom2Cat (f ≫ h) (g ≫ h); letI := hom2Cat (g ≫ h) (g ≫ k)
    letI := hom2Cat (f ≫ h) (f ≫ k); letI := hom2Cat (f ≫ k) (g ≫ k)
    letI := hom2Cat (f ≫ h) (g ≫ k)
    ∀ (σ : η ⟶ η') (τ : θ ⟶ θ'),
      hcomp (whiskerL3 f τ) (whiskerR3 k σ) ≫ eqToHom (Bicategory.whisker_exchange η' θ') =
        eqToHom (Bicategory.whisker_exchange η θ) ≫ hcomp (whiskerR3 h σ) (whiskerL3 g τ)
  α_nat_mid : ∀ {a b c d : C} (f : a ⟶ b) {g g' : b ⟶ c} (h : c ⟶ d) {η η' : g ⟶ g'},
    letI := hom2Cat g g'
    letI := hom2Cat (f ≫ g) (f ≫ g')
    letI := hom2Cat ((f ≫ g) ≫ h) ((f ≫ g') ≫ h)
    letI := hom2Cat (f ≫ (g ≫ h)) (f ≫ (g' ≫ h))
    letI := hom2Cat ((f ≫ g) ≫ h) (f ≫ (g' ≫ h))
    letI := hom2Cat (g ≫ h) (g' ≫ h)
    letI := hom2Cat ((f ≫ g) ≫ h) (f ≫ (g ≫ h))
    letI := hom2Cat ((f ≫ g') ≫ h) (f ≫ (g' ≫ h))
    ∀ (σ : η ⟶ η'),
      hcomp (whiskerR3 h (whiskerL3 f σ)) (𝟙 (α_ f g' h).hom) ≫
          eqToHom (Bicategory.associator_naturality_middle f η' h) =
        eqToHom (Bicategory.associator_naturality_middle f η h) ≫
          hcomp (𝟙 (α_ f g h).hom) (whiskerL3 f (whiskerR3 h σ))
  α_nat_left : ∀ {a b c d : C} {f f' : a ⟶ b} (g : b ⟶ c) (h : c ⟶ d) {η η' : f ⟶ f'},
    letI := hom2Cat f f'
    letI := hom2Cat (f ≫ g) (f' ≫ g)
    letI := hom2Cat ((f ≫ g) ≫ h) ((f' ≫ g) ≫ h)
    letI := hom2Cat (f ≫ (g ≫ h)) (f' ≫ (g ≫ h))
    letI := hom2Cat ((f ≫ g) ≫ h) (f' ≫ (g ≫ h))
    letI := hom2Cat ((f ≫ g) ≫ h) (f ≫ (g ≫ h))
    letI := hom2Cat ((f' ≫ g) ≫ h) (f' ≫ (g ≫ h))
    ∀ (σ : η ⟶ η'),
      hcomp (whiskerR3 h (whiskerR3 g σ)) (𝟙 (α_ f' g h).hom) ≫
          eqToHom (Bicategory.associator_naturality_left η' g h) =
        eqToHom (Bicategory.associator_naturality_left η g h) ≫
          hcomp (𝟙 (α_ f g h).hom) (whiskerR3 (g ≫ h) σ)
  α_nat_right : ∀ {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} {η η' : h ⟶ h'},
    letI := hom2Cat h h'
    letI := hom2Cat (g ≫ h) (g ≫ h')
    letI := hom2Cat (f ≫ (g ≫ h)) (f ≫ (g ≫ h'))
    letI := hom2Cat ((f ≫ g) ≫ h) ((f ≫ g) ≫ h')
    letI := hom2Cat ((f ≫ g) ≫ h) (f ≫ (g ≫ h'))
    letI := hom2Cat ((f ≫ g) ≫ h) (f ≫ (g ≫ h))
    letI := hom2Cat ((f ≫ g) ≫ h') (f ≫ (g ≫ h'))
    ∀ (σ : η ⟶ η'),
      hcomp (whiskerL3 (f ≫ g) σ) (𝟙 (α_ f g h').hom) ≫
          eqToHom (Bicategory.associator_naturality_right f g η') =
        eqToHom (Bicategory.associator_naturality_right f g η) ≫
          hcomp (𝟙 (α_ f g h).hom) (whiskerL3 f (whiskerL3 g σ))
  lunit_nat : ∀ {a b : C} {f f' : a ⟶ b} {η η' : f ⟶ f'},
    letI := hom2Cat f f'
    letI := hom2Cat (𝟙 a ≫ f) (𝟙 a ≫ f')
    letI := hom2Cat (𝟙 a ≫ f) f'
    letI := hom2Cat (𝟙 a ≫ f) f
    letI := hom2Cat (𝟙 a ≫ f') f'
    ∀ (σ : η ⟶ η'),
      hcomp (whiskerL3 (𝟙 a) σ) (𝟙 (λ_ f').hom) ≫
          eqToHom (Bicategory.leftUnitor_naturality η') =
        eqToHom (Bicategory.leftUnitor_naturality η) ≫
          hcomp (𝟙 (λ_ f).hom) σ
  runit_nat : ∀ {a b : C} {f f' : a ⟶ b} {η η' : f ⟶ f'},
    letI := hom2Cat f f'
    letI := hom2Cat (f ≫ 𝟙 b) (f' ≫ 𝟙 b)
    letI := hom2Cat (f ≫ 𝟙 b) f'
    letI := hom2Cat (f ≫ 𝟙 b) f
    letI := hom2Cat (f' ≫ 𝟙 b) f'
    ∀ (σ : η ⟶ η'),
      hcomp (whiskerR3 (𝟙 b) σ) (𝟙 (ρ_ f').hom) ≫
          eqToHom (Bicategory.rightUnitor_naturality η') =
        eqToHom (Bicategory.rightUnitor_naturality η) ≫
          hcomp (𝟙 (ρ_ f).hom) σ

/-- A right adjoint `(fR, η, ε)` of a 1-morphism `f : x ⟶ y` in a `Cat`-enriched
bicategory, with snake identities holding up to invertible 3-morphisms `sL` and `sR`. -/
structure WeakRightAdj {C : Type*} [CatBicategory C] {x y : C} (f : x ⟶ y) where
  fR : y ⟶ x
  unit : 𝟙 x ⟶ f ≫ fR
  counit : fR ≫ f ⟶ 𝟙 y
  snakeL :
    letI := CatBicategory.hom2Cat f f
    ((λ_ f).inv ≫ (unit ▷ f) ≫ (α_ f fR f).hom ≫ (f ◁ counit) ≫ (ρ_ f).hom) ≅ 𝟙 f
  snakeR :
    letI := CatBicategory.hom2Cat fR fR
    ((ρ_ fR).inv ≫ (fR ◁ unit) ≫ (α_ fR f fR).inv ≫ (counit ▷ fR) ≫ (λ_ fR).hom) ≅ 𝟙 fR

/-- The mating functor `Φ^f_{g,h} : Hom(g ≫ f, h) ⥤ Hom(g, h ≫ fR)`
(in paper notation: `N ↦ (id_{f^R} ∘ N) • (η ∘ id_g)`). -/
def phiFunctor {C : Type*} [CatBicategory C] {x y z : C} (f : x ⟶ y)
    (adj : WeakRightAdj f) (g : z ⟶ x) (h : z ⟶ y) :
    letI := CatBicategory.hom2Cat (g ≫ f) h
    letI := CatBicategory.hom2Cat g (h ≫ adj.fR)
    (g ≫ f ⟶ h) ⥤ (g ⟶ h ≫ adj.fR) := by
  letI := CatBicategory.hom2Cat (g ≫ f) h
  letI := CatBicategory.hom2Cat g (h ≫ adj.fR)
  letI := CatBicategory.hom2Cat g (g ≫ 𝟙 x)
  letI := CatBicategory.hom2Cat (g ≫ 𝟙 x) (g ≫ (f ≫ adj.fR))
  letI := CatBicategory.hom2Cat (g ≫ (f ≫ adj.fR)) ((g ≫ f) ≫ adj.fR)
  letI := CatBicategory.hom2Cat ((g ≫ f) ≫ adj.fR) (h ≫ adj.fR)
  letI := CatBicategory.hom2Cat (g ≫ (f ≫ adj.fR)) (h ≫ adj.fR)
  letI := CatBicategory.hom2Cat (g ≫ 𝟙 x) (h ≫ adj.fR)
  exact
    { obj := fun N => (ρ_ g).inv ≫ (g ◁ adj.unit) ≫ (α_ g f adj.fR).inv ≫ (N ▷ adj.fR)
      map := fun σ => CatBicategory.hcomp (𝟙 _) (CatBicategory.hcomp (𝟙 _)
        (CatBicategory.hcomp (𝟙 _) (CatBicategory.whiskerR3 adj.fR σ)))
      map_id := fun N => by
        simp only [CatBicategory.whiskerR3_id, CatBicategory.hcomp_id]
      map_comp := fun σ τ => by
        simp only [CatBicategory.whiskerR3_comp]
        calc CatBicategory.hcomp (𝟙 _) (CatBicategory.hcomp (𝟙 _)
                (CatBicategory.hcomp (𝟙 _) (CatBicategory.whiskerR3 adj.fR σ ≫ CatBicategory.whiskerR3 adj.fR τ)))
            = CatBicategory.hcomp (𝟙 _ ≫ 𝟙 _) (CatBicategory.hcomp (𝟙 _ ≫ 𝟙 _)
                (CatBicategory.hcomp (𝟙 _ ≫ 𝟙 _) (CatBicategory.whiskerR3 adj.fR σ ≫ CatBicategory.whiskerR3 adj.fR τ))) := by
                simp only [Category.id_comp]
          _ = _ := by
                simp only [CatBicategory.hcomp_comp] }

/-- The inverse mating functor `(Φ^f_{g,h})^{-1} : Hom(g, h ≫ fR) ⥤ Hom(g ≫ f, h)`
(in paper notation: `M ↦ (ε ∘ id_h) • (id_f ∘ M)`). -/
def phiInvFunctor {C : Type*} [CatBicategory C] {x y z : C} (f : x ⟶ y)
    (adj : WeakRightAdj f) (g : z ⟶ x) (h : z ⟶ y) :
    letI := CatBicategory.hom2Cat g (h ≫ adj.fR)
    letI := CatBicategory.hom2Cat (g ≫ f) h
    (g ⟶ h ≫ adj.fR) ⥤ (g ≫ f ⟶ h) := by
  letI := CatBicategory.hom2Cat g (h ≫ adj.fR)
  letI := CatBicategory.hom2Cat (g ≫ f) h
  letI := CatBicategory.hom2Cat (g ≫ f) ((h ≫ adj.fR) ≫ f)
  letI := CatBicategory.hom2Cat ((h ≫ adj.fR) ≫ f) (h ≫ (adj.fR ≫ f))
  letI := CatBicategory.hom2Cat (h ≫ (adj.fR ≫ f)) (h ≫ 𝟙 y)
  letI := CatBicategory.hom2Cat (h ≫ 𝟙 y) h
  letI := CatBicategory.hom2Cat (h ≫ (adj.fR ≫ f)) h
  letI := CatBicategory.hom2Cat ((h ≫ adj.fR) ≫ f) h
  exact
    { obj := fun M => (M ▷ f) ≫ (α_ h adj.fR f).hom ≫ (h ◁ adj.counit) ≫ (ρ_ h).hom
      map := fun σ => CatBicategory.hcomp (CatBicategory.whiskerR3 f σ) (𝟙 _)
      map_id := fun M => by simp only [CatBicategory.whiskerR3_id, CatBicategory.hcomp_id]
      map_comp := fun σ τ => by
        simp only [CatBicategory.whiskerR3_comp]
        calc CatBicategory.hcomp (CatBicategory.whiskerR3 f σ ≫ CatBicategory.whiskerR3 f τ) (𝟙 _)
            = CatBicategory.hcomp (CatBicategory.whiskerR3 f σ ≫ CatBicategory.whiskerR3 f τ) (𝟙 _ ≫ 𝟙 _) := by
                simp only [Category.id_comp]
          _ = _ := by simp only [CatBicategory.hcomp_comp] }

/-- The mating functor `Ψ^f_{g,h} : Hom(fR ≫ g, h) ⥤ Hom(g, f ≫ h)`
(in paper notation: `N ↦ (N ∘ id_f) • (id_g ∘ η)`). -/
def psiFunctor {C : Type*} [CatBicategory C] {x y z : C} (f : x ⟶ y)
    (adj : WeakRightAdj f) (g : x ⟶ z) (h : y ⟶ z) :
    letI := CatBicategory.hom2Cat (adj.fR ≫ g) h
    letI := CatBicategory.hom2Cat g (f ≫ h)
    (adj.fR ≫ g ⟶ h) ⥤ (g ⟶ f ≫ h) := by
  letI := CatBicategory.hom2Cat (adj.fR ≫ g) h
  letI := CatBicategory.hom2Cat g (f ≫ h)
  letI := CatBicategory.hom2Cat g (𝟙 x ≫ g)
  letI := CatBicategory.hom2Cat (𝟙 x ≫ g) ((f ≫ adj.fR) ≫ g)
  letI := CatBicategory.hom2Cat ((f ≫ adj.fR) ≫ g) (f ≫ (adj.fR ≫ g))
  letI := CatBicategory.hom2Cat (f ≫ (adj.fR ≫ g)) (f ≫ h)
  letI := CatBicategory.hom2Cat ((f ≫ adj.fR) ≫ g) (f ≫ h)
  letI := CatBicategory.hom2Cat (𝟙 x ≫ g) (f ≫ h)
  exact
    { obj := fun N => (λ_ g).inv ≫ (adj.unit ▷ g) ≫ (α_ f adj.fR g).hom ≫ (f ◁ N)
      map := fun σ => CatBicategory.hcomp (𝟙 _) (CatBicategory.hcomp (𝟙 _)
        (CatBicategory.hcomp (𝟙 _) (CatBicategory.whiskerL3 f σ)))
      map_id := fun N => by simp only [CatBicategory.whiskerL3_id, CatBicategory.hcomp_id]
      map_comp := fun σ τ => by
        simp only [CatBicategory.whiskerL3_comp]
        calc CatBicategory.hcomp (𝟙 _) (CatBicategory.hcomp (𝟙 _)
                (CatBicategory.hcomp (𝟙 _) (CatBicategory.whiskerL3 f σ ≫ CatBicategory.whiskerL3 f τ)))
            = CatBicategory.hcomp (𝟙 _ ≫ 𝟙 _) (CatBicategory.hcomp (𝟙 _ ≫ 𝟙 _)
                (CatBicategory.hcomp (𝟙 _ ≫ 𝟙 _) (CatBicategory.whiskerL3 f σ ≫ CatBicategory.whiskerL3 f τ))) := by
                simp only [Category.id_comp]
          _ = _ := by simp only [CatBicategory.hcomp_comp] }

/-- The inverse mating functor `(Ψ^f_{g,h})^{-1} : Hom(g, f ≫ h) ⥤ Hom(fR ≫ g, h)`
(in paper notation: `M ↦ (id_h ∘ ε) • (M ∘ id_{f^R})`). -/
def psiInvFunctor {C : Type*} [CatBicategory C] {x y z : C} (f : x ⟶ y)
    (adj : WeakRightAdj f) (g : x ⟶ z) (h : y ⟶ z) :
    letI := CatBicategory.hom2Cat g (f ≫ h)
    letI := CatBicategory.hom2Cat (adj.fR ≫ g) h
    (g ⟶ f ≫ h) ⥤ (adj.fR ≫ g ⟶ h) := by
  letI := CatBicategory.hom2Cat g (f ≫ h)
  letI := CatBicategory.hom2Cat (adj.fR ≫ g) h
  letI := CatBicategory.hom2Cat (adj.fR ≫ g) (adj.fR ≫ (f ≫ h))
  letI := CatBicategory.hom2Cat (adj.fR ≫ (f ≫ h)) ((adj.fR ≫ f) ≫ h)
  letI := CatBicategory.hom2Cat ((adj.fR ≫ f) ≫ h) (𝟙 y ≫ h)
  letI := CatBicategory.hom2Cat (𝟙 y ≫ h) h
  letI := CatBicategory.hom2Cat ((adj.fR ≫ f) ≫ h) h
  letI := CatBicategory.hom2Cat (adj.fR ≫ (f ≫ h)) h
  exact
    { obj := fun M => (adj.fR ◁ M) ≫ (α_ adj.fR f h).inv ≫ (adj.counit ▷ h) ≫ (λ_ h).hom
      map := fun σ => CatBicategory.hcomp (CatBicategory.whiskerL3 adj.fR σ) (𝟙 _)
      map_id := fun M => by simp only [CatBicategory.whiskerL3_id, CatBicategory.hcomp_id]
      map_comp := fun σ τ => by
        simp only [CatBicategory.whiskerL3_comp]
        calc CatBicategory.hcomp (CatBicategory.whiskerL3 adj.fR σ ≫ CatBicategory.whiskerL3 adj.fR τ) (𝟙 _)
            = CatBicategory.hcomp (CatBicategory.whiskerL3 adj.fR σ ≫ CatBicategory.whiskerL3 adj.fR τ) (𝟙 _ ≫ 𝟙 _) := by
                simp only [Category.id_comp]
          _ = _ := by simp only [CatBicategory.hcomp_comp] }

/-- Proposition (Section 2, arXiv:2304.12167) for `n = 3, k = 1`: both mating functors
`Φ^f_{g,h}` and `Ψ^f_{g,h}` are equivalences of `Hom`-categories with the explicit
inverses `phiInvFunctor` and `psiInvFunctor`. -/
theorem main :
    ∀ {C : Type*} [CatBicategory C] {x y z : C} (f : x ⟶ y) (adj : WeakRightAdj f),
    (∀ (g : z ⟶ x) (h : z ⟶ y),
      letI := CatBicategory.hom2Cat (g ≫ f) h
      letI := CatBicategory.hom2Cat g (h ≫ adj.fR)
      ∃ e : (g ≫ f ⟶ h) ≌ (g ⟶ h ≫ adj.fR),
        e.functor = phiFunctor f adj g h ∧ e.inverse = phiInvFunctor f adj g h) ∧
    (∀ (g : x ⟶ z) (h : y ⟶ z),
      letI := CatBicategory.hom2Cat (adj.fR ≫ g) h
      letI := CatBicategory.hom2Cat g (f ≫ h)
      ∃ e : (adj.fR ≫ g ⟶ h) ≌ (g ⟶ f ≫ h),
        e.functor = psiFunctor f adj g h ∧ e.inverse = psiInvFunctor f adj g h) := by
  sorry

end OMA.S_arxiv_2304_12167
