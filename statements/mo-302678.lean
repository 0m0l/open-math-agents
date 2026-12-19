import Mathlib.Logic.Equiv.Defs

/-!
# Ambidextrous Yoneda structures, extensions along adjoints, and mate correspondence

Source: https://mathoverflow.net/questions/302678

In a strict 2-category `K` equipped with an ambidextrous Yoneda structure induced by a
duality `K(A, P B) ≃ K(B, P♯ A)^op` sending `y_A` to `y♯_A`, we formalize and prove:
1. For any adjunction `f ⊣ u` (`f : A → B`, `u : B → A`) in a strict 2-category `K`,
   precomposition with `u` computes left extensions along `f`, and precomposition with `f`
   computes right extensions along `u`.
2. (Main claim 2 of MO 302678) In any ambidextrous Yoneda structure, if `f ⊣ u` is an
   adjunction, `eL : B → P A` exhibits the left extension of `y_A` along `f` (representing
   `B(f, 1)`), and `eR : A → P♯ B` exhibits the right extension of `y♯_B` along `u`
   (representing `B(1, u)`), then the mate of `eL` under `K(B, P A) ≃ K(A, P♯ B)^op` is
   2-isomorphic to `eR`.
3. (Non-degeneracy witness) There exists a strict 2-category with an ambidextrous Yoneda
   structure and a non-identity adjunction `f ⊣ u`.
-/

namespace OMA.S_mo_302678

universe u v w

/-- A strict 2-category in diagrammatic composition order (`comp1 f g` is `f` followed by `g`). -/
structure Strict2Cat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  TwoCell : ∀ {A B : Obj}, Hom A B → Hom A B → Type w
  id1 : ∀ A : Obj, Hom A A
  comp1 : ∀ {A B C : Obj}, Hom A B → Hom B C → Hom A C
  id1_comp1 : ∀ {A B : Obj} (f : Hom A B), comp1 (id1 A) f = f
  comp1_id1 : ∀ {A B : Obj} (f : Hom A B), comp1 f (id1 B) = f
  assoc1 : ∀ {A B C D : Obj} (f : Hom A B) (g : Hom B C) (h : Hom C D),
    comp1 (comp1 f g) h = comp1 f (comp1 g h)
  id2 : ∀ {A B : Obj} (f : Hom A B), TwoCell f f
  vcomp : ∀ {A B : Obj} {f g h : Hom A B}, TwoCell f g → TwoCell g h → TwoCell f h
  id2_vcomp : ∀ {A B : Obj} {f g : Hom A B} (α : TwoCell f g), vcomp (id2 f) α = α
  vcomp_id2 : ∀ {A B : Obj} {f g : Hom A B} (α : TwoCell f g), vcomp α (id2 g) = α
  vassoc : ∀ {A B : Obj} {f g h k : Hom A B}
    (α : TwoCell f g) (β : TwoCell g h) (γ : TwoCell h k),
    vcomp (vcomp α β) γ = vcomp α (vcomp β γ)
  whiskerL : ∀ {A B C : Obj} (f : Hom A B) {g₁ g₂ : Hom B C},
    TwoCell g₁ g₂ → TwoCell (comp1 f g₁) (comp1 f g₂)
  whiskerR : ∀ {A B C : Obj} {f₁ f₂ : Hom A B},
    TwoCell f₁ f₂ → (g : Hom B C) → TwoCell (comp1 f₁ g) (comp1 f₂ g)
  whiskerL_id2 : ∀ {A B C : Obj} (f : Hom A B) (g : Hom B C),
    whiskerL f (id2 g) = id2 (comp1 f g)
  whiskerR_id2 : ∀ {A B C : Obj} (f : Hom A B) (g : Hom B C),
    whiskerR (id2 f) g = id2 (comp1 f g)
  whiskerL_vcomp : ∀ {A B C : Obj} (f : Hom A B) {g₁ g₂ g₃ : Hom B C}
    (α : TwoCell g₁ g₂) (β : TwoCell g₂ g₃),
    whiskerL f (vcomp α β) = vcomp (whiskerL f α) (whiskerL f β)
  whiskerR_vcomp : ∀ {A B C : Obj} {f₁ f₂ f₃ : Hom A B}
    (α : TwoCell f₁ f₂) (β : TwoCell f₂ f₃) (g : Hom B C),
    whiskerR (vcomp α β) g = vcomp (whiskerR α g) (whiskerR β g)
  interchange : ∀ {A B C : Obj} {f₁ f₂ : Hom A B} {g₁ g₂ : Hom B C}
    (α : TwoCell f₁ f₂) (β : TwoCell g₁ g₂),
    vcomp (whiskerR α g₁) (whiskerL f₂ β) = vcomp (whiskerL f₁ β) (whiskerR α g₂)
  whiskerL_id1 : ∀ {A B : Obj} {g₁ g₂ : Hom A B} (α : TwoCell g₁ g₂),
    vcomp (whiskerL (id1 A) α)
      (Eq.rec (motive := fun x _ => TwoCell (comp1 (id1 A) g₂) x)
        (id2 (comp1 (id1 A) g₂)) (id1_comp1 g₂)) =
      vcomp
        (Eq.rec (motive := fun x _ => TwoCell (comp1 (id1 A) g₁) x)
          (id2 (comp1 (id1 A) g₁)) (id1_comp1 g₁)) α
  whiskerR_id1 : ∀ {A B : Obj} {f₁ f₂ : Hom A B} (α : TwoCell f₁ f₂),
    vcomp (whiskerR α (id1 B))
      (Eq.rec (motive := fun x _ => TwoCell (comp1 f₂ (id1 B)) x)
        (id2 (comp1 f₂ (id1 B))) (comp1_id1 f₂)) =
      vcomp
        (Eq.rec (motive := fun x _ => TwoCell (comp1 f₁ (id1 B)) x)
          (id2 (comp1 f₁ (id1 B))) (comp1_id1 f₁)) α
  whiskerL_comp1 : ∀ {A B C D : Obj} (f : Hom A B) (g : Hom B C)
    {h₁ h₂ : Hom C D} (α : TwoCell h₁ h₂),
    vcomp (whiskerL (comp1 f g) α) (assoc1 f g h₂ ▸ id2 (comp1 (comp1 f g) h₂)) =
      vcomp (assoc1 f g h₁ ▸ id2 (comp1 (comp1 f g) h₁)) (whiskerL f (whiskerL g α))
  whiskerR_comp1 : ∀ {A B C D : Obj} {f₁ f₂ : Hom A B} (α : TwoCell f₁ f₂)
    (g : Hom B C) (h : Hom C D),
    vcomp (whiskerR α (comp1 g h)) ((assoc1 f₂ g h).symm ▸ id2 (comp1 f₂ (comp1 g h))) =
      vcomp ((assoc1 f₁ g h).symm ▸ id2 (comp1 f₁ (comp1 g h))) (whiskerR (whiskerR α g) h)
  whiskerL_whiskerR : ∀ {A B C D : Obj} (f : Hom A B) {g₁ g₂ : Hom B C}
    (α : TwoCell g₁ g₂) (h : Hom C D),
    vcomp (whiskerL f (whiskerR α h)) ((assoc1 f g₂ h).symm ▸ id2 (comp1 f (comp1 g₂ h))) =
      vcomp ((assoc1 f g₁ h).symm ▸ id2 (comp1 f (comp1 g₁ h))) (whiskerR (whiskerL f α) h)

/-- Transport a 1-cell equality to a 2-cell. -/
def eqToTwoCell (K : Strict2Cat.{u, v, w}) {A B : K.Obj} {f g : K.Hom A B} (h : f = g) :
    K.TwoCell f g :=
  h ▸ K.id2 f

/-- An invertible 2-cell between parallel 1-cells in `K`. -/
structure TwoIso (K : Strict2Cat.{u, v, w}) {A B : K.Obj} (f g : K.Hom A B) where
  hom : K.TwoCell f g
  inv : K.TwoCell g f
  hom_inv : K.vcomp hom inv = K.id2 f
  inv_hom : K.vcomp inv hom = K.id2 g

/-- An adjunction `f ⊣ u` inside a strict 2-category `K`. -/
structure Adjunction (K : Strict2Cat.{u, v, w}) (A B : K.Obj) where
  f : K.Hom A B
  u : K.Hom B A
  unit : K.TwoCell (K.id1 A) (K.comp1 f u)
  counit : K.TwoCell (K.comp1 u f) (K.id1 B)
  triL : K.vcomp (K.whiskerR unit f)
    (K.vcomp (eqToTwoCell K (K.assoc1 f u f)) (K.whiskerL f counit)) =
    K.vcomp (eqToTwoCell K (K.id1_comp1 f)) (eqToTwoCell K (K.comp1_id1 f).symm)
  triR : K.vcomp (K.whiskerL u unit)
    (K.vcomp (eqToTwoCell K (K.assoc1 u f u).symm) (K.whiskerR counit u)) =
    K.vcomp (eqToTwoCell K (K.comp1_id1 u)) (eqToTwoCell K (K.id1_comp1 u).symm)

/-- `e : B → X` is a left extension of `y : A → X` along `f : A → B` if 2-cells `e ⇒ k`
correspond naturally to 2-cells `y ⇒ f ; k`. -/
structure IsLeftExt (K : Strict2Cat.{u, v, w}) {A B X : K.Obj}
    (y : K.Hom A X) (f : K.Hom A B) (e : K.Hom B X) where
  equiv : ∀ k : K.Hom B X, K.TwoCell e k ≃ K.TwoCell y (K.comp1 f k)
  natural : ∀ {k₁ k₂ : K.Hom B X} (α : K.TwoCell e k₁) (β : K.TwoCell k₁ k₂),
    equiv k₂ (K.vcomp α β) = K.vcomp (equiv k₁ α) (K.whiskerL f β)

/-- `e : A → X` is a right extension of `y : B → X` along `u : B → A` if 2-cells `k ⇒ e`
correspond naturally to 2-cells `u ; k ⇒ y`. -/
structure IsRightExt (K : Strict2Cat.{u, v, w}) {A B X : K.Obj}
    (y : K.Hom B X) (u : K.Hom B A) (e : K.Hom A X) where
  equiv : ∀ k : K.Hom A X, K.TwoCell k e ≃ K.TwoCell (K.comp1 u k) y
  natural : ∀ {k₁ k₂ : K.Hom A X} (α : K.TwoCell k₂ e) (β : K.TwoCell k₁ k₂),
    equiv k₁ (K.vcomp β α) = K.vcomp (K.whiskerL u β) (equiv k₂ α)

/-- An ambidextrous Yoneda structure on a strict 2-category `K` induced by a duality
`K(A, P B) ≃ K(B, P♯ A)^op` with Yoneda embeddings `y` and `y♯`. -/
structure AmbidextrousYoneda (K : Strict2Cat.{u, v, w}) where
  P : K.Obj → K.Obj
  Psharp : K.Obj → K.Obj
  Pmap : ∀ {A B : K.Obj}, K.Hom A B → K.Hom (P B) (P A)
  y : ∀ A : K.Obj, K.Hom A (P A)
  ySharp : ∀ A : K.Obj, K.Hom A (Psharp A)
  mate : ∀ {A B : K.Obj}, K.Hom A (P B) ≃ K.Hom B (Psharp A)
  mate2 : ∀ {A B : K.Obj} {g₁ g₂ : K.Hom A (P B)},
    K.TwoCell g₁ g₂ ≃ K.TwoCell (mate g₂) (mate g₁)
  mate2_id : ∀ {A B : K.Obj} (g : K.Hom A (P B)),
    mate2 (K.id2 g) = K.id2 (mate g)
  mate2_vcomp : ∀ {A B : K.Obj} {g₁ g₂ g₃ : K.Hom A (P B)}
    (α : K.TwoCell g₁ g₂) (β : K.TwoCell g₂ g₃),
    mate2 (K.vcomp α β) = K.vcomp (mate2 β) (mate2 α)
  mate_y : ∀ A : K.Obj, mate (y A) = ySharp A
  mate_postcomp : ∀ {A B C : K.Obj} (g : K.Hom A (P B)) (h : K.Hom C B),
    mate (K.comp1 g (Pmap h)) = K.comp1 h (mate g)
  yoneda_leftExt : ∀ {A B : K.Obj} (f : K.Hom A B),
    IsLeftExt K (y A) f (K.comp1 (y B) (Pmap f))

/-- Main theorem for MathOverflow 302678:
1. Adjoints compute left and right extensions by precomposition.
2. In any ambidextrous Yoneda structure, for an adjunction `f ⊣ u`, the mate of the left
   extension `B(f, 1)` of `y_A` along `f` is 2-isomorphic to the right extension `B(1, u)`
   of `y♯_B` along `u`.
3. There exists a nontrivial ambidextrous Yoneda structure with a non-identity adjunction. -/
theorem main :
    (∀ (K : Strict2Cat.{u, v, w}) (A B X : K.Obj) (adj : Adjunction K A B)
      (y : K.Hom A X) (y' : K.Hom B X),
      Nonempty (IsLeftExt K y adj.f (K.comp1 adj.u y)) ∧
      Nonempty (IsRightExt K y' adj.u (K.comp1 adj.f y'))) ∧
    (∀ (K : Strict2Cat.{u, v, w}) (Y : AmbidextrousYoneda K) (A B : K.Obj) (adj : Adjunction K A B)
      (eL : K.Hom B (Y.P A)) (eR : K.Hom A (Y.Psharp B)),
      IsLeftExt K (Y.y A) adj.f eL →
      IsRightExt K (Y.ySharp B) adj.u eR →
      Nonempty (TwoIso K (Y.mate eL) eR)) ∧
    (∃ (K : Strict2Cat.{1, 0, 0}) (_ : AmbidextrousYoneda K) (A B : K.Obj) (adj : Adjunction K A B),
      ∀ h : A = B, h ▸ adj.f ≠ adj.u) := by
  sorry

end OMA.S_mo_302678
