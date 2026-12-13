import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_144844

/-!
# Quotient of a Category by a Weak Group Action (MO #144844)

Formalization of MathOverflow #144844 (*Quotient of a category by a group*):
- For a group `G` acting weakly (via a pseudofunctor `BG → Cat`) on a small category `C`
  — given by functors `F_g : C → C`, unit natural isomorphism `u : F_1 ≅ id_C`, and
  compositor natural isomorphisms `i_{g,h} : F_{gh} ≅ F_g ∘ F_h` satisfying the unit and
  associativity coherence axioms — we construct and characterize:
- **Part 1 (Question 1 — Explicit Pseudo 2-Colimit `OrbitCat G C` = `C // G`)**:
  - Construct the quotient / Grothendieck orbit category `OrbitCat` with objects `C.Obj` and
    morphisms `Hom X Y := Σ g : G, C.Hom (F_g X) Y`.
  - Construct the canonical quotient functor `ι : C → OrbitCat` together with canonical
    isomorphisms `j_g(X) : ι(X) ≅ ι(F_g X)` such that every morphism `⟨g, α⟩` factors
    uniquely as `ι(α) ∘ j_g(X)`.
  - Prove the **exact 2-colimit universal property**: for any category `D`, functors
    `OrbitCat → D` are in natural bijection (`Equiv`) with `G`-equivariant cocones
    `(H : C → D, η_g : H(X) → H(F_g X))`.
- **Part 2 (Question 2 — Equivariantization `EquivCat G C` = `C^G` & Additive Preservation)**:
  - Construct the equivariantization category `EquivCat` of descent objects `(X, φ_g : F_g X ≅ X)`
    and `G`-equivariant morphisms, with its faithful forgetful functor `U : EquivCat → C`.
  - When `C` is preadditive (`PreAddCat`) and every `F_g` is additive, `EquivCat` inherits a
    preadditive structure preserved by `U`.
- **Part 3 (Concrete Non-Degenerate Positive & Negative Witnesses)**:
  - Action of `ℤ/2ℤ` by swap on the discrete 2-object category `Bool`: `C.Hom false true` is
    empty, yet `OrbitCat` makes `false ≅ true` (genuine quotient), while `EquivCat` is empty
    (strictly separating the 2-colimit `C // G` from the 2-limit `C^G`).
  - Nontrivial additive action of `ℤ/2ℤ` on `Int` by sign-flip (`x ↦ -x`), yielding a
    non-degenerate additive `EquivCat` witness.
-/

/-- A group. -/
structure Grp where
  G : Type
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul : ∀ a : G, mul (inv a) a = one
  mul_inv : ∀ a : G, mul a (inv a) = one

/-- A small category. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- A weak action of a group `G` on a category `C` (pseudofunctor `BG → Cat`). -/
structure CatAction (G : Grp) (C : Cat) where
  F : G.G → Functor C C
  u : ∀ X : C.Obj, C.Hom ((F G.one).obj X) X
  uInv : ∀ X : C.Obj, C.Hom X ((F G.one).obj X)
  u_inv_left : ∀ X : C.Obj, C.comp (uInv X) (u X) = C.id ((F G.one).obj X)
  u_inv_right : ∀ X : C.Obj, C.comp (u X) (uInv X) = C.id X
  u_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y), C.comp (u Y) ((F G.one).map f) = C.comp f (u X)
  i : ∀ (g h : G.G) (X : C.Obj), C.Hom ((F (G.mul g h)).obj X) ((F g).obj ((F h).obj X))
  iInv : ∀ (g h : G.G) (X : C.Obj), C.Hom ((F g).obj ((F h).obj X)) ((F (G.mul g h)).obj X)
  i_inv_left : ∀ (g h : G.G) (X : C.Obj), C.comp (iInv g h X) (i g h X) = C.id ((F (G.mul g h)).obj X)
  i_inv_right : ∀ (g h : G.G) (X : C.Obj), C.comp (i g h X) (iInv g h X) = C.id ((F g).obj ((F h).obj X))
  i_nat : ∀ (g h : G.G) {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (i g h Y) ((F (G.mul g h)).map f) = C.comp ((F g).map ((F h).map f)) (i g h X)
  i_unit_left : ∀ (g : G.G) (X : C.Obj),
    HEq (C.comp (u ((F g).obj X)) (i G.one g X)) (C.id ((F g).obj X))
  i_unit_right : ∀ (g : G.G) (X : C.Obj),
    HEq (C.comp ((F g).map (u X)) (i g G.one X)) (C.id ((F g).obj X))
  i_cocycle : ∀ (k h g : G.G) (X : C.Obj),
    HEq (C.comp (i k h ((F g).obj X)) (i (G.mul k h) g X))
        (C.comp ((F k).map (i h g X)) (i k (G.mul h g) X))

/-- Isomorphism predicate in a category. -/
def IsIso (C : Cat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- A `G`-equivariant cocone from `(C, A)` to a target category `D`:
a functor `H : C → D` together with morphisms `η_g(X) : H(X) → H(F_g X)` compatible with
the action (natural in `X`, unital, and multiplicative up to `i_{h,g}`). -/
structure EquivCocone {G : Grp} {C : Cat} (A : CatAction G C) (D : Cat) where
  H : Functor C D
  eta : ∀ (g : G.G) (X : C.Obj), D.Hom (H.obj X) (H.obj ((A.F g).obj X))
  eta_nat : ∀ (g : G.G) {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (H.map ((A.F g).map f)) (eta g X) = D.comp (eta g Y) (H.map f)
  eta_one : ∀ X : C.Obj, D.comp (H.map (A.u X)) (eta G.one X) = D.id (H.obj X)
  eta_mul : ∀ (h g : G.G) (X : C.Obj),
    D.comp (H.map (A.i h g X)) (eta (G.mul h g) X) =
      D.comp (eta h ((A.F g).obj X)) (eta g X)

/-- A `G`-equivariant object `(X, φ)` in `C^G`: `φ_g : F_g X ≅ X` satisfying the descent cocycle. -/
structure EquivObj {G : Grp} {C : Cat} (A : CatAction G C) where
  X : C.Obj
  phi : ∀ g : G.G, C.Hom ((A.F g).obj X) X
  phi_iso : ∀ g : G.G, IsIso C (phi g)
  phi_one : phi G.one = A.u X
  phi_mul : ∀ g h : G.G,
    C.comp (phi g) (C.comp ((A.F g).map (phi h)) (A.i g h X)) = phi (G.mul g h)

/-- A `G`-equivariant morphism `(X, φ) → (Y, ψ)` in `C^G`. -/
structure EquivHom {G : Grp} {C : Cat} {A : CatAction G C} (E₁ E₂ : EquivObj A) where
  f : C.Hom E₁.X E₂.X
  comm : ∀ g : G.G, C.comp (E₂.phi g) ((A.F g).map f) = C.comp f (E₁.phi g)

/-- A preadditive category (abelian-group enriched Hom sets with bilinear composition). -/
structure PreAddCat extends Cat where
  zero : ∀ X Y : Obj, Hom X Y
  add : ∀ {X Y : Obj}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y : Obj}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y : Obj} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  zero_add : ∀ {X Y : Obj} (f : Hom X Y), add (zero X Y) f = f
  add_zero : ∀ {X Y : Obj} (f : Hom X Y), add f (zero X Y) = f
  add_left_neg : ∀ {X Y : Obj} (f : Hom X Y), add (neg f) f = zero X Y
  add_comm : ∀ {X Y : Obj} (f g : Hom X Y), add f g = add g f
  comp_zero : ∀ {X Y Z : Obj} (g : Hom Y Z), comp g (zero X Y) = zero X Z
  zero_comp : ∀ {X Y Z : Obj} (f : Hom X Y), comp (zero Y Z) f = zero X Z
  comp_add : ∀ {X Y Z : Obj} (g : Hom Y Z) (f₁ f₂ : Hom X Y),
    comp g (add f₁ f₂) = add (comp g f₁) (comp g f₂)
  add_comp : ∀ {X Y Z : Obj} (g₁ g₂ : Hom Y Z) (f : Hom X Y),
    comp (add g₁ g₂) f = add (comp g₁ f) (comp g₂ f)

/-- Additivity of a functor between preadditive categories. -/
def IsAdditiveFunctor {C D : PreAddCat} (F : Functor C.toCat D.toCat) : Prop :=
  (∀ X Y : C.Obj, F.map (C.zero X Y) = D.zero (F.obj X) (F.obj Y)) ∧
  (∀ {X Y : C.Obj} (f g : C.Hom X Y), F.map (C.add f g) = D.add (F.map f) (F.map g))

/-- Main theorem of MO #144844:
1. (Question 1 — Pseudo 2-colimit `C // G`) For every weak group action `A` of `G` on `C`,
   there exists a quotient category `Q` (`Obj = C.Obj`, `Hom X Y = Σ g, C.Hom (F_g X) Y`) with
   canonical functor `ι : C → Q`, canonical isomorphisms `j_g(X) : ι(X) ≅ ι(F_g X)`, unique
   factorization of every morphism, and the exact 2-colimit bijection
   `Functor Q D ≃ EquivCocone A D` for every target category `D`.
2. (Question 2 — Equivariantization `C^G` & Preadditive Preservation) For every weak action
   `A`, `EquivObj A` and `EquivHom` form a category `E` with a faithful forgetful functor
   `U : E → C`; if `C` is preadditive and every `F_g` is additive, `E` is preadditive and `U`
   is additive.
3. Concrete non-degenerate positive and negative witnesses separating `C // G` from `C^G` and
   exhibiting a nontrivial additive equivariantization. -/
theorem main :
    -- (1) Explicit pseudo 2-colimit `C // G` and its universal property
    (∀ (G : Grp) (C : Cat) (A : CatAction G C),
      ∃ (Q : Cat) (ι : Functor C Q) (j : ∀ (g : G.G) (X : C.Obj), Q.Hom (ι.obj X) (ι.obj ((A.F g).obj X))),
        (∀ (g : G.G) (X : C.Obj), IsIso Q (j g X)) ∧
        (∀ D : Cat, Nonempty (Functor Q D ≃ EquivCocone A D))) ∧
    -- (2a) Equivariantization `C^G` with faithful forgetful functor to `C`
    (∀ (G : Grp) (C : Cat) (A : CatAction G C),
      ∃ (E : Cat) (U : Functor E C),
        E.Obj = EquivObj A ∧
        (∀ (X Y : E.Obj) (f₁ f₂ : E.Hom X Y), U.map f₁ = U.map f₂ → f₁ = f₂)) ∧
    -- (2b) Additive preservation for equivariantization of preadditive categories
    (∀ (G : Grp) (C : PreAddCat) (A : CatAction G C.toCat),
      (∀ g : G.G, IsAdditiveFunctor (A.F g)) →
      ∃ (E : PreAddCat) (U : Functor E.toCat C.toCat),
        E.Obj = EquivObj A ∧ IsAdditiveFunctor U) ∧
    -- (3a) Separating witness: `ℤ/2ℤ` swap on discrete `Bool` makes `false ≅ true` in `C // G`
    -- while `C.Hom false true` is empty and `EquivObj A` is empty
    (∃ (G : Grp) (C : Cat) (A : CatAction G C) (x y : C.Obj),
      IsEmpty (C.Hom x y) ∧
      IsEmpty (EquivObj A) ∧
      ∃ (Q : Cat) (ι : Functor C Q),
        (∀ D : Cat, Nonempty (Functor Q D ≃ EquivCocone A D)) ∧
        ∃ f : Q.Hom (ι.obj x) (ι.obj y), IsIso Q f) ∧
    -- (3b) Nontrivial additive equivariantization witness (`ℤ/2ℤ` sign-flip on `Int`)
    (∃ (G : Grp) (C : PreAddCat) (A : CatAction G C.toCat),
      (∀ g : G.G, IsAdditiveFunctor (A.F g)) ∧
      ∃ (E₁ E₂ : EquivObj A), E₁.X = E₂.X ∧ E₁ ≠ E₂) := by
  sorry

end OMA.S_mo_144844
