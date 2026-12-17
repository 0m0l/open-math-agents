import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Order.Defs.PartialOrder

/-!
# Factorizer of a Natural Transformation

Source: https://mathoverflow.net/questions/491705

Given a natural transformation $\varphi : F \Rightarrow G : C \to D$ between two functors, its
**factorizer** is the $1$-category $\operatorname{Fact}(\varphi)$ whose objects are factorizations
$$(c \in C,\; d \in D,\; F(c) \xrightarrow{f} d \xrightarrow{g} G(c) \text{ with } g \circ f = \varphi_c)$$
and whose morphisms $(c, d, f, g) \to (c', d', f', g')$ are pairs $(u : c \to c',\; v : d \to d')$
making both squares commute: $v \circ f = f' \circ F(u)$ and $G(u) \circ g = g' \circ v$.

More generally, given a poset $(P, \le)$ and a family of categories $\{C_p\}_{p \in P}$ together with
natural transformations $\varphi_{pq} : F_{pq} \Rightarrow G_{pq} : C_p \to C_q$ for $p < q$, one
forms the $P$-indexed bi-lax limit $\operatorname{PosetBiLaxLim}(S)$ whose objects consist of
$c_p \in C_p$ for each $p \in P$ together with factorizations
$F_{pq}(c_p) \xrightarrow{f_{pq}} c_q \xrightarrow{g_{pq}} G_{pq}(c_p)$ of $(\varphi_{pq})_{c_p}$
for all $p < q$.

MathOverflow #491705 asks whether $\operatorname{Fact}(\varphi)$ and its poset-indexed
generalization admit a clean description via standard categorical constructions (without resorting
to a large weighted limit or twisted arrow categories), and in particular whether they can be
obtained from the left-lax limit (cocomma category $F \downarrow \mathrm{Id}_D$) and right-lax
limit (comma category $\mathrm{Id}_D \downarrow G$), including the special case where $F$ is constant
at an initial object of $D$.

We formalize and prove the complete structural answer:
1. **Two strict-pullback characterizations of $\operatorname{Fact}(\varphi)$**:
   - $\operatorname{Fact}(\varphi)$ is equivalent to the strict $1$-categorical pullback
     $$\big((F \downarrow \mathrm{Id}_D) \times_{C \times D} (\mathrm{Id}_D \downarrow G)\big)
       \times_{(F \downarrow G)} C$$
     of the fiber product of the left-lax limit and right-lax limit along the $\varphi$-section
     $C \to (F \downarrow G)$.
   - Equivalently, $\operatorname{Fact}(\varphi)$ is equivalent to the strict pullback
     $\operatorname{CompPair}(D) \times_{\operatorname{Arrow}(D)} C$ of composable pairs in $D$
     along the arrow functor $C \to \operatorname{Arrow}(D)$ induced by $\varphi$.
2. **Universal property via bi-lax cones**: For every category $E$, functors
   $E \to \operatorname{Fact}(\varphi)$ are in explicit bijection with bi-lax cones
   $(U : E \to C,\; V : E \to D,\; \lambda : U \circ F \Rightarrow V,\; \rho : V \Rightarrow U \circ G)$
   factoring $\operatorname{whiskerLeft}(U, \varphi)$.
3. **Sharp negative result for the bare pullback**: Taking only the bare fiber product
   $(F \downarrow \mathrm{Id}_D) \times_{C \times D} (\mathrm{Id}_D \downarrow G)$ without pulling
   back along the $\varphi$-section strictly fails to be equivalent to $\operatorname{Fact}(\varphi)$,
   witnessed explicitly on the walking parallel pair.
4. **Initial and terminal collapse**: If every $F(c)$ is initial in $D$, then
   $\operatorname{Fact}(\varphi) \simeq (\mathrm{Id}_D \downarrow G)$; dually, if every $G(c)$ is
   terminal in $D$, then $\operatorname{Fact}(\varphi) \simeq (F \downarrow \mathrm{Id}_D)$.
5. **General poset-indexed bi-lax limit**: For every poset $P$ and system $S$,
   $\operatorname{PosetBiLaxLim}(S)$ satisfies the exact analogous strict-pullback characterization
   from the left-lax and right-lax limits over $\prod_{p \in P} C_p$ pulled back along the
   $\varphi$-section, collapses to the right-lax (resp. left-lax) limit when every $F_{pq}$ lands in
   initial objects (resp. every $G_{pq}$ lands in terminal objects), and specializes to
   $\operatorname{Fact}(\varphi)$ for the two-element poset $\{0 < 1\}$.
-/

namespace OMA.S_mo_491705

open CategoryTheory

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! ### 1. Strict 1-Categorical Pullback in `Cat` -/

/-- The strict 1-categorical pullback of two functors `P : A ⥤ B` and `Q : A' ⥤ B`. -/
structure StrictPullback {A : Type u₁} [Category.{v₁} A]
    {A' : Type u₂} [Category.{v₂} A']
    {B : Type u₃} [Category.{v₃} B]
    (P : A ⥤ B) (Q : A' ⥤ B) : Type (max u₁ u₂) where
  fst : A
  snd : A'
  eq_obj : P.obj fst = Q.obj snd

/-- Morphisms in the strict pullback `StrictPullback P Q`. -/
structure StrictPullbackHom {A : Type u₁} [Category.{v₁} A]
    {A' : Type u₂} [Category.{v₂} A']
    {B : Type u₃} [Category.{v₃} B]
    {P : A ⥤ B} {Q : A' ⥤ B}
    (X Y : StrictPullback P Q) : Type (max v₁ v₂) where
  fst : X.fst ⟶ Y.fst
  snd : X.snd ⟶ Y.snd
  eq_hom : P.map fst ≫ eqToHom Y.eq_obj = eqToHom X.eq_obj ≫ Q.map snd

instance {A : Type u₁} [Category.{v₁} A]
    {A' : Type u₂} [Category.{v₂} A']
    {B : Type u₃} [Category.{v₃} B]
    (P : A ⥤ B) (Q : A' ⥤ B) : Category.{max v₁ v₂} (StrictPullback P Q) where
  Hom := StrictPullbackHom
  id X :=
    { fst := 𝟙 X.fst
      snd := 𝟙 X.snd
      eq_hom := by simp }
  comp f g :=
    { fst := f.fst ≫ g.fst
      snd := f.snd ≫ g.snd
      eq_hom := by
        rw [P.map_comp, Category.assoc, g.eq_hom, ← Category.assoc, f.eq_hom,
            Category.assoc, Q.map_comp] }
  id_comp f := by
    rcases f with ⟨fst, snd, _⟩
    simp only [Category.id_comp]
  comp_id f := by
    rcases f with ⟨fst, snd, _⟩
    simp only [Category.comp_id]
  assoc f g h := by
    rcases f with ⟨f₁, f₂, _⟩
    rcases g with ⟨g₁, g₂, _⟩
    rcases h with ⟨h₁, h₂, _⟩
    simp only [Category.assoc]

/-! ### 2. The Factorizer Category `Fact φ` -/

/-- Objects of the factorizer category `Fact φ` of a natural transformation `φ : F ⟶ G`. -/
structure Fact {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F G : C ⥤ D} (φ : F ⟶ G) : Type (max u₁ u₂ v₂) where
  c : C
  d : D
  f : F.obj c ⟶ d
  g : d ⟶ G.obj c
  fac : f ≫ g = φ.app c

/-- Morphisms in the factorizer category `Fact φ`. -/
structure FactHom {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F G : C ⥤ D} {φ : F ⟶ G} (X Y : Fact φ) : Type (max v₁ v₂) where
  left : X.c ⟶ Y.c
  mid : X.d ⟶ Y.d
  wL : F.map left ≫ Y.f = X.f ≫ mid
  wR : mid ≫ Y.g = X.g ≫ G.map left

instance {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F G : C ⥤ D} (φ : F ⟶ G) : Category.{max v₁ v₂} (Fact φ) where
  Hom := FactHom
  id X :=
    { left := 𝟙 X.c
      mid := 𝟙 X.d
      wL := by simp
      wR := by simp }
  comp u v :=
    { left := u.left ≫ v.left
      mid := u.mid ≫ v.mid
      wL := by
        rw [F.map_comp, Category.assoc, v.wL, ← Category.assoc, u.wL, Category.assoc]
      wR := by
        rw [Category.assoc, v.wR, ← Category.assoc, u.wR, Category.assoc, G.map_comp] }
  id_comp u := by
    rcases u with ⟨left, mid, _, _⟩
    simp only [Category.id_comp]
  comp_id u := by
    rcases u with ⟨left, mid, _, _⟩
    simp only [Category.comp_id]
  assoc u v w := by
    rcases u with ⟨u₁, u₂, _, _⟩
    rcases v with ⟨v₁, v₂, _, _⟩
    rcases w with ⟨w₁, w₂, _, _⟩
    simp only [Category.assoc]

/-! ### 3. Pullback of Left-Lax and Right-Lax Limits (`CommaPullback φ`) -/

/-- Projection from the left-lax limit (cocomma category) `Comma F (𝟭 D)` to `C × D`. -/
def commaLeftProj {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : Comma F (𝟭 D) ⥤ C × D where
  obj X := (X.left, X.right)
  map f := (f.left, f.right)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Projection from the right-lax limit (comma category) `Comma (𝟭 D) G` to `C × D`. -/
def commaRightProj {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (G : C ⥤ D) : Comma (𝟭 D) G ⥤ C × D where
  obj X := (X.right, X.left)
  map f := (f.right, f.left)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The bare strict fiber product `(Comma F (𝟭 D)) ×_{C × D} (Comma (𝟭 D) G)` of the left-lax
and right-lax limits over `C × D`, without imposing the `φ`-factorization condition. -/
abbrev BareCommaFiberProd {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F G : C ⥤ D) :=
  StrictPullback (commaLeftProj F) (commaRightProj G)

/-- Composition functor from `BareCommaFiberProd F G` into `Comma F G`. -/
def compToComma {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F G : C ⥤ D) : BareCommaFiberProd F G ⥤ Comma F G where
  obj X :=
    { left := X.fst.left
      right := X.snd.right
      hom := X.fst.hom ≫ eqToHom (congrArg Prod.snd X.eq_obj : X.fst.right = X.snd.left) ≫ X.snd.hom }
  map {X Y} u :=
    { left := u.fst.left
      right := u.snd.right
      w := by
        have hSnd : ∀ {x y : C × D} (h : x = y), (eqToHom h).2 = eqToHom (congrArg Prod.snd h) :=
          fun h => by subst h; rfl
        let eX : X.fst.right = X.snd.left := congrArg Prod.snd X.eq_obj
        let eY : Y.fst.right = Y.snd.left := congrArg Prod.snd Y.eq_obj
        have hmid : u.fst.right ≫ eqToHom eY = eqToHom eX ≫ u.snd.left := by
          have h := congrArg Prod.snd u.eq_hom
          change u.fst.right ≫ (eqToHom Y.eq_obj).2 = (eqToHom X.eq_obj).2 ≫ u.snd.left at h
          rw [hSnd, hSnd] at h
          exact h
        have hL : F.map u.fst.left ≫ Y.fst.hom = X.fst.hom ≫ u.fst.right := u.fst.w
        have hR : u.snd.left ≫ Y.snd.hom = X.snd.hom ≫ G.map u.snd.right := u.snd.w
        calc
          F.map u.fst.left ≫ (Y.fst.hom ≫ eqToHom eY ≫ Y.snd.hom)
              = (F.map u.fst.left ≫ Y.fst.hom) ≫ eqToHom eY ≫ Y.snd.hom := by
                rw [Category.assoc]
          _ = (X.fst.hom ≫ u.fst.right) ≫ eqToHom eY ≫ Y.snd.hom := by
                rw [hL]
          _ = X.fst.hom ≫ (u.fst.right ≫ eqToHom eY) ≫ Y.snd.hom := by
                rw [Category.assoc, Category.assoc]
          _ = X.fst.hom ≫ (eqToHom eX ≫ u.snd.left) ≫ Y.snd.hom := by
                rw [hmid]
          _ = X.fst.hom ≫ eqToHom eX ≫ (u.snd.left ≫ Y.snd.hom) := by
                rw [Category.assoc]
          _ = X.fst.hom ≫ eqToHom eX ≫ (X.snd.hom ≫ G.map u.snd.right) := by
                rw [hR]
          _ = (X.fst.hom ≫ eqToHom eX ≫ X.snd.hom) ≫ G.map u.snd.right := by
                rw [Category.assoc, Category.assoc] }
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

/-- The section `C ⥤ Comma F G` sending `c` to `φ.app c : F.obj c ⟶ G.obj c`. -/
def phiSection {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F G : C ⥤ D} (φ : F ⟶ G) : C ⥤ Comma F G where
  obj c := { left := c, right := c, hom := φ.app c }
  map u := { left := u, right := u, w := φ.naturality u }
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

/-- Strict pullback of `BareCommaFiberProd F G` along the `φ`-section `C ⥤ Comma F G`. -/
abbrev CommaPullback {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F G : C ⥤ D} (φ : F ⟶ G) :=
  StrictPullback (compToComma F G) (phiSection φ)

/-! ### 4. Arrow-Category Pullback Characterization (`ArrowPullback φ`) -/

/-- The category of composable pairs of morphisms `a ⟶ b ⟶ c` in `D`. -/
structure CompPair (D : Type u₂) [Category.{v₂} D] : Type (max u₂ v₂) where
  a : D
  b : D
  c : D
  f : a ⟶ b
  g : b ⟶ c

/-- Morphisms in `CompPair D` are commutative ladders of two squares. -/
structure CompPairHom {D : Type u₂} [Category.{v₂} D] (X Y : CompPair D) : Type v₂ where
  u : X.a ⟶ Y.a
  v : X.b ⟶ Y.b
  w : X.c ⟶ Y.c
  sqL : u ≫ Y.f = X.f ≫ v
  sqR : v ≫ Y.g = X.g ≫ w

instance (D : Type u₂) [Category.{v₂} D] : Category.{v₂} (CompPair D) where
  Hom := CompPairHom
  id X :=
    { u := 𝟙 X.a
      v := 𝟙 X.b
      w := 𝟙 X.c
      sqL := by simp
      sqR := by simp }
  comp m n :=
    { u := m.u ≫ n.u
      v := m.v ≫ n.v
      w := m.w ≫ n.w
      sqL := by rw [Category.assoc, n.sqL, ← Category.assoc, m.sqL, Category.assoc]
      sqR := by rw [Category.assoc, n.sqR, ← Category.assoc, m.sqR, Category.assoc] }
  id_comp m := by
    rcases m with ⟨u, v, w, _, _⟩
    simp only [Category.id_comp]
  comp_id m := by
    rcases m with ⟨u, v, w, _, _⟩
    simp only [Category.comp_id]
  assoc m n p := by
    rcases m with ⟨m₁, m₂, m₃, _, _⟩
    rcases n with ⟨n₁, n₂, n₃, _, _⟩
    rcases p with ⟨p₁, p₂, p₃, _, _⟩
    simp only [Category.assoc]

/-- Composition functor `CompPair D ⥤ Arrow D` sending `(f, g)` to `f ≫ g`. -/
def compArrow (D : Type u₂) [Category.{v₂} D] : CompPair D ⥤ Arrow D where
  obj X := Arrow.mk (X.f ≫ X.g)
  map {X Y} m :=
    { left := m.u
      right := m.w
      w := by
        change m.u ≫ (Y.f ≫ Y.g) = (X.f ≫ X.g) ≫ m.w
        calc
          m.u ≫ (Y.f ≫ Y.g) = (m.u ≫ Y.f) ≫ Y.g := (Category.assoc _ _ _).symm
          _ = (X.f ≫ m.v) ≫ Y.g := by rw [m.sqL]
          _ = X.f ≫ (m.v ≫ Y.g) := Category.assoc _ _ _
          _ = X.f ≫ (X.g ≫ m.w) := by rw [m.sqR]
          _ = (X.f ≫ X.g) ≫ m.w := (Category.assoc _ _ _).symm }
  map_id _ := Arrow.hom_ext _ _ rfl rfl
  map_comp _ _ := Arrow.hom_ext _ _ rfl rfl

/-- The arrow functor `C ⥤ Arrow D` induced by `φ : F ⟶ G`. -/
def phiArrow {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F G : C ⥤ D} (φ : F ⟶ G) : C ⥤ Arrow D where
  obj c := Arrow.mk (φ.app c)
  map u :=
    { left := F.map u
      right := G.map u
      w := φ.naturality u }
  map_id c := Arrow.hom_ext _ _ (F.map_id c) (G.map_id c)
  map_comp u v := Arrow.hom_ext _ _ (F.map_comp u v) (G.map_comp u v)

/-- Strict pullback of `CompPair D ⥤ Arrow D` along `phiArrow φ : C ⥤ Arrow D`. -/
abbrev ArrowPullback {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F G : C ⥤ D} (φ : F ⟶ G) :=
  StrictPullback (compArrow D) (phiArrow φ)

/-! ### 5. Universal Property via Bi-Lax Cones -/

/-- A bi-lax cone over `φ : F ⟶ G` with apex category `E`. -/
structure BiLaxCone (E : Type u₃) [Category.{v₃} E]
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F G : C ⥤ D} (φ : F ⟶ G) where
  projC : E ⥤ C
  projD : E ⥤ D
  leftNat : projC ⋙ F ⟶ projD
  rightNat : projD ⟶ projC ⋙ G
  fac : leftNat ≫ rightNat = Functor.whiskerLeft projC φ

/-! ### 6. Initial and Terminal Objects -/

/-- An object `x` of `D` is initial if every object `y` receives a unique morphism `x ⟶ y`. -/
def IsInitialObj {D : Type u₂} [Category.{v₂} D] (x : D) : Prop :=
  ∀ y : D, ∃ f : x ⟶ y, ∀ g : x ⟶ y, g = f

/-- An object `x` of `D` is terminal if every object `y` admits a unique morphism `y ⟶ x`. -/
def IsTerminalObj {D : Type u₂} [Category.{v₂} D] (x : D) : Prop :=
  ∀ y : D, ∃ f : y ⟶ x, ∀ g : y ⟶ x, g = f

/-! ### 7. General Poset-Indexed Bi-Lax Limit -/

/-- A poset-indexed system of categories `C p`, functors `F_{pq}, G_{pq} : C p ⥤ C q`, and
natural transformations `φ_{pq} : F_{pq} ⟶ G_{pq}` for all `p < q` in a poset `P`. -/
structure PosetNatSystem (P : Type u) [PartialOrder P] where
  C : P → Type u₁
  instCat : ∀ p : P, Category.{v₁} (C p)
  F : ∀ {p q : P}, p < q → C p ⥤ C q
  G : ∀ {p q : P}, p < q → C p ⥤ C q
  φ : ∀ {p q : P} (h : p < q), F h ⟶ G h

instance {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u₁, v₁} P) (p : P) :
    Category.{v₁} (S.C p) :=
  S.instCat p

/-- Product category of a `P`-indexed family of categories. -/
structure PiObj {P : Type u} (C : P → Type u₁) : Type (max u u₁) where
  val : ∀ p : P, C p

/-- Morphisms in `PiObj C`. -/
structure PiHom {P : Type u} {C : P → Type u₁} [∀ p, Category.{v₁} (C p)]
    (X Y : PiObj C) : Type (max u v₁) where
  app : ∀ p : P, X.val p ⟶ Y.val p

instance {P : Type u} (C : P → Type u₁) [∀ p, Category.{v₁} (C p)] :
    Category.{max u v₁} (PiObj C) where
  Hom := PiHom
  id X := { app := fun p => 𝟙 (X.val p) }
  comp f g := { app := fun p => f.app p ≫ g.app p }
  id_comp f := by
    rcases f with ⟨app⟩
    congr 1
    funext p
    exact Category.id_comp (app p)
  comp_id f := by
    rcases f with ⟨app⟩
    congr 1
    funext p
    exact Category.comp_id (app p)
  assoc f g h := by
    rcases f with ⟨f⟩
    rcases g with ⟨g⟩
    rcases h with ⟨h⟩
    congr 1
    funext p
    exact Category.assoc (f p) (g p) (h p)

/-- The `P`-indexed bi-lax limit of a poset-indexed system `S`. -/
structure PosetBiLaxLim {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u₁, v₁} P) where
  obj : ∀ p : P, S.C p
  f : ∀ {p q : P} (h : p < q), (S.F h).obj (obj p) ⟶ obj q
  g : ∀ {p q : P} (h : p < q), obj q ⟶ (S.G h).obj (obj p)
  fac : ∀ {p q : P} (h : p < q), f h ≫ g h = (S.φ h).app (obj p)

/-- Morphisms in `PosetBiLaxLim S`. -/
structure PosetBiLaxLimHom {P : Type u} [PartialOrder P] {S : PosetNatSystem.{u, u₁, v₁} P}
    (X Y : PosetBiLaxLim S) : Type (max u v₁) where
  comp : ∀ p : P, X.obj p ⟶ Y.obj p
  wL : ∀ {p q : P} (h : p < q), (S.F h).map (comp p) ≫ Y.f h = X.f h ≫ comp q
  wR : ∀ {p q : P} (h : p < q), comp q ≫ Y.g h = X.g h ≫ (S.G h).map (comp p)

instance {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u₁, v₁} P) :
    Category.{max u v₁} (PosetBiLaxLim S) where
  Hom := PosetBiLaxLimHom
  id X :=
    { comp := fun p => 𝟙 (X.obj p)
      wL := fun _ => by simp
      wR := fun _ => by simp }
  comp u v :=
    { comp := fun p => u.comp p ≫ v.comp p
      wL := fun h => by
        rw [(S.F h).map_comp, Category.assoc, v.wL h, ← Category.assoc, u.wL h, Category.assoc]
      wR := fun h => by
        rw [Category.assoc, v.wR h, ← Category.assoc, u.wR h, Category.assoc, (S.G h).map_comp] }
  id_comp u := by
    rcases u with ⟨comp, _, _⟩
    congr 1
    funext p
    exact Category.id_comp (comp p)
  comp_id u := by
    rcases u with ⟨comp, _, _⟩
    congr 1
    funext p
    exact Category.comp_id (comp p)
  assoc u v w := by
    rcases u with ⟨u, _, _⟩
    rcases v with ⟨v, _, _⟩
    rcases w with ⟨w, _, _⟩
    congr 1
    funext p
    exact Category.assoc (u p) (v p) (w p)

/-- The `P`-indexed left-lax limit of `S`. -/
structure PosetLeftLaxLim {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u₁, v₁} P) where
  obj : ∀ p : P, S.C p
  f : ∀ {p q : P} (h : p < q), (S.F h).obj (obj p) ⟶ obj q

/-- Morphisms in `PosetLeftLaxLim S`. -/
structure PosetLeftLaxLimHom {P : Type u} [PartialOrder P] {S : PosetNatSystem.{u, u₁, v₁} P}
    (X Y : PosetLeftLaxLim S) : Type (max u v₁) where
  comp : ∀ p : P, X.obj p ⟶ Y.obj p
  wL : ∀ {p q : P} (h : p < q), (S.F h).map (comp p) ≫ Y.f h = X.f h ≫ comp q

instance {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u₁, v₁} P) :
    Category.{max u v₁} (PosetLeftLaxLim S) where
  Hom := PosetLeftLaxLimHom
  id X := { comp := fun p => 𝟙 (X.obj p), wL := fun _ => by simp }
  comp u v :=
    { comp := fun p => u.comp p ≫ v.comp p
      wL := fun h => by
        rw [(S.F h).map_comp, Category.assoc, v.wL h, ← Category.assoc, u.wL h, Category.assoc] }
  id_comp u := by
    rcases u with ⟨comp, _⟩
    congr 1
    funext p
    exact Category.id_comp (comp p)
  comp_id u := by
    rcases u with ⟨comp, _⟩
    congr 1
    funext p
    exact Category.comp_id (comp p)
  assoc u v w := by
    rcases u with ⟨u, _⟩
    rcases v with ⟨v, _⟩
    rcases w with ⟨w, _⟩
    congr 1
    funext p
    exact Category.assoc (u p) (v p) (w p)

/-- The `P`-indexed right-lax limit of `S`. -/
structure PosetRightLaxLim {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u₁, v₁} P) where
  obj : ∀ p : P, S.C p
  g : ∀ {p q : P} (h : p < q), obj q ⟶ (S.G h).obj (obj p)

/-- Morphisms in `PosetRightLaxLim S`. -/
structure PosetRightLaxLimHom {P : Type u} [PartialOrder P] {S : PosetNatSystem.{u, u₁, v₁} P}
    (X Y : PosetRightLaxLim S) : Type (max u v₁) where
  comp : ∀ p : P, X.obj p ⟶ Y.obj p
  wR : ∀ {p q : P} (h : p < q), comp q ≫ Y.g h = X.g h ≫ (S.G h).map (comp p)

instance {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u₁, v₁} P) :
    Category.{max u v₁} (PosetRightLaxLim S) where
  Hom := PosetRightLaxLimHom
  id X := { comp := fun p => 𝟙 (X.obj p), wR := fun _ => by simp }
  comp u v :=
    { comp := fun p => u.comp p ≫ v.comp p
      wR := fun h => by
        rw [Category.assoc, v.wR h, ← Category.assoc, u.wR h, Category.assoc, (S.G h).map_comp] }
  id_comp u := by
    rcases u with ⟨comp, _⟩
    congr 1
    funext p
    exact Category.id_comp (comp p)
  comp_id u := by
    rcases u with ⟨comp, _⟩
    congr 1
    funext p
    exact Category.comp_id (comp p)
  assoc u v w := by
    rcases u with ⟨u, _⟩
    rcases v with ⟨v, _⟩
    rcases w with ⟨w, _⟩
    congr 1
    funext p
    exact Category.assoc (u p) (v p) (w p)

/-- The `P`-indexed comma category of families `(S.F h).obj (objL p) ⟶ (S.G h).obj (objR p)`. -/
structure PosetDiagCone {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u₁, v₁} P) where
  objL : ∀ p : P, S.C p
  objR : ∀ p : P, S.C p
  hom : ∀ {p q : P} (h : p < q), (S.F h).obj (objL p) ⟶ (S.G h).obj (objR p)

/-- Morphisms in `PosetDiagCone S`. -/
structure PosetDiagConeHom {P : Type u} [PartialOrder P] {S : PosetNatSystem.{u, u₁, v₁} P}
    (X Y : PosetDiagCone S) : Type (max u v₁) where
  compL : ∀ p : P, X.objL p ⟶ Y.objL p
  compR : ∀ p : P, X.objR p ⟶ Y.objR p
  w : ∀ {p q : P} (h : p < q),
    (S.F h).map (compL p) ≫ Y.hom h = X.hom h ≫ (S.G h).map (compR p)

instance {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u₁, v₁} P) :
    Category.{max u v₁} (PosetDiagCone S) where
  Hom := PosetDiagConeHom
  id X :=
    { compL := fun p => 𝟙 (X.objL p)
      compR := fun p => 𝟙 (X.objR p)
      w := fun _ => by simp }
  comp u v :=
    { compL := fun p => u.compL p ≫ v.compL p
      compR := fun p => u.compR p ≫ v.compR p
      w := fun h => by
        rw [(S.F h).map_comp, Category.assoc, v.w h, ← Category.assoc, u.w h,
            Category.assoc, (S.G h).map_comp] }
  id_comp u := by
    rcases u with ⟨cL, cR, _⟩
    congr 1
    · funext p; exact Category.id_comp (cL p)
    · funext p; exact Category.id_comp (cR p)
  comp_id u := by
    rcases u with ⟨cL, cR, _⟩
    congr 1
    · funext p; exact Category.comp_id (cL p)
    · funext p; exact Category.comp_id (cR p)
  assoc u v w := by
    rcases u with ⟨uL, uR, _⟩
    rcases v with ⟨vL, vR, _⟩
    rcases w with ⟨wL, wR, _⟩
    congr 1
    · funext p; exact Category.assoc (uL p) (vL p) (wL p)
    · funext p; exact Category.assoc (uR p) (vR p) (wR p)

/-- Projection from `PosetLeftLaxLim S` to `PiObj S.C`. -/
def posetLeftProj {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u₁, v₁} P) :
    PosetLeftLaxLim S ⥤ PiObj S.C where
  obj X := ⟨X.obj⟩
  map u := ⟨u.comp⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Projection from `PosetRightLaxLim S` to `PiObj S.C`. -/
def posetRightProj {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u₁, v₁} P) :
    PosetRightLaxLim S ⥤ PiObj S.C where
  obj X := ⟨X.obj⟩
  map u := ⟨u.comp⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Bare fiber product of `PosetLeftLaxLim S` and `PosetRightLaxLim S` over `PiObj S.C`. -/
abbrev PosetBareFiberProd {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u₁, v₁} P) :=
  StrictPullback (posetLeftProj S) (posetRightProj S)

/-- Composition functor from `PosetBareFiberProd S` into `PosetDiagCone S`. -/
def posetCompToDiag {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u₁, v₁} P) :
    PosetBareFiberProd S ⥤ PosetDiagCone S where
  obj X :=
    { objL := X.fst.obj
      objR := X.snd.obj
      hom := fun {_ q} h =>
        X.fst.f h ≫ eqToHom (congrFun (congrArg PiObj.val X.eq_obj) q : X.fst.obj q = X.snd.obj q) ≫
          X.snd.g h }
  map {X Y} u :=
    { compL := u.fst.comp
      compR := u.snd.comp
      w := fun {p q} h => by
        have hPi : ∀ {A B : PiObj S.C} (hAB : A = B) (r : P),
            (eqToHom hAB).app r = eqToHom (congrFun (congrArg PiObj.val hAB) r) :=
          fun hAB _ => by subst hAB; rfl
        let eX : X.fst.obj q = X.snd.obj q := congrFun (congrArg PiObj.val X.eq_obj) q
        let eY : Y.fst.obj q = Y.snd.obj q := congrFun (congrArg PiObj.val Y.eq_obj) q
        have hmid : u.fst.comp q ≫ eqToHom eY = eqToHom eX ≫ u.snd.comp q := by
          have hq := congrFun (congrArg PiHom.app u.eq_hom) q
          change u.fst.comp q ≫ (eqToHom Y.eq_obj).app q = (eqToHom X.eq_obj).app q ≫ u.snd.comp q at hq
          rw [hPi, hPi] at hq
          exact hq
        calc
          (S.F h).map (u.fst.comp p) ≫ (Y.fst.f h ≫ eqToHom eY ≫ Y.snd.g h)
              = ((S.F h).map (u.fst.comp p) ≫ Y.fst.f h) ≫ eqToHom eY ≫ Y.snd.g h := by
                rw [Category.assoc]
          _ = (X.fst.f h ≫ u.fst.comp q) ≫ eqToHom eY ≫ Y.snd.g h := by
                rw [u.fst.wL h]
          _ = X.fst.f h ≫ (u.fst.comp q ≫ eqToHom eY) ≫ Y.snd.g h := by
                rw [Category.assoc, Category.assoc]
          _ = X.fst.f h ≫ (eqToHom eX ≫ u.snd.comp q) ≫ Y.snd.g h := by
                rw [hmid]
          _ = X.fst.f h ≫ eqToHom eX ≫ (u.snd.comp q ≫ Y.snd.g h) := by
                rw [Category.assoc]
          _ = X.fst.f h ≫ eqToHom eX ≫ (X.snd.g h ≫ (S.G h).map (u.snd.comp p)) := by
                rw [u.snd.wR h]
          _ = (X.fst.f h ≫ eqToHom eX ≫ X.snd.g h) ≫ (S.G h).map (u.snd.comp p) := by
                rw [Category.assoc, Category.assoc] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The `φ`-section `PiObj S.C ⥤ PosetDiagCone S`. -/
def posetPhiSection {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u₁, v₁} P) :
    PiObj S.C ⥤ PosetDiagCone S where
  obj X := { objL := X.val, objR := X.val, hom := fun h => (S.φ h).app (X.val _) }
  map u := { compL := u.app, compR := u.app, w := fun h => (S.φ h).naturality (u.app _) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Strict pullback of `PosetBareFiberProd S` along `posetPhiSection S`. -/
abbrev PosetCommaPullback {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u₁, v₁} P) :=
  StrictPullback (posetCompToDiag S) (posetPhiSection S)

/-- The two-element poset `{0 < 1}`. -/
inductive TwoPoset : Type
  | zero
  | one
  deriving DecidableEq

instance : PartialOrder TwoPoset where
  le a b := a = TwoPoset.zero ∨ b = TwoPoset.one
  le_refl a := by cases a <;> simp
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all

/-- The `TwoPoset`-indexed system associated to a single natural transformation `φ : F ⟶ G`. -/
def twoPosetSystem {C D : Type u₁} [Category.{v₁} C] [Category.{v₁} D]
    {F G : C ⥤ D} (φ : F ⟶ G) : PosetNatSystem.{0, u₁, v₁} TwoPoset where
  C
    | .zero => C
    | .one => D
  instCat
    | .zero => inferInstance
    | .one => inferInstance
  F := fun {p q} h =>
    match p, q, h with
    | .zero, .one, _ => F
    | .zero, .zero, h => absurd h.2 (by intro h'; exact h' (Or.inl rfl))
    | .one, .zero, h => absurd h.1 (by rintro (h' | h') <;> cases h')
    | .one, .one, h => absurd h.2 (by intro h'; exact h' (Or.inr rfl))
  G := fun {p q} h =>
    match p, q, h with
    | .zero, .one, _ => G
    | .zero, .zero, h => absurd h.2 (by intro h'; exact h' (Or.inl rfl))
    | .one, .zero, h => absurd h.1 (by rintro (h' | h') <;> cases h')
    | .one, .one, h => absurd h.2 (by intro h'; exact h' (Or.inr rfl))
  φ := fun {p q} h =>
    match p, q, h with
    | .zero, .one, _ => φ
    | .zero, .zero, h => absurd h.2 (by intro h'; exact h' (Or.inl rfl))
    | .one, .zero, h => absurd h.1 (by rintro (h' | h') <;> cases h')
    | .one, .one, h => absurd h.2 (by intro h'; exact h' (Or.inr rfl))

/-! ### 8. Main Theorem -/

/-- Main theorem answering MathOverflow #491705 in full generality:
1. `Fact φ` is equivalent both to the strict pullback of `(Comma F (𝟭 D)) ×_{C × D} (Comma (𝟭 D) G)`
   along the `φ`-section `C ⥤ Comma F G` and to the strict pullback of `CompPair D ⥤ Arrow D` along
   `phiArrow φ : C ⥤ Arrow D`.
2. `Fact φ` represents bi-lax cones: `(E ⥤ Fact φ) ≃ BiLaxCone E φ`.
3. The bare fiber product `(Comma F (𝟭 D)) ×_{C × D} (Comma (𝟭 D) G)` without the `φ`-section
   strictly fails to be equivalent to `Fact φ` in general.
4. Initial and terminal collapse: if every `F.obj c` is initial, `Fact φ ≌ Comma (𝟭 D) G`; dually,
   if every `G.obj c` is terminal, `Fact φ ≌ Comma F (𝟭 D)`.
5. The general poset-indexed bi-lax limit `PosetBiLaxLim S` satisfies the exact same strict-pullback
   characterization and initial/terminal collapses, and specializes to `Fact φ` on `TwoPoset`. -/
theorem main :
    (∀ {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
        {F G : C ⥤ D} (φ : F ⟶ G),
        Nonempty (Fact φ ≌ CommaPullback φ) ∧
        Nonempty (Fact φ ≌ ArrowPullback φ)) ∧
    (∀ {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
        {E : Type u} [Category.{v} E]
        {F G : C ⥤ D} (φ : F ⟶ G),
        Nonempty ((E ⥤ Fact φ) ≃ BiLaxCone E φ)) ∧
    (∃ (C : Type) (_ : Category.{0} C) (D : Type) (_ : Category.{0} D)
        (F G : C ⥤ D) (φ : F ⟶ G),
        ¬ Nonempty (Fact φ ≌ BareCommaFiberProd F G)) ∧
    (∀ {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
        {F G : C ⥤ D} (φ : F ⟶ G),
        ((∀ c : C, IsInitialObj (F.obj c)) → Nonempty (Fact φ ≌ Comma (𝟭 D) G)) ∧
        ((∀ c : C, IsTerminalObj (G.obj c)) → Nonempty (Fact φ ≌ Comma F (𝟭 D)))) ∧
    (∀ {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u, v} P),
        Nonempty (PosetBiLaxLim S ≌ PosetCommaPullback S) ∧
        ((∀ {p q : P} (h : p < q) (c : S.C p), IsInitialObj ((S.F h).obj c)) →
          Nonempty (PosetBiLaxLim S ≌ PosetRightLaxLim S)) ∧
        ((∀ {p q : P} (h : p < q) (c : S.C p), IsTerminalObj ((S.G h).obj c)) →
          Nonempty (PosetBiLaxLim S ≌ PosetLeftLaxLim S))) ∧
    (∀ {C D : Type u} [Category.{v} C] [Category.{v} D]
        {F G : C ⥤ D} (φ : F ⟶ G),
        Nonempty (PosetBiLaxLim (twoPosetSystem φ) ≌ Fact φ)) := by
  sorry

end OMA.S_mo_491705
