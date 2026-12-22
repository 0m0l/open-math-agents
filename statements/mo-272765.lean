import Mathlib.Logic.Basic

/-!
# MathOverflow 272765: Category of all sheaves on all spaces and their (co)morphisms

We formalize from first principles the comparison between the two notions of morphisms
in the category of all sheaves over all spaces:
- **Bredon comorphisms** `(f : X → Y, ψ : F → f_* E)` (used for ringed spaces), and
- **Bundle-like / `f^*`-morphisms** `(f : X → Y, θ : E → f^* F)` (total category of the
  Grothendieck fibration `∫ Sh → B`).

Our main theorem establishes four structural pillars:
1. **Bredon Comorphisms as a Grothendieck Bifibration**: Given an indexed category of sheaves
   with adjunctions `f^* ⊣ f_*`, Bredon comorphisms `(f, ψ : F → f_* E)` and transposed
   morphisms `(f, φ : f^* F → E)` form categories over `B` that are strictly isomorphic via
   `f^* ⊣ f_*`, and the forgetful projection `π_com` to `B` is a Grothendieck bifibration
   (both cartesian and cocartesian lifts exist for every base morphism).
2. **Category Structure & Grothendieck Fibration of `f^*`-Morphisms**: The pairs
   `(f : X → Y, θ : E → f^* F)` form a category `C_bun` over `B` whose projection to `B` is
   a Grothendieck fibration (with cartesian lifts over every base morphism `f`).
3. **Exact Obstruction to Opfibration & Constructive Failure for Stalk Pullback**:
   (a) A pair `(f : X → Y, E ∈ Sh(X))` admits a cocartesian lift in `C_bun` if and only if
       the functor `F ↦ Hom_{Sh(X)}(E, f^* F)` is representable.
   (b) For the concrete stalk-at-`∞` pullback `i_∞^*` on `ℕ`-directed germ systems
       (sheaves on the neighborhood filter of `∞ ∈ ℕ ∪ {∞}`), `i_∞^*` fails to preserve
       `ℕ`-indexed products, so `i_∞^*` admits no left adjoint and `C_bun` is not an opfibration.
4. **Exact Isomorphism with Classical Bundle Maps**: Over spaces/sets with fibered bundles
   `p : E → X`, the category of pullback bundle morphisms `(f, θ : E → f^* F)` covering `id_X`
   is strictly isomorphic over the base to the classical category of bundle maps
   `(f : X → Y, f̃ : E → F)` with `q ∘ f̃ = f ∘ p`.
-/

namespace OMA.S_mo_272765

/-! ### Part 1: Categories, Indexed Sheaves, and Adjoint Pushforward -/

/-- A locally small category (`Obj : Type 1`, `Hom : Obj → Obj → Type`). -/
structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A category structure on a fixed object type `Obj` and hom family `Hom`. -/
structure CatOn (Obj : Type 1) (Hom : Obj → Obj → Type) where
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Transport a morphism along equalities of its endpoints. -/
def eqHom {C : Cat} {A B A' B' : C.Obj} (hA : A = A') (hB : B = B')
    (f : C.Hom A B) : C.Hom A' B' :=
  hA ▸ hB ▸ f

/-- A pseudofunctor `Sh : B^op → Cat` of sheaves and pullback functors `f^* : Sh(Y) → Sh(X)`
with coherence isomorphisms `id_X^* ≅ Id` and `(g ∘ f)^* ≅ f^* ∘ g^*`. -/
structure IndexedSheaves (B : Cat) where
  fiber : B.Obj → Cat
  pullObj : ∀ {X Y : B.Obj}, B.Hom X Y → (fiber Y).Obj → (fiber X).Obj
  pullMap : ∀ {X Y : B.Obj} (f : B.Hom X Y) {E F : (fiber Y).Obj},
    (fiber Y).Hom E F → (fiber X).Hom (pullObj f E) (pullObj f F)
  pullMap_id : ∀ {X Y : B.Obj} (f : B.Hom X Y) (E : (fiber Y).Obj),
    pullMap f ((fiber Y).id E) = (fiber X).id (pullObj f E)
  pullMap_comp : ∀ {X Y : B.Obj} (f : B.Hom X Y) {E F G : (fiber Y).Obj}
    (v : (fiber Y).Hom F G) (u : (fiber Y).Hom E F),
    pullMap f ((fiber Y).comp v u) = (fiber X).comp (pullMap f v) (pullMap f u)
  pullIdHom : ∀ (X : B.Obj) (E : (fiber X).Obj), (fiber X).Hom (pullObj (B.id X) E) E
  pullIdInv : ∀ (X : B.Obj) (E : (fiber X).Obj), (fiber X).Hom E (pullObj (B.id X) E)
  pullId_hom_inv : ∀ (X : B.Obj) (E : (fiber X).Obj),
    (fiber X).comp (pullIdHom X E) (pullIdInv X E) = (fiber X).id E
  pullId_inv_hom : ∀ (X : B.Obj) (E : (fiber X).Obj),
    (fiber X).comp (pullIdInv X E) (pullIdHom X E) = (fiber X).id (pullObj (B.id X) E)
  pullId_nat : ∀ (X : B.Obj) {E F : (fiber X).Obj} (u : (fiber X).Hom E F),
    (fiber X).comp u (pullIdHom X E) = (fiber X).comp (pullIdHom X F) (pullMap (B.id X) u)
  pullCompHom : ∀ {X Y Z : B.Obj} (g : B.Hom Y Z) (f : B.Hom X Y) (E : (fiber Z).Obj),
    (fiber X).Hom (pullObj (B.comp g f) E) (pullObj f (pullObj g E))
  pullCompInv : ∀ {X Y Z : B.Obj} (g : B.Hom Y Z) (f : B.Hom X Y) (E : (fiber Z).Obj),
    (fiber X).Hom (pullObj f (pullObj g E)) (pullObj (B.comp g f) E)
  pullComp_hom_inv : ∀ {X Y Z : B.Obj} (g : B.Hom Y Z) (f : B.Hom X Y) (E : (fiber Z).Obj),
    (fiber X).comp (pullCompHom g f E) (pullCompInv g f E) = (fiber X).id (pullObj f (pullObj g E))
  pullComp_inv_hom : ∀ {X Y Z : B.Obj} (g : B.Hom Y Z) (f : B.Hom X Y) (E : (fiber Z).Obj),
    (fiber X).comp (pullCompInv g f E) (pullCompHom g f E) = (fiber X).id (pullObj (B.comp g f) E)
  pullComp_nat : ∀ {X Y Z : B.Obj} (g : B.Hom Y Z) (f : B.Hom X Y) {E F : (fiber Z).Obj}
    (u : (fiber Z).Hom E F),
    (fiber X).comp (pullMap f (pullMap g u)) (pullCompHom g f E) =
      (fiber X).comp (pullCompHom g f F) (pullMap (B.comp g f) u)
  pull_left_unit : ∀ {X Y : B.Obj} (f : B.Hom X Y) (F : (fiber Y).Obj),
    (fiber X).comp (pullMap f (pullIdHom Y F)) (pullCompHom (B.id Y) f F) =
      eqHom (congrArg (fun k => pullObj k F) (B.id_comp f).symm) rfl ((fiber X).id (pullObj f F))
  pull_right_unit : ∀ {X Y : B.Obj} (f : B.Hom X Y) (F : (fiber Y).Obj),
    (fiber X).comp (pullIdHom X (pullObj f F)) (pullCompHom f (B.id X) F) =
      eqHom (congrArg (fun k => pullObj k F) (B.comp_id f).symm) rfl ((fiber X).id (pullObj f F))
  pull_assoc : ∀ {W X Y Z : B.Obj} (h : B.Hom Y Z) (g : B.Hom X Y) (f : B.Hom W X)
    (E : (fiber Z).Obj),
    (fiber W).comp (pullCompHom g f (pullObj h E)) (pullCompHom h (B.comp g f) E) =
      (fiber W).comp (pullMap f (pullCompHom h g E))
        ((fiber W).comp (pullCompHom (B.comp h g) f E)
          (eqHom (congrArg (fun k => pullObj k E) (B.comp_assoc h g f)) rfl
            ((fiber W).id (pullObj (B.comp (B.comp h g) f) E))))

/-- An indexed category of sheaves equipped with right adjoint pushforwards `f^* ⊣ f_*`. -/
structure IndexedAdjointSheaves (B : Cat) extends IndexedSheaves B where
  pushObj : ∀ {X Y : B.Obj}, B.Hom X Y → (fiber X).Obj → (fiber Y).Obj
  pushMap : ∀ {X Y : B.Obj} (f : B.Hom X Y) {E F : (fiber X).Obj},
    (fiber X).Hom E F → (fiber Y).Hom (pushObj f E) (pushObj f F)
  pushMap_id : ∀ {X Y : B.Obj} (f : B.Hom X Y) (E : (fiber X).Obj),
    pushMap f ((fiber X).id E) = (fiber Y).id (pushObj f E)
  pushMap_comp : ∀ {X Y : B.Obj} (f : B.Hom X Y) {E F G : (fiber X).Obj}
    (v : (fiber X).Hom F G) (u : (fiber X).Hom E F),
    pushMap f ((fiber X).comp v u) = (fiber Y).comp (pushMap f v) (pushMap f u)
  adjUnit : ∀ {X Y : B.Obj} (f : B.Hom X Y) (F : (fiber Y).Obj),
    (fiber Y).Hom F (pushObj f (pullObj f F))
  adjCounit : ∀ {X Y : B.Obj} (f : B.Hom X Y) (E : (fiber X).Obj),
    (fiber X).Hom (pullObj f (pushObj f E)) E
  adjUnit_nat : ∀ {X Y : B.Obj} (f : B.Hom X Y) {F1 F2 : (fiber Y).Obj}
    (u : (fiber Y).Hom F1 F2),
    (fiber Y).comp (pushMap f (pullMap f u)) (adjUnit f F1) =
      (fiber Y).comp (adjUnit f F2) u
  adjCounit_nat : ∀ {X Y : B.Obj} (f : B.Hom X Y) {E1 E2 : (fiber X).Obj}
    (u : (fiber X).Hom E1 E2),
    (fiber X).comp u (adjCounit f E1) =
      (fiber X).comp (adjCounit f E2) (pullMap f (pushMap f u))
  adj_left_tri : ∀ {X Y : B.Obj} (f : B.Hom X Y) (F : (fiber Y).Obj),
    (fiber X).comp (adjCounit f (pullObj f F)) (pullMap f (adjUnit f F)) =
      (fiber X).id (pullObj f F)
  adj_right_tri : ∀ {X Y : B.Obj} (f : B.Hom X Y) (E : (fiber X).Obj),
    (fiber Y).comp (pushMap f (adjCounit f E)) (adjUnit f (pushObj f E)) =
      (fiber Y).id (pushObj f E)

/-! ### Part 2: Total Objects, the Three Morphism Notions, and (Co)Cartesian Lifts -/

/-- An object of the category of all sheaves over all spaces: a pair `(X, E)` with `E ∈ Sh(X)`. -/
structure TotObj {B : Cat} (S : IndexedSheaves B) where
  base : B.Obj
  sheaf : (S.fiber base).Obj

/-- The second notion of morphism (`f^*`-morphism / bundle-like morphism):
a pair `(f : X → Y, θ : E → f^* F)`. -/
structure BunHom {B : Cat} (S : IndexedSheaves B) (P Q : TotObj S) where
  baseMap : B.Hom P.base Q.base
  fiberMap : (S.fiber P.base).Hom P.sheaf (S.pullObj baseMap Q.sheaf)

/-- Bredon's comorphism `(f : X → Y, ψ : F → f_* E)` from `(X, E)` to `(Y, F)`. -/
structure ComHom {B : Cat} (S : IndexedAdjointSheaves B)
    (P Q : TotObj S.toIndexedSheaves) where
  baseMap : B.Hom P.base Q.base
  coMap : (S.fiber Q.base).Hom Q.sheaf (S.pushObj baseMap P.sheaf)

/-- Transposed `f^*`-covariant morphism `(f : X → Y, φ : f^* F → E)` from `(X, E)` to `(Y, F)`. -/
structure CovPullHom {B : Cat} (S : IndexedSheaves B) (P Q : TotObj S) where
  baseMap : B.Hom P.base Q.base
  pullMap : (S.fiber P.base).Hom (S.pullObj baseMap Q.sheaf) P.sheaf

/-- A morphism `m : P → Q` in a category `E` over `B` is cartesian if every `k : R → Q`
whose base projection factors as `π(m) ∘ h` lifts uniquely to `u : R → P` over `h` with
`m ∘ u = k`. -/
def IsCartesian {Obj : Type 1} {Hom : Obj → Obj → Type} {B : Cat}
    (E : CatOn Obj Hom) (πObj : Obj → B.Obj)
    (πHom : ∀ {P Q : Obj}, Hom P Q → B.Hom (πObj P) (πObj Q))
    {P Q : Obj} (m : Hom P Q) : Prop :=
  ∀ {R : Obj} (k : Hom R Q) (h : B.Hom (πObj R) (πObj P)),
    πHom k = B.comp (πHom m) h →
    ∃ u : Hom R P,
      πHom u = h ∧ E.comp m u = k ∧
      ∀ u' : Hom R P, πHom u' = h → E.comp m u' = k → u' = u

/-- Dual notion: a morphism `m : P → Q` in `E` over `B` is cocartesian if every `k : P → R`
whose base projection factors as `h ∘ π(m)` lifts uniquely to `u : Q → R` over `h` with
`u ∘ m = k`. -/
def IsCocartesian {Obj : Type 1} {Hom : Obj → Obj → Type} {B : Cat}
    (E : CatOn Obj Hom) (πObj : Obj → B.Obj)
    (πHom : ∀ {P Q : Obj}, Hom P Q → B.Hom (πObj P) (πObj Q))
    {P Q : Obj} (m : Hom P Q) : Prop :=
  ∀ {R : Obj} (k : Hom P R) (h : B.Hom (πObj Q) (πObj R)),
    πHom k = B.comp h (πHom m) →
    ∃ u : Hom Q R,
      πHom u = h ∧ E.comp u m = k ∧
      ∀ u' : Hom Q R, πHom u' = h → E.comp u' m = k → u' = u

/-! ### Part 3: Stalk-at-`∞` Pullback on `ℕ`-Directed Germ Systems (Sheaves on `ℕ ∪ {∞}`) -/

/-- A germ system at `∞ ∈ ℕ ∪ {∞}`: a directed system of sets `(level n)_{n ∈ ℕ}` with
restriction maps `step n : level n → level (n + 1)`. -/
structure GermSys where
  level : Nat → Type
  step : ∀ n : Nat, level n → level (n + 1)

/-- Iterate `A.step` `k` times from level `n` to level `n + k`. -/
def GermSys.shift (A : GermSys) : ∀ (n k : Nat), A.level n → A.level (n + k)
  | _, 0, x => x
  | n, k + 1, x => A.step (n + k) (A.shift n k x)

/-- Equivalence relation defining the stalk `i_∞^*(A) = colim_n A.level n`. -/
def GermRel (A : GermSys) (p q : Sigma A.level) : Prop :=
  ∃ (k1 k2 : Nat) (h : p.1 + k1 = q.1 + k2),
    (h ▸ A.shift p.1 k1 p.2) = A.shift q.1 k2 q.2

/-- The stalk at `∞`, `i_∞^*(A) := (Σ n, A.level n) / GermRel A`. -/
def stalkInf (A : GermSys) : Type :=
  Quot (GermRel A)

/-- A morphism of germ systems `(A_n) → (B_n)` commuting with restriction steps. -/
structure GermHom (A B : GermSys) where
  fn : ∀ n : Nat, A.level n → B.level n
  comm : ∀ (n : Nat) (x : A.level n), fn (n + 1) (A.step n x) = B.step n (fn n x)

/-- Induced map on stalks `i_∞^*(φ) : i_∞^*(A) → i_∞^*(B)`. -/
def stalkMap {A B : GermSys} (φ : GermHom A B) : stalkInf A → stalkInf B :=
  Quot.lift (fun p => Quot.mk (GermRel B) ⟨p.1, φ.fn p.1 p.2⟩) (fun p q hpq => by
    rcases hpq with ⟨k1, k2, h, hshift⟩
    apply Quot.sound
    refine ⟨k1, k2, h, ?_⟩
    have hcomm : ∀ (n k : Nat) (x : A.level n),
        φ.fn (n + k) (A.shift n k x) = B.shift n k (φ.fn n x) := by
      intro n k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro x
        change φ.fn ((n + k) + 1) (A.step (n + k) (A.shift n k x)) =
          B.step (n + k) (B.shift n k (φ.fn n x))
        rw [φ.comm, ih]
    have htr : ∀ {m1 m2 : Nat} (hm : m1 = m2) (x : A.level m1) (y : A.level m2),
        (hm ▸ x) = y → (hm ▸ φ.fn m1 x) = φ.fn m2 y := by
      intro m1 m2 hm x y hxy
      subst hm; subst hxy; rfl
    rw [← hcomm p.1 k1 p.2, ← hcomm q.1 k2 q.2]
    exact htr h (A.shift p.1 k1 p.2) (A.shift q.1 k2 q.2) hshift)

/-- Product of an `ℕ`-indexed family of germ systems: `(∏_k F_k)_n = ∀ k, (F_k)_n`. -/
def prodGermSys (F : Nat → GermSys) : GermSys where
  level := fun n => ∀ k : Nat, (F k).level n
  step := fun n x k => (F k).step n (x k)

/-- Projection `∏_k F_k → F_j` of germ systems. -/
def prodGermProj (F : Nat → GermSys) (j : Nat) : GermHom (prodGermSys F) (F j) where
  fn := fun _ x => x j
  comm := fun _ _ => rfl

/-- The `k`-th test germ system `T_k`: `PUnit` for `n < k` and `Bool` for `n ≥ k`,
transitioning via `PUnit.unit ↦ false` at `n = k - 1` and `id` thereafter. -/
def testGermSys (k : Nat) : GermSys where
  level := fun n => if n < k then PUnit else Bool
  step := fun n x =>
    if h1 : n + 1 < k then
      by rw [if_pos h1]; exact PUnit.unit
    else if h0 : n < k then
      by rw [if_neg h1]; exact false
    else
      by
        rw [if_neg h1]
        rw [if_neg h0] at x
        exact x

/-! ### Part 4: Fibered Bundles and Bundle Maps -/

/-- A fibered bundle `p : Total → Base` of types. -/
structure TypeBundle where
  Base : Type
  Total : Type
  proj : Total → Base

/-- A classical bundle map `(f : X → Y, f̃ : E → F)` with `q ∘ f̃ = f ∘ p`. -/
structure BundleSquareHom (E F : TypeBundle) where
  baseMap : E.Base → F.Base
  totalMap : E.Total → F.Total
  comm : ∀ e : E.Total, F.proj (totalMap e) = baseMap (E.proj e)

/-- The pullback bundle `f^* F = { (x, y) ∈ X × F | f(x) = q(y) }` over `X`. -/
def pullbackTotal {X : Type} (F : TypeBundle) (f : X → F.Base) : Type :=
  { p : X × F.Total // f p.1 = F.proj p.2 }

/-- A pullback-form bundle morphism `(f : X → Y, θ : E → f^* F)` covering `id_X`. -/
structure PullbackBundleHom (E F : TypeBundle) where
  baseMap : E.Base → F.Base
  fiberMap : E.Total → pullbackTotal F baseMap
  coversId : ∀ e : E.Total, (fiberMap e).1.1 = E.proj e

/-! ### Main Theorem -/

theorem main :
    -- Pillar 1: Bredon comorphisms ≅ f^*-covariant morphisms over B, and form a Grothendieck bifibration
    (∀ {B : Cat} (S : IndexedAdjointSheaves B),
      ∃ (catCom : CatOn (TotObj S.toIndexedSheaves) (ComHom S))
        (catCov : CatOn (TotObj S.toIndexedSheaves) (CovPullHom S.toIndexedSheaves))
        (F_hom : ∀ {P Q}, ComHom S P Q → CovPullHom S.toIndexedSheaves P Q)
        (G_hom : ∀ {P Q}, CovPullHom S.toIndexedSheaves P Q → ComHom S P Q),
        -- Strict isomorphism of categories catCom ≅ catCov over B
        (∀ {P Q} (m : ComHom S P Q), (F_hom m).baseMap = m.baseMap) ∧
        (∀ {P Q} (m : ComHom S P Q), G_hom (F_hom m) = m) ∧
        (∀ {P Q} (n : CovPullHom S.toIndexedSheaves P Q), F_hom (G_hom n) = n) ∧
        (∀ P, F_hom (catCom.id P) = catCov.id P) ∧
        (∀ {P Q R} (m2 : ComHom S Q R) (m1 : ComHom S P Q),
          F_hom (catCom.comp m2 m1) = catCov.comp (F_hom m2) (F_hom m1)) ∧
        -- Base projection functoriality
        (∀ P, (catCom.id P).baseMap = B.id P.base) ∧
        (∀ {P Q R} (m2 : ComHom S Q R) (m1 : ComHom S P Q),
          (catCom.comp m2 m1).baseMap = B.comp m2.baseMap m1.baseMap) ∧
        -- Grothendieck bifibration: cartesian and cocartesian lifts exist for every base map f
        (∀ {X Y : B.Obj} (f : B.Hom X Y) (F : (S.fiber Y).Obj),
          ∃ m : ComHom S ⟨X, S.pullObj f F⟩ ⟨Y, F⟩,
            m.baseMap = f ∧ IsCartesian catCom TotObj.base (fun u => u.baseMap) m) ∧
        (∀ {X Y : B.Obj} (f : B.Hom X Y) (E : (S.fiber X).Obj),
          ∃ m : ComHom S ⟨X, E⟩ ⟨Y, S.pushObj f E⟩,
            m.baseMap = f ∧ IsCocartesian catCom TotObj.base (fun u => u.baseMap) m)) ∧
    -- Pillar 2: Bundle-like f^*-morphisms form a category C_bun whose projection to B is a Grothendieck fibration
    (∀ {B : Cat} (S : IndexedSheaves B),
      ∃ (catBun : CatOn (TotObj S) (BunHom S)),
        (∀ P, (catBun.id P).baseMap = B.id P.base) ∧
        (∀ {P Q R} (m2 : BunHom S Q R) (m1 : BunHom S P Q),
          (catBun.comp m2 m1).baseMap = B.comp m2.baseMap m1.baseMap) ∧
        (∀ {X Y : B.Obj} (f : B.Hom X Y) (F : (S.fiber Y).Obj),
          ∃ m : BunHom S ⟨X, S.pullObj f F⟩ ⟨Y, F⟩,
            m.baseMap = f ∧ IsCartesian catBun TotObj.base (fun u => u.baseMap) m)) ∧
    -- Pillar 3: Exact representability criterion for cocartesian lifts in C_bun & stalk-at-∞ counterexample
    ((∀ {B : Cat} (S : IndexedSheaves B) {X Y : B.Obj} (f : B.Hom X Y) (E : (S.fiber X).Obj),
      (∃ (L : (S.fiber Y).Obj) (η : (S.fiber X).Hom E (S.pullObj f L)),
        ∀ (F : (S.fiber Y).Obj) (θ : (S.fiber X).Hom E (S.pullObj f F)),
          ∃ (u : (S.fiber Y).Hom L F),
            (S.fiber X).comp (S.pullMap f u) η = θ ∧
            ∀ (u' : (S.fiber Y).Hom L F),
              (S.fiber X).comp (S.pullMap f u') η = θ → u' = u) ↔
      (∃ (L : (S.fiber Y).Obj) (η : (S.fiber X).Hom E (S.pullObj f L)),
        ∀ (Z : B.Obj) (F : (S.fiber Z).Obj) (h : B.Hom Y Z)
          (τ : (S.fiber X).Hom E (S.pullObj (B.comp h f) F)),
          ∃ (u : (S.fiber Y).Hom L (S.pullObj h F)),
            (S.fiber X).comp (S.pullCompInv h f F)
              ((S.fiber X).comp (S.pullMap f u) η) = τ ∧
            ∀ (u' : (S.fiber Y).Hom L (S.pullObj h F)),
              (S.fiber X).comp (S.pullCompInv h f F)
                ((S.fiber X).comp (S.pullMap f u') η) = τ → u' = u)) ∧
      (¬ ∃ (x : stalkInf (prodGermSys testGermSys)),
        ∀ k : Nat,
          stalkMap (prodGermProj testGermSys k) x =
            Quot.mk (GermRel (testGermSys k))
              ⟨k, by dsimp [testGermSys]; rw [if_neg (Nat.lt_irrefl k)]; exact true⟩)) ∧
    -- Pillar 4: Strict isomorphism of categories between pullback bundle morphisms and classical bundle maps
    (∃ (catPull : CatOn TypeBundle PullbackBundleHom)
       (catSq : CatOn TypeBundle BundleSquareHom)
       (toSquare : ∀ {E F : TypeBundle}, PullbackBundleHom E F → BundleSquareHom E F)
       (fromSquare : ∀ {E F : TypeBundle}, BundleSquareHom E F → PullbackBundleHom E F),
      (∀ {E F : TypeBundle} (m : PullbackBundleHom E F), (toSquare m).baseMap = m.baseMap) ∧
      (∀ {E F : TypeBundle} (m : PullbackBundleHom E F), fromSquare (toSquare m) = m) ∧
      (∀ {E F : TypeBundle} (n : BundleSquareHom E F), toSquare (fromSquare n) = n) ∧
      (∀ E : TypeBundle, toSquare (catPull.id E) = catSq.id E) ∧
      (∀ {E F G : TypeBundle} (m2 : PullbackBundleHom F G) (m1 : PullbackBundleHom E F),
        toSquare (catPull.comp m2 m1) = catSq.comp (toSquare m2) (toSquare m1))) := by
  sorry

end OMA.S_mo_272765
