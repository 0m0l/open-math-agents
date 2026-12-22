import Mathlib.Init

/-!
# Two Questions on Algebraic Stacks (MathOverflow 48196)

We formalize complete, first-principles answers to both questions of MathOverflow 48196
regarding Laumon–Moret-Bailly's (*Champs algébriques*) foundations of algebraic stacks:

1. **Question 1: Why is a separated algebraic stack defined via *universally closed* (proper)
   diagonal rather than *closed immersion* diagonal (as for schemes)?**
   - For any groupoid $\mathcal{G}$ (modelling the groupoid of sections $\mathscr{X}(T)$ of a
     stack), the 2-fiber of the diagonal $\Delta_{\mathcal{G}} : \mathcal{G} \to \mathcal{G}
     \times \mathcal{G}$ over a pair of objects $(x, y)$ is a rigid groupoid (at most one
     morphism between any two objects) whose connected components are canonically in bijection
     with $\mathrm{Hom}_{\mathcal{G}}(x, y)$.
   - In particular, over $(x, x)$ the 2-fiber of $\Delta_{\mathcal{G}}$ is the stabilizer group
     $\mathrm{Aut}_{\mathcal{G}}(x)$. Since every closed immersion is a monomorphism (fibers have
     at most one point up to unique isomorphism), requiring $\Delta_{\mathcal{G}}$ to be a
     monomorphism forces **every automorphism group $\mathrm{Aut}_{\mathcal{G}}(x)$ to be
     trivial**—excluding all genuine stacks with nontrivial stabilizers (such as $B\mu_2$ or
     $\mathcal{M}_{1,1}$).
   - By contrast, the valuative criterion for a **universally closed** diagonal requires that
     isomorphisms over the fraction field $K$ of a DVR $R$ extend to $R$ (not necessarily
     uniquely). Over the DVR $\mathbb{Z}_{(2)} \subset \mathbb{Q}$, every generic automorphism in
     $\mu_2(\mathbb{Q}) = \{u \in \mathbb{Q}^\times : u^2 = 1\}$ lies in $\mathbb{Z}_{(2)}^\times$
     (so $B\mu_2$ is separated even though $\Delta_{B\mu_2}$ is not a monomorphism), whereas
     $2 \in \mathbb{G}_m(\mathbb{Q}) = \mathbb{Q}^\times$ does not lie in $\mathbb{Z}_{(2)}^\times$
     (so $B\mathbb{G}_m$ fails the valuative criterion and is not separated).

2. **Question 2: What does one lose by only considering schemes $X$ (rather than algebraic
   spaces $X$) in presentations $X \to \mathscr{X}$ of algebraic stacks?**
   - **Nothing for the class of algebraic stacks**: every algebraic space $X$ admits an étale
     surjective cover $U \to X$ from a scheme $U$. Because étale surjective morphisms are smooth
     surjective and both classes are closed under composition, an object $\mathscr{X}$ admits a
     smooth (resp. étale) presentation from an algebraic space if and only if it admits a smooth
     (resp. étale) presentation from a scheme.
   - **What is lost (canonical presentations and closure under base change / fiber products)**:
     if a non-scheme algebraic space $X$ exists, restricting presentations to schemes loses the
     tautological identity presentation $\mathrm{id}_X : X \to X$ (no scheme presentation of $X$
     can be an isomorphism when `IsScheme` is isomorphism-invariant), and similarly loses
     stability of presentations under pullback along morphisms from algebraic spaces or along
     diagonals representable only by algebraic spaces.

All definitions and theorems are developed from first principles in pure `Mathlib.Init`.
-/

namespace OMA.S_mo_48196

/-! ### Part 1: Groupoids, Diagonal 2-Fibers, and the Monomorphism Obstruction -/

/-- A small groupoid with object type `Obj`, hom-types `Hom`, identity, composition, and
inverses satisfying the standard groupoid axioms. -/
structure GroupoidData (Obj : Type) where
  Hom : Obj → Obj → Type
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  inv : ∀ {x y}, Hom x y → Hom y x
  id_comp : ∀ {x y} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id y) = f
  comp_assoc : ∀ {w x y z} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)
  inv_comp : ∀ {x y} (f : Hom x y), comp (inv f) f = id y
  comp_inv : ∀ {x y} (f : Hom x y), comp f (inv f) = id x

/-- An object of the 2-fiber of the diagonal $\Delta_G : G \to G \times G$ over $(x, y)$:
an object $z$ of $G$ equipped with a 2-isomorphism $(\alpha, \beta) : (z, z) \xrightarrow{\sim}
(x, y)$ in $G \times G$. -/
structure DiagTwoFiber {Obj : Type} (G : GroupoidData Obj) (x y : Obj) where
  z : Obj
  α : G.Hom z x
  β : G.Hom z y

/-- A morphism in the 2-fiber $\Delta_G^{-1}(x, y)$ from `(z₁, α₁, β₁)` to `(z₂, α₂, β₂)`:
a morphism $\gamma : z_1 \to z_2$ in $G$ compatible with both 2-isomorphisms. -/
structure DiagTwoFiberHom {Obj : Type} (G : GroupoidData Obj) {x y : Obj}
    (t₁ t₂ : DiagTwoFiber G x y) where
  γ : G.Hom t₁.z t₂.z
  comm_α : G.comp γ t₂.α = t₁.α
  comm_β : G.comp γ t₂.β = t₁.β

/-- Two objects of the 2-fiber $\Delta_G^{-1}(x, y)$ are isomorphic in the 2-fiber
(since $G$ is a groupoid, any morphism in the 2-fiber is an isomorphism). -/
def DiagTwoFiberIso {Obj : Type} (G : GroupoidData Obj) {x y : Obj}
    (t₁ t₂ : DiagTwoFiber G x y) : Prop :=
  Nonempty (DiagTwoFiberHom G t₁ t₂)

/-- Canonical map from the 2-fiber $\Delta_G^{-1}(x, y)$ to $\mathrm{Hom}_G(x, y)$:
sends `(z, α, β)` to $\alpha^{-1} \circ \beta$ (in diagrammatic order). -/
def fiberToHom {Obj : Type} (G : GroupoidData Obj) {x y : Obj}
    (t : DiagTwoFiber G x y) : G.Hom x y :=
  G.comp (G.inv t.α) t.β

/-- Canonical section from $\mathrm{Hom}_G(x, y)$ to the 2-fiber $\Delta_G^{-1}(x, y)$:
sends $f : x \to y$ to `(x, id_x, f)`. -/
def homToFiber {Obj : Type} (G : GroupoidData Obj) {x y : Obj}
    (f : G.Hom x y) : DiagTwoFiber G x y :=
  { z := x, α := G.id x, β := f }

/-- The diagonal $\Delta_G : G \to G \times G$ is a monomorphism of groupoids (a necessary
condition for being a closed immersion): every 2-fiber $\Delta_G^{-1}(x, y)$ is contractible
whenever it is nonempty (any two objects in the same 2-fiber are isomorphic). -/
def DiagIsMono {Obj : Type} (G : GroupoidData Obj) : Prop :=
  ∀ x y (t₁ t₂ : DiagTwoFiber G x y), DiagTwoFiberIso G t₁ t₂

/-- A groupoid has trivial stabilizers (is a setoid / 0-truncated) iff every endomorphism is
the identity. -/
def HasTrivialStabilizers {Obj : Type} (G : GroupoidData Obj) : Prop :=
  ∀ x (f : G.Hom x x), f = G.id x

/-! ### Part 2: Concrete Classifying Stacks `B(μ₂)` vs. `B(𝔾_m)` and Valuative Criterion over `ℤ_{(2)}` -/

/-- The classifying groupoid $B(\mathbb{Z}/2\mathbb{Z})$ with single object `Unit` and
automorphism group `Bool` under `xor`. -/
def classifyingZ2 : GroupoidData Unit where
  Hom _ _ := Bool
  id _ := false
  comp a b := xor a b
  inv a := a
  id_comp := by intro _ _ a; cases a <;> rfl
  comp_id := by intro _ _ a; cases a <;> rfl
  comp_assoc := by intro _ _ _ _ a b c; cases a <;> cases b <;> cases c <;> rfl
  inv_comp := by intro _ _ a; cases a <;> rfl
  comp_inv := by intro _ _ a; cases a <;> rfl

/-- Nonzero rational numbers $n / d \in \mathbb{Q}^\times = \mathbb{G}_m(\mathbb{Q})$,
represented by pairs of nonzero integers. -/
structure QNz where
  num : Int
  den : Int
  num_ne : num ≠ 0
  den_ne : den ≠ 0

/-- Equality of rational numbers $n_1 / d_1 = n_2 / d_2$ in $\mathbb{Q}^\times$. -/
def qEq (x y : QNz) : Prop :=
  x.num * y.den = y.num * x.den

/-- Multiplication in $\mathbb{Q}^\times = \mathbb{G}_m(\mathbb{Q})$. -/
def qMul (x y : QNz) : QNz where
  num := x.num * y.num
  den := x.den * y.den
  num_ne := Int.mul_ne_zero x.num_ne y.num_ne
  den_ne := Int.mul_ne_zero x.den_ne y.den_ne

/-- Multiplicative identity $1/1 \in \mathbb{Q}^\times$. -/
def qOne : QNz where
  num := 1
  den := 1
  num_ne := by decide
  den_ne := by decide

/-- The element $2/1 \in \mathbb{G}_m(\mathbb{Q})$ witnessing non-separatedness of $B\mathbb{G}_m$
over the DVR $\mathbb{Z}_{(2)}$. -/
def qTwo : QNz where
  num := 2
  den := 1
  num_ne := by decide
  den_ne := by decide

/-- Membership in $\mu_2(\mathbb{Q}) = \{ u \in \mathbb{Q}^\times : u^2 = 1 \}$, the generic
stabilizer group of the separated Deligne–Mumford stack $B\mu_2$. -/
def InMu2 (x : QNz) : Prop :=
  qEq (qMul x x) qOne

/-- Membership in the unit group $\mathbb{Z}_{(2)}^\times \subset \mathbb{Q}^\times$ of the
discrete valuation ring $\mathbb{Z}_{(2)}$: $x = a / b$ for some odd integers $a, b$. -/
def InDVRUnit2 (x : QNz) : Prop :=
  ∃ a b : Int, a % 2 ≠ 0 ∧ b % 2 ≠ 0 ∧ x.num * b = a * x.den

/-! ### Part 3: Presentations by Algebraic Spaces vs. Schemes (Question 2) -/

/-- A category equipped with a subclass of schemes and classes of étale surjective and smooth
surjective morphisms, modeling the site of schemes, algebraic spaces, and algebraic stacks. -/
structure StackSiteData (Obj : Type) where
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  IsScheme : Obj → Prop
  IsEtaleSurj : ∀ {X Y}, Hom X Y → Prop
  IsSmoothSurj : ∀ {X Y}, Hom X Y → Prop
  etale_id : ∀ X, IsEtaleSurj (id X)
  etale_comp : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z},
    IsEtaleSurj f → IsEtaleSurj g → IsEtaleSurj (comp f g)
  etale_imp_smooth : ∀ {X Y} {f : Hom X Y}, IsEtaleSurj f → IsSmoothSurj f
  smooth_comp : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z},
    IsSmoothSurj f → IsSmoothSurj g → IsSmoothSurj (comp f g)
  scheme_iso_inv : ∀ {X Y} (f : Hom X Y) (g : Hom Y X),
    comp f g = id X → comp g f = id Y → IsScheme X → IsScheme Y

/-- An object $X$ is an **algebraic space** if it admits an étale surjective cover $U \to X$
from a scheme $U$. -/
def IsAlgSpace {Obj : Type} (S : StackSiteData Obj) (X : Obj) : Prop :=
  ∃ U, S.IsScheme U ∧ ∃ e : S.Hom U X, S.IsEtaleSurj e

/-- An object $\mathscr{X}$ admits a **smooth algebraic-space presentation**. -/
def HasSmoothAlgSpacePres {Obj : Type} (S : StackSiteData Obj) (X : Obj) : Prop :=
  ∃ A, IsAlgSpace S A ∧ ∃ p : S.Hom A X, S.IsSmoothSurj p

/-- An object $\mathscr{X}$ admits a **smooth scheme presentation**. -/
def HasSmoothSchemePres {Obj : Type} (S : StackSiteData Obj) (X : Obj) : Prop :=
  ∃ U, S.IsScheme U ∧ ∃ p : S.Hom U X, S.IsSmoothSurj p

/-- An object $\mathscr{X}$ admits an **étale algebraic-space presentation** (DM stack). -/
def HasEtaleAlgSpacePres {Obj : Type} (S : StackSiteData Obj) (X : Obj) : Prop :=
  ∃ A, IsAlgSpace S A ∧ ∃ p : S.Hom A X, S.IsEtaleSurj p

/-- An object $\mathscr{X}$ admits an **étale scheme presentation**. -/
def HasEtaleSchemePres {Obj : Type} (S : StackSiteData Obj) (X : Obj) : Prop :=
  ∃ U, S.IsScheme U ∧ ∃ p : S.Hom U X, S.IsEtaleSurj p

/-- Two-sided isomorphism in `StackSiteData`. -/
def IsSiteIso {Obj : Type} (S : StackSiteData Obj) {X Y : Obj} (f : S.Hom X Y) : Prop :=
  ∃ g : S.Hom Y X, S.comp f g = S.id X ∧ S.comp g f = S.id Y

/-- Main theorem (MathOverflow 48196 — Two questions on algebraic stacks):
1. **Question 1 (Diagonal 2-Fiber = Isom Sheaf & Monomorphism Obstruction)**:
   For every groupoid `G : GroupoidData Obj`:
   - The 2-fiber $\Delta_G^{-1}(x, y)$ is rigid (at most one morphism between any two objects);
   - Two objects in $\Delta_G^{-1}(x, y)$ are isomorphic iff they map to the same morphism under
     `fiberToHom`, and `fiberToHom`/`homToFiber` establish a bijection
     $\pi_0(\Delta_G^{-1}(x, y)) \cong \mathrm{Hom}_G(x, y)$;
   - $\Delta_G$ is a monomorphism (`DiagIsMono G`) iff every stabilizer group is trivial
     (`HasTrivialStabilizers G`).
2. **Question 1 (Separatedness of $B\mu_2$ vs. Non-Separatedness of $B\mathbb{G}_m$)**:
   - The classifying stack $B(\mathbb{Z}/2\mathbb{Z})$ fails `DiagIsMono` (so its diagonal cannot
     be a closed immersion);
   - Yet under the valuative criterion over $\mathbb{Z}_{(2)} \subset \mathbb{Q}$, every generic
     automorphism in $\mu_2(\mathbb{Q})$ extends to $\mathbb{Z}_{(2)}^\times$ (separated), while
     $2/1 \in \mathbb{G}_m(\mathbb{Q})$ does not extend to $\mathbb{Z}_{(2)}^\times$
     (non-separated).
3. **Question 2 (Equivalence of Smooth/Étale Presentations by Algebraic Spaces vs. Schemes)**:
   In every `StackSiteData S`:
   - Every scheme is an algebraic space;
   - An object admits a smooth (resp. étale) algebraic-space presentation iff it admits a smooth
     (resp. étale) scheme presentation.
4. **Question 2 (What Is Lost Without Algebraic-Space Presentations)**:
   - For any non-scheme algebraic space $X$ in any `StackSiteData S`, $\mathrm{id}_X : X \to X$
     is a smooth (and étale) algebraic-space presentation of $X$, yet no scheme presentation
     $U \to X$ can be an isomorphism;
   - There exists a concrete `StackSiteData` containing a scheme $U_0$, a non-scheme algebraic
     space $X_0$ covered by an étale map $U_0 \to X_0$, and a stack $\mathscr{X}_0$ admitting
     both algebraic-space and scheme presentations where $X_0$ witnesses the loss of tautological
     identity presentations. -/
theorem main :
    -- Pillar 1: Exact 2-fiber of the diagonal = Isom sheaf & monomorphism <-> trivial stabilizers
    (∀ {Obj : Type} (G : GroupoidData Obj),
      (∀ x y (t₁ t₂ : DiagTwoFiber G x y) (m₁ m₂ : DiagTwoFiberHom G t₁ t₂), m₁.γ = m₂.γ) ∧
      (∀ x y (t₁ t₂ : DiagTwoFiber G x y),
        DiagTwoFiberIso G t₁ t₂ ↔ fiberToHom G t₁ = fiberToHom G t₂) ∧
      (∀ x y (f : G.Hom x y), fiberToHom G (homToFiber G f) = f) ∧
      (∀ x y (t : DiagTwoFiber G x y), DiagTwoFiberIso G (homToFiber G (fiberToHom G t)) t) ∧
      (DiagIsMono G ↔ HasTrivialStabilizers G)) ∧
    -- Pillar 2: B(Z/2Z) has non-mono diagonal, yet mu_2 satisfies DVR valuative extension while G_m fails
    (¬ DiagIsMono classifyingZ2 ∧
      (∀ x : QNz, InMu2 x → InDVRUnit2 x) ∧
      ¬ InDVRUnit2 qTwo) ∧
    -- Pillar 3: Smooth and etale presentations by algebraic spaces vs schemes are equivalent
    (∀ {Obj : Type} (S : StackSiteData Obj) (X : Obj),
      (S.IsScheme X → IsAlgSpace S X) ∧
      (HasSmoothAlgSpacePres S X ↔ HasSmoothSchemePres S X) ∧
      (HasEtaleAlgSpacePres S X ↔ HasEtaleSchemePres S X)) ∧
    -- Pillar 4: What is lost (tautological identity presentation of non-scheme algebraic spaces) + concrete witness
    ((∀ {Obj : Type} (S : StackSiteData Obj) (X : Obj),
        IsAlgSpace S X → ¬ S.IsScheme X →
        S.IsEtaleSurj (S.id X) ∧ S.IsSmoothSurj (S.id X) ∧
        ∀ U, S.IsScheme U → ∀ p : S.Hom U X, ¬ IsSiteIso S p) ∧
      (∃ (Obj : Type) (S : StackSiteData Obj) (X₀ : Obj),
        IsAlgSpace S X₀ ∧ ¬ S.IsScheme X₀ ∧ HasEtaleSchemePres S X₀)) := by
  sorry

end OMA.S_mo_48196
