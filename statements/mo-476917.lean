import Mathlib.Algebra.Field.Basic

/-!
# Reconstruction of a Poisson-Lie Group Structure from a Lie Bialgebra (mo-476917)

Formalizes:
1. **General 1-cocycle & Sklyanin coboundary reconstruction**:
   Given a group `G` acting linearly on an abelian group `W` via `Ad : G → W → W`,
   any coboundary `Π_r g = Ad g r - r` satisfies the multiplicative 1-cocycle equation
   `c (g₁ * g₂) = c g₁ + Ad g₁ (c g₂)`, and any 1-cocycle satisfies `c 1 = 0` and
   `Π (g⁻¹) = - Ad (g⁻¹) (c g)`.
2. **The Borel Lie bialgebra `b₊ ⊂ sl₂`**:
   Over any field `K` with `2 ≠ 0`, `b₊ = K × K` with basis `H = (1, 0)`, `E = (0, 1)`,
   bracket `[H, E] = 2E`, wedge `E ∧ H = 1`, adjoint action `ad_{(x, y)}(w) = 2 x w`,
   and cobracket `δ(H) = 0`, `δ(E) = E ∧ H` forms a Lie bialgebra (skew-symmetry,
   Jacobi identity, and 1-cocycle identity for `δ`), and `δ` is not a coboundary on `b₊`.
3. **Explicit integration to the simply-connected Borel group `B₊`**:
   For `B₊ = {(a, b) ∈ K × K | a ≠ 0}` with multiplication
   `(a₁, b₁) * (a₂, b₂) = (a₁ a₂, a₁ b₂ + a₂⁻¹ b₁)` and adjoint action
   `Ad_{(a, b)}(E ∧ H) = a² (E ∧ H)`:
   - `B₊` is a group and `Ad` is a group action compatible with `[·, ·]` and `∧`.
   - `Π(a, b) = a b` is the unique 1-cocycle `φ : B₊ → K` with `φ(a, 0) = 0` and `φ(1, b) = b`.
4. **Explicit Poisson bracket on `B₊`**:
   The bracket `{f, h}(a, b) = a b (f_a h_b - f_b h_a)` satisfies skew-symmetry,
   the Leibniz rule, the Jacobi identity, Poisson-Lie multiplicativity
   `{f ∘ m, h ∘ m}_{B₊ × B₊} = {f, h}_{B₊} ∘ m`, and linearizes at `(1, 0)` to `δ`.
-/

namespace OMA.S_mo_476917

/-- A multiplicative group `G` acting additively on an abelian group `W` via `Ad`. -/
structure AdjointRep (G W : Type*) [Group G] [AddCommGroup W] where
  Ad : G → W → W
  ad_one : ∀ w : W, Ad 1 w = w
  ad_mul : ∀ g₁ g₂ : G, ∀ w : W, Ad (g₁ * g₂) w = Ad g₁ (Ad g₂ w)
  ad_add : ∀ g : G, ∀ w₁ w₂ : W, Ad g (w₁ + w₂) = Ad g w₁ + Ad g w₂
  ad_neg : ∀ g : G, ∀ w : W, Ad g (-w) = -Ad g w

/-- The multiplicative 1-cocycle condition `c (g₁ * g₂) = c g₁ + Ad g₁ (c g₂)`. -/
def IsGroupCocycle {G W : Type*} [Group G] [AddCommGroup W]
    (R : AdjointRep G W) (c : G → W) : Prop :=
  ∀ g₁ g₂ : G, c (g₁ * g₂) = c g₁ + R.Ad g₁ (c g₂)

/-- The Sklyanin coboundary map `g ↦ Ad g r - r`. -/
def sklyaninCoboundary {G W : Type*} [Group G] [AddCommGroup W]
    (R : AdjointRep G W) (r : W) (g : G) : W :=
  R.Ad g r - r

/-- Lie bracket on `b₊ = K × K` with `[H, E] = 2 E`, where `H = (1, 0)` and `E = (0, 1)`. -/
def bBracket {K : Type*} [Field K] (u v : K × K) : K × K :=
  (0, 2 * (u.1 * v.2 - v.1 * u.2))

/-- Exterior product `b₊ × b₊ → Λ² b₊ ≅ K` sending `(E, H)` to `1`. -/
def bWedge {K : Type*} [Field K] (u v : K × K) : K :=
  u.2 * v.1 - u.1 * v.2

/-- Adjoint action of `b₊` on `Λ² b₊ ≅ K`: `ad_{(x, y)}(w) = 2 x w`. -/
def bAdLie {K : Type*} [Field K] (u : K × K) (w : K) : K :=
  2 * u.1 * w

/-- Lie bialgebra cobracket on `b₊`: `δ(H) = 0`, `δ(E) = E ∧ H`. -/
def bDelta {K : Type*} [Field K] (u : K × K) : K :=
  u.2

/-- Elements `(a, b) ∈ K × K` with `a ≠ 0`, modeling upper-triangular matrices
`[[a, b], [0, a⁻¹]]`. -/
structure BPlus (K : Type*) [Field K] where
  a : K
  b : K
  ha : a ≠ 0

/-- Group multiplication on `B₊`: `(a₁, b₁) * (a₂, b₂) = (a₁ a₂, a₁ b₂ + a₂⁻¹ b₁)`. -/
def bMul {K : Type*} [Field K] (g₁ g₂ : BPlus K) : BPlus K :=
  ⟨g₁.a * g₂.a, g₁.a * g₂.b + g₂.a⁻¹ * g₁.b, mul_ne_zero g₁.ha g₂.ha⟩

/-- Identity element `(1, 0)` of `B₊`. -/
def bOne {K : Type*} [Field K] : BPlus K :=
  ⟨1, 0, one_ne_zero⟩

/-- Inverse element `(a⁻¹, -b)` of `(a, b)` in `B₊`. -/
def bInv {K : Type*} [Field K] (g : BPlus K) : BPlus K :=
  ⟨g.a⁻¹, -g.b, inv_ne_zero g.ha⟩

/-- Adjoint action of `B₊` on `b₊`: `Ad_{(a, b)}(x, y) = (x, a² y - 2 a b x)`. -/
def bAd {K : Type*} [Field K] (g : BPlus K) (u : K × K) : K × K :=
  (u.1, g.a * g.a * u.2 - 2 * g.a * g.b * u.1)

/-- Induced adjoint action of `B₊` on `Λ² b₊ ≅ K`: `Ad_{(a, b)}(w) = a² w`. -/
def bAdWedge {K : Type*} [Field K] (g : BPlus K) (w : K) : K :=
  g.a * g.a * w

/-- Explicit 1-cocycle `Π(a, b) = a * b` integrating `δ` on `B₊`. -/
def bCocycle {K : Type*} [Field K] (g : BPlus K) : K :=
  g.a * g.b

/-- First-order partial derivatives `(∂_a f, ∂_b f)` at a point. -/
structure Jet1 (K : Type*) where
  fa : K
  fb : K

/-- Second-order symmetric partial derivatives `(f_a, f_b, f_aa, f_ab, f_bb)` at a point. -/
structure Jet2 (K : Type*) where
  fa : K
  fb : K
  faa : K
  fab : K
  fbb : K

/-- The explicit Poisson bracket `{f, h}(a, b) = a b (f_a h_b - f_b h_a)` on `B₊`. -/
def poissonB {K : Type*} [Field K] (a b : K) (f h : Jet1 K) : K :=
  a * b * (f.fa * h.fb - f.fb * h.fa)

/-- First-order jet of `{g, h}` at `(a, b)` computed by the product and chain rules. -/
def poissonJet1 {K : Type*} [Field K] (a b : K) (g h : Jet2 K) : Jet1 K :=
  ⟨b * (g.fa * h.fb - g.fb * h.fa) +
      a * b * (g.faa * h.fb + g.fa * h.fab - g.fab * h.fa - g.fb * h.faa),
   a * (g.fa * h.fb - g.fb * h.fa) +
      a * b * (g.fab * h.fb + g.fa * h.fbb - g.fbb * h.fa - g.fb * h.fab)⟩

/-- Product Poisson bracket `{F, H}_{B₊ × B₊}` at `((a₁, b₁), (a₂, b₂))`. -/
def poissonProd {K : Type*} [Field K] (a₁ b₁ a₂ b₂ : K)
    (Fa₁ Fb₁ Fa₂ Fb₂ Ha₁ Hb₁ Ha₂ Hb₂ : K) : K :=
  a₁ * b₁ * (Fa₁ * Hb₁ - Fb₁ * Ha₁) + a₂ * b₂ * (Fa₂ * Hb₂ - Fb₂ * Ha₂)

/-- General cocycle reconstruction and explicit Poisson-Lie group structure on `B₊`. -/
theorem main :
    (∀ {G W : Type} [Group G] [AddCommGroup W] (R : AdjointRep G W) (r : W),
      IsGroupCocycle R (sklyaninCoboundary R r)) ∧
    (∀ {G W : Type} [Group G] [AddCommGroup W] (R : AdjointRep G W) (c : G → W),
      IsGroupCocycle R c → c 1 = 0 ∧ ∀ g : G, c g⁻¹ = -R.Ad g⁻¹ (c g)) ∧
    (∀ {K : Type} [Field K] (u v w : K × K),
      bBracket u u = (0, 0) ∧
      bBracket u v = (-((bBracket v u).1), -((bBracket v u).2)) ∧
      ((bBracket u (bBracket v w)).1 + (bBracket v (bBracket w u)).1 +
        (bBracket w (bBracket u v)).1,
       (bBracket u (bBracket v w)).2 + (bBracket v (bBracket w u)).2 +
        (bBracket w (bBracket u v)).2) = (0, 0) ∧
      bDelta ((1, 0) : K × K) = 0 ∧
      bDelta ((0, 1) : K × K) = bWedge ((0, 1) : K × K) ((1, 0) : K × K) ∧
      bDelta (bBracket u v) = bAdLie u (bDelta v) - bAdLie v (bDelta u)) ∧
    (∀ {K : Type} [Field K], (2 : K) ≠ 0 →
      ¬ ∃ r : K, ∀ u : K × K, bDelta u = bAdLie u r) ∧
    (∀ {K : Type} [Field K] (g₁ g₂ g₃ : BPlus K) (u v : K × K) (w : K),
      bMul (bMul g₁ g₂) g₃ = bMul g₁ (bMul g₂ g₃) ∧
      bMul bOne g₁ = g₁ ∧ bMul g₁ bOne = g₁ ∧
      bMul g₁ (bInv g₁) = bOne ∧ bMul (bInv g₁) g₁ = bOne ∧
      bAd g₁ (bBracket u v) = bBracket (bAd g₁ u) (bAd g₁ v) ∧
      bWedge (bAd g₁ u) (bAd g₁ v) = bAdWedge g₁ (bWedge u v) ∧
      bAdWedge (bMul g₁ g₂) w = bAdWedge g₁ (bAdWedge g₂ w) ∧
      bCocycle (bMul g₁ g₂) = bCocycle g₁ + bAdWedge g₁ (bCocycle g₂)) ∧
    (∀ {K : Type} [Field K] (φ : BPlus K → K),
      (∀ g₁ g₂ : BPlus K, φ (bMul g₁ g₂) = φ g₁ + bAdWedge g₁ (φ g₂)) →
      (∀ (a : K) (ha : a ≠ 0), φ ⟨a, 0, ha⟩ = 0) →
      (∀ b : K, φ ⟨1, b, one_ne_zero⟩ = b) →
      ∀ g : BPlus K, φ g = bCocycle g) ∧
    (∀ {K : Type} [Field K] (a b : K) (f g h : Jet2 K) (s t : K),
      poissonB a b ⟨f.fa, f.fb⟩ ⟨g.fa, g.fb⟩ = -poissonB a b ⟨g.fa, g.fb⟩ ⟨f.fa, f.fb⟩ ∧
      poissonB a b ⟨s * f.fa + t * g.fa, s * f.fb + t * g.fb⟩ ⟨h.fa, h.fb⟩ =
        s * poissonB a b ⟨f.fa, f.fb⟩ ⟨h.fa, h.fb⟩ +
        t * poissonB a b ⟨g.fa, g.fb⟩ ⟨h.fa, h.fb⟩ ∧
      poissonB a b ⟨f.fa, f.fb⟩ (poissonJet1 a b g h) +
      poissonB a b ⟨g.fa, g.fb⟩ (poissonJet1 a b h f) +
      poissonB a b ⟨h.fa, h.fb⟩ (poissonJet1 a b f g) = 0) ∧
    (∀ {K : Type} [Field K] (g₁ g₂ : BPlus K) (f h : Jet1 K),
      let m := bMul g₁ g₂
      poissonProd g₁.a g₁.b g₂.a g₂.b
        (g₂.a * f.fa + g₂.b * f.fb) (g₂.a⁻¹ * f.fb)
        (g₁.a * f.fa - (g₂.a * g₂.a)⁻¹ * g₁.b * f.fb) (g₁.a * f.fb)
        (g₂.a * h.fa + g₂.b * h.fb) (g₂.a⁻¹ * h.fb)
        (g₁.a * h.fa - (g₂.a * g₂.a)⁻¹ * g₁.b * h.fb) (g₁.a * h.fb) =
      poissonB m.a m.b f h) ∧
    (∀ {K : Type} [Field K] (a b : K),
      poissonB a b ⟨1, 0⟩ ⟨0, 1⟩ = a * b) := by
  sorry

end OMA.S_mo_476917
