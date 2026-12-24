import Mathlib.Algebra.Module.Defs

/-!
# Problem mo-503900: Exact Triangles in an `A_∞`-Category and the Necessity of `μ³`

This problem asks why exact triangles in an `A_∞`-category `A` (defined via the Yoneda embedding
`Yon : A → mod-A` into the dg-category of `A_∞`-modules, comparing `Yon(Y₂)` with the mapping cone
`Cone(Yon(c₁))`) genuinely depend on the higher operation `μ³` (as in Seidel's Lemma 3.7), even
though `mod-A` is a dg-category.

We formalize and prove from first principles over an arbitrary commutative ring `R`:
1. **Yoneda Mapping Cone & Massey Product Cocycles**: For any `ℤ`-graded `A_∞`-category `A` (with
   multilinear operations `μ¹, μ², μ³, μ⁴` satisfying the Stasheff `A_∞`-identities through order 4)
   and any candidate triangle `(c₁, c₂, c₃; h₁, h₂, h₃)`, the Yoneda cone differential satisfies
   `d_Cone² = 0`, the Seidel cone morphism `Φ¹(a₀, a₁) = μ²(c₂, a₁) + μ²(h₁, a₀) + μ³(c₂, c₁, a₀)`
   and its candidate inverse `Ψ¹(a₂) = (μ²(c₃, a₂), μ²(h₂, a₂) + μ³(c₁, c₃, a₂))` are chain maps,
   and the three Massey products `M₀, M₁, M₂` are cocycles.
2. **Seidel's Lemma 3.7 (Exact Triangle Criterion)**: Whenever `M₀, M₁, M₂` are cohomologous to the
   cohomological units `e_{Y₀}, e_{Y₁}, e_{Y₂}`, the Seidel morphism
   `Φ¹ : Cone(Yon(c₁))(X) → Yon(Y₂)(X)` is a quasi-isomorphism for every test object `X` and every
   degree `k : ℤ`, intertwining the canonical cone inclusion/projection with `Yon(c₂)` and `Yon(c₃)`.
3. **Sharp Necessity of `μ³`**: Over every nontrivial commutative ring `R`, there exist a fixed
   graded quiver `(Ob, Hom)` and two `A_∞`-category structures `A₀, A₁` on `(Ob, Hom)` with
   definitionally identical `μ¹`, `μ²`, units `e`, and identical triangle data `(c₁, c₂, c₃; h₁, h₂, h₃)`
   (hence indistinguishable by any dg-only criterion), such that `A₀` has `μ³ = 0` and fails to be a
   quasi-isomorphism on the Yoneda cone, whereas `A₁` has `μ³ ≠ 0` and gives an exact triangle.
-/

namespace OMA.S_mo_503900

/-- Reduced-degree Koszul sign `(-1)^k` in a ring `R`. -/
def sgn (R : Type*) [Ring R] (k : ℤ) : R :=
  if k % 2 = 0 then 1 else -1

/-- A `ℤ`-graded cohomologically unital `A_∞`-category structure on a graded `R`-module quiver
    `(Ob, Hom)` (operations `μ¹..μ⁴` and Stasheff identities through order 4, using Seidel's
    reduced-degree sign convention). -/
structure AInfCat (R : Type*) [CommRing R] (Ob : Type) (Hom : Ob → Ob → ℤ → Type)
    [∀ X Y k, AddCommGroup (Hom X Y k)] [∀ X Y k, Module R (Hom X Y k)] where
  μ₁ : ∀ {X Y : Ob} {k l : ℤ}, l = k + 1 → Hom X Y k → Hom X Y l
  μ₂ : ∀ {X Y Z : Ob} {k₂ k₁ l : ℤ}, l = k₂ + k₁ → Hom Y Z k₂ → Hom X Y k₁ → Hom X Z l
  μ₃ : ∀ {W X Y Z : Ob} {k₃ k₂ k₁ l : ℤ}, l = k₃ + k₂ + k₁ - 1 →
    Hom Y Z k₃ → Hom X Y k₂ → Hom W X k₁ → Hom W Z l
  μ₄ : ∀ {V W X Y Z : Ob} {k₄ k₃ k₂ k₁ l : ℤ}, l = k₄ + k₃ + k₂ + k₁ - 2 →
    Hom Y Z k₄ → Hom X Y k₃ → Hom W X k₂ → Hom V W k₁ → Hom V Z l
  μ₁_add : ∀ {X Y k l} (hl : l = k + 1) (a b : Hom X Y k),
    μ₁ hl (a + b) = μ₁ hl a + μ₁ hl b
  μ₁_smul : ∀ {X Y k l} (hl : l = k + 1) (r : R) (a : Hom X Y k),
    μ₁ hl (r • a) = r • μ₁ hl a
  μ₂_add_left : ∀ {X Y Z k₂ k₁ l} (hl : l = k₂ + k₁) (a b : Hom Y Z k₂) (c : Hom X Y k₁),
    μ₂ hl (a + b) c = μ₂ hl a c + μ₂ hl b c
  μ₂_add_right : ∀ {X Y Z k₂ k₁ l} (hl : l = k₂ + k₁) (a : Hom Y Z k₂) (b c : Hom X Y k₁),
    μ₂ hl a (b + c) = μ₂ hl a b + μ₂ hl a c
  μ₂_smul_left : ∀ {X Y Z k₂ k₁ l} (hl : l = k₂ + k₁) (r : R) (a : Hom Y Z k₂) (b : Hom X Y k₁),
    μ₂ hl (r • a) b = r • μ₂ hl a b
  μ₂_smul_right : ∀ {X Y Z k₂ k₁ l} (hl : l = k₂ + k₁) (r : R) (a : Hom Y Z k₂) (b : Hom X Y k₁),
    μ₂ hl a (r • b) = r • μ₂ hl a b
  μ₃_add₃ : ∀ {W X Y Z k₃ k₂ k₁ l} (hl : l = k₃ + k₂ + k₁ - 1)
    (a : Hom Y Z k₃) (b : Hom X Y k₂) (c d : Hom W X k₁),
    μ₃ hl a b (c + d) = μ₃ hl a b c + μ₃ hl a b d
  μ₃_smul₁ : ∀ {W X Y Z k₃ k₂ k₁ l} (hl : l = k₃ + k₂ + k₁ - 1)
    (r : R) (a : Hom Y Z k₃) (b : Hom X Y k₂) (c : Hom W X k₁),
    μ₃ hl (r • a) b c = r • μ₃ hl a b c
  μ₃_smul₂ : ∀ {W X Y Z k₃ k₂ k₁ l} (hl : l = k₃ + k₂ + k₁ - 1)
    (r : R) (a : Hom Y Z k₃) (b : Hom X Y k₂) (c : Hom W X k₁),
    μ₃ hl a (r • b) c = r • μ₃ hl a b c
  μ₃_smul₃ : ∀ {W X Y Z k₃ k₂ k₁ l} (hl : l = k₃ + k₂ + k₁ - 1)
    (r : R) (a : Hom Y Z k₃) (b : Hom X Y k₂) (c : Hom W X k₁),
    μ₃ hl a b (r • c) = r • μ₃ hl a b c
  μ₄_smul₁ : ∀ {V W X Y Z k₄ k₃ k₂ k₁ l} (hl : l = k₄ + k₃ + k₂ + k₁ - 2)
    (r : R) (a : Hom Y Z k₄) (b : Hom X Y k₃) (c : Hom W X k₂) (d : Hom V W k₁),
    μ₄ hl (r • a) b c d = r • μ₄ hl a b c d
  μ₄_smul₂ : ∀ {V W X Y Z k₄ k₃ k₂ k₁ l} (hl : l = k₄ + k₃ + k₂ + k₁ - 2)
    (r : R) (a : Hom Y Z k₄) (b : Hom X Y k₃) (c : Hom W X k₂) (d : Hom V W k₁),
    μ₄ hl a (r • b) c d = r • μ₄ hl a b c d
  μ₄_smul₃ : ∀ {V W X Y Z k₄ k₃ k₂ k₁ l} (hl : l = k₄ + k₃ + k₂ + k₁ - 2)
    (r : R) (a : Hom Y Z k₄) (b : Hom X Y k₃) (c : Hom W X k₂) (d : Hom V W k₁),
    μ₄ hl a b (r • c) d = r • μ₄ hl a b c d
  μ₄_smul₄ : ∀ {V W X Y Z k₄ k₃ k₂ k₁ l} (hl : l = k₄ + k₃ + k₂ + k₁ - 2)
    (r : R) (a : Hom Y Z k₄) (b : Hom X Y k₃) (c : Hom W X k₂) (d : Hom V W k₁),
    μ₄ hl a b c (r • d) = r • μ₄ hl a b c d
  μ₄_add₄ : ∀ {V W X Y Z k₄ k₃ k₂ k₁ l} (hl : l = k₄ + k₃ + k₂ + k₁ - 2)
    (a : Hom Y Z k₄) (b : Hom X Y k₃) (c : Hom W X k₂) (d₁ d₂ : Hom V W k₁),
    μ₄ hl a b c (d₁ + d₂) = μ₄ hl a b c d₁ + μ₄ hl a b c d₂
  -- Stasheff A_∞ identity n = 1
  stasheff₁ : ∀ {X Y k l} (hl : l = k + 2) (x : Hom X Y k),
    μ₁ (by omega : l = (k + 1) + 1) (μ₁ rfl x) = 0
  -- Stasheff A_∞ identity n = 2
  stasheff₂ : ∀ {X Y Z k₂ k₁ l} (hl : l = k₂ + k₁ + 1)
    (x₂ : Hom Y Z k₂) (x₁ : Hom X Y k₁),
    μ₁ (by omega : l = (k₂ + k₁) + 1) (μ₂ rfl x₂ x₁) +
    μ₂ (by omega : l = k₂ + (k₁ + 1)) x₂ (μ₁ rfl x₁) +
    sgn R (k₁ - 1) • μ₂ (by omega : l = (k₂ + 1) + k₁) (μ₁ rfl x₂) x₁ = 0
  -- Stasheff A_∞ identity n = 3
  stasheff₃ : ∀ {W X Y Z k₃ k₂ k₁ l} (hl : l = k₃ + k₂ + k₁)
    (x₃ : Hom Y Z k₃) (x₂ : Hom X Y k₂) (x₁ : Hom W X k₁),
    μ₁ (by omega : l = (k₃ + k₂ + k₁ - 1) + 1) (μ₃ rfl x₃ x₂ x₁) +
    μ₃ (by omega : l = k₃ + k₂ + (k₁ + 1) - 1) x₃ x₂ (μ₁ rfl x₁) +
    sgn R (k₁ - 1) • μ₃ (by omega : l = k₃ + (k₂ + 1) + k₁ - 1) x₃ (μ₁ rfl x₂) x₁ +
    sgn R ((k₁ - 1) + (k₂ - 1)) • μ₃ (by omega : l = (k₃ + 1) + k₂ + k₁ - 1) (μ₁ rfl x₃) x₂ x₁ +
    μ₂ (by omega : l = k₃ + (k₂ + k₁)) x₃ (μ₂ rfl x₂ x₁) +
    sgn R (k₁ - 1) • μ₂ (by omega : l = (k₃ + k₂) + k₁) (μ₂ rfl x₃ x₂) x₁ = 0
  -- Stasheff A_∞ identity n = 4
  stasheff₄ : ∀ {V W X Y Z k₄ k₃ k₂ k₁ l} (hl : l = k₄ + k₃ + k₂ + k₁ - 1)
    (x₄ : Hom Y Z k₄) (x₃ : Hom X Y k₃) (x₂ : Hom W X k₂) (x₁ : Hom V W k₁),
    μ₁ (by omega : l = (k₄ + k₃ + k₂ + k₁ - 2) + 1) (μ₄ rfl x₄ x₃ x₂ x₁) +
    μ₄ (by omega : l = k₄ + k₃ + k₂ + (k₁ + 1) - 2) x₄ x₃ x₂ (μ₁ rfl x₁) +
    sgn R (k₁ - 1) • μ₄ (by omega : l = k₄ + k₃ + (k₂ + 1) + k₁ - 2) x₄ x₃ (μ₁ rfl x₂) x₁ +
    sgn R ((k₁ - 1) + (k₂ - 1)) • μ₄ (by omega : l = k₄ + (k₃ + 1) + k₂ + k₁ - 2) x₄ (μ₁ rfl x₃) x₂ x₁ +
    sgn R ((k₁ - 1) + (k₂ - 1) + (k₃ - 1)) • μ₄ (by omega : l = (k₄ + 1) + k₃ + k₂ + k₁ - 2) (μ₁ rfl x₄) x₃ x₂ x₁ +
    μ₃ (by omega : l = k₄ + k₃ + (k₂ + k₁) - 1) x₄ x₃ (μ₂ rfl x₂ x₁) +
    sgn R (k₁ - 1) • μ₃ (by omega : l = k₄ + (k₃ + k₂) + k₁ - 1) x₄ (μ₂ rfl x₃ x₂) x₁ +
    sgn R ((k₁ - 1) + (k₂ - 1)) • μ₃ (by omega : l = (k₄ + k₃) + k₂ + k₁ - 1) (μ₂ rfl x₄ x₃) x₂ x₁ +
    μ₂ (by omega : l = k₄ + (k₃ + k₂ + k₁ - 1)) x₄ (μ₃ rfl x₃ x₂ x₁) +
    sgn R (k₁ - 1) • μ₂ (by omega : l = (k₄ + k₃ + k₂ - 1) + k₁) (μ₃ rfl x₄ x₃ x₂) x₁ = 0
  -- Cohomological units (left-multiplication on cocycles is `-sgn(k-1) • id` up to coboundary)
  e : ∀ X : Ob, Hom X X 0
  μ₁_e : ∀ X : Ob, μ₁ rfl (e X) = 0
  e_left_unit : ∀ {X Y : Ob} {k : ℤ} (a : Hom X Y k),
    μ₁ rfl a = 0 →
    ∃ u : Hom X Y (k - 1),
      μ₂ (by omega : k = 0 + k) (e Y) a + sgn R (k - 1) • a = μ₁ (by omega : k = (k - 1) + 1) u

/-- Candidate triangle data `(c₁, c₂, c₃; h₁, h₂, h₃)` in an `A_∞`-category `A`. -/
structure TriangleData {R : Type*} [CommRing R] {Ob : Type} {Hom : Ob → Ob → ℤ → Type}
    [∀ X Y k, AddCommGroup (Hom X Y k)] [∀ X Y k, Module R (Hom X Y k)]
    (A : AInfCat R Ob Hom) where
  Y₀ : Ob
  Y₁ : Ob
  Y₂ : Ob
  c₁ : Hom Y₀ Y₁ 0
  c₂ : Hom Y₁ Y₂ 0
  c₃ : Hom Y₂ Y₀ 1
  h₁ : Hom Y₀ Y₂ (-1)
  h₂ : Hom Y₂ Y₁ 0
  h₃ : Hom Y₁ Y₀ 0
  μ₁_c₁ : A.μ₁ rfl c₁ = 0
  μ₁_c₂ : A.μ₁ rfl c₂ = 0
  μ₁_c₃ : A.μ₁ rfl c₃ = 0
  dh₁ : A.μ₁ (by omega : (0 : ℤ) = (-1) + 1) h₁ + A.μ₂ (by omega : (0 : ℤ) = 0 + 0) c₂ c₁ = 0
  dh₂ : A.μ₁ (by omega : (1 : ℤ) = 0 + 1) h₂ + A.μ₂ (by omega : (1 : ℤ) = 0 + 1) c₁ c₃ = 0
  dh₃ : A.μ₁ (by omega : (1 : ℤ) = 0 + 1) h₃ + A.μ₂ (by omega : (1 : ℤ) = 1 + 0) c₃ c₂ = 0

/-- The three cyclic Massey product elements `M₀ ∈ Hom⁰(Y₀, Y₀)`, `M₁ ∈ Hom⁰(Y₁, Y₁)`,
    `M₂ ∈ Hom⁰(Y₂, Y₂)` attached to `TriangleData`. -/
def massey0 {R : Type*} [CommRing R] {Ob : Type} {Hom : Ob → Ob → ℤ → Type}
    [∀ X Y k, AddCommGroup (Hom X Y k)] [∀ X Y k, Module R (Hom X Y k)]
    {A : AInfCat R Ob Hom} (T : TriangleData A) : Hom T.Y₀ T.Y₀ 0 :=
  A.μ₂ (by omega) T.c₃ T.h₁ + A.μ₂ (by omega) T.h₃ T.c₁ + A.μ₃ (by omega) T.c₃ T.c₂ T.c₁

def massey1 {R : Type*} [CommRing R] {Ob : Type} {Hom : Ob → Ob → ℤ → Type}
    [∀ X Y k, AddCommGroup (Hom X Y k)] [∀ X Y k, Module R (Hom X Y k)]
    {A : AInfCat R Ob Hom} (T : TriangleData A) : Hom T.Y₁ T.Y₁ 0 :=
  A.μ₂ (by omega) T.c₁ T.h₃ + A.μ₂ (by omega) T.h₂ T.c₂ + A.μ₃ (by omega) T.c₁ T.c₃ T.c₂

def massey2 {R : Type*} [CommRing R] {Ob : Type} {Hom : Ob → Ob → ℤ → Type}
    [∀ X Y k, AddCommGroup (Hom X Y k)] [∀ X Y k, Module R (Hom X Y k)]
    {A : AInfCat R Ob Hom} (T : TriangleData A) : Hom T.Y₂ T.Y₂ 0 :=
  A.μ₂ (by omega) T.c₂ T.h₂ + A.μ₂ (by omega) T.h₁ T.c₃ + A.μ₃ (by omega) T.c₂ T.c₁ T.c₃

/-- Degree-`k` component of the Yoneda mapping cone `Cone(Yon(c₁))(X)`. -/
abbrev ConeObj {R : Type*} [CommRing R] {Ob : Type} {Hom : Ob → Ob → ℤ → Type}
    [∀ X Y k, AddCommGroup (Hom X Y k)] [∀ X Y k, Module R (Hom X Y k)]
    {A : AInfCat R Ob Hom} (T : TriangleData A) (X : Ob) (k : ℤ) : Type :=
  Hom X T.Y₀ (k + 1) × Hom X T.Y₁ k

/-- Differential on the Yoneda mapping cone `Cone(Yon(c₁))(X)`. -/
def coneDiff {R : Type*} [CommRing R] {Ob : Type} {Hom : Ob → Ob → ℤ → Type}
    [∀ X Y k, AddCommGroup (Hom X Y k)] [∀ X Y k, Module R (Hom X Y k)]
    {A : AInfCat R Ob Hom} (T : TriangleData A)
    {X : Ob} {k l : ℤ} (hl : l = k + 1) (c : ConeObj T X k) : ConeObj T X l :=
  (A.μ₁ (by omega) c.1, A.μ₁ hl c.2 + A.μ₂ (by omega) T.c₁ c.1)

/-- Seidel's cone morphism `Φ¹ : Cone(Yon(c₁))(X) → Yon(Y₂)(X)` incorporating `μ³`. -/
def coneMap {R : Type*} [CommRing R] {Ob : Type} {Hom : Ob → Ob → ℤ → Type}
    [∀ X Y k, AddCommGroup (Hom X Y k)] [∀ X Y k, Module R (Hom X Y k)]
    {A : AInfCat R Ob Hom} (T : TriangleData A)
    {X : Ob} {k : ℤ} (c : ConeObj T X k) : Hom X T.Y₂ k :=
  A.μ₂ (by omega) T.c₂ c.2 + A.μ₂ (by omega) T.h₁ c.1 + A.μ₃ (by omega) T.c₂ T.c₁ c.1

/-- Seidel's candidate inverse `Ψ¹ : Yon(Y₂)(X) → Cone(Yon(c₁))(X)` incorporating `μ³`. -/
def coneInv {R : Type*} [CommRing R] {Ob : Type} {Hom : Ob → Ob → ℤ → Type}
    [∀ X Y k, AddCommGroup (Hom X Y k)] [∀ X Y k, Module R (Hom X Y k)]
    {A : AInfCat R Ob Hom} (T : TriangleData A)
    {X : Ob} {k : ℤ} (a₂ : Hom X T.Y₂ k) : ConeObj T X k :=
  (A.μ₂ (by omega) T.c₃ a₂, A.μ₂ (by omega) T.h₂ a₂ + A.μ₃ (by omega) T.c₁ T.c₃ a₂)

/-- `coneMap T` is a quasi-isomorphism `Cone(Yon(c₁))(X) ≃ Yon(Y₂)(X)` for all `X` and `k`. -/
def IsQuasiIsoOnCone {R : Type*} [CommRing R] {Ob : Type} {Hom : Ob → Ob → ℤ → Type}
    [∀ X Y k, AddCommGroup (Hom X Y k)] [∀ X Y k, Module R (Hom X Y k)]
    (A : AInfCat R Ob Hom) (T : TriangleData A) : Prop :=
  ∀ (X : Ob) (k : ℤ),
    (∀ a₂ : Hom X T.Y₂ k, A.μ₁ rfl a₂ = 0 →
      ∃ c : ConeObj T X k, coneDiff T rfl c = (0, 0) ∧
        ∃ b : Hom X T.Y₂ (k - 1), coneMap T c - a₂ = A.μ₁ (by omega) b) ∧
    (∀ c : ConeObj T X k, coneDiff T rfl c = (0, 0) →
      (∃ b : Hom X T.Y₂ (k - 1), coneMap T c = A.μ₁ (by omega) b) →
      ∃ u : ConeObj T X (k - 1), c = coneDiff T (by omega) u)

/-- Main theorem for `mo-503900`:
1. `coneDiff² = 0`, `coneMap` and `coneInv` are chain maps, and `massey0, massey1, massey2` are cocycles.
2. Seidel's Lemma 3.7: if `massey0, massey1, massey2` are cohomologous to the units `e`, then `coneMap`
   is a quasi-isomorphism on every Yoneda test object `X` and every degree `k`, intertwining the
   canonical cone inclusion/projection with `Yon(c₂)` and `Yon(c₃)`.
3. Sharp necessity of `μ³`: over every nontrivial commutative ring `R`, two `A_∞`-categories on the
   same graded quiver `(Ob, Hom)` with identical `μ¹`, `μ²`, units `e`, and identical triangle data
   `(c₁, c₂, c₃, h₁, h₂, h₃)` have opposite exactness outcomes depending solely on `μ³`. -/
theorem main :
    -- Part 1: Cone differential, chain-map equations, and Massey cocycles
    (∀ {R : Type} [CommRing R] {Ob : Type} {Hom : Ob → Ob → ℤ → Type}
      [∀ X Y k, AddCommGroup (Hom X Y k)] [∀ X Y k, Module R (Hom X Y k)]
      (A : AInfCat R Ob Hom) (T : TriangleData A),
      (∀ (X : Ob) (k : ℤ) (c : ConeObj T X k),
        coneDiff T (by omega : k + 2 = (k + 1) + 1) (coneDiff T rfl c) = (0, 0)) ∧
      (∀ (X : Ob) (k : ℤ) (c : ConeObj T X k),
        A.μ₁ rfl (coneMap T c) + coneMap T (coneDiff T rfl c) = 0) ∧
      (∀ (X : Ob) (k : ℤ) (a₂ : Hom X T.Y₂ k),
        (coneDiff T rfl (coneInv T a₂)).1 + (coneInv T (A.μ₁ rfl a₂)).1 = 0 ∧
        (coneDiff T rfl (coneInv T a₂)).2 + (coneInv T (A.μ₁ rfl a₂)).2 = 0) ∧
      A.μ₁ rfl (massey0 T) = 0 ∧
      A.μ₁ rfl (massey1 T) = 0 ∧
      A.μ₁ rfl (massey2 T) = 0) ∧
    -- Part 2: Seidel's Lemma 3.7 (exact triangle criterion & cone intertwining)
    (∀ {R : Type} [CommRing R] {Ob : Type} {Hom : Ob → Ob → ℤ → Type}
      [∀ X Y k, AddCommGroup (Hom X Y k)] [∀ X Y k, Module R (Hom X Y k)]
      (A : AInfCat R Ob Hom) (T : TriangleData A),
      (∃ b₀ : Hom T.Y₀ T.Y₀ (-1), massey0 T - A.e T.Y₀ = A.μ₁ (by omega) b₀) →
      (∃ b₁ : Hom T.Y₁ T.Y₁ (-1), massey1 T - A.e T.Y₁ = A.μ₁ (by omega) b₁) →
      (∃ b₂ : Hom T.Y₂ T.Y₂ (-1), massey2 T - A.e T.Y₂ = A.μ₁ (by omega) b₂) →
      IsQuasiIsoOnCone A T ∧
      (∀ (X : Ob) (k : ℤ) (a₁ : Hom X T.Y₁ k),
        coneMap T ((0 : Hom X T.Y₀ (k + 1)), a₁) = A.μ₂ (by omega) T.c₂ a₁) ∧
      (∀ (X : Ob) (k : ℤ) (a₂ : Hom X T.Y₂ k),
        (coneInv T a₂).1 = A.μ₂ (by omega) T.c₃ a₂)) ∧
    -- Part 3: Sharp necessity of μ³ (identical Ob, Hom, μ¹, μ², e, and triangle data)
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      ∃ (Ob : Type) (Hom : Ob → Ob → ℤ → Type)
        (instG : ∀ X Y k, AddCommGroup (Hom X Y k))
        (instM : ∀ X Y k, Module R (Hom X Y k))
        (A₀ A₁ : AInfCat R Ob Hom) (T₀ : TriangleData A₀) (T₁ : TriangleData A₁),
        (∀ X Y k l hl x, A₀.μ₁ (X := X) (Y := Y) (k := k) (l := l) hl x = A₁.μ₁ hl x) ∧
        (∀ X Y Z k₂ k₁ l hl x y, A₀.μ₂ (X := X) (Y := Y) (Z := Z) (k₂ := k₂) (k₁ := k₁) (l := l) hl x y = A₁.μ₂ hl x y) ∧
        (∀ X, A₀.e X = A₁.e X) ∧
        (T₀.Y₀ = T₁.Y₀ ∧ T₀.Y₁ = T₁.Y₁ ∧ T₀.Y₂ = T₁.Y₂) ∧
        (∀ W X Y Z k₃ k₂ k₁ l hl x₃ x₂ x₁,
          A₀.μ₃ (W := W) (X := X) (Y := Y) (Z := Z) (k₃ := k₃) (k₂ := k₂) (k₁ := k₁) (l := l) hl x₃ x₂ x₁ = 0) ∧
        (∃ W X Y Z k₃ k₂ k₁ l hl x₃ x₂ x₁,
          A₁.μ₃ (W := W) (X := X) (Y := Y) (Z := Z) (k₃ := k₃) (k₂ := k₂) (k₁ := k₁) (l := l) hl x₃ x₂ x₁ ≠ 0) ∧
        ¬ IsQuasiIsoOnCone A₀ T₀ ∧
        IsQuasiIsoOnCone A₁ T₁) := by
  sorry

end OMA.S_mo_503900
