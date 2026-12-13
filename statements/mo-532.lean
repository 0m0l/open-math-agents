import Mathlib

/-!
# Orthogonality of the induced Pimsner–Popa basis

Source: https://mathoverflow.net/questions/532

Use the right-module convention, with inner product `E_N(x^* y)`.
The data below are the real star algebras underlying the Jones tower `N ⊆ M ⊆ M_1`,
its Jones projection, and its two conditional expectations. The Jones compression relation and
the dual expectation on `x e_1 y` are the standard identities of the finite-index basic
construction, with `d^2 = [M : N]`.

For the given basis write `p_i = E_N(b_i^* b_i)`. The indexed family `d b_i e_1 b_j` is
orthogonal exactly when left multiplication by every `p_i` preserves each right submodule
`b_j N`. In that case its diagonal coefficients are projections, and the diagonal coefficient
at `(i, j)` is nonzero exactly when `p_i b_j` is nonzero. The induced family has unit diagonal
exactly when the initial basis has unit diagonal.
-/

open scoped BigOperators

namespace OMA.S_mo_532

universe u v w z

variable {N : Type u} {M : Type v} {A : Type w} {I : Type z}
  [Ring N] [StarRing N] [Algebra ℝ N]
  [Ring M] [StarRing M] [Algebra ℝ M]
  [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

/-- The structural identities of the finite-index Jones basic construction used here. -/
structure JonesTower (N : Type u) (M : Type v) (A : Type w)
    [Ring N] [StarRing N] [Algebra ℝ N]
    [Ring M] [StarRing M] [Algebra ℝ M]
    [Ring A] [StarRing A] [Algebra ℝ A] where
  incl : N →⋆ₐ[ℝ] M
  up : M →⋆ₐ[ℝ] A
  expect : M →ₗ[ℝ] N
  dualExpect : A →ₗ[ℝ] M
  e : A
  d : ℝ
  d_pos : 0 < d
  e_selfAdjoint : star e = e
  expect_star : ∀ x, expect (star x) = star (expect x)
  expect_right : ∀ x n, expect (x * incl n) = expect x * n
  compress : ∀ x, e * up x * e = up (incl (expect x)) * e
  markov : ∀ x y, dualExpect (up x * e * up y) = (d * d)⁻¹ • (x * y)

def IsProjection (p : N) : Prop :=
  star p = p ∧ p * p = p

/-- A finite right Pimsner–Popa basis with projection-valued diagonal. -/
structure RightBasis (T : JonesTower N M A) (I : Type z) [Fintype I] where
  b : I → M
  orthogonal : ∀ i j, i ≠ j → T.expect (star (b i) * b j) = 0
  projections : ∀ i, IsProjection (T.expect (star (b i) * b i))
  reconstruct : ∀ x, x = ∑ i, b i * T.incl (T.expect (star (b i) * x))

variable [Fintype I] (T : JonesTower N M A) (B : RightBasis T I)

/-- The right support projection of a basis vector. -/
def support (i : I) : N :=
  T.expect (star (B.b i) * B.b i)

/-- The associated family in the basic construction. -/
def induced (a : I × I) : A :=
  T.d • (T.up (B.b a.1) * T.e * T.up (B.b a.2))

/-- The (N)-valued Gram coefficient in the basic construction. -/
def gram (a b : I × I) : N :=
  T.expect (T.dualExpect (star (induced T B a) * induced T B b))

def InducedOrthogonal : Prop :=
  ∀ a b, a ≠ b → gram T B a b = 0

def InducedProjectionOrthonormal : Prop :=
  InducedOrthogonal T B ∧ ∀ a, IsProjection (gram T B a a)

def InducedUnitOrthonormal : Prop :=
  InducedOrthogonal T B ∧ ∀ a, gram T B a a = 1

/-- Left multiplication by each (p_i) preserves every right submodule (b_j N). -/
def PreservesSummands : Prop :=
  ∀ i j, ∃ n : N, T.incl (support T B i) * B.b j = B.b j * T.incl n

def Claim : Prop :=
  ∀ (N : Type u) (M : Type v) (A : Type w) (I : Type z)
    [Ring N] [StarRing N] [Algebra ℝ N]
    [Ring M] [StarRing M] [Algebra ℝ M]
    [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A] [Fintype I]
    (T : JonesTower N M A) (B : RightBasis T I),
    (∀ i j k l, gram T B (i, j) (k, l) =
      T.expect (star (B.b j) * T.incl (T.expect (star (B.b i) * B.b k)) * B.b l)) ∧
    (InducedOrthogonal T B ↔ PreservesSummands T B) ∧
    (InducedProjectionOrthonormal T B ↔ PreservesSummands T B) ∧
    (InducedOrthogonal T B → ∀ i j,
      gram T B (i, j) (i, j) ≠ 0 ↔ T.incl (support T B i) * B.b j ≠ 0) ∧
    (InducedUnitOrthonormal T B ↔ ∀ i, support T B i = 1)

theorem main : Claim := by sorry

end OMA.S_mo_532
