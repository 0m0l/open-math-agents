import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace OMA.S_mo_232380

universe u

/-!
# Problem mo-232380: Efficient Computation of Equivariant Maps Between GL_n-Representations

We formalize the representation-theoretic reduction for computing the space of
`GL_n(K)`-equivariant linear maps `Hom_{GL_n}(V, W)` between two finite-dimensional
polynomial representations `V` and `W` over any field `K` of characteristic zero,
specified by `d × d` matrices of polynomials in the `n²` matrix entries:

1. **Infinitesimalization (`gl_n`-representation)**: The first-order algebraic
   differential `dρ(X) = coeff₁(t ↦ ρ(I + t X))` of a polynomial `GL_n(K)`-representation
   `ρ` is a `K`-linear Lie algebra homomorphism `gl_n(K) → gl_d(K)`.
2. **Equivalence of `GL_n`, `gl_n`, and Chevalley-generator equivariance**: A linear map
   `T : K^{d₁} → K^{d₂}` is `GL_n(K)`-equivariant if and only if it is `gl_n(K)`-equivariant,
   if and only if it commutes with the at most `3n - 2` Chevalley generators
   `E_{k,k}` (`0 ≤ k < n`), `E_{k,k+1}`, and `E_{k+1,k}` (`0 ≤ k < n - 1`), replacing
   multivariate polynomial matrix equations in `n²` variables by a small constant linear system.
3. **Highest-weight vector reduction**: When `V` is generated as a `gl_n`-module from a
   highest-weight vector `v₀` of weight `ν` under the lowering operators `E_{k+1,k}` (such as
   an irreducible Schur module `S_ν(K^n)`), evaluation `T ↦ T v₀` maps `Hom_{GL_n}(V, W)`
   injectively into the `ν`-highest-weight subspace `W_ν^+` of `W`, cutting the linear system
   from dimension `d₁ · d₂` to `d₂`.
-/

/-- Evaluate a `d × d` matrix of `n²`-variable polynomials at an `n × n` matrix `A`. -/
noncomputable def evalMat {K : Type u} [CommRing K] {n d : Nat}
    (P : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n × Fin n) K))
    (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin d) (Fin d) K :=
  fun r c => MvPolynomial.eval (fun p : Fin n × Fin n => A p.1 p.2) (P r c)

/-- A finite-dimensional polynomial `GL_n(K)`-representation of dimension `d`, given by a
    `d × d` matrix of polynomials in `n²` variables that preserves matrix multiplication
    and the identity matrix. -/
structure PolyGLRep (K : Type u) [CommRing K] (n d : Nat) where
  poly : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n × Fin n) K)
  eval_one : evalMat poly 1 = 1
  eval_mul : ∀ A B : Matrix (Fin n) (Fin n) K,
    evalMat poly (A * B) = evalMat poly A * evalMat poly B

/-- Action of an `n × n` matrix `A` under a polynomial representation `ρ`. -/
noncomputable def PolyGLRep.act {K : Type u} [CommRing K] {n d : Nat}
    (ρ : PolyGLRep K n d) (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin d) (Fin d) K :=
  evalMat ρ.poly A

/-- Restriction of a multivariate polynomial `p` along the affine line `t ↦ A + t X`
    as a univariate polynomial in `K[T]`. -/
noncomputable def linePoly {K : Type u} [CommRing K] {n : Nat}
    (A X : Matrix (Fin n) (Fin n) K)
    (p : MvPolynomial (Fin n × Fin n) K) : Polynomial K :=
  MvPolynomial.eval₂ Polynomial.C
    (fun ij : Fin n × Fin n =>
      Polynomial.C (A ij.1 ij.2) + Polynomial.C (X ij.1 ij.2) * Polynomial.X) p

/-- Infinitesimal `gl_n(K)`-representation `dρ(X)` obtained as the linear coefficient
    of `t ↦ ρ(I + t X)`. -/
noncomputable def diffRep {K : Type u} [CommRing K] {n d : Nat}
    (ρ : PolyGLRep K n d) (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin d) (Fin d) K :=
  fun r c => (linePoly 1 X (ρ.poly r c)).coeff 1

/-- Lie bracket `[X, Y] = X Y - Y X` of `n × n` matrices. -/
def matBracket {K : Type u} [CommRing K] {n : Nat}
    (X Y : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  X * Y - Y * X

/-- Standard matrix unit `E_{i,j}` with `1` at entry `(i, j)` and `0` elsewhere. -/
def matUnit {K : Type u} [CommRing K] {n : Nat}
    (i j : Fin n) : Matrix (Fin n) (Fin n) K :=
  fun r c => if r = i ∧ c = j then 1 else 0

/-- Membership in `GL_n(K)`: existence of a two-sided matrix inverse. -/
def IsInvertible {K : Type u} [CommRing K] {n : Nat}
    (g : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ gInv : Matrix (Fin n) (Fin n) K, g * gInv = 1 ∧ gInv * g = 1

/-- A linear map `T : K^{d₁} → K^{d₂}` is `GL_n(K)`-equivariant between `ρV` and `ρW`. -/
def IsGLEquivariant {K : Type u} [CommRing K] {n d₁ d₂ : Nat}
    (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) : Prop :=
  ∀ g : Matrix (Fin n) (Fin n) K, IsInvertible g → ρW.act g * T = T * ρV.act g

/-- A linear map `T : K^{d₁} → K^{d₂}` is `gl_n(K)`-equivariant between `dρV` and `dρW`. -/
def IsLieEquivariant {K : Type u} [CommRing K] {n d₁ d₂ : Nat}
    (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) K, diffRep ρW X * T = T * diffRep ρV X

/-- A linear map `T : K^{d₁} → K^{d₂}` commutes with the `3n - 2` Chevalley generators
    `E_{k,k}`, `E_{k,k+1}`, and `E_{k+1,k}` of `gl_n(K)`. -/
def IsChevalleyEquivariant {K : Type u} [CommRing K] {n d₁ d₂ : Nat}
    (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) : Prop :=
  (∀ k : Fin n,
    diffRep ρW (matUnit k k) * T = T * diffRep ρV (matUnit k k)) ∧
  (∀ (k : Nat) (hk : k + 1 < n),
    diffRep ρW (matUnit ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩) * T =
      T * diffRep ρV (matUnit ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩)) ∧
  (∀ (k : Nat) (hk : k + 1 < n),
    diffRep ρW (matUnit ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩) * T =
      T * diffRep ρV (matUnit ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩))

/-- A vector `v ∈ K^d` is a highest-weight vector of weight `ν : Fin n → K` for `ρ` if
    it is a `ν`-eigenvector of all diagonal matrices `dρ(E_{k,k})` and annihilated by
    all simple raising operators `dρ(E_{k,k+1})`. -/
def IsHighestWeightVector {K : Type u} [CommRing K] {n d : Nat}
    (ρ : PolyGLRep K n d) (ν : Fin n → K) (v : Fin d → K) : Prop :=
  (∀ k : Fin n, Matrix.mulVec (diffRep ρ (matUnit k k)) v = ν k • v) ∧
  (∀ (k : Nat) (hk : k + 1 < n),
    Matrix.mulVec (diffRep ρ (matUnit ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩)) v = 0)

/-- The `K`-linear span of a vector `v₀` under the simple lowering operators `dρ(E_{k+1,k})`. -/
inductive InLowerSpan {K : Type u} [CommRing K] {n d : Nat}
    (ρ : PolyGLRep K n d) (v₀ : Fin d → K) : (Fin d → K) → Prop
  | gen : InLowerSpan ρ v₀ v₀
  | add {u w : Fin d → K} :
      InLowerSpan ρ v₀ u → InLowerSpan ρ v₀ w → InLowerSpan ρ v₀ (u + w)
  | smul (c : K) {u : Fin d → K} :
      InLowerSpan ρ v₀ u → InLowerSpan ρ v₀ (c • u)
  | lower (k : Nat) (hk : k + 1 < n) {u : Fin d → K} :
      InLowerSpan ρ v₀ u →
      InLowerSpan ρ v₀ (Matrix.mulVec (diffRep ρ (matUnit ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩)) u)

/-- Main theorem for MathOverflow 232380: over any field `K` of characteristic zero,
    the algebraic differential `dρ` of a polynomial `GL_n(K)`-representation is a Lie
    algebra homomorphism, `GL_n(K)`-equivariance reduces faithfully to commutation with
    the `3n - 2` Chevalley generators of `gl_n(K)`, and for any highest-weight cyclic
    representation `V` of weight `ν`, evaluation at the highest-weight vector `v₀` embeds
    `Hom_{GL_n}(V, W)` injectively into the `ν`-highest-weight subspace of `W`. -/
theorem main :
    ∀ {K : Type u} [Field K] [CharZero K] {n d₁ d₂ : Nat}
      (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂),
      (∀ (X Y : Matrix (Fin n) (Fin n) K),
        diffRep ρV (X + Y) = diffRep ρV X + diffRep ρV Y) ∧
      (∀ (c : K) (X : Matrix (Fin n) (Fin n) K),
        diffRep ρV (c • X) = c • diffRep ρV X) ∧
      (∀ (X Y : Matrix (Fin n) (Fin n) K),
        diffRep ρV (matBracket X Y) = matBracket (diffRep ρV X) (diffRep ρV Y)) ∧
      (∀ (T : Matrix (Fin d₂) (Fin d₁) K),
        IsGLEquivariant ρV ρW T ↔ IsLieEquivariant ρV ρW T) ∧
      (∀ (T : Matrix (Fin d₂) (Fin d₁) K),
        IsGLEquivariant ρV ρW T ↔ IsChevalleyEquivariant ρV ρW T) ∧
      (∀ (ν : Fin n → K) (v₀ : Fin d₁ → K),
        IsHighestWeightVector ρV ν v₀ →
        (∀ v : Fin d₁ → K, InLowerSpan ρV v₀ v) →
        (∀ T : Matrix (Fin d₂) (Fin d₁) K,
          IsGLEquivariant ρV ρW T →
          IsHighestWeightVector ρW ν (Matrix.mulVec T v₀)) ∧
        (∀ T₁ T₂ : Matrix (Fin d₂) (Fin d₁) K,
          IsGLEquivariant ρV ρW T₁ →
          IsGLEquivariant ρV ρW T₂ →
          Matrix.mulVec T₁ v₀ = Matrix.mulVec T₂ v₀ →
          T₁ = T₂)) := by
  sorry

end OMA.S_mo_232380
