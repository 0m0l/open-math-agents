import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Subalgebra of Functions on the Cotangent Bundle of the Flag Variety

First-principles formalization for `G = SL_n` over an arbitrary commutative ring `R` of the
cotangent-bundle projection morphism `Φ_n : U_n^- × 𝔫_n → 𝔫_n^-`, `(u, X) ↦ π_{𝔫_n^-}(u X u⁻¹)`,
and its algebra comorphism `i : R[𝔫_n^-] ↪ R[U_n^-] ⊗ R[𝔫_n]`:

1. **Direct Dominance & Explicit Bruhat-Section Surjectivity (for all `n` and all `R`)**:
   Using the lower-triangular Pascal matrix `P_n ∈ U_n^-(R)` and its explicit Bruhat factorization
   `P_n = b_1 · w_0 · b_2` with `b_1, b_2 ∈ B_n(R)` and longest Weyl element `w_0`, we construct
   an explicit linear section `Z ↦ X(Z) ∈ 𝔫_n(R)` satisfying `Φ_n(P_n, X(Z)) = Z` for every
   `Z ∈ 𝔫_n^-(R)`. Consequently `Φ_n` is surjective and its comorphism `f ↦ f ∘ Φ_n` is injective
   directly, without passing through the Springer resolution.
2. **Torus `T`-Equivariance & Root-Weight Eigenfunctions (for all `n`)**:
   For any invertible diagonal matrix `D = diag(d_1, …, d_n)`,
   `Φ_n(D u D⁻¹, D X D⁻¹) = D · Φ_n(u, X) · D⁻¹`, so each `(i, j)`-entry (`j < i`) of `Φ_n`
   is a `T`-eigenfunction transforming by `d_i d_j⁻¹`.
3. **Exact Image Characterization for `SL_2`**:
   `Φ_2` sends `((1, 0; y, 1), (0, x; 0, 0))` to `(0, 0; -x y², 0)`. The resulting polynomial
   comorphism `i_2 : R[z] →+* R[x, y]`, `z ↦ -x y²`, is injective over every commutative ring `R`,
   its image is exactly the subalgebra of polynomials supported on monomials `x^a y^{2a}`, and
   over any nontrivial ring `R` neither `x` nor `y` lies in the image.
4. **Explicit Generating `T`-Eigenfunctions for `SL_3`**:
   Exact polynomial formulas for the three strictly lower-triangular coordinate functions
   `(2, 1)`, `(3, 2)`, `(3, 1)` of `Φ_3(u, X)`.
-/

namespace OMA.S_mo_103533

noncomputable section

/-- Strictly upper-triangular matrices `𝔫_n(R)`. -/
def IsStrictUpper {n : ℕ} {R : Type*} [Zero R] (X : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j ≤ i → X i j = 0

/-- Strictly lower-triangular matrices `𝔫_n^-(R)`. -/
def IsStrictLower {n : ℕ} {R : Type*} [Zero R] (Z : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, i ≤ j → Z i j = 0

/-- Unitriangular lower-triangular matrices `U_n^-(R)`. -/
def IsUnitLower {n : ℕ} {R : Type*} [Zero R] [One R] (u : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i : Fin n, u i i = 1) ∧ (∀ i j : Fin n, i < j → u i j = 0)

/-- Upper-triangular matrices `b ∈ 𝔟_n(R)`. -/
def IsUpperTri {n : ℕ} {R : Type*} [Zero R] (b : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j < i → b i j = 0

/-- Projection `π_{𝔫_n^-} : 𝔤 → 𝔫_n^-` killing the Borel subalgebra `𝔟_n`. -/
def projStrictLower {n : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j < i then M i j else 0

/-- The morphism `Φ_n(u, X) = π_{𝔫_n^-}(u X u⁻¹)` on `U_n^-(R) × 𝔫_n(R) → 𝔫_n^-(R)`. -/
def cotangentMap {n : ℕ} {R : Type*} [CommRing R]
    (u uInv X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  projStrictLower (u * X * uInv)

/-- The lower-triangular Pascal matrix `(P_n)_{i,j} = C(i, j)` (`j ≤ i`) in `U_n^-(R)`. -/
def pascalLower (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j ≤ i then (Nat.choose i.val j.val : R) else 0

/-- The inverse lower-triangular Pascal matrix `(P_n⁻¹)_{i,j} = (-1)^(i-j) C(i, j)` (`j ≤ i`). -/
def pascalLowerInv (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if j ≤ i then (-1 : R) ^ (i.val - j.val) * (Nat.choose i.val j.val : R) else 0

/-- First upper-triangular Bruhat factor `(b_1)_{i,j} = C(n - 1 - i, j - i)` (`i ≤ j`). -/
def bruhatB1 (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if i ≤ j then (Nat.choose (n - 1 - i.val) (j.val - i.val) : R) else 0

/-- Second upper-triangular Bruhat factor `(b_2)_{i,j} = (-1)^i C(n - 1 - i, j - i)` (`i ≤ j`). -/
def bruhatB2 (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if i ≤ j then (-1 : R) ^ i.val * (Nat.choose (n - 1 - i.val) (j.val - i.val) : R) else 0

/-- Longest Weyl element `(w_0)_{i,j} = δ_{i + j + 1 = n}` in `M_n(R)`. -/
def longestWeyl (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i.val + j.val + 1 = n then 1 else 0

/-- Explicit `SL_2` unitriangular lower matrix `u_2(y) = [[1, 0], [y, 1]]`. -/
def sl2U {R : Type*} [CommRing R] (y : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j =>
    if i = j then 1 else if i.val = 1 ∧ j.val = 0 then y else 0

/-- Explicit `SL_2` strictly upper-triangular matrix `X_2(x) = [[0, x], [0, 0]]`. -/
def sl2X {R : Type*} [CommRing R] (x : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j => if i.val = 0 ∧ j.val = 1 then x else 0

/-- The polynomial algebra comorphism `i_2 : R[z] →+* R[x, y]` for `SL_2`, sending
`z ↦ -x y²` (where `X 0` is `x` on `𝔫` and `X 1` is `y` on `U^-`). -/
def sl2Comorphism (R : Type*) [CommRing R] : Polynomial R →+* MvPolynomial (Fin 2) R :=
  Polynomial.eval₂RingHom MvPolynomial.C (-MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2)

/-- Explicit `SL_3` unitriangular lower matrix `u_3(a, b, c) = [[1,0,0],[a,1,0],[c,b,1]]`. -/
def sl3U {R : Type*} [CommRing R] (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j =>
    if i = j then 1
    else if i.val = 1 ∧ j.val = 0 then a
    else if i.val = 2 ∧ j.val = 1 then b
    else if i.val = 2 ∧ j.val = 0 then c
    else 0

/-- Explicit inverse of `sl3U a b c`. -/
def sl3UInv {R : Type*} [CommRing R] (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j =>
    if i = j then 1
    else if i.val = 1 ∧ j.val = 0 then -a
    else if i.val = 2 ∧ j.val = 1 then -b
    else if i.val = 2 ∧ j.val = 0 then a * b - c
    else 0

/-- Explicit `SL_3` strictly upper-triangular matrix `X_3(x, y, w) = [[0,x,w],[0,0,y],[0,0,0]]`. -/
def sl3X {R : Type*} [CommRing R] (x y w : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 1 then x
    else if i.val = 1 ∧ j.val = 2 then y
    else if i.val = 0 ∧ j.val = 2 then w
    else 0

theorem main :
    -- Part 1: Direct dominance & Bruhat-section surjectivity for all n and all commutative rings R
    (∀ (n : ℕ) (R : Type) [CommRing R],
      IsUnitLower (pascalLower n R) ∧
      IsUpperTri (bruhatB1 n R) ∧
      IsUpperTri (bruhatB2 n R) ∧
      pascalLower n R * pascalLowerInv n R = 1 ∧
      pascalLowerInv n R * pascalLower n R = 1 ∧
      pascalLower n R = bruhatB1 n R * longestWeyl n R * bruhatB2 n R) ∧
    (∀ (n : ℕ) (R : Type) [CommRing R] (Z : Matrix (Fin n) (Fin n) R),
      IsStrictLower Z →
      ∃ X : Matrix (Fin n) (Fin n) R,
        IsStrictUpper X ∧
        cotangentMap (pascalLower n R) (pascalLowerInv n R) X = Z) ∧
    (∀ (n : ℕ) (R : Type) [CommRing R] (α : Type)
      (f₁ f₂ : Matrix (Fin n) (Fin n) R → α),
      (∀ (u uInv X : Matrix (Fin n) (Fin n) R),
        IsUnitLower u → u * uInv = 1 → uInv * u = 1 → IsStrictUpper X →
        f₁ (cotangentMap u uInv X) = f₂ (cotangentMap u uInv X)) →
      ∀ Z : Matrix (Fin n) (Fin n) R, IsStrictLower Z → f₁ Z = f₂ Z) ∧
    -- Part 2: Torus T-equivariance and exact root weights for all n
    (∀ (n : ℕ) (R : Type) [CommRing R]
      (d dInv : Fin n → R) (hd : ∀ i, d i * dInv i = 1)
      (u uInv X : Matrix (Fin n) (Fin n) R),
      let D : Matrix (Fin n) (Fin n) R := Matrix.diagonal d
      let DInv : Matrix (Fin n) (Fin n) R := Matrix.diagonal dInv
      cotangentMap (D * u * DInv) (D * uInv * DInv) (D * X * DInv) =
        D * cotangentMap u uInv X * DInv ∧
      ∀ i j : Fin n, j < i →
        cotangentMap (D * u * DInv) (D * uInv * DInv) (D * X * DInv) i j =
          d i * dInv j * cotangentMap u uInv X i j) ∧
    -- Part 3: Concrete image characterization for SL_2
    (∀ (R : Type) [CommRing R] (x y : R),
      sl2U y * sl2U (-y) = 1 ∧
      cotangentMap (sl2U y) (sl2U (-y)) (sl2X x) ⟨1, by decide⟩ ⟨0, by decide⟩ = -(x * y ^ 2)) ∧
    (∀ (R : Type) [CommRing R],
      Function.Injective (sl2Comorphism R) ∧
      ∀ P : MvPolynomial (Fin 2) R,
        P ∈ Set.range (sl2Comorphism R) ↔
          ∀ d : Fin 2 →₀ ℕ, MvPolynomial.coeff d P ≠ 0 → d 1 = 2 * d 0) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      MvPolynomial.X (0 : Fin 2) ∉ Set.range (sl2Comorphism R) ∧
      MvPolynomial.X (1 : Fin 2) ∉ Set.range (sl2Comorphism R)) ∧
    -- Part 4: Explicit generating T-eigenfunctions for SL_3
    (∀ (R : Type) [CommRing R] (a b c x y w : R),
      sl3U a b c * sl3UInv a b c = 1 ∧
      cotangentMap (sl3U a b c) (sl3UInv a b c) (sl3X x y w) ⟨1, by decide⟩ ⟨0, by decide⟩ =
        -(a ^ 2 * x) + (a * w + y) * (a * b - c) ∧
      cotangentMap (sl3U a b c) (sl3UInv a b c) (sl3X x y w) ⟨2, by decide⟩ ⟨1, by decide⟩ =
        c * x - b * (c * w + b * y) ∧
      cotangentMap (sl3U a b c) (sl3UInv a b c) (sl3X x y w) ⟨2, by decide⟩ ⟨0, by decide⟩ =
        -(a * c * x) + (c * w + b * y) * (a * b - c)) := by
  sorry

end

end OMA.S_mo_103533
