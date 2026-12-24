import Mathlib.Algebra.Group.Defs

/-!
# Problem mo-25407: Sheaves on Thickened Nodal Cubics

For an irreducible plane nodal cubic `C = V(h)` defined by `h(x, y, z) = y^2 z - x^3 - x^2 z`
over a field `F` of any characteristic, the local ring at the node is `R_1 = F[[u, v]] / (uv)`,
whose torsion-free and finite-length modules have tame representation type (Drozd–Greuel).
When `h` is replaced by any power `h^m` with `m ≥ 2`, the local ring at the node becomes
`R_m = F[[u, v]] / (u^m v^m)`, and the representation theory becomes **strictly wild**:
no combinatorial classification comparable to Drozd–Greuel exists.

We formalize this sharp dichotomy from first principles over any commutative ring `R`:
1. **Geometry of the nodal cubic `C = V(h)` and its `m`-th thickening `C_m = V(h^m)`**:
   `(0, 0, 1)` is a singular point of `C` whose affine quadratic leading part factors as
   `y^2 - x^2 = (y - x)(y + x)`, while for every `m ≥ 2` every point of `C` is a singular
   point of `C_m = V(h^m)`.
2. **Reduced node (`m = 1`) conductor splitting**:
   For any commuting pair `(U, V)` satisfying the reduced-node relation `U V = 0` whose active
   parameter `U + V` is injective (the torsion-free / Cohen–Macaulay condition), the branch
   images satisfy `im(U) ∩ im(V) = {0}`.
3. **Strict wildness embedding for all `m ≥ 2`, all rings `R`, and all matrix sizes `n`**:
   An explicit `4n × 4n` block-matrix functor `(A, B) ↦ (U_{A,B}, V_{A,B})` over `R` such that:
   - `U_{A,B}` and `V_{A,B}` commute (`U V = V U`),
   - `U_{A,B}^m V_{A,B}^m = 0` for every `m ≥ 2` (so it defines an `R[u, v]/(u^m v^m)`-module),
   - `U_{A,B} V_{A,B} ≠ 0` whenever `1 ≠ 0` and `n ≥ 1` (does not factor through `m = 1`),
   - simultaneous conjugacy of `(U_{A1,B1}, V_{A1,B1})` and `(U_{A2,B2}, V_{A2,B2})` holds
     iff `(A1, B1)` and `(A2, B2)` are simultaneously conjugate in `GL_n(R)`,
   - `(U_{A,B}, V_{A,B})` is indecomposable iff `(A, B)` is indecomposable.
4. **Explicit 2-parameter family of pairwise non-isomorphic indecomposable `R_m`-modules (`n = 1`)**:
   Over any connected commutative ring `R` (e.g. any field `F` of any characteristic), the
   4-dimensional modules `M_{λ, μ}` (`(λ, μ) ∈ R × R`) are all indecomposable and satisfy
   `M_{λ1, μ1} ≅ M_{λ2, μ2} ↔ λ1 = λ2 ∧ μ1 = μ2`.
-/

namespace OMA.S_mo_25407

-- ============================================================================
-- Section 1: Minimal Commutative Ring and Nodal Cubic Geometry
-- ============================================================================

/-- Minimal self-contained commutative ring with 1. -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Natural-number power `a^k` in `R`. -/
def crPow (R : CommRingData) (a : R.Carrier) : Nat → R.Carrier
  | 0 => R.one
  | k + 1 => R.mul (crPow R a k) a

/-- Natural-number scalar `n · 1` in `R`. -/
def crNat (R : CommRingData) : Nat → R.Carrier
  | 0 => R.zero
  | k + 1 => R.add (crNat R k) R.one

/-- Projective nodal cubic form `h(x, y, z) = y^2 z - x^3 - x^2 z`. -/
def nodalCubic (R : CommRingData) (x y z : R.Carrier) : R.Carrier :=
  R.add (R.mul (R.mul y y) z)
    (R.neg (R.add (R.mul (R.mul x x) x) (R.mul (R.mul x x) z)))

/-- Formal partial derivative `∂h/∂x = -(3 x^2 + 2 x z)`. -/
def nodalCubicDx (R : CommRingData) (x _y z : R.Carrier) : R.Carrier :=
  R.neg (R.add (R.mul (crNat R 3) (R.mul x x)) (R.mul (crNat R 2) (R.mul x z)))

/-- Formal partial derivative `∂h/∂y = 2 y z`. -/
def nodalCubicDy (R : CommRingData) (_x y z : R.Carrier) : R.Carrier :=
  R.mul (crNat R 2) (R.mul y z)

/-- Formal partial derivative `∂h/∂z = y^2 - x^2`. -/
def nodalCubicDz (R : CommRingData) (x y _z : R.Carrier) : R.Carrier :=
  R.add (R.mul y y) (R.neg (R.mul x x))

/-- Formal partial derivative `∂(h^m)/∂x = m h^{m-1} ∂h/∂x` for `m ≥ 1`. -/
def thickCubicDx (R : CommRingData) (m : Nat) (x y z : R.Carrier) : R.Carrier :=
  R.mul (R.mul (crNat R m) (crPow R (nodalCubic R x y z) (m - 1))) (nodalCubicDx R x y z)

/-- Formal partial derivative `∂(h^m)/∂y = m h^{m-1} ∂h/∂y` for `m ≥ 1`. -/
def thickCubicDy (R : CommRingData) (m : Nat) (x y z : R.Carrier) : R.Carrier :=
  R.mul (R.mul (crNat R m) (crPow R (nodalCubic R x y z) (m - 1))) (nodalCubicDy R x y z)

/-- Formal partial derivative `∂(h^m)/∂z = m h^{m-1} ∂h/∂z` for `m ≥ 1`. -/
def thickCubicDz (R : CommRingData) (m : Nat) (x y z : R.Carrier) : R.Carrier :=
  R.mul (R.mul (crNat R m) (crPow R (nodalCubic R x y z) (m - 1))) (nodalCubicDz R x y z)

-- ============================================================================
-- Section 2: Matrix Algebra over R and 4×4 Block-Matrix Wildness Functor
-- ============================================================================

/-- Finite sum `∑_{i : Fin n} f i` in `R`. -/
def finSumR (R : CommRingData) (n : Nat) (f : Fin n → R.Carrier) : R.Carrier :=
  let rec go : (k : Nat) → k ≤ n → R.Carrier
    | 0, _ => R.zero
    | k + 1, hk => R.add (go k (Nat.le_of_succ_le hk)) (f ⟨k, hk⟩)
  go n (Nat.le_refl n)

/-- `n × n` matrices over `R`. -/
abbrev Mat (R : CommRingData) (n : Nat) : Type :=
  Fin n → Fin n → R.Carrier

/-- Zero `n × n` matrix over `R`. -/
def matZero (R : CommRingData) (n : Nat) : Mat R n :=
  fun _ _ => R.zero

/-- Identity `n × n` matrix over `R`. -/
def matOne (R : CommRingData) (n : Nat) : Mat R n :=
  fun i j => if i = j then R.one else R.zero

/-- Matrix addition over `R`. -/
def matAdd (R : CommRingData) (n : Nat) (A B : Mat R n) : Mat R n :=
  fun i j => R.add (A i j) (B i j)

/-- Matrix multiplication over `R`. -/
def matMul (R : CommRingData) (n : Nat) (A B : Mat R n) : Mat R n :=
  fun i j => finSumR R n (fun k => R.mul (A i k) (B k j))

/-- Matrix-vector action `A · v` on `Fin n → R.Carrier`. -/
def matVec (R : CommRingData) (n : Nat) (A : Mat R n) (v : Fin n → R.Carrier) :
    Fin n → R.Carrier :=
  fun i => finSumR R n (fun k => R.mul (A i k) (v k))

/-- `4 × 4` block matrices with `n × n` blocks (representing `4n × 4n` matrices over `R`). -/
abbrev BlockMat4 (R : CommRingData) (n : Nat) : Type :=
  Fin 4 → Fin 4 → Mat R n

/-- Zero `4 × 4` block matrix. -/
def bmZero (R : CommRingData) (n : Nat) : BlockMat4 R n :=
  fun _ _ => matZero R n

/-- Identity `4 × 4` block matrix. -/
def bmOne (R : CommRingData) (n : Nat) : BlockMat4 R n :=
  fun i j => if i = j then matOne R n else matZero R n

/-- Multiplication of `4 × 4` block matrices. -/
def bmMul (R : CommRingData) (n : Nat) (M N : BlockMat4 R n) : BlockMat4 R n :=
  fun i j =>
    matAdd R n
      (matAdd R n (matMul R n (M i 0) (N 0 j)) (matMul R n (M i 1) (N 1 j)))
      (matAdd R n (matMul R n (M i 2) (N 2 j)) (matMul R n (M i 3) (N 3 j)))

/-- Power `M^k` of a `4 × 4` block matrix. -/
def bmPow (R : CommRingData) (n : Nat) (M : BlockMat4 R n) : Nat → BlockMat4 R n
  | 0 => bmOne R n
  | k + 1 => bmMul R n (bmPow R n M k) M

/-- Wildness functor matrix `U_{A}` acting as `u` in `R[u, v]/(u^m v^m)`. -/
def wildU (R : CommRingData) (n : Nat) (A : Mat R n) : BlockMat4 R n
  | ⟨1, _⟩, ⟨0, _⟩ => matOne R n
  | ⟨3, _⟩, ⟨1, _⟩ => A
  | ⟨3, _⟩, ⟨2, _⟩ => matOne R n
  | _, _ => matZero R n

/-- Wildness functor matrix `V_{B}` acting as `v` in `R[u, v]/(u^m v^m)`. -/
def wildV (R : CommRingData) (n : Nat) (B : Mat R n) : BlockMat4 R n
  | ⟨2, _⟩, ⟨0, _⟩ => matOne R n
  | ⟨3, _⟩, ⟨1, _⟩ => matOne R n
  | ⟨3, _⟩, ⟨2, _⟩ => B
  | _, _ => matZero R n

/-- Simultaneous conjugacy of pairs of `n × n` matrices over `R`. -/
def PairConj (R : CommRingData) (n : Nat) (A1 B1 A2 B2 : Mat R n) : Prop :=
  ∃ P Pinv : Mat R n,
    matMul R n Pinv P = matOne R n ∧
    matMul R n P Pinv = matOne R n ∧
    matMul R n P A1 = matMul R n A2 P ∧
    matMul R n P B1 = matMul R n B2 P

/-- Simultaneous conjugacy of pairs of `4n × 4n` block matrices over `R`. -/
def BlockConj (R : CommRingData) (n : Nat) (U1 V1 U2 V2 : BlockMat4 R n) : Prop :=
  ∃ Q Qinv : BlockMat4 R n,
    bmMul R n Qinv Q = bmOne R n ∧
    bmMul R n Q Qinv = bmOne R n ∧
    bmMul R n Q U1 = bmMul R n U2 Q ∧
    bmMul R n Q V1 = bmMul R n V2 Q

/-- Indecomposability of a matrix pair `(A, B)`: only idempotent endomorphisms are `0` and `I`. -/
def PairIndec (R : CommRingData) (n : Nat) (A B : Mat R n) : Prop :=
  ∀ P : Mat R n,
    matMul R n P P = P →
    matMul R n P A = matMul R n A P →
    matMul R n P B = matMul R n B P →
    P = matZero R n ∨ P = matOne R n

/-- Indecomposability of a block-matrix pair `(U, V)`: only idempotent endomorphisms are `0` and `I`. -/
def BlockIndec (R : CommRingData) (n : Nat) (U V : BlockMat4 R n) : Prop :=
  ∀ Q : BlockMat4 R n,
    bmMul R n Q Q = Q →
    bmMul R n Q U = bmMul R n U Q →
    bmMul R n Q V = bmMul R n V Q →
    Q = bmZero R n ∨ Q = bmOne R n

/-- Scalar `1 × 1` matrix with entry `c ∈ R`. -/
def scalarMat (R : CommRingData) (c : R.Carrier) : Mat R 1 :=
  fun _ _ => c

-- ============================================================================
-- Main Theorem
-- ============================================================================

/--
Main theorem for `mo-25407`: nodal cubic thickening geometry, reduced-node conductor splitting,
strict wildness of `R[u, v]/(u^m v^m)` for every `m ≥ 2`, and the explicit 2-parameter family
of pairwise non-isomorphic indecomposable modules.
-/
theorem main :
    -- Part 1: Nodal cubic singularity at (0, 0, 1) and universal non-reducedness of C_m = V(h^m)
    (∀ R : CommRingData,
      nodalCubic R R.zero R.zero R.one = R.zero ∧
      nodalCubicDx R R.zero R.zero R.one = R.zero ∧
      nodalCubicDy R R.zero R.zero R.one = R.zero ∧
      nodalCubicDz R R.zero R.zero R.one = R.zero ∧
      (∀ x y : R.Carrier,
        R.add (R.mul y y) (R.neg (R.mul x x)) =
          R.mul (R.add y (R.neg x)) (R.add y x)) ∧
      (∀ (m : Nat), 2 ≤ m → ∀ x y z : R.Carrier, nodalCubic R x y z = R.zero →
        crPow R (nodalCubic R x y z) m = R.zero ∧
        thickCubicDx R m x y z = R.zero ∧
        thickCubicDy R m x y z = R.zero ∧
        thickCubicDz R m x y z = R.zero)) ∧
    -- Part 2: Reduced node (m = 1) conductor splitting for torsion-free modules (U + V injective)
    (∀ (R : CommRingData) (n : Nat) (U V : Mat R n),
      matMul R n U V = matZero R n →
      matMul R n V U = matZero R n →
      (∀ w : Fin n → R.Carrier, matVec R n (matAdd R n U V) w = (fun _ => R.zero) → w = (fun _ => R.zero)) →
      ∀ (y x1 x2 : Fin n → R.Carrier),
        y = matVec R n U x1 → y = matVec R n V x2 → y = (fun _ => R.zero)) ∧
    -- Part 3: Strict wildness of R_m = R[u, v]/(u^m v^m) for all m ≥ 2, all rings R, all sizes n
    (∀ (R : CommRingData) (n : Nat) (A B : Mat R n),
      bmMul R n (wildU R n A) (wildV R n B) = bmMul R n (wildV R n B) (wildU R n A) ∧
      (∀ m : Nat, 2 ≤ m →
        bmMul R n (bmPow R n (wildU R n A) m) (bmPow R n (wildV R n B) m) = bmZero R n) ∧
      (R.one ≠ R.zero → 0 < n → bmMul R n (wildU R n A) (wildV R n B) ≠ bmZero R n) ∧
      (BlockIndec R n (wildU R n A) (wildV R n B) ↔ PairIndec R n A B)) ∧
    (∀ (R : CommRingData) (n : Nat) (A1 B1 A2 B2 : Mat R n),
      BlockConj R n (wildU R n A1) (wildV R n B1) (wildU R n A2) (wildV R n B2) ↔
      PairConj R n A1 B1 A2 B2) ∧
    -- Part 4: Explicit 2-parameter family of pairwise non-isomorphic indecomposable R_m-modules
    (∀ (R : CommRingData) (lam1 mu1 lam2 mu2 : R.Carrier),
      BlockConj R 1 (wildU R 1 (scalarMat R lam1)) (wildV R 1 (scalarMat R mu1))
                    (wildU R 1 (scalarMat R lam2)) (wildV R 1 (scalarMat R mu2)) ↔
      (lam1 = lam2 ∧ mu1 = mu2)) ∧
    (∀ (R : CommRingData),
      (∀ e : R.Carrier, R.mul e e = e → e = R.zero ∨ e = R.one) →
      ∀ (lam mu : R.Carrier),
        BlockIndec R 1 (wildU R 1 (scalarMat R lam)) (wildV R 1 (scalarMat R mu))) := by
  sorry

end OMA.S_mo_25407
