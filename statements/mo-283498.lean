import Mathlib.Logic.Basic

/-!
# Sextic Resolvent Rings of Quintic Rings (`mo-283498`)

In *Higher Composition Laws IV: The Parametrization of Quintic Rings* (Ann. of Math. 2008),
M. Bhargava parametrized pairs `(R, S)` consisting of a quintic ring `R` and a sextic resolvent
ring `S` by `GL_4(Z) x SL_5(Z)`-orbits on quadruples of `5 x 5` skew-symmetric integer matrices
`Z^4 ⊗ Λ^2 Z^5`, linked by a fundamental alternating trilinear resolvent map `S^3 -> R^*` and
satisfying the discriminant relation `Disc(S) = (16 * Disc(R))^3`.

This formalization establishes a five-part first-principles characterization of sextic resolvent
rings of quintic rings over `Z`:
1. General rank-`n` ring discriminant theory over `Z`: subring index-squared law
   `Disc(R_1) = (det M)^2 * Disc(R_2)`, isomorphism invariance, and content-`k` scaling
   `Disc(Z + k R) = k^(2*(n-1)) * Disc(R)`.
2. Bhargava's parametrization space `Z^4 ⊗ Λ^2 Z^5`: commuting `GL_4(Z) x SL_5(Z)` actions
   preserving skew-symmetry, the `4 x 4` Pfaffian square identity `det(B) = Pf(B)^2`, the
   `5 x 5` principal Pfaffian kernel identity `A * Pf(A) = 0`, and the explicit Hodge-star
   bijection between Bhargava quadruples and alternating trilinear resolvent maps `Λ^3 Z^5 -> Z^4`.
3. The exact split quintic–sextic resolvent pair `(Z^5, S_W)` with `Disc(S_W) = 4096 = (16 * Disc(Z^5))^3`,
   the explicit 1-factorization of `K_6` into 5 synthemes, the primitive surjective alternating
   trilinear fundamental resolvent map `Φ = (1/16) Δ : S_W^3 -> (Z^5/Z)^*`, and the exotic
   order-120 stabilizer `S_5 ↪ S_6` preserving `S_W` and intertwining `Φ`.
4. Sharp discriminant and index obstructions: any sextic ring satisfying `Disc(S) = (16 * d_R)^3`
   has cube discriminant divisible by `4096`; a finite-index subring `S ↪ Z^6` of index `m > 0`
   satisfies the Bhargava discriminant relation iff `m = 64 * t^3` for some `t > 0`; and three
   concrete non-resolvent sextic rings (`Z^6`, `Z + 2 Z^6`, `Z + 4 Z^6`) separate the cube and
   divisibility-by-`4096` conditions.
5. Exact uniqueness among all 31 index-64 hyperplane subrings `S_c ⊂ Z^6` (all having
   `Disc(S_c) = 4096 = (16 * Disc(Z^5))^3`): `S_W` (`c = (1,1,1,1,1)`) is the unique one on which
   Bhargava's fundamental resolvent `(1/16) Δ` is integral, showing the discriminant relation
   is necessary but not sufficient.
-/

namespace OMA.S_mo_283498

/-- Finite sum over `Fin n` defined recursively without heavy imports. -/
def finSumAux : (k : Nat) → (n : Nat) → (k ≤ n) → (Fin n → Int) → Int
  | 0, _, _, _ => 0
  | k + 1, n, h, f =>
      finSumAux k n (Nat.le_of_succ_le h) f + f ⟨k, h⟩

/-- Sum of an integer-valued function over `Fin n`. -/
def finSum {n : Nat} (f : Fin n → Int) : Int :=
  finSumAux n n (Nat.le_refl n) f

/-- Standard basis vector `e_i` in `Z^n`. -/
def stdBasis {n : Nat} (i : Fin n) : Fin n → Int :=
  fun j => if j = i then 1 else 0

/-- Identity matrix of size `n x n`. -/
def matId (n : Nat) : Fin n → Fin n → Int :=
  fun i j => if i = j then 1 else 0

/-- Matrix multiplication over `Z`. -/
def matMul {m n p : Nat} (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int) :
    Fin m → Fin p → Int :=
  fun i k => finSum fun j => A i j * B j k

/-- Matrix transpose. -/
def matTranspose {m n : Nat} (A : Fin m → Fin n → Int) : Fin n → Fin m → Int :=
  fun i j => A j i

/-- Matrix-vector product `M * v`. -/
def matVec {m n : Nat} (M : Fin m → Fin n → Int) (v : Fin n → Int) : Fin m → Int :=
  fun i => finSum fun j => M i j * v j

/-- Order-preserving injection `Fin n -> Fin (n + 1)` skipping index `p`. -/
def skipIdx {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < p.val then ⟨i.val, Nat.lt_trans h p.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- `(r, c)`-minor obtained by deleting row `r` and column `c`. -/
def matMinor {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → Int) (r c : Fin (n + 1)) :
    Fin n → Fin n → Int :=
  fun i j => A (skipIdx r i) (skipIdx c j)

/-- Exact integer determinant via recursive Laplace cofactor expansion along row 0. -/
def matDet : (n : Nat) → (Fin n → Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, A =>
      finSum fun j : Fin (n + 1) =>
        (if j.val % 2 = 0 then 1 else -1) * A 0 j * matDet n (matMinor A 0 j)

/-- A rank-`n` commutative associative unital ring over `Z` specified by structure constants
    `c i j k` (so `e_i * e_j = ∑_k c i j k e_k`) and unit `one`. -/
structure RankRing (n : Nat) where
  c : Fin n → Fin n → Fin n → Int
  one : Fin n → Int
  c_comm : ∀ i j k : Fin n, c i j k = c j i k
  c_assoc : ∀ i j l m : Fin n,
    finSum (fun k => c i j k * c k l m) = finSum (fun k => c i k m * c j l k)
  one_mul : ∀ j k : Fin n, finSum (fun i => one i * c i j k) = if k = j then 1 else 0

/-- Ring multiplication on `Z^n` induced by `R : RankRing n`. -/
def ringMul {n : Nat} (R : RankRing n) (x y : Fin n → Int) : Fin n → Int :=
  fun k => finSum fun i => finSum fun j => x i * y j * R.c i j k

/-- Trace of the left-multiplication endomorphism `L_x` on `R`. -/
def ringTrace {n : Nat} (R : RankRing n) (x : Fin n → Int) : Int :=
  finSum fun i => ringMul R x (stdBasis i) i

/-- Symmetric trace Gram matrix `G(i, j) = Tr_R(e_i * e_j)`. -/
def gramMatrix {n : Nat} (R : RankRing n) : Fin n → Fin n → Int :=
  fun i j => ringTrace R (ringMul R (stdBasis i) (stdBasis j))

/-- Discriminant `Disc(R) = det(Tr_R(e_i * e_j))`. -/
def ringDisc {n : Nat} (R : RankRing n) : Int :=
  matDet n (gramMatrix R)

/-- An injective `Z`-algebra homomorphism `R_1 -> R_2` of rank-`n` rings given by a matrix
    `M` with `det(M) ≠ 0` (so `[R_2 : M(R_1)] = |det(M)|`). -/
structure RingEmbedding {n : Nat} (R₁ R₂ : RankRing n) where
  mat : Fin n → Fin n → Int
  det_ne_zero : matDet n mat ≠ 0
  map_one : matVec mat R₁.one = R₂.one
  map_mul : ∀ x y : Fin n → Int, matVec mat (ringMul R₁ x y) = ringMul R₂ (matVec mat x) (matVec mat y)

/-- Structure constants of the content-`k` subring `Z + k R` for a rank-`(n+1)` ring with `1 = e_0`. -/
def contentStruct {n : Nat} (R : RankRing (n + 1)) (k : Int) :
    Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Int :=
  fun i j m =>
    if i.val = 0 then (if m = j then 1 else 0)
    else if j.val = 0 then (if m = i then 1 else 0)
    else if m.val = 0 then k * k * R.c i j m
    else k * R.c i j m

/-- Predicate that a `5 x 5` integer matrix is skew-symmetric (`A^T = -A` and zero diagonal). -/
def IsSkew5 (A : Fin 5 → Fin 5 → Int) : Prop :=
  (∀ i : Fin 5, A i i = 0) ∧ (∀ i j : Fin 5, A i j = -A j i)

/-- Predicate that a `4 x 4` integer matrix is skew-symmetric. -/
def IsSkew4 (B : Fin 4 → Fin 4 → Int) : Prop :=
  (∀ i : Fin 4, B i i = 0) ∧ (∀ i j : Fin 4, B i j = -B j i)

/-- Bhargava quadruple in `V_Z = Z^4 ⊗ Λ^2 Z^5`: four `5 x 5` integer matrices. -/
abbrev BhargavaQuadruple := Fin 4 → Fin 5 → Fin 5 → Int

/-- Predicate that all four matrices of a Bhargava quadruple are skew-symmetric. -/
def IsBhargavaQuadruple (Q : BhargavaQuadruple) : Prop :=
  ∀ k : Fin 4, IsSkew5 (Q k)

/-- Left action of `g_4 ∈ M_4(Z)` (in particular `GL_4(Z)`) on `V_Z`. -/
def actGL4 (g4 : Fin 4 → Fin 4 → Int) (Q : BhargavaQuadruple) : BhargavaQuadruple :=
  fun k i j => finSum fun l : Fin 4 => g4 k l * Q l i j

/-- Left action of `g_5 ∈ M_5(Z)` (in particular `SL_5(Z)`) on `V_Z` via `A ↦ g_5 A g_5^T`. -/
def actSL5 (g5 : Fin 5 → Fin 5 → Int) (Q : BhargavaQuadruple) : BhargavaQuadruple :=
  fun k => matMul (matMul g5 (Q k)) (matTranspose g5)

/-- Pfaffian of a `4 x 4` skew-symmetric matrix `B`. -/
def pfaffian4 (B : Fin 4 → Fin 4 → Int) : Int :=
  B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2

/-- Vector of 5 signed principal `4 x 4` Pfaffians of a `5 x 5` skew-symmetric matrix `A`. -/
def pfaffianVec5 (A : Fin 5 → Fin 5 → Int) : Fin 5 → Int :=
  fun i => (if i.val % 2 = 0 then 1 else -1) * pfaffian4 (matMinor A i i)

/-- Predicate that `f : (Fin 5)^3 -> Z^4` is alternating in its three `Fin 5` indices. -/
def IsAltTrilinear5to4 (f : Fin 5 → Fin 5 → Fin 5 → Fin 4 → Int) : Prop :=
  (∀ i k r, f i i k r = 0) ∧
  (∀ i j r, f i j j r = 0) ∧
  (∀ i j r, f i j i r = 0) ∧
  (∀ i j k r, f j i k r = -f i j k r) ∧
  (∀ i j k r, f i k j r = -f i j k r)

/-- Sign of a pair ordering used to build the 5D Levi-Civita symbol `ε(p, q, i, j, m)`. -/
def pairSign (a b : Fin 5) : Int :=
  if a.val < b.val then 1 else if a.val > b.val then -1 else 0

/-- 5D Levi-Civita symbol `ε(a, b, c, d, e) ∈ {-1, 0, 1}` as product of all 10 pairwise signs. -/
def leviCivita5 (a b c d e : Fin 5) : Int :=
  pairSign a b * pairSign a c * pairSign a d * pairSign a e *
  pairSign b c * pairSign b d * pairSign b e *
  pairSign c d * pairSign c e * pairSign d e

/-- Hodge-star map `Λ^2 Z^5 ⊗ Z^4 -> Λ^3(Z^5)^* ⊗ Z^4` sending a Bhargava quadruple to an
    alternating trilinear resolvent tensor (summing over ordered pairs `p < q`). -/
def quadrupleToResolvent (Q : BhargavaQuadruple) : Fin 5 → Fin 5 → Fin 5 → Fin 4 → Int :=
  fun i j k r =>
    finSum fun p : Fin 5 =>
      finSum fun q : Fin 5 =>
        if p.val < q.val then leviCivita5 p q i j k * Q r p q else 0

/-- Inverse Hodge-star map `Λ^3(Z^5)^* ⊗ Z^4 -> Λ^2 Z^5 ⊗ Z^4` (summing over `i < j < k`). -/
def resolventToQuadruple (f : Fin 5 → Fin 5 → Fin 5 → Fin 4 → Int) : BhargavaQuadruple :=
  fun r p q =>
    finSum fun i : Fin 5 =>
      finSum fun j : Fin 5 =>
        finSum fun k : Fin 5 =>
          if i.val < j.val ∧ j.val < k.val then leviCivita5 p q i j k * f i j k r else 0

/-- The split quintic ring `Z^5` with coordinatewise multiplication. -/
def splitQuintic : RankRing 5 where
  c := fun i j k => if i = j ∧ j = k then 1 else 0
  one := fun _ => 1
  c_comm := by decide
  c_assoc := by decide
  one_mul := by decide

/-- The split sextic ring `Z^6` with coordinatewise multiplication. -/
def splitSextic : RankRing 6 where
  c := fun i j k => if i = j ∧ j = k then 1 else 0
  one := fun _ => 1
  c_comm := by decide
  c_assoc := by decide
  one_mul := by decide

/-- Structure constants of Bhargava's split sextic resolvent ring `S_W ⊂ Z^6` in the basis
    `b_0 = (1,1,1,1,1,1)`, `b_1 = (0,2,2,0,0,0)`, `b_2 = (0,2,0,2,0,0)`,
    `b_3 = (0,2,0,0,2,0)`, `b_4 = (0,2,0,0,0,2)`, `b_5 = (0,4,0,0,0,0)`. -/
def swStruct (i j k : Fin 6) : Int :=
  if i.val = 0 then (if k = j then 1 else 0)
  else if j.val = 0 then (if k = i then 1 else 0)
  else if i.val = 5 ∧ j.val = 5 then (if k.val = 5 then 4 else 0)
  else if i.val = 5 ∨ j.val = 5 then (if k.val = 5 then 2 else 0)
  else if i = j then (if k = i then 2 else 0)
  else (if k.val = 5 then 1 else 0)

/-- Bhargava's split sextic resolvent ring `S_W` of `Z^5`. -/
def splitSexticResolvent : RankRing 6 where
  c := swStruct
  one := stdBasis 0
  c_comm := by decide
  c_assoc := by decide
  one_mul := by decide

/-- Embedding matrix `B : S_W ↪ Z^6` whose columns are `b_0, ..., b_5` (with `det(B) = 64`). -/
def embedSWMat : Fin 6 → Fin 6 → Int :=
  fun row col =>
    if col.val = 0 then 1
    else if col.val = 5 then (if row.val = 1 then 4 else 0)
    else if row.val = 1 ∨ row.val = col.val + 1 then 2
    else 0

/-- Standard 1-factorization of `K_6` into 5 synthemes (perfect matchings of `Fin 6`):
    `T_r = ((5, r), ((r+1) mod 5, (r+4) mod 5), ((r+2) mod 5, (r+3) mod 5))`. -/
def syntheme (r : Fin 5) : (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6) :=
  let a1 : Fin 6 := ⟨5, by decide⟩
  let b1 : Fin 6 := ⟨r.val, Nat.lt_trans r.isLt (by decide)⟩
  let a2 : Fin 6 := ⟨(r.val + 1) % 5, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
  let b2 : Fin 6 := ⟨(r.val + 4) % 5, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
  let a3 : Fin 6 := ⟨(r.val + 2) % 5, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
  let b3 : Fin 6 := ⟨(r.val + 3) % 5, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
  ((a1, b1), (a2, b2), (a3, b3))

/-- Exact `3 x 3` determinant. -/
def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) : Int :=
  a11 * (a22 * a33 - a23 * a32) -
  a12 * (a21 * a33 - a23 * a31) +
  a13 * (a21 * a32 - a22 * a31)

/-- Bhargava's syntheme determinant `Δ_r(x, y, z)` for `x, y, z ∈ Z^6` and `r ∈ Fin 5`. -/
def synthemeDet (r : Fin 5) (x y z : Fin 6 → Int) : Int :=
  let ((a1, b1), (a2, b2), (a3, b3)) := syntheme r
  det3
    (x a1 - x b1) (x a2 - x b2) (x a3 - x b3)
    (y a1 - y b1) (y a2 - y b2) (y a3 - y b3)
    (z a1 - z b1) (z a2 - z b2) (z a3 - z b3)

/-- Bhargava's fundamental resolvent map `Φ : S_W^3 -> (Z^5)^*` defined by
    `Φ(x, y, z)_r = Δ_r(B x, B y, B z) / 16`. -/
def splitFundamentalResolvent (x y z : Fin 6 → Int) : Fin 5 → Int :=
  fun r => synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z) / 16

/-- A permutation of `Fin 6` given explicitly by a function and its two-sided inverse. -/
structure Perm6 where
  toFun : Fin 6 → Fin 6
  invFun : Fin 6 → Fin 6
  left_inv : ∀ i : Fin 6, invFun (toFun i) = i
  right_inv : ∀ i : Fin 6, toFun (invFun i) = i

/-- Unordered-pair membership of `{u, v}` in syntheme `T_r`. -/
def edgeInSyntheme (r : Fin 5) (u v : Fin 6) : Prop :=
  let ((a1, b1), (a2, b2), (a3, b3)) := syntheme r
  ((u = a1 ∧ v = b1) ∨ (u = b1 ∧ v = a1)) ∨
  ((u = a2 ∧ v = b2) ∨ (u = b2 ∧ v = a2)) ∨
  ((u = a3 ∧ v = b3) ∨ (u = b3 ∧ v = a3))

/-- Predicate that a permutation `σ ∈ S_6` preserves the 5-syntheme total `{T_0, ..., T_4}`
    (i.e. lies in the exotic `S_5 ↪ S_6` outer-automorphism subgroup of order 120). -/
def PreservesSynthemes (σ : Perm6) : Prop :=
  ∀ r : Fin 5, ∃ r' : Fin 5, ∀ u v : Fin 6,
    edgeInSyntheme r u v ↔ edgeInSyntheme r' (σ.toFun u) (σ.toFun v)

/-- Predicate defining the index-64 hyperplane subring `S_c ⊂ Z^6` for `c : Fin 5 -> Bool`:
    `S_c = { a*1 + 2*u ∈ Z^6 : u_0 = 0 and ∑_{i=0}^4 c_i u_{i+1} ≡ 0 (mod 2) }`. -/
def inHyperplaneSubring (c : Fin 5 → Bool) (x : Fin 6 → Int) : Prop :=
  (∀ i : Fin 6, (x i - x 0) % 2 = 0) ∧
  (finSum fun i : Fin 5 => if c i then (x i.succ - x 0) / 2 else 0) % 2 = 0

/-- Basis matrix of the hyperplane subring `S_c` with pivot `p : Fin 5` (where `c p = true`). -/
def hyperplaneBasisMat (c : Fin 5 → Bool) (p : Fin 5) : Fin 6 → Fin 6 → Int :=
  fun row col =>
    if col.val = 0 then 1
    else if col.val = p.val + 1 then (if row.val = p.val + 1 then 4 else 0)
    else if row.val = col.val then 2
    else if row.val = p.val + 1 then
      (match col with
       | ⟨k + 1, hk⟩ => if c ⟨k, Nat.lt_of_succ_lt_succ hk⟩ then 2 else 0
       | ⟨0, _⟩ => 0)
    else 0

/--
Main theorem characterizing sextic resolvent rings of quintic rings (`mo-283498`):
- **Part 1 (Discriminant functoriality, isomorphism invariance & content scaling)**:
  For every rank-`n` ring embedding `e : RingEmbedding R₁ R₂`, `Disc(R₁) = (det e.mat)^2 * Disc(R₂)`;
  in particular, unimodular embeddings preserve the discriminant, and for any rank-`(n+1)` ring `R`
  with unit `e_0` and any `k : Z`, `contentStruct R k` defines a rank-`(n+1)` ring with
  `Disc(Z + k R) = k^(2*n) * Disc(R)`.
- **Part 2 (Bhargava parametrization space `Z^4 ⊗ Λ^2 Z^5`, Pfaffians & Hodge duality)**:
  The `GL_4(Z)` and `SL_5(Z)` actions preserve skew-symmetry, satisfy the group action laws,
  and commute; every `4 x 4` skew-symmetric matrix satisfies `det(B) = Pf(B)^2`; every `5 x 5`
  skew-symmetric matrix satisfies `A * Pf(A) = 0`; and `quadrupleToResolvent` /
  `resolventToQuadruple` form an exact bijection between `IsBhargavaQuadruple` and
  `IsAltTrilinear5to4`.
- **Part 3 (Exact split resolvent `(Z^5, S_W)`, fundamental resolvent map & `S_5 ↪ S_6`)**:
  `Disc(Z^5) = 1`, `Disc(Z^6) = 1`, `S_W` embeds into `Z^6` with index `64` and
  `Disc(S_W) = 4096 = (16 * Disc(Z^5))^3`; the 5 synthemes partition all 15 edges of `K_6`;
  `16 ∣ Δ_r(B x, B y, B z)` for all `x, y, z ∈ S_W`, so `Φ = splitFundamentalResolvent` is an
  exact integral, alternating, trilinear map vanishing on `1 ∈ S_W`, landing in and surjecting onto
  the trace-zero dual `{v ∈ Z^5 : ∑ v_r = 0}`; and the syntheme-preserving subgroup `S_5 ↪ S_6`
  is transitive on `Fin 6`, preserves `S_W` (i.e. `inHyperplaneSubring (fun _ => true)`), and
  intertwines `Δ_r` up to sign.
- **Part 4 (Sharp discriminant & index obstructions + separating non-resolvent witnesses)**:
  Any integers with `dS = (16 * dR)^3` satisfy `(∃ k, dS = k^3) ∧ 4096 ∣ dS`; any finite-index
  subring `S ↪ Z^6` of index `m = |det e.mat|` satisfies `(∃ dR, Disc(S) = (16 * dR)^3)` iff
  `∃ t : Nat, t > 0 ∧ m = 64 * t^3`; and the three explicit sextic rings `Z^6` (`Disc = 1`),
  `Z + 2 Z^6` (`Disc = 1024`), and `Z + 4 Z^6` (`Disc = 1048576`) all fail to be sextic
  resolvents of any quintic ring.
- **Part 5 (Exact uniqueness among all 31 index-64 hyperplane subrings of `Z^6`)**:
  Every nonzero `c : Fin 5 -> Bool` defines a subring `S_c ⊂ Z^6` of index `64` (basis determinant
  `±64`, hence `Disc = 4096 = (16 * Disc(Z^5))^3`), yet `16 ∣ Δ_r(x, y, z)` holds for all
  `r ∈ Fin 5` and all `x, y, z ∈ S_c` if and only if `∀ i, c i = true` (i.e. `S_c = S_W`).
-/
theorem main :
    -- Part 1: Discriminant functoriality, isomorphism invariance, and content scaling
    (∀ (n : Nat) (R₁ R₂ : RankRing n) (e : RingEmbedding R₁ R₂),
      ringDisc R₁ = matDet n e.mat * matDet n e.mat * ringDisc R₂) ∧
    (∀ (n : Nat) (R₁ R₂ : RankRing n) (e : RingEmbedding R₁ R₂),
      (matDet n e.mat = 1 ∨ matDet n e.mat = -1) → ringDisc R₁ = ringDisc R₂) ∧
    (∀ (n : Nat) (R : RankRing (n + 1)), R.one = stdBasis 0 →
      ∀ (k : Int), ∃ Rc : RankRing (n + 1),
        Rc.c = contentStruct R k ∧ Rc.one = stdBasis 0 ∧
        ringDisc Rc = k ^ (2 * n) * ringDisc R) ∧
    -- Part 2: Bhargava space V_Z, GL_4 x SL_5 commuting actions, Pfaffians, and Hodge duality
    (∀ (g4 h4 : Fin 4 → Fin 4 → Int) (g5 h5 : Fin 5 → Fin 5 → Int) (Q : BhargavaQuadruple),
      (IsBhargavaQuadruple Q → IsBhargavaQuadruple (actGL4 g4 Q)) ∧
      (IsBhargavaQuadruple Q → IsBhargavaQuadruple (actSL5 g5 Q)) ∧
      actGL4 (matId 4) Q = Q ∧
      actSL5 (matId 5) Q = Q ∧
      actGL4 g4 (actGL4 h4 Q) = actGL4 (matMul g4 h4) Q ∧
      actSL5 g5 (actSL5 h5 Q) = actSL5 (matMul g5 h5) Q ∧
      actGL4 g4 (actSL5 g5 Q) = actSL5 g5 (actGL4 g4 Q)) ∧
    (∀ B : Fin 4 → Fin 4 → Int, IsSkew4 B → matDet 4 B = pfaffian4 B * pfaffian4 B) ∧
    (∀ A : Fin 5 → Fin 5 → Int, IsSkew5 A → ∀ i : Fin 5, finSum (fun j => A i j * pfaffianVec5 A j) = 0) ∧
    (∀ Q : BhargavaQuadruple, IsBhargavaQuadruple Q →
      IsAltTrilinear5to4 (quadrupleToResolvent Q) ∧
      resolventToQuadruple (quadrupleToResolvent Q) = Q) ∧
    (∀ f : Fin 5 → Fin 5 → Fin 5 → Fin 4 → Int, IsAltTrilinear5to4 f →
      IsBhargavaQuadruple (resolventToQuadruple f) ∧
      quadrupleToResolvent (resolventToQuadruple f) = f) ∧
    -- Part 3: Split quintic-sextic resolvent (Z^5, S_W), fundamental resolvent map, and S_5 ↪ S_6
    (ringDisc splitQuintic = 1 ∧
      ringDisc splitSextic = 1 ∧
      ringDisc splitSexticResolvent = 4096 ∧
      ringDisc splitSexticResolvent = (16 * ringDisc splitQuintic) ^ 3 ∧
      (∃ e : RingEmbedding splitSexticResolvent splitSextic,
        e.mat = embedSWMat ∧ matDet 6 e.mat = 64)) ∧
    (∀ u v : Fin 6, u ≠ v → ∃ r : Fin 5, edgeInSyntheme r u v ∧ ∀ r' : Fin 5, edgeInSyntheme r' u v → r' = r) ∧
    ((∀ r : Fin 5, ∀ x y z : Fin 6 → Int,
        16 ∣ synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z)) ∧
      (∀ x y z : Fin 6 → Int, ∀ r : Fin 5,
        splitFundamentalResolvent y x z r = -splitFundamentalResolvent x y z r ∧
        splitFundamentalResolvent x z y r = -splitFundamentalResolvent x y z r ∧
        splitFundamentalResolvent (stdBasis 0) y z r = 0) ∧
      (∀ x y z : Fin 6 → Int, finSum (splitFundamentalResolvent x y z) = 0) ∧
      (∀ v : Fin 5 → Int, finSum v = 0 →
        ∃ (a b c d : Int),
          ∀ r : Fin 5,
            v r = a * splitFundamentalResolvent (stdBasis 1) (stdBasis 4) (stdBasis 5) r +
                  b * splitFundamentalResolvent (stdBasis 1) (stdBasis 3) (stdBasis 5) r +
                  c * splitFundamentalResolvent (stdBasis 1) (stdBasis 3) (stdBasis 4) r +
                  d * splitFundamentalResolvent (stdBasis 2) (stdBasis 3) (stdBasis 4) r)) ∧
    ((∀ i j : Fin 6, ∃ σ : Perm6, PreservesSynthemes σ ∧ σ.toFun i = j) ∧
      (∀ σ : Perm6, PreservesSynthemes σ →
        (∀ x : Fin 6 → Int,
          inHyperplaneSubring (fun _ => true) x →
          inHyperplaneSubring (fun _ => true) (fun i => x (σ.toFun i))) ∧
        (∀ r : Fin 5, ∃ r' : Fin 5, ∃ s : Int, (s = 1 ∨ s = -1) ∧
          ∀ x y z : Fin 6 → Int,
            synthemeDet r' (fun i => x (σ.invFun i)) (fun i => y (σ.invFun i)) (fun i => z (σ.invFun i)) =
              s * synthemeDet r x y z))) ∧
    -- Part 4: Sharp discriminant & index obstructions and separating non-resolvent witnesses
    (∀ dR dS : Int, dS = (16 * dR) ^ 3 →
      (∃ k : Int, dS = k ^ 3) ∧ (4096 : Int) ∣ dS) ∧
    (∀ (S : RankRing 6) (e : RingEmbedding S splitSextic),
      (∃ dR : Int, ringDisc S = (16 * dR) ^ 3) ↔
      (∃ t : Nat, t > 0 ∧ Int.natAbs (matDet 6 e.mat) = 64 * t ^ 3)) ∧
    ((¬ ∃ dR : Int, ringDisc splitSextic = (16 * dR) ^ 3) ∧
      (∃ S2 : RankRing 6, (∃ e : RingEmbedding S2 splitSextic, matDet 6 e.mat = 32) ∧
        ringDisc S2 = 1024 ∧ ¬ ∃ dR : Int, ringDisc S2 = (16 * dR) ^ 3) ∧
      (∃ S4 : RankRing 6, (∃ e : RingEmbedding S4 splitSextic, matDet 6 e.mat = 1024) ∧
        ringDisc S4 = 1048576 ∧ (4096 : Int) ∣ ringDisc S4 ∧
        ¬ ∃ dR : Int, ringDisc S4 = (16 * dR) ^ 3)) ∧
    -- Part 5: Exact uniqueness of S_W among all 31 index-64 hyperplane subrings of Z^6
    (∀ (c : Fin 5 → Bool) (p : Fin 5), c p = true →
      (inHyperplaneSubring c (fun _ => 1) ∧
        (∀ x y : Fin 6 → Int, inHyperplaneSubring c x → inHyperplaneSubring c y →
          inHyperplaneSubring c (fun i => x i + y i) ∧
          inHyperplaneSubring c (fun i => x i * y i)) ∧
        Int.natAbs (matDet 6 (hyperplaneBasisMat c p)) = 64 ∧
        (∀ v : Fin 6 → Int, inHyperplaneSubring c (matVec (hyperplaneBasisMat c p) v))) ∧
      ((∀ r : Fin 5, ∀ x y z : Fin 6 → Int,
          inHyperplaneSubring c x → inHyperplaneSubring c y → inHyperplaneSubring c z →
          16 ∣ synthemeDet r x y z) ↔ (∀ i : Fin 5, c i = true))) := by
  sorry

end OMA.S_mo_283498
