import Mathlib.Algebra.Field.Defs

/-!
# Representation Type of Tensor Product Algebras `A ⊗_K K[x]/(x^r)` (MO 260427)

Let `A = KQ/I` be a finite-dimensional bound quiver algebra whose underlying quiver `Q` is a
linearly oriented Dynkin quiver of type `A_n` (`0 → 1 → ⋯ → n - 1`). Such a linear Nakayama
algebra is uniquely determined by its Kupisch series `c = [c_0, c_1, ..., c_{n-1}]`, where `c_i`
is the dimension of the indecomposable projective module at vertex `i` (`c_{n-1} = 1` and
`2 ≤ c_i ≤ c_{i+1} + 1` for `i + 1 < n`). Let `B = K[x]/(x^r)` (`r ≥ 1`), and consider the tensor
product algebra `C = A ⊗_K B`.

We formalize finite-dimensional `C`-modules directly as tuples of `K`-vector spaces `K^{d_i}` with
commuting linear operators `X_i` (`X_i^r = 0`) and `F_i : K^{d_i} → K^{d_{i+1}}`
(`F_i X_i = X_{i+1} F_i`) satisfying all Kupisch zero-path relations `F_{i+c_i-1} ⋯ F_i = 0`,
together with morphisms, isomorphisms, direct sums, short exact sequences, indecomposability, and
representation-finiteness. Our main theorem establishes:
1. Functorial monotonicity of representation-finiteness under Kupisch quotients, `r`-quotients,
   and contiguous interval truncations.
2. Complete classification and Auslander–Reiten mesh exact sequences for `r = 1` (arbitrary linear
   Nakayama algebra `A_c`: exactly `c.sum` indecomposables, the interval modules `M[i, j]`).
3. Complete classification and Auslander–Reiten mesh exact sequences for `n = 1` (`K[x]/(x^r)`:
   exactly `r` indecomposables, the nilpotent Jordan blocks `J_k`).
4. Complete classification for the non-trivial tensor product `K A_2 ⊗_K K[x]/(x^2)` (`c = [2, 1]`,
   `r = 2`): representation-finite over every field `K`, with exactly 9 pairwise non-isomorphic
   indecomposable modules.
5. Sharp representation-infiniteness over every infinite field `K`:
   - `¬ IsRepFinite K c r` whenever `r ≥ 3` and some `c_i ≥ 3` (via an explicit 8-dimensional
     1-parameter family of indecomposable modules);
   - `¬ IsRepFinite K c r` whenever `r ≥ 2` and some 5-vertex subinterval has `c_a ≥ 4` and
     `c_{a+1} ≥ 4` (via an explicit 12-dimensional 1-parameter family of indecomposable modules).
-/

namespace OMA.S_mo_260427

/-- Finite sum over `Fin n` in an additive monoid. -/
def finSum {K : Type} [Zero K] [Add K] : (n : ℕ) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Zero `m × n` matrix over `K`. -/
def matZero {K : Type} [Zero K] (m n : ℕ) : Fin m → Fin n → K :=
  fun _ _ => 0

/-- Identity `n × n` matrix over `K`. -/
def matId {K : Type} [Zero K] [One K] (n : ℕ) : Fin n → Fin n → K :=
  fun i j => if i = j then 1 else 0

/-- Matrix multiplication of an `m × k` matrix and a `k × n` matrix over `K`. -/
def matMul {K : Type} [Semiring K] {m k n : ℕ}
    (A : Fin m → Fin k → K) (B : Fin k → Fin n → K) : Fin m → Fin n → K :=
  fun i j => finSum k (fun t => A i t * B t j)

/-- Matrix-vector multiplication over `K`. -/
def matVec {K : Type} [Semiring K] {m n : ℕ}
    (A : Fin m → Fin n → K) (v : Fin n → K) : Fin m → K :=
  fun i => finSum n (fun j => A i j * v j)

/-- Natural-number power of a square `n × n` matrix over `K`. -/
def matPow {K : Type} [Semiring K] {n : ℕ} (A : Fin n → Fin n → K) : ℕ → (Fin n → Fin n → K)
  | 0 => matId n
  | k + 1 => matMul A (matPow A k)

/-- A valid Kupisch series `[c_0, ..., c_{n-1}]` for a linearly oriented quiver `A_n`
(`0 → 1 → ⋯ → n - 1`): `n ≥ 1`, `c_{n-1} = 1`, and `2 ≤ c_i ≤ c_{i+1} + 1` for `i + 1 < n`. -/
def IsLinearKupisch (c : List ℕ) : Prop :=
  0 < c.length ∧
  (∀ (h : 0 < c.length), c[c.length - 1]'(Nat.sub_lt h Nat.zero_lt_one) = 1) ∧
  (∀ (i : ℕ) (h : i + 1 < c.length),
    2 ≤ c[i]'(Nat.lt_of_succ_lt h) ∧ c[i]'(Nat.lt_of_succ_lt h) ≤ c[i + 1]'h + 1)

/-- Contiguous interval truncation of a Kupisch series `c` to the `m` vertices
`a, a + 1, ..., a + m - 1`, capping each projective dimension at the remaining interval length. -/
def truncKupisch (c : List ℕ) (a m : ℕ) : List ℕ :=
  List.ofFn (fun k : Fin m => min (c.getD (a + k.val) 1) (m - k.val))

/-- Composition of `len` consecutive quiver arrows `F_{i + len - 1} ∘ ⋯ ∘ F_i` starting at
vertex `i` and ending at vertex `i + len`. -/
def pathComp {K : Type} [Semiring K] {n : ℕ} {dim : Fin n → ℕ}
    (opF : (i : ℕ) → (h : i + 1 < n) → Fin (dim ⟨i + 1, h⟩) → Fin (dim ⟨i, Nat.lt_of_succ_lt h⟩) → K) :
    (i len : ℕ) → (hEnd : i + len < n) →
    Fin (dim ⟨i + len, hEnd⟩) → Fin (dim ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i len) hEnd⟩) → K
  | i, 0, hEnd => matId (dim ⟨i, hEnd⟩)
  | i, len + 1, hEnd =>
      matMul
        (opF (i + len) (by omega))
        (pathComp opF i len (by omega))

/-- A finite-dimensional representation (left module) of the tensor product algebra
`C(c, r) = (K A_n / I_c) ⊗_K K[x]/(x^r)` over a field `K`. -/
structure Rep (K : Type) [Field K] (c : List ℕ) (r : ℕ) where
  dim : Fin c.length → ℕ
  opX : (i : Fin c.length) → Fin (dim i) → Fin (dim i) → K
  opF : (i : ℕ) → (h : i + 1 < c.length) →
    Fin (dim ⟨i + 1, h⟩) → Fin (dim ⟨i, Nat.lt_of_succ_lt h⟩) → K
  nilpX : ∀ i : Fin c.length, matPow (opX i) r = matZero (dim i) (dim i)
  comm : ∀ (i : ℕ) (h : i + 1 < c.length),
    matMul (opF i h) (opX ⟨i, Nat.lt_of_succ_lt h⟩) =
      matMul (opX ⟨i + 1, h⟩) (opF i h)
  kupischRel : ∀ (i : ℕ) (hi : i < c.length) (hEnd : i + c[i]'hi < c.length),
    pathComp opF i (c[i]'hi) hEnd = matZero (dim ⟨i + c[i]'hi, hEnd⟩) (dim ⟨i, hi⟩)

/-- A homomorphism of `C(c, r)`-representations. -/
structure RepHom {K : Type} [Field K] {c : List ℕ} {r : ℕ} (M N : Rep K c r) where
  map : (i : Fin c.length) → Fin (N.dim i) → Fin (M.dim i) → K
  commX : ∀ i : Fin c.length, matMul (map i) (M.opX i) = matMul (N.opX i) (map i)
  commF : ∀ (i : ℕ) (h : i + 1 < c.length),
    matMul (map ⟨i + 1, h⟩) (M.opF i h) = matMul (N.opF i h) (map ⟨i, Nat.lt_of_succ_lt h⟩)

/-- An isomorphism of `C(c, r)`-representations. -/
structure RepIso {K : Type} [Field K] {c : List ℕ} {r : ℕ} (M N : Rep K c r) where
  toHom : RepHom M N
  invHom : RepHom N M
  left_inv : ∀ i : Fin c.length, matMul (invHom.map i) (toHom.map i) = matId (M.dim i)
  right_inv : ∀ i : Fin c.length, matMul (toHom.map i) (invHom.map i) = matId (N.dim i)

/-- Total `K`-vector-space dimension of a `C(c, r)`-representation. -/
def Rep.totalDim {K : Type} [Field K] {c : List ℕ} {r : ℕ} (M : Rep K c r) : ℕ :=
  finSum c.length M.dim

/-- Block-diagonal direct sum of two matrices. -/
def matBlockDiag {K : Type} [Zero K] {m₁ n₁ m₂ n₂ : ℕ}
    (A : Fin m₁ → Fin n₁ → K) (B : Fin m₂ → Fin n₂ → K) :
    Fin (m₁ + m₂) → Fin (n₁ + n₂) → K :=
  fun i j =>
    if hi : i.val < m₁ then
      if hj : j.val < n₁ then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < n₁ then 0
      else B ⟨i.val - m₁, by omega⟩ ⟨j.val - n₁, by omega⟩

/-- Direct sum of two `C(c, r)`-representations (stated as a predicate on `S` so the statement
file stays free of proof terms while defining block-diagonal direct sums canonically). -/
def IsDirectSum {K : Type} [Field K] {c : List ℕ} {r : ℕ} (M N S : Rep K c r) : Prop :=
  ∃ hdim : ∀ i : Fin c.length, S.dim i = M.dim i + N.dim i,
    (∀ i : Fin c.length,
      (hdim i ▸ S.opX i : Fin (M.dim i + N.dim i) → Fin (M.dim i + N.dim i) → K) =
        matBlockDiag (M.opX i) (N.opX i)) ∧
    (∀ (i : ℕ) (h : i + 1 < c.length),
      ∀ (a : Fin (S.dim ⟨i + 1, h⟩)) (b : Fin (S.dim ⟨i, Nat.lt_of_succ_lt h⟩)),
        S.opF i h a b =
          matBlockDiag (M.opF i h) (N.opF i h)
            ⟨a.val, (hdim ⟨i + 1, h⟩) ▸ a.isLt⟩
            ⟨b.val, (hdim ⟨i, Nat.lt_of_succ_lt h⟩) ▸ b.isLt⟩)

/-- A representation `M` is indecomposable if it is nonzero and cannot be written as a direct sum
of two nonzero representations. -/
def IsIndecomposable {K : Type} [Field K] {c : List ℕ} {r : ℕ} (M : Rep K c r) : Prop :=
  0 < M.totalDim ∧
  ∀ M₁ M₂ S : Rep K c r, IsDirectSum M₁ M₂ S → Nonempty (RepIso M S) →
    M₁.totalDim = 0 ∨ M₂.totalDim = 0

/-- Exactness of a short exact sequence `0 → M → N → P → 0` of `C(c, r)`-representations. -/
def IsShortExact {K : Type} [Field K] {c : List ℕ} {r : ℕ} {M N P : Rep K c r}
    (f : RepHom M N) (g : RepHom N P) : Prop :=
  (∀ (i : Fin c.length) (x : Fin (M.dim i) → K),
    matVec (f.map i) x = (fun _ => 0) → x = (fun _ => 0)) ∧
  (∀ (i : Fin c.length) (z : Fin (P.dim i) → K),
    ∃ y : Fin (N.dim i) → K, matVec (g.map i) y = z) ∧
  (∀ (i : Fin c.length) (y : Fin (N.dim i) → K),
    matVec (g.map i) y = (fun _ => 0) ↔ ∃ x : Fin (M.dim i) → K, matVec (f.map i) x = y)

/-- The tensor product algebra `C(c, r) = (K A_n / I_c) ⊗_K K[x]/(x^r)` is representation-finite
over `K` if there are only finitely many isomorphism classes of finite-dimensional indecomposable
representations. -/
def IsRepFinite (K : Type) [Field K] (c : List ℕ) (r : ℕ) : Prop :=
  ∃ L : List (Rep K c r), ∀ M : Rep K c r, IsIndecomposable M →
    ∃ N ∈ L, Nonempty (RepIso M N)

/-- Predicate characterizing the interval module `M[i, j]` of a linear Nakayama algebra
(`r = 1`): 1-dimensional on vertices `i ≤ t ≤ j` with identity maps between consecutive vertices
in `[i, j]`, and 0 elsewhere. -/
def IsIntervalRep {K : Type} [Field K] {c : List ℕ} (i j : ℕ) (M : Rep K c 1) : Prop :=
  (∀ t : Fin c.length, M.dim t = if i ≤ t.val ∧ t.val ≤ j then 1 else 0) ∧
  (∀ (t : ℕ) (h : t + 1 < c.length)
    (a : Fin (M.dim ⟨t + 1, h⟩)) (b : Fin (M.dim ⟨t, Nat.lt_of_succ_lt h⟩)),
    M.opF t h a b = 1)

/-- Predicate characterizing the `k × k` nilpotent Jordan block `J_k` over `K[x]/(x^r)`
(`c = [1]`). -/
def IsJordanRep {K : Type} [Field K] {r : ℕ} (k : ℕ) (M : Rep K [1] r) : Prop :=
  M.dim ⟨0, Nat.zero_lt_one⟩ = k ∧
  ∀ (a b : Fin (M.dim ⟨0, Nat.zero_lt_one⟩)),
    M.opX ⟨0, Nat.zero_lt_one⟩ a b = if a.val = b.val + 1 then 1 else 0

/-- Main theorem for MO 260427 (*Representation type of certain tensor product algebras*):
for every field `K`, the representation type and Auslander–Reiten structure of
`C(c, r) = (K A_n / I_c) ⊗_K K[x]/(x^r)` satisfy the five sharp laws below. -/
theorem main :
    (∀ (K : Type) [Field K] (c c' : List ℕ) (r r' : ℕ) (hlen : c'.length = c.length),
      (∀ (i : ℕ) (hi : i < c.length), c'[i]'(by omega) ≤ c[i]'hi) →
      1 ≤ r' → r' ≤ r →
      IsRepFinite K c r → IsRepFinite K c' r') ∧
    (∀ (K : Type) [Field K] (c : List ℕ) (r a m : ℕ),
      IsLinearKupisch c → 1 ≤ m → a + m ≤ c.length →
      IsRepFinite K c r → IsRepFinite K (truncKupisch c a m) r) ∧
    (∀ (K : Type) [Field K] (c : List ℕ),
      IsLinearKupisch c →
      IsRepFinite K c 1 ∧
      (∀ (i j : ℕ) (hi : i < c.length), i ≤ j → j < c.length → j - i < c[i]'hi →
        ∃ M : Rep K c 1, IsIntervalRep i j M ∧ IsIndecomposable M) ∧
      (∀ M : Rep K c 1, IsIndecomposable M →
        ∃ (i j : ℕ) (hi : i < c.length) (N : Rep K c 1),
          i ≤ j ∧ j < c.length ∧ j - i < c[i]'hi ∧
          IsIntervalRep i j N ∧ Nonempty (RepIso M N)) ∧
      (∀ (i₁ j₁ i₂ j₂ : ℕ) (M₁ M₂ : Rep K c 1),
        i₁ ≤ j₁ → j₁ < c.length → i₂ ≤ j₂ → j₂ < c.length →
        IsIntervalRep i₁ j₁ M₁ → IsIntervalRep i₂ j₂ M₂ →
        Nonempty (RepIso M₁ M₂) → i₁ = i₂ ∧ j₁ = j₂) ∧
      (∀ (i j : ℕ) (hi : i < c.length) (hj : j + 1 < c.length),
        i ≤ j → j + 1 - i < c[i]'hi →
        ∃ (A B₁ B₂ B C : Rep K c 1) (f : RepHom A B) (g : RepHom B C),
          IsIntervalRep (i + 1) (j + 1) A ∧
          IsIntervalRep (i + 1) j B₁ ∧
          IsIntervalRep i (j + 1) B₂ ∧
          IsDirectSum B₁ B₂ B ∧
          IsIntervalRep i j C ∧
          IsShortExact f g)) ∧
    (∀ (K : Type) [Field K] (r : ℕ),
      1 ≤ r →
      IsRepFinite K [1] r ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ r →
        ∃ M : Rep K [1] r, IsJordanRep k M ∧ IsIndecomposable M) ∧
      (∀ M : Rep K [1] r, IsIndecomposable M →
        ∃ (k : ℕ) (N : Rep K [1] r),
          1 ≤ k ∧ k ≤ r ∧ IsJordanRep k N ∧ Nonempty (RepIso M N)) ∧
      (∀ (k₁ k₂ : ℕ) (M₁ M₂ : Rep K [1] r),
        IsJordanRep k₁ M₁ → IsJordanRep k₂ M₂ →
        Nonempty (RepIso M₁ M₂) → k₁ = k₂) ∧
      (∀ k : ℕ, 1 ≤ k → k < r →
        ∃ (A B₁ B₂ B C : Rep K [1] r) (f : RepHom A B) (g : RepHom B C),
          IsJordanRep k A ∧
          IsJordanRep (k - 1) B₁ ∧
          IsJordanRep (k + 1) B₂ ∧
          IsDirectSum B₁ B₂ B ∧
          IsJordanRep k C ∧
          IsShortExact f g)) ∧
    (∀ (K : Type) [Field K],
      IsRepFinite K [2, 1] 2 ∧
      ∃ L : List (Rep K [2, 1] 2),
        L.length = 9 ∧
        (∀ M ∈ L, IsIndecomposable M) ∧
        (∀ (i j : Fin L.length), Nonempty (RepIso L[i] L[j]) → i = j) ∧
        (∀ M : Rep K [2, 1] 2, IsIndecomposable M → ∃ N ∈ L, Nonempty (RepIso M N))) ∧
    (∀ (K : Type) [Field K],
      (∃ enum : ℕ → K, ∀ m n : ℕ, enum m = enum n → m = n) →
      (∀ (c : List ℕ) (r : ℕ),
        IsLinearKupisch c → 3 ≤ r →
        (∃ (a : ℕ) (ha : a < c.length), 3 ≤ c[a]'ha) →
        ¬ IsRepFinite K c r) ∧
      (∀ (c : List ℕ) (r : ℕ),
        IsLinearKupisch c → 2 ≤ r →
        (∃ (a : ℕ) (h5 : a + 5 ≤ c.length),
          4 ≤ c[a]'(by omega) ∧ 4 ≤ c[a + 1]'(by omega)) →
        ¬ IsRepFinite K c r)) := by
  sorry

end OMA.S_mo_260427
