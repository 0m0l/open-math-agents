import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Algebra.Basic

/-!
# Binary Necklace Semigroups, Cyclic Nakayama Algebras, Frobenius Criterion, and Taft Algebras (mo-369835)

Given a binary necklace `c : ZMod n → Bool` with `n ≥ 2` points (white = `false`,
black = `true`), we associate a finite semigroup with zero `S(c)` and its contracted
semigroup algebra `K₀[S(c)]` over a field `K`:

- The Kupisch length at vertex `i` is `c_i = n` if `i` is white and `c_i = n + 1` if `i` is black.
- Nonzero elements of `S(c)` are paths `(i, d)` starting at `i ∈ ZMod n` of arrow-length
  `d < c_i` (where `d = 0` is the idempotent `e_i`, and `d ≥ 1` is the interval `[i, i + d]`
  containing `d + 1` points, including `[i, i]` of length `n + 1` when `i` is black).
- Multiplication concatenates compatible paths `(i, d₁) * (i + d₁, d₂) = (i, d₁ + d₂)`
  whenever `d₁ + d₂ < c_i`, and yields `0` otherwise.

We formalize and prove:
1. `S(c)` is an associative finite semigroup with zero of cardinality `1 + n² + #{i | c i = true}`.
2. `K₀[S(c)]` is a unital associative `K`-algebra with orthogonal idempotents `e_i` summing to `1`
   and Kupisch series `c_i = dim_K(e_i A)`.
3. Uniseriality (cyclic Nakayama property): for every `i`, the right ideals contained in `e_i A`
   form a chain of length `c_i + 1`.
4. Frobenius characterization: `K₀[S(c)]` admits a nondegenerate associative bilinear form
   `(x, y) ↦ λ(x * y)` if and only if the necklace `c` is monochromatic (all white or all black).
5. Taft algebra isomorphism: when all points are white and `u ∈ K` is a primitive `n`-th root
   of unity with `(n : K) ≠ 0`, `K₀[S(c)]` has generators `C, X` satisfying `C^n = 1`, `X^n = 0`,
   `X C = u C X`, such that `{C^a X^b | 0 ≤ a, b < n}` is a `K`-basis of `K₀[S(c)]`.
-/

namespace OMA.S_mo_369835

universe u

/-- Kupisch length at vertex `i`: `n` for a white point (`false`) and `n + 1` for a black point (`true`). -/
def kupischLen {n : ℕ} (c : ZMod n → Bool) (i : ZMod n) : ℕ :=
  if c i then n + 1 else n

/-- Nonzero basis elements of the binary necklace semigroup `S(c)`:
pairs `⟨i, d⟩` where `i ∈ ZMod n` is the starting vertex and `d < kupischLen c i` is the arrow-length. -/
abbrev NecklacePath {n : ℕ} (c : ZMod n → Bool) : Type :=
  Σ i : ZMod n, Fin (kupischLen c i)

/-- The binary necklace semigroup `S(c)` with adjoined zero element `none`. -/
abbrev NecklaceSemigroup {n : ℕ} (c : ZMod n → Bool) : Type :=
  Option (NecklacePath c)

/-- Multiplication in the binary necklace semigroup `S(c)`. -/
def semigroupMul {n : ℕ} {c : ZMod n → Bool} :
    NecklaceSemigroup c → NecklaceSemigroup c → NecklaceSemigroup c
  | some ⟨i, d₁⟩, some ⟨j, d₂⟩ =>
      if h : j = i + (d₁.val : ZMod n) ∧ d₁.val + d₂.val < kupischLen c i then
        some ⟨i, ⟨d₁.val + d₂.val, h.2⟩⟩
      else
        none
  | _, _ => none

/-- Underlying `K`-vector space of the contracted semigroup algebra `K₀[S(c)]`. -/
abbrev NecklaceAlg (K : Type u) {n : ℕ} (c : ZMod n → Bool) : Type u :=
  NecklacePath c → K

/-- Standard basis element corresponding to a nonzero semigroup element `p`. -/
def basisElem {K : Type u} [Field K] {n : ℕ} {c : ZMod n → Bool}
    (p : NecklacePath c) : NecklaceAlg K c :=
  fun q => if q = p then 1 else 0

/-- Primitive idempotent `e_i` at vertex `i ∈ ZMod n`. -/
def idem {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (i : ZMod n) : NecklaceAlg K c :=
  basisElem ⟨i, ⟨0, by unfold kupischLen; split_ifs <;> have := NeZero.pos n <;> omega⟩⟩

/-- Multiplication in the contracted semigroup algebra `K₀[S(c)]`. -/
def algMul {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (x y : NecklaceAlg K c) : NecklaceAlg K c :=
  fun p => ∑ q : NecklacePath c, ∑ r : NecklacePath c,
    if semigroupMul (some q) (some r) = some p then x q * y r else 0

/-- Right `K₀[S(c)]`-submodule (right ideal) predicate on `NecklaceAlg K c`. -/
def IsRightSubmodule {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (M : Set (NecklaceAlg K c)) : Prop :=
  (0 : NecklaceAlg K c) ∈ M ∧
  (∀ x y, x ∈ M → y ∈ M → x + y ∈ M) ∧
  (∀ (a : K) x, x ∈ M → a • x ∈ M) ∧
  (∀ x y, x ∈ M → algMul x y ∈ M)

/-- The canonical `r`-th radical filtration piece of the projective module `e_i A`:
functions supported on paths starting at `i` of arrow-length at least `r`. -/
def radicalPiece {K : Type u} [Field K] {n : ℕ} {c : ZMod n → Bool}
    (i : ZMod n) (r : ℕ) : Set (NecklaceAlg K c) :=
  { x | (∀ p : NecklacePath c, p.1 ≠ i → x p = 0) ∧
        (∀ d : Fin (kupischLen c i), d.val < r → x ⟨i, d⟩ = 0) }

/-- A `K`-linear functional `f` on `NecklaceAlg K c` is Frobenius if its associated
associative bilinear form `(x, y) ↦ f (algMul x y)` is nondegenerate on both sides. -/
def IsFrobeniusFunctional {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (f : NecklaceAlg K c →ₗ[K] K) : Prop :=
  (∀ x : NecklaceAlg K c, x ≠ 0 → ∃ y : NecklaceAlg K c, f (algMul x y) ≠ 0) ∧
  (∀ y : NecklaceAlg K c, y ≠ 0 → ∃ x : NecklaceAlg K c, f (algMul x y) ≠ 0)

theorem main :
    ∀ {K : Type u} [Field K] {n : ℕ} [NeZero n], 2 ≤ n →
    ∀ (c : ZMod n → Bool),
      ((∀ x y z : NecklaceSemigroup c,
          semigroupMul (semigroupMul x y) z = semigroupMul x (semigroupMul y z)) ∧
       (∀ x : NecklaceSemigroup c, semigroupMul none x = none ∧ semigroupMul x none = none) ∧
       Fintype.card (NecklaceSemigroup c) =
         1 + n * n + (Finset.univ.filter fun i : ZMod n => c i = true).card) ∧
      (∃ (A : Type u) (_ : Ring A) (_ : Algebra K A) (e : A ≃ₗ[K] NecklaceAlg K c),
        (∀ x y : A, e (x * y) = algMul (e x) (e y)) ∧
        (e 1 = ∑ i : ZMod n, idem i) ∧
        (∀ i j : ZMod n, algMul (idem (K := K) (c := c) i) (idem j) =
          if i = j then idem i else 0) ∧
        (∀ i : ZMod n, ∀ x : NecklaceAlg K c,
          algMul (idem i) x = x ↔ ∀ p : NecklacePath c, p.1 ≠ i → x p = 0) ∧
        ((∀ i : ZMod n, c i = false) →
          ∀ u : K, u ^ n = 1 → (∀ k : ℕ, 0 < k → k < n → u ^ k ≠ 1) → (n : K) ≠ 0 →
            ∃ C X : A,
              C ^ n = 1 ∧
              X ^ n = 0 ∧
              X * C = u • (C * X) ∧
              ∀ z : A, ∃! coeff : Fin n → Fin n → K,
                z = ∑ a : Fin n, ∑ b : Fin n, coeff a b • (C ^ a.val * X ^ b.val))) ∧
      (∀ (i : ZMod n) (M : Set (NecklaceAlg K c)),
        IsRightSubmodule M →
        (∀ x ∈ M, algMul (idem i) x = x) →
        ∃! r : Fin (kupischLen c i + 1), M = radicalPiece i r.val) ∧
      ((∃ f : NecklaceAlg K c →ₗ[K] K, IsFrobeniusFunctional f) ↔
        ((∀ i : ZMod n, c i = false) ∨ (∀ i : ZMod n, c i = true))) := by
  sorry

end OMA.S_mo_369835
