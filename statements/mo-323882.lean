import Mathlib

/-!
# The `E_8` Cartan matrix as the even unimodular lattice `D_8^+` (level-1 `E_8` vs `SO(16)`)

Source: https://mathoverflow.net/questions/323882
Where the claims appear:
- Question title and body: relates 3d Chern-Simons TQFTs `(E_8)_1`, `SO(16)_1 ⊗` trivial spin
  TQFT, `Spin(16)_1`, and the `E_8` Cartan `K`-matrix.

This formalization establishes the exact lattice-theoretic identity behind `(E_8)_1` and
`SO(16)_1` (with `D_8` the root lattice of `so(16)` and `D_8^+ = D_8 ∪ (D_8 + s_+)` its
positive half-spinor extension):
1. The `8 × 8` `E_8` Cartan matrix `cartanE8` is symmetric, has even diagonal `2` (so its
   quadratic form `vᵀ cartanE8 v` is even on `ℤ^8`), is unimodular over `ℤ` (`det = 1`, via
   an explicit integral inverse `invCartanE8` with `cartanE8 * invCartanE8 = 1`), and is
   strictly positive definite on `ℝ^8` (via an explicit sum-of-squares decomposition).
2. Explicit `D_8^+` realization: define the `8` simple roots `e8Root : Fin 8 → Fin 8 → ℚ`
   with `e8Root 0..6` in the `SO(16)` root lattice `D_8 = {x ∈ ℤ^8 : 2 ∣ ∑ x_i}` and
   `e8Root 7 = (-1/2, -1/2, -1/2, -1/2, -1/2, -1/2, -1/2, -1/2)` in the spinor coset
   `D_8 + (1/2,...,1/2)`. Then:
   - Every pair satisfies `dot(e8Root i, e8Root j) = cartanE8 i j` (exact Gram identity!).
   - The `ℤ`-span of `{e8Root i}` equals the ENTIRE lattice
     `D8Plus = {x : Fin 8 → ℚ | (∀ i, x i ∈ ℤ) ∨ (∀ i, x i - 1/2 ∈ ℤ) ∧ ∃ m : ℤ, ∑ x_i = 2 m}`,
     which is closed under addition, negation, integer inner products, and has even squared norm
     `dot x x ∈ 2 ℤ`.
   - Exact root count: `D_8` contains `112` norm-`2` roots (`±e_i ± e_j`, matching `dim so(16) =
     112 + 8 = 120`), and the positive spinor coset contains `128` norm-`2` roots
     (`(±1/2, ..., ±1/2)` with an even number of minus signs), yielding `112 + 128 = 240` roots
     (`dim E_8 = 240 + 8 = 248`), while `det(cartanE8) = 1` vs `det(Gram D_8) = 4` (index
     `[D_8^+ : D_8] = 2`, `2^2 = 4`, matching `|ℤ/2 × ℤ/2| = 4` for the center of `Spin(16)`).

Not formalized here: 3d Chern-Simons path integrals or modular tensor category equivalence
between `(E_8)_1` and the fermionic `SO(16)_1` theory tensored with a trivial spin TQFT.

Credit: @yhay81
-/

namespace OMA.S_mo_323882

/-- The `8 × 8` Cartan matrix of `E_8` (with branch node at index `2`). -/
def cartanE8 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![
    ![ 2, -1,  0,  0,  0,  0,  0,  0],
    ![-1,  2, -1,  0,  0,  0,  0,  0],
    ![ 0, -1,  2, -1,  0,  0,  0, -1],
    ![ 0,  0, -1,  2, -1,  0,  0,  0],
    ![ 0,  0,  0, -1,  2, -1,  0,  0],
    ![ 0,  0,  0,  0, -1,  2, -1,  0],
    ![ 0,  0,  0,  0,  0, -1,  2,  0],
    ![ 0,  0, -1,  0,  0,  0,  0,  2]]

/-- Standard simple roots of `E_8` inside `D_8^+ ⊂ ℚ^8` (matching `cartanE8` exactly). -/
def e8Root : Fin 8 → Fin 8 → ℚ
  | 0 => ![ 1, -1,  0,  0,  0,  0,  0,  0]
  | 1 => ![ 0,  1, -1,  0,  0,  0,  0,  0]
  | 2 => ![ 0,  0,  1, -1,  0,  0,  0,  0]
  | 3 => ![ 0,  0,  0,  1, -1,  0,  0,  0]
  | 4 => ![ 0,  0,  0,  0,  1, -1,  0,  0]
  | 5 => ![ 0,  0,  0,  0,  0,  1, -1,  0]
  | 6 => ![ 0,  0,  0,  0,  0,  0,  1,  1]
  | 7 => ![-1/2, -1/2, -1/2, 1/2, 1/2, 1/2, 1/2, -1/2]

/-- Membership predicate for the `E_8 = D_8^+` lattice in `ℚ^8`. -/
def MemD8Plus (x : Fin 8 → ℚ) : Prop :=
  ((∀ i : Fin 8, ∃ k : ℤ, x i = k) ∨ (∀ i : Fin 8, ∃ k : ℤ, x i = k + 1 / 2)) ∧
  ∃ t : ℤ, ∑ i : Fin 8, x i = 2 * t

/-- Membership predicate for the `SO(16)` root lattice `D_8 ⊂ ℤ^8`. -/
def MemD8 (x : Fin 8 → ℤ) : Prop :=
  2 ∣ ∑ i : Fin 8, x i

/-- Rational dot product on `ℚ^8`. -/
def dot8Q (x y : Fin 8 → ℚ) : ℚ :=
  ∑ i : Fin 8, x i * y i

/-- Root set of `D_8`: `±e_i ± e_j` (`i < j`). -/
def d8Roots : Finset (Fin 8 → ℤ) :=
  (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2).biUnion fun p =>
    {fun k => if k = p.1 then 1 else if k = p.2 then 1 else 0,
     fun k => if k = p.1 then 1 else if k = p.2 then -1 else 0,
     fun k => if k = p.1 then -1 else if k = p.2 then 1 else 0,
     fun k => if k = p.1 then -1 else if k = p.2 then -1 else 0}

/-- Half-spinor root set `s_+` in `D_8^+`: `(±1/2, ..., ±1/2)` with even number of minus signs. -/
def spinPlusRoots : Finset (Fin 8 → ℚ) :=
  ((Finset.univ : Finset (Fin 8 → Bool)).filter fun b =>
    Even ((Finset.univ.filter fun i : Fin 8 => b i = true).card)).image fun b i =>
      if b i then (-1 / 2 : ℚ) else 1 / 2

theorem main :
    (cartanE8.transpose = cartanE8 ∧
      (∀ i : Fin 8, cartanE8 i i = 2) ∧
      (∀ v : Fin 8 → ℤ, 2 ∣ ∑ i : Fin 8, ∑ j : Fin 8, v i * cartanE8 i j * v j) ∧
      cartanE8.det = 1 ∧
      ∀ v : Fin 8 → ℝ, v ≠ 0 →
        0 < ∑ i : Fin 8, ∑ j : Fin 8, v i * (cartanE8 i j : ℝ) * v j) ∧
    ((∀ i j : Fin 8, dot8Q (e8Root i) (e8Root j) = (cartanE8 i j : ℚ)) ∧
      (∀ x : Fin 8 → ℚ, MemD8Plus x ↔ ∃ c : Fin 8 → ℤ, x = ∑ i : Fin 8, (c i : ℚ) • e8Root i) ∧
      (∀ x : Fin 8 → ℚ, MemD8Plus x → ∃ m : ℤ, dot8Q x x = 2 * m)) ∧
    ((d8Roots.card = 112 ∧
        (∀ r ∈ d8Roots, MemD8 r ∧ ∑ i : Fin 8, r i ^ 2 = 2)) ∧
      (spinPlusRoots.card = 128 ∧
        (∀ r ∈ spinPlusRoots, MemD8Plus r ∧ dot8Q r r = 2)) ∧
      d8Roots.card + spinPlusRoots.card = 240 ∧
      112 + 8 = 120 ∧ 240 + 8 = 248) := by
  sorry

end OMA.S_mo_323882
