import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Sort

/-!
# Power Operations on Kac Coordinates of Finite-Order Elements in Lie Groups (MO 350085)

Kac's theorem parameterizes conjugacy classes of finite-order elements in a compact connected
simple Lie group `G` via barycentric Kac coordinates `(a_0, a_1, ..., a_l)` in the fundamental
alcove `Δ = {a_i ≥ 0, ∑ m_i a_i = 1}` of the affine Weyl group `W_aff`, where `m_0 = 1` and
`(m_0, ..., m_l)` lies in the kernel of the affine Cartan matrix `C`.

We formalize the explicit description of the power operation `x ↦ x^k` (`k ∈ ℤ`) on Kac
coordinates in two parts:
1. **General crystallographic root datum (all affine types A–G)**:
   - The Kac marks lie in the kernel of the affine Cartan matrix `C` (`∑_i m_i C_{j,i} = 0`) and
     `C_{j,j} = 2`.
   - Every simple affine reflection `s_j` acts on Kac coordinates by `a_i ↦ a_i - C_{j,i} a_j`,
     is an involution, preserves `∑_i m_i a_i = 1`, and satisfies the exact energy-drop identity
     `‖s_j(x) - p‖² - ‖x - p‖² = (4 / (M · ‖α̃_j‖²)) · a_j(x)` with respect to the alcove
     barycenter `p`.
   - Consequently, for any finite-order element `x` (order dividing `d > 0`) and any `k ∈ ℤ`,
     greedy reflection of negative Kac coordinates terminates in finitely many steps, yielding a
     finite word `w` of simple affine reflections sending `k · x` into the fundamental alcove
     while preserving the denominator `d`.
2. **Closed-form power operation and alcove uniqueness for type `A_{n+1}` (`SU(n + 2)`, all `n`)**:
   - Define `reduceA n x` explicitly by sorting the fractional parts `fract(x_i) ∈ [0, 1)` and
     cyclically shifting by `r = -∑ ⌊x_i⌋`, and define `powerA n k x := reduceA n (k · x)`.
   - Prove that `reduceA n x` lies in the fundamental alcove and is `W_aff(A_{n+1})`-equivalent
     to `x`, that fundamental-alcove representatives are unique modulo `W_aff(A_{n+1})`, and that
     `powerA` satisfies the full power-operation laws (`powerA n 1 x = x`, `powerA n 0 x = 0`,
     `powerA n (m * k) x = powerA n m (powerA n k x)`, and `d`-periodicity for `d`-torsion).
-/

namespace OMA.S_mo_350085

/-- Symmetric bilinear form on `ℚ^r` defined by a Gram matrix `G`. -/
def bilinear {r : ℕ} (G : Fin r → Fin r → ℚ) (x y : Fin r → ℚ) : ℚ :=
  ∑ p : Fin r, ∑ q : Fin r, G p q * x p * y q

/-- A crystallographic root basis in `ℚ^rank` equipped with a positive-definite bilinear form,
    dual fundamental coweights, positive Kac marks, and the associated affine Cartan matrix. -/
structure AffineRootDatum where
  rank : ℕ
  gram : Fin rank → Fin rank → ℚ
  gram_symm : ∀ p q : Fin rank, gram p q = gram q p
  gram_pos : ∀ x : Fin rank → ℚ, x ≠ 0 → 0 < bilinear gram x x
  simpleRoot : Fin rank → (Fin rank → ℚ)
  simpleRoot_ne_zero : ∀ i : Fin rank, simpleRoot i ≠ 0
  fundCoweight : Fin rank → (Fin rank → ℚ)
  dual_pairing : ∀ i j : Fin rank,
    bilinear gram (fundCoweight i) (simpleRoot j) = if i = j then 1 else 0
  marks : Fin rank → ℕ
  marks_pos : ∀ i : Fin rank, 0 < marks i
  highestRoot_ne_zero : (fun p : Fin rank => ∑ i : Fin rank, (marks i : ℚ) * simpleRoot i p) ≠ 0
  cartan : Fin (rank + 1) → Fin (rank + 1) → ℤ
  cartan_spec : ∀ j i : Fin (rank + 1),
    let hr : Fin rank → ℚ := fun p => ∑ k : Fin rank, (marks k : ℚ) * simpleRoot k p
    let er : Fin (rank + 1) → (Fin rank → ℚ) := Fin.cases (fun p => -hr p) simpleRoot
    (cartan j i : ℚ) * bilinear gram (er j) (er j) = 2 * bilinear gram (er i) (er j)

/-- Highest root `θ = ∑ m_i α_i`. -/
def highestRoot (D : AffineRootDatum) : Fin D.rank → ℚ :=
  fun p => ∑ i : Fin D.rank, (D.marks i : ℚ) * D.simpleRoot i p

/-- Extended simple roots `α̃_0 = -θ`, `α̃_{i+1} = α_i`. -/
def extRoot (D : AffineRootDatum) : Fin (D.rank + 1) → (Fin D.rank → ℚ) :=
  Fin.cases (fun p => -highestRoot D p) D.simpleRoot

/-- Affine Kac marks `m_0 = 1`, `m_{i+1} = marks i`. -/
def kacMark (D : AffineRootDatum) : Fin (D.rank + 1) → ℕ :=
  Fin.cases 1 D.marks

/-- Barycentric Kac coordinates `a_0(x) = 1 - ⟨x, θ⟩`, `a_{i+1}(x) = ⟨x, α_i⟩`. -/
def kacCoord (D : AffineRootDatum) (x : Fin D.rank → ℚ) : Fin (D.rank + 1) → ℚ :=
  Fin.cases (1 - bilinear D.gram x (highestRoot D))
    (fun i => bilinear D.gram x (D.simpleRoot i))

/-- Fundamental alcove `Δ = {x : ∀ i, a_i(x) ≥ 0}`. -/
def inAlcove (D : AffineRootDatum) (x : Fin D.rank → ℚ) : Prop :=
  ∀ i : Fin (D.rank + 1), 0 ≤ kacCoord D x i

/-- Order dividing `d`: all Kac coordinates lie in `(1/d) ℤ`. -/
def hasOrderDiv (D : AffineRootDatum) (d : ℕ) (x : Fin D.rank → ℚ) : Prop :=
  ∀ i : Fin (D.rank + 1), ∃ z : ℤ, (d : ℚ) * kacCoord D x i = z

/-- Simple affine reflection `s_j` (`j = 0` reflects across `⟨x, θ⟩ = 1`;
    `j = k + 1` reflects across `⟨x, α_k⟩ = 0`). -/
def affineRefl (D : AffineRootDatum) (j : Fin (D.rank + 1)) (x : Fin D.rank → ℚ) :
    Fin D.rank → ℚ :=
  Fin.cases
    (fun p => x p + (2 * kacCoord D x 0 / bilinear D.gram (highestRoot D) (highestRoot D)) *
      highestRoot D p)
    (fun k p => x p - (2 * kacCoord D x k.succ / bilinear D.gram (D.simpleRoot k) (D.simpleRoot k)) *
      D.simpleRoot k p)
    j

/-- Action of a finite word of simple affine reflections. -/
def applyReflWord (D : AffineRootDatum) (w : List (Fin (D.rank + 1))) (x : Fin D.rank → ℚ) :
    Fin D.rank → ℚ :=
  w.foldl (fun acc j => affineRefl D j acc) x

/-- Explicit interior barycenter `p = (1 / M) ∑ ω_i^∨` of the fundamental alcove,
    where `M = 1 + ∑ m_i` and every Kac coordinate of `p` equals `1 / M`. -/
def alcoveBarycenter (D : AffineRootDatum) : Fin D.rank → ℚ :=
  let M : ℚ := ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ)
  fun p => (1 / M) * ∑ i : Fin D.rank, D.fundCoweight i p

/-- Zero-sum Cartan hyperplane `{x ∈ ℚ^{n+2} : ∑ x_i = 0}` for `SU(n + 2)` (type `A_{n+1}`). -/
def sumZero (n : ℕ) (x : Fin (n + 2) → ℚ) : Prop :=
  ∑ i : Fin (n + 2), x i = 0

/-- Fundamental alcove of `SU(n + 2)`: `∑ x_i = 0`, nondecreasing, and diameter `x_{n+1} - x_0 ≤ 1`. -/
def inAlcoveA (n : ℕ) (x : Fin (n + 2) → ℚ) : Prop :=
  sumZero n x ∧ (∀ i j : Fin (n + 2), i ≤ j → x i ≤ x j) ∧
    x ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ - x ⟨0, Nat.zero_lt_succ (n + 1)⟩ ≤ 1

/-- Affine Weyl group equivalence for `A_{n+1}`: permutation plus zero-sum integer translation. -/
def affWeylEquivA (n : ℕ) (x y : Fin (n + 2) → ℚ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin (n + 2))) (z : Fin (n + 2) → ℤ),
    (∑ i : Fin (n + 2), z i = 0) ∧ ∀ i : Fin (n + 2), y i = x (σ i) + (z i : ℚ)

/-- Explicit closed-form alcove reduction for `A_{n+1}`: sort the fractional parts
    `fract(x_i) ∈ [0, 1)` and shift the largest `r = -∑ ⌊x_i⌋` entries down by `1`. -/
def reduceA (n : ℕ) (x : Fin (n + 2) → ℚ) : Fin (n + 2) → ℚ :=
  let s : List ℚ := List.insertionSort (· ≤ ·) (List.ofFn (fun i : Fin (n + 2) => Int.fract (x i)))
  let r : ℕ := (-(∑ i : Fin (n + 2), Int.floor (x i))).toNat
  fun i =>
    if i.val < r then s.getD (n + 2 - r + i.val) 0 - 1
    else s.getD (i.val - r) 0

/-- Explicit closed-form `k`-th power operation on the fundamental alcove of `SU(n + 2)`. -/
def powerA (n : ℕ) (k : ℤ) (x : Fin (n + 2) → ℚ) : Fin (n + 2) → ℚ :=
  reduceA n (fun i => (k : ℚ) * x i)

/-- Main theorem (MO 350085): explicit Kac-coordinate power operation via affine reflection
    alcove reduction for general crystallographic root systems, together with the exact
    closed-form power operation, alcove uniqueness, and power laws for type `A_{n+1}`. -/
theorem main :
    (∀ D : AffineRootDatum,
      (∀ j : Fin (D.rank + 1), D.cartan j j = 2) ∧
      (∀ j : Fin (D.rank + 1), ∑ i : Fin (D.rank + 1), (kacMark D i : ℤ) * D.cartan j i = 0) ∧
      (∀ (j : Fin (D.rank + 1)) (x : Fin D.rank → ℚ) (i : Fin (D.rank + 1)),
        kacCoord D (affineRefl D j x) i = kacCoord D x i - (D.cartan j i : ℚ) * kacCoord D x j) ∧
      (∀ (j : Fin (D.rank + 1)) (x : Fin D.rank → ℚ),
        affineRefl D j (affineRefl D j x) = x) ∧
      (∀ x : Fin D.rank → ℚ, ∑ i : Fin (D.rank + 1), (kacMark D i : ℚ) * kacCoord D x i = 1) ∧
      (∀ (j : Fin (D.rank + 1)) (x : Fin D.rank → ℚ),
        bilinear D.gram (affineRefl D j x - alcoveBarycenter D)
            (affineRefl D j x - alcoveBarycenter D) -
          bilinear D.gram (x - alcoveBarycenter D) (x - alcoveBarycenter D) =
          (4 / (((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) *
            bilinear D.gram (extRoot D j) (extRoot D j))) * kacCoord D x j) ∧
      (∀ (d : ℕ), 0 < d → ∀ (x : Fin D.rank → ℚ), hasOrderDiv D d x → ∀ (k : ℤ),
        ∃ w : List (Fin (D.rank + 1)),
          inAlcove D (applyReflWord D w (fun p => (k : ℚ) * x p)) ∧
          hasOrderDiv D d (applyReflWord D w (fun p => (k : ℚ) * x p)))) ∧
    (∀ n : ℕ,
      (∀ x : Fin (n + 2) → ℚ, sumZero n x →
        inAlcoveA n (reduceA n x) ∧ affWeylEquivA n x (reduceA n x)) ∧
      (∀ x y : Fin (n + 2) → ℚ,
        inAlcoveA n x → inAlcoveA n y → affWeylEquivA n x y → x = y) ∧
      (∀ x : Fin (n + 2) → ℚ, inAlcoveA n x →
        (∀ k : ℤ, inAlcoveA n (powerA n k x) ∧
          affWeylEquivA n (fun i => (k : ℚ) * x i) (powerA n k x)) ∧
        powerA n 1 x = x ∧
        powerA n 0 x = 0 ∧
        (∀ m k : ℤ, powerA n (m * k) x = powerA n m (powerA n k x)) ∧
        (∀ d : ℕ, 0 < d → (∀ i : Fin (n + 2), ∃ z : ℤ, (d : ℚ) * x i = z) →
          (∀ k : ℤ, powerA n (k + (d : ℤ)) x = powerA n k x) ∧
          powerA n (d : ℤ) x = 0))) := by
  sorry

end OMA.S_mo_350085
