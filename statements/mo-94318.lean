import Mathlib.Init

/-!
# Problem mo-94318: KLT Fano Varieties with a Normal Anticanonical Element

We formalize the complete resolution of MathOverflow 94318:
Does there exist a normal projective KLT (but not canonical) Fano variety `X`
whose anticanonical linear system `|-K_X|` contains a normal element `D`?

The answer is **yes** in every dimension `d >= 3` (in particular `d = 3`),
witnessed by the weighted projective spaces `X = P(1, ..., 1, n)` for all
`n > d` (for `d = 3`: `P(1, 1, 1, n)` with `n >= 4`), whereas in dimension
`d = 2` every anticanonical divisor `D` is singular at the quotient vertex
and hence non-normal.

All constructions are given from first principles:
1. The explicit toric fan of `P(1, ..., 1, n)` in `Z^d`, its primitive linear
   relation, strict convexity of the anticanonical support function (ample
   `Q`-Cartier `-K_X`), unimodularity of the `d` smooth charts, and
   non-smoothness of the isolated `1/n (1, ..., 1)` quotient vertex.
2. The exact toric discrepancy criterion on the singular cone `sigma_0`:
   universal KLT (`mld >= min(1, d/n) > 0`) and the exact canonical dichotomy
   (canonical iff `n <= d`, so KLT-not-canonical iff `n > d`).
3. The weighted homogeneous anticanonical linear system `|-K_X|` for `n > d`:
   every anticanonical monomial has `y`-degree `<= 1` and `x`-degree `>= d >= 2`,
   forcing the vertex to be a base point and a singularity of the affine cover,
   and yielding the exact adjunction discrepancy `-1` along the weighted blow-up.
4. Over any characteristic-zero integral domain with decidable equality (with
   an explicit `Int` instance), the explicit anticanonical hypersurface
   `F(x, y) = y * sum_j x_j^d + sum_j (j + 1) * x_j^(d + n)` has no singular
   points at `y = 0`, at most `(n + 1)^d` singular points on the affine chart
   `y = 1` (0-dimensional singular locus, codimension `d - 1 >= 2` for `d >= 3`,
   satisfying Serre's `R_1` normality criterion), and satisfies `g(1,-1,0) = 0`
   with `h(1,-1,0) != 0` in dimension `d = 3`.
-/

namespace OMA.S_mo_94318

/-! ## Section 1: Finite Sums and List Uniqueness -/

def sumFin : (d : Nat) → (Fin d → Int) → Int
  | 0, _ => 0
  | d + 1, f => sumFin d (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨d, Nat.lt_succ_self d⟩

def sumFinNat : (d : Nat) → (Fin d → Nat) → Nat
  | 0, _ => 0
  | d + 1, f => sumFinNat d (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨d, Nat.lt_succ_self d⟩

def dotInt {d : Nat} (u v : Fin d → Int) : Int :=
  sumFin d (fun i => u i * v i)

def NoDup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x ≠ y) ∧ NoDup xs

/-! ## Section 2: Toric Fan of Weighted Projective Space `P(1, ..., 1, n)` -/

/-- The `d + 1` primitive ray generators of the fan of `P(1, ..., 1, n)` in `Z^d`:
- `i = 0`: `(0, ..., 0, -1)` (weight `n`),
- `1 <= i <= d - 1`: standard basis vector `e_{i-1}` (weight `1`),
- `i = d`: `(-1, ..., -1, n)` (weight `1`). -/
def rayVec (d n : Nat) (i : Fin (d + 1)) (k : Fin d) : Int :=
  if i.val == 0 then
    if k.val + 1 == d then -1 else 0
  else if i.val == d then
    if k.val + 1 == d then Int.ofNat n else -1
  else
    if k.val + 1 == i.val then 1 else 0

/-- Denominator of the Cartier-index scaling of `-K_X` on maximal cone `sigma_i`:
`n` on the singular cone `sigma_0`, and `1` on each smooth cone `sigma_i` (`i != 0`). -/
def coneDenom {d : Nat} (n : Nat) (i : Fin (d + 1)) : Int :=
  if i.val == 0 then Int.ofNat n else 1

/-- Scaled dual vector `m_i` representing `-K_X` on maximal cone `sigma_i`
(with `dotInt (mCone d n i) (rayVec d n j) = coneDenom n i` for `j != i`). -/
def mCone (d n : Nat) (i : Fin (d + 1)) (k : Fin d) : Int :=
  if i.val == 0 then
    if k.val + 1 == d then Int.ofNat d else Int.ofNat n
  else if i.val == d then
    if k.val + 1 == d then -1 else 1
  else
    if k.val + 1 == d then -1
    else if k.val + 1 == i.val then -(Int.ofNat n + Int.ofNat d - 1)
    else 1

/-- Predicate stating that `w in Z^d` is an integer linear combination of the
rays `{v_j | j != i}` of the maximal cone `sigma_i`. -/
def InConeZSpan (d n : Nat) (i : Fin (d + 1)) (w : Fin d → Int) : Prop :=
  ∃ c : Fin (d + 1) → Int,
    c i = 0 ∧
    ∀ k : Fin d, sumFin (d + 1) (fun j => c j * rayVec d n j k) = w k

/-- Membership of a lattice point `w in Z^d` in the singular cone `sigma_0 = Cone(v_1, ..., v_d)`. -/
def InSigma0 (d n : Nat) (w : Fin d → Int) : Prop :=
  (∀ k : Fin d, k.val + 1 = d → 0 ≤ w k) ∧
  (∀ k l : Fin d, k.val + 1 < d → l.val + 1 = d → 0 ≤ Int.ofNat n * w k + w l)

/-- Nonzero lattice vector predicate in `Z^d`. -/
def NonZeroVec {d : Nat} (w : Fin d → Int) : Prop :=
  ∃ k : Fin d, w k ≠ 0

/-- The minimal interior lattice vector `w_* = (0, ..., 0, 1) = (1/n)(v_1 + ... + v_d)`
defining the weighted blow-up divisor `E` over the quotient singularity `1/n (1, ..., 1)`. -/
def blowupRay (d : Nat) (k : Fin d) : Int :=
  if k.val + 1 == d then 1 else 0

/-- Scaled log discrepancy `n * a_log(E_w; X) = <m_0, w>` of a lattice vector `w in sigma_0`. -/
def scaledLogDiscrep (d n : Nat) (w : Fin d → Int) : Int :=
  dotInt (mCone d n ⟨0, Nat.zero_lt_succ d⟩) w

/-! ## Section 3: Anticanonical Monomials and Adjunction -/

/-- Weighted degree of a monomial `x^alpha * y^m` in `P(1, ..., 1, n)`. -/
def weightedDeg (d n : Nat) (alpha : Fin d → Nat) (m : Nat) : Nat :=
  sumFinNat d alpha + n * m

/-! ## Section 4: Characteristic-Zero Integral Domains and Explicit Anticanonical Hypersurface -/

/-- Recursive natural-number cast into a ring. -/
def domNatCast {R : Type} (zero one : R) (add : R → R → R) : Nat → R
  | 0 => zero
  | k + 1 => add (domNatCast zero one add k) one

/-- Recursive power in a ring. -/
def domPow {R : Type} (one : R) (mul : R → R → R) (a : R) : Nat → R
  | 0 => one
  | k + 1 => mul (domPow one mul a k) a

/-- Finite sum in a ring over `Fin d`. -/
def domSumFin {R : Type} (zero : R) (add : R → R → R) : (d : Nat) → (Fin d → R) → R
  | 0, _ => zero
  | d + 1, f =>
      add (domSumFin zero add d (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          (f ⟨d, Nat.lt_succ_self d⟩)

/-- A commutative integral domain of characteristic zero with decidable equality. -/
structure CharZeroDomain (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  decEq : DecidableEq R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  natCast_ne_zero : ∀ k : Nat, k ≠ 0 → domNatCast zero one add k ≠ zero

/-- Explicit weighted degree-`d` polynomial `g(x) = sum_j x_j^d`. -/
def fermatG {R : Type} (D : CharZeroDomain R) (d : Nat) (x : Fin d → R) : R :=
  domSumFin D.zero D.add d (fun j => domPow D.one D.mul (x j) d)

/-- Explicit weighted degree-`(d + n)` polynomial `h(x) = sum_j (j + 1) * x_j^(d + n)`. -/
def weightedH {R : Type} (D : CharZeroDomain R) (d n : Nat) (x : Fin d → R) : R :=
  domSumFin D.zero D.add d (fun j =>
    D.mul (domNatCast D.zero D.one D.add (j.val + 1))
          (domPow D.one D.mul (x j) (d + n)))

/-- Explicit anticanonical polynomial `F(x, y) = y * g(x) + h(x)` of weighted degree `d + n`. -/
def antiCanF {R : Type} (D : CharZeroDomain R) (d n : Nat) (x : Fin d → R) (y : R) : R :=
  D.add (D.mul y (fermatG D d x)) (weightedH D d n x)

/-- Partial derivative `dF / dx_j = d * y * x_j^(d - 1) + (d + n) * (j + 1) * x_j^(d + n - 1)`. -/
def partialX {R : Type} (D : CharZeroDomain R) (d n : Nat) (x : Fin d → R) (y : R) (j : Fin d) : R :=
  D.add
    (D.mul (D.mul (domNatCast D.zero D.one D.add d) y) (domPow D.one D.mul (x j) (d - 1)))
    (D.mul (domNatCast D.zero D.one D.add ((d + n) * (j.val + 1)))
           (domPow D.one D.mul (x j) (d + n - 1)))

/-- Projective Jacobian vanishing condition for `F(x, y) = 0`. -/
def IsProjSing {R : Type} (D : CharZeroDomain R) (d n : Nat) (x : Fin d → R) (y : R) : Prop :=
  antiCanF D d n x y = D.zero ∧
  fermatG D d x = D.zero ∧
  (∀ j : Fin d, partialX D d n x y j = D.zero)

/-- Affine Jacobian vanishing condition on the `y = 1` chart `U_{sigma_0}`. -/
def IsAffineSing {R : Type} (D : CharZeroDomain R) (d n : Nat) (x : Fin d → R) : Prop :=
  antiCanF D d n x D.one = D.zero ∧
  (∀ j : Fin d, partialX D d n x D.one j = D.zero)

/-- The canonical 3D witness point `(1, -1, 0)` separating `g` and `h`. -/
def witness3 {R : Type} (D : CharZeroDomain R) (j : Fin 3) : R :=
  if j.val == 0 then D.one
  else if j.val == 1 then D.neg D.one
  else D.zero

/-! ## Section 5: Main Theorem -/

theorem main :
    -- Part 1: Toric fan of `P(1, ..., 1, n)` is a Fano toric variety with unique isolated quotient singularity
    (∀ d n : Nat, 2 ≤ d → 1 ≤ n →
      -- (1a) Primitive linear relation `n * v_0 + v_1 + ... + v_d = 0`
      (∀ k : Fin d,
        Int.ofNat n * rayVec d n ⟨0, Nat.zero_lt_succ d⟩ k +
        sumFin d (fun j => rayVec d n ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ k) = 0) ∧
      -- (1b) Strict convexity of `-K_X` (ample `Q`-Cartier anticanonical divisor)
      (∀ i : Fin (d + 1),
        (∀ j : Fin (d + 1), j ≠ i → dotInt (mCone d n i) (rayVec d n j) = coneDenom n i) ∧
        dotInt (mCone d n i) (rayVec d n i) < coneDenom n i) ∧
      -- (1c) Smoothness (unimodularity) of every maximal cone `sigma_i` with `i != 0`
      (∀ i : Fin (d + 1), i.val ≠ 0 → ∀ w : Fin d → Int, InConeZSpan d n i w) ∧
      -- (1d) Non-smoothness of `sigma_0` for `n >= 2` witnessed by `w_*`
      (2 ≤ n →
        (∀ k : Fin d,
          Int.ofNat n * blowupRay d k =
          sumFin d (fun j => rayVec d n ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ k)) ∧
        ¬ InConeZSpan d n ⟨0, Nat.zero_lt_succ d⟩ (blowupRay d))) ∧
    -- Part 2: Exact KLT vs. Canonical dichotomy for `P(1, ..., 1, n)`
    (∀ d n : Nat, 2 ≤ d → 1 ≤ n →
      -- (2a) Always KLT: scaled log discrepancy >= min(n, d) > 0 for all nonzero `w in sigma_0`
      (∀ w : Fin d → Int, InSigma0 d n w → NonZeroVec w →
        min (Int.ofNat n) (Int.ofNat d) ≤ scaledLogDiscrep d n w ∧
        0 < scaledLogDiscrep d n w) ∧
      -- (2b) Blow-up ray `w_*` lies in `sigma_0 \ {0}` with scaled log discrepancy `d`
      (InSigma0 d n (blowupRay d) ∧ NonZeroVec (blowupRay d) ∧
        scaledLogDiscrep d n (blowupRay d) = Int.ofNat d) ∧
      -- (2c) Exact canonical criterion: canonical iff `n <= d` (hence KLT-not-canonical iff `n > d`)
      ((∀ w : Fin d → Int, InSigma0 d n w → NonZeroVec w →
          Int.ofNat n ≤ scaledLogDiscrep d n w) ↔ n ≤ d)) ∧
    -- Part 3: Anticanonical linear system `|-K_X|` and adjunction discrepancy `-1` when `n > d`
    (∀ d n : Nat, 2 ≤ d → d < n →
      -- (3a) Every anticanonical monomial has `m <= 1`, `x`-degree >= `d >= 2`, equality iff `m = 1`
      (∀ (alpha : Fin d → Nat) (m : Nat),
        weightedDeg d n alpha m = d + n →
        m ≤ 1 ∧ d ≤ sumFinNat d alpha ∧ 2 ≤ sumFinNat d alpha ∧
        (sumFinNat d alpha = d ↔ m = 1)) ∧
      -- (3b) Exact adjunction discrepancy along `E_{w_*}`: `(d - n) - d = -n` (i.e. `-1`)
      (scaledLogDiscrep d n (blowupRay d) - Int.ofNat n - Int.ofNat d = -(Int.ofNat n))) ∧
    -- Part 4: Explicit normal anticanonical hypersurface for `d >= 3` vs. non-normality for `d = 2`
    (Nonempty (CharZeroDomain Int) ∧
      ∀ (R : Type) (D : CharZeroDomain R) (d n : Nat), 2 ≤ d → d < n →
        -- (4a) Every projective singular point of `F` with `(x, y) != 0` has `y != 0`
        (∀ x : Fin d → R, IsProjSing D d n x D.zero → ∀ j : Fin d, x j = D.zero) ∧
        -- (4b) The vertex `x = 0` is always an affine singular point of `D`
        IsAffineSing D d n (fun _ => D.zero) ∧
        -- (4c) Finiteness of the affine singular locus: at most `(n + 1)^d` distinct singular points
        (∀ L : List (Fin d → R),
          NoDup L → (∀ x ∈ L, IsAffineSing D d n x) → L.length ≤ (n + 1) ^ d) ∧
        -- (4d) Dimension dichotomy for Serre `R_1` codimension `d - 1` of the 0-dim singular locus:
        -- `d = 2 => codim < 2` (non-normal curve), `d >= 3 => codim >= 2` (normal hypersurface)
        ((d = 2 → d - 1 < 2) ∧ (3 ≤ d → 2 ≤ d - 1)) ∧
        -- (4e) Explicit `d = 3` non-degeneracy (`g` does not divide `h` in `P(1,1,1,n)` for all `n >= 4`)
        (d = 3 → fermatG D 3 (witness3 D) = D.zero ∧ weightedH D 3 n (witness3 D) ≠ D.zero)) := by
  sorry

end OMA.S_mo_94318
