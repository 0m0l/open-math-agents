import Mathlib.Init

/-!
# Statement of `mo-464660`: Higher Direct Images of Pluricanonical Bundles Need Not Be Torsion-Free

We answer MathOverflow 464660 in the negative: for a smooth projective morphism
`f : X -> S` to a smooth variety `S` and `m >= 2`, the higher direct images
`R^i f_* O_X(m K_X)` (`i >= 2`) need NOT be torsion-free.

Concretely, we construct the smooth projective family of Hirzebruch surfaces
`f : X = P(E) -> A^1` degenerating `F_0 = P^1 x P^1` (`t != 0`) to `F_4` (`t = 0`),
defined by the explicit `SL_2`-gluing matrix `g(z, t) = [[z^{-2}, t], [0, z^2]]`
on `P^1 x A^1`:
1. **Smooth family & Birkhoff trivialization**: `det g(z, t) = 1`; at `t = 0`,
   `g(z, 0) = diag(z^{-2}, z^2)` (giving `E_0 = O(-2) + O(2)` and `X_0 = F_4`);
   for `t != 0`, `g(z, t) * C(z^{-1}, t) = A(z, t)` with `C` regular on `U_infty`,
   `A` regular on `U_0`, and `det C = det A = t` (giving `E_t = O + O` and `X_t = F_0`).
2. **Explicit `t`-torsion in `R^2 f_* O_X(2 K_{X/A^1})`**: via the induced Cech complex
   of `F = R^1 pi_* O_X(2 K_{X/A^1}) = Sym^2(E) tensor O_{P^1}(-4)` on `P^1 x A^1`,
   the explicit 1-cocycle `omega = (t z^{-4}, 2 z^{-2}, 0)` satisfies `t * [omega] = 0`
   in `H^1(P^1 x A^1, F) = R^2 f_* O_X(2 K_{X/A^1})`, while `n * [omega] != 0` for every
   nonzero integer `n` (genuine `t`-torsion over `Q[t]` and `C[t]`).
3. **All pluricanonical orders `m >= 2` and all degrees `i >= 2`**: exact Leray-Serre-Hirzebruch
   cohomology dimensions on `F_e`, Hirzebruch-Riemann-Roch invariance
   `chi(F_e, m K_{F_e}) = (2 m - 1)^2`, strict jump `h^1(F_4, m K) >= 2 m - 3 >= 1 > 0 = h^1(F_0, m K)`
   for all `m >= 2`, and Kunneth extension `X x E^{i-2}` yielding a strict `h^{i-1}` jump
   for every `i >= 2` and `m >= 2`.
-/

namespace OMA.S_mo_464660

/-! ## Section 1: Concrete Polynomials `Z[t]` and Laurent Polynomials `Z[t, z, z^{-1}]` -/

/-- Polynomials in `t` over `Int`, represented by their coefficient sequence `d |-> coeff(t^d)`. -/
abbrev PolyT := Nat → Int

def polyZero : PolyT := fun _ => 0

def polyConst (c : Int) : PolyT := fun d => if d = 0 then c else 0

def polyT : PolyT := fun d => if d = 1 then 1 else 0

def polyAdd (p q : PolyT) : PolyT := fun d => p d + q d

def polySub (p q : PolyT) : PolyT := fun d => p d - q d

def polyScale (c : Int) (p : PolyT) : PolyT := fun d => c * p d

def polyMulT (p : PolyT) : PolyT := fun d =>
  match d with
  | 0 => 0
  | n + 1 => p n

def polyEvalZero (p : PolyT) : Int := p 0

/-- Formal Laurent series/polynomials in `z` with coefficients in `Z[t]`,
mapping `k : Int` to the coefficient of `z^k`. -/
abbrev LaurentZ := Int → PolyT

def laurZero : LaurentZ := fun _ => polyZero

def laurMono (k : Int) (p : PolyT) : LaurentZ := fun j => if j = k then p else polyZero

def laurAdd (f g : LaurentZ) : LaurentZ := fun k => polyAdd (f k) (g k)

def laurSub (f g : LaurentZ) : LaurentZ := fun k => polySub (f k) (g k)

def laurScale (c : Int) (f : LaurentZ) : LaurentZ := fun k => polyScale c (f k)

def laurMulT (f : LaurentZ) : LaurentZ := fun k => polyMulT (f k)

/-- Multiplication by `z^s`: the coefficient of `z^k` in `z^s * f(z)` is the coefficient
of `z^{k - s}` in `f(z)`. -/
def laurShiftZ (s : Int) (f : LaurentZ) : LaurentZ := fun k => f (k - s)

/-- Regular on `U_0 = Spec Z[t, z]` (no negative powers of `z`). -/
def IsReg0 (f : LaurentZ) : Prop := ∀ k : Int, k < 0 → f k = polyZero

/-- Regular on `U_infty = Spec Z[t, z^{-1}]` (no positive powers of `z`). -/
def IsRegInf (f : LaurentZ) : Prop := ∀ k : Int, 0 < k → f k = polyZero

/-! ## Section 2: `2 x 2` Gluing Matrix of `E -> P^1 x A^1` and Birkhoff Trivialization -/

/-- `2 x 2` matrix over `LaurentZ` with entrywise `t`-evaluation at `t = 0`. -/
structure Mat2L where
  a : LaurentZ
  b : LaurentZ
  c : LaurentZ
  d : LaurentZ

/-- Action of a `2 x 2` Laurent matrix on a pair `(v1, v2)` using shift/scale combinations,
specialized to the gluing matrix `g(z, t) = [[z^{-2}, t], [0, z^2]]` and its Birkhoff factors. -/
def glueE : Mat2L :=
  { a := laurMono (-2) (polyConst 1)
    b := laurMono 0 polyT
    c := laurZero
    d := laurMono 2 (polyConst 1) }

/-- Right Birkhoff factor `C(z^{-1}, t) = [[t, 0], [-z^{-2}, 1]]` (regular on `U_infty`, `det = t`). -/
def birkhoffC : Mat2L :=
  { a := laurMono 0 polyT
    b := laurZero
    c := laurMono (-2) (polyConst (-1))
    d := laurMono 0 (polyConst 1) }

/-- Left Birkhoff factor `A(z, t) = [[0, t], [-1, z^2]]` (regular on `U_0`, `det = t`). -/
def birkhoffA : Mat2L :=
  { a := laurZero
    b := laurMono 0 polyT
    c := laurMono 0 (polyConst (-1))
    d := laurMono 2 (polyConst 1) }

/-- Concrete `2 x 2` matrix product evaluated at any pair `(z, t)` in `Int x Int`
via Laurent polynomial evaluation `(z, zInv)` with `z * zInv = 1`. -/
structure Mat2Int where
  a : Int
  b : Int
  c : Int
  d : Int

def mat2IntMul (X Y : Mat2Int) : Mat2Int :=
  { a := X.a * Y.a + X.b * Y.c
    b := X.a * Y.b + X.b * Y.d
    c := X.c * Y.a + X.d * Y.c
    d := X.c * Y.b + X.d * Y.d }

def mat2IntDet (X : Mat2Int) : Int := X.a * X.d - X.b * X.c

/-- Evaluation of `g(z, t)`, `C(z^{-1}, t)`, `A(z, t)` at any ring elements `z, zInv, t`
satisfying `z * zInv = 1`. -/
def glueEval (z zInv t : Int) : Mat2Int :=
  { a := zInv * zInv, b := t, c := 0, d := z * z }

def birkhoffCEval (zInv t : Int) : Mat2Int :=
  { a := t, b := 0, c := -(zInv * zInv), d := 1 }

def birkhoffAEval (z t : Int) : Mat2Int :=
  { a := 0, b := t, c := -1, d := z * z }

/-! ## Section 3: Cech Complex of `R^1 pi_* O_X(2 K_{X/A^1}) = Sym^2(E) tensor O_{P^1}(-4)` -/

abbrev Vec3 := LaurentZ × LaurentZ × LaurentZ

def IsReg0Vec3 (v : Vec3) : Prop :=
  IsReg0 v.1 ∧ IsReg0 v.2.1 ∧ IsReg0 v.2.2

def IsRegInfVec3 (v : Vec3) : Prop :=
  IsRegInf v.1 ∧ IsRegInf v.2.1 ∧ IsRegInf v.2.2

def vec3Sub (u v : Vec3) : Vec3 :=
  (laurSub u.1 v.1, laurSub u.2.1 v.2.1, laurSub u.2.2 v.2.2)

def vec3Scale (c : Int) (v : Vec3) : Vec3 :=
  (laurScale c v.1, laurScale c v.2.1, laurScale c v.2.2)

def vec3MulT (v : Vec3) : Vec3 :=
  (laurMulT v.1, laurMulT v.2.1, laurMulT v.2.2)

/-- Action of the transition matrix `M(z, t) = z^{-4} * Sym^2(g(z, t))`:
`[[z^{-8}, t z^{-6}, t^2 z^{-4}], [0, z^{-4}, 2 t z^{-2}], [0, 0, 1]]`. -/
def applyM (q : Vec3) : Vec3 :=
  ( laurAdd (laurShiftZ (-8) q.1)
      (laurAdd (laurMulT (laurShiftZ (-6) q.2.1))
               (laurMulT (laurMulT (laurShiftZ (-4) q.2.2)))),
    laurAdd (laurShiftZ (-4) q.2.1)
      (laurScale 2 (laurMulT (laurShiftZ (-2) q.2.2))),
    q.2.2 )

/-- Cech differential `delta(p, q) = p - M(z, t) q` for `F = Sym^2(E) tensor O(-4)`. -/
def cechDiff (p q : Vec3) : Vec3 := vec3Sub p (applyM q)

/-- Coboundary predicate in `C^1({U_0, U_infty}, F)`. -/
def InCechImage (w : Vec3) : Prop :=
  ∃ p q : Vec3, IsReg0Vec3 p ∧ IsRegInfVec3 q ∧ cechDiff p q = w

/-- Explicit Cech 1-cocycle `omega = (t z^{-4}, 2 z^{-2}, 0)` generating the `t`-torsion
in `H^1(P^1 x A^1, F) = R^2 f_* O_X(2 K_{X/A^1})`. -/
def omegaVec : Vec3 :=
  (laurMono (-4) polyT, laurMono (-2) (polyConst 2), laurZero)

/-! ## Section 4: Leray-Serre-Hirzebruch Cohomology for All `m >= 2` and `i >= 2` -/

/-- `h^0(P^1, O_{P^1}(d)) = max(0, d + 1)`. -/
def h0P1 (d : Int) : Nat :=
  if 0 ≤ d then (d + 1).toNat else 0

/-- `h^1(P^1, O_{P^1}(d)) = max(0, -d - 1)`. -/
def h1P1 (d : Int) : Nat :=
  if d ≤ -2 then (-d - 1).toNat else 0

/-- Finite sum `sum_{j = 0}^{n} f(j)`. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n + 1, f => sumNat n f + f (n + 1)

/-- `h^1(F_e, m K_{F_e}) = h^1(F_e, (1 - m) K_{F_e}) = sum_{j=0}^{2m-2} h^1(P^1, O((m-1)(2+e) - j e))`
for `m >= 1`. -/
def h1HirzPluricanon (e m : Nat) : Nat :=
  sumNat (2 * m - 2) (fun j => h1P1 (Int.ofNat ((m - 1) * (2 + e)) - Int.ofNat (j * e)))

/-- `h^2(F_e, m K_{F_e}) = h^0(F_e, (1 - m) K_{F_e}) = sum_{j=0}^{2m-2} h^0(P^1, O((m-1)(2+e) - j e))`
for `m >= 1`. -/
def h2HirzPluricanon (e m : Nat) : Nat :=
  sumNat (2 * m - 2) (fun j => h0P1 (Int.ofNat ((m - 1) * (2 + e)) - Int.ofNat (j * e)))

/-- Kunneth `h^{i-1}(F_e x E^{i-2}, m K)` for `i >= 2`, where `E` is an elliptic curve
(`K_E = 0`, `h^0(E, O_E) = h^1(E, O_E) = 1`, `h^0(F_e, m K) = 0`). -/
def kunnethJumpDim (i e m : Nat) : Nat :=
  h1HirzPluricanon e m + (if 3 ≤ i then (i - 2) * h2HirzPluricanon e m else 0)

/-! ## Main Theorem -/

/-- Complete negative resolution of `mo-464660`:
1. The smooth projective Hirzebruch family `f : P(E) -> A^1` has `det g(z, t) = 1`,
   special fiber `F_4` (`g(z, 0)` diagonal with exponents `(-2, 2)`), and general fiber
   `F_0 = P^1 x P^1` (explicit Birkhoff factorization `g * C = A` with `C` regular on
   `U_infty`, `A` regular on `U_0`, and `det C = det A = t`).
2. `R^2 f_* O_X(2 K_{X/A^1}) = H^1(P^1 x A^1, Sym^2(E) tensor O(-4))` contains the explicit
   nonzero `t`-torsion class `[omega]`: `t * [omega] = 0` while `n * [omega] != 0` for
   every nonzero integer `n`.
3. For every `m >= 2`, `h^1(F_0, m K) = 0`, `h^1(F_4, m K) >= 2 m - 3 >= 1` (with
   `h^1(F_4, 2 K) = 1`), Hirzebruch-Riemann-Roch gives `h^2(F_e, m K) - h^1(F_e, m K) = (2 m - 1)^2`
   for all `e >= 0` and `m >= 1`, and for every `i >= 2` and `m >= 2` the product family
   `X x E^{i-2} -> A^1` exhibits a strict jump `h^{i-1}(F_4 x E^{i-2}, m K) > h^{i-1}(F_0 x E^{i-2}, m K)`.
-/
theorem main :
    -- Part 1: Smooth family `F_4 ~> F_0` and Birkhoff trivialization
    ((IsRegInf birkhoffC.a ∧ IsRegInf birkhoffC.b ∧ IsRegInf birkhoffC.c ∧ IsRegInf birkhoffC.d) ∧
     (IsReg0 birkhoffA.a ∧ IsReg0 birkhoffA.b ∧ IsReg0 birkhoffA.c ∧ IsReg0 birkhoffA.d) ∧
     (∀ k : Int, polyEvalZero (glueE.b k) = 0) ∧
     (∀ z zInv t : Int, z * zInv = 1 →
       mat2IntDet (glueEval z zInv t) = 1 ∧
       mat2IntDet (birkhoffCEval zInv t) = t ∧
       mat2IntDet (birkhoffAEval z t) = t ∧
       mat2IntMul (glueEval z zInv t) (birkhoffCEval zInv t) = birkhoffAEval z t)) ∧
    -- Part 2: Explicit nonzero `t`-torsion in `R^2 f_* O_X(2 K_{X/A^1})`
    (InCechImage (vec3MulT omegaVec) ∧
     (∀ n : Int, n ≠ 0 → ¬ InCechImage (vec3Scale n omegaVec))) ∧
    -- Part 3: All `m >= 2`, HRR invariance, and all `i >= 2` Kunneth jumps
    ((∀ m : Nat, 2 ≤ m → h1HirzPluricanon 0 m = 0) ∧
     (∀ m : Nat, 2 ≤ m → 2 * m - 3 ≤ h1HirzPluricanon 4 m ∧ 1 ≤ h1HirzPluricanon 4 m) ∧
     h1HirzPluricanon 4 2 = 1 ∧
     (∀ e m : Nat, 1 ≤ m →
       Int.ofNat (h2HirzPluricanon e m) - Int.ofNat (h1HirzPluricanon e m) =
       Int.ofNat ((2 * m - 1) * (2 * m - 1))) ∧
     (∀ i m : Nat, 2 ≤ i → 2 ≤ m → kunnethJumpDim i 0 m < kunnethJumpDim i 4 m)) := by
  sorry

end OMA.S_mo_464660
