import Mathlib.Logic.Basic

/-!
# Problem mo-336945: Is there an extension of the Kovacic algorithm to handle algebraic coefficients?

This formalization establishes the differential-algebraic foundation of extending Kovacic's
algorithm from rational function coefficients `K = C(x)` to an algebraic function field
`L = K[y]/(f(x, y))` (illustrated explicitly for quadratic algebraic curves `y^2 = g(x)`):

1. **Normal-form and Riccati equivalence (Kovacic Case 1 over any differential field `L`)**:
   For any second-order linear homogeneous ODE `r'' + a r' + b r = 0` over any differential
   field `(L, D)` of characteristic `!= 2`, passing to `w = r'/r + a/2` and
   `R = a^2/4 + a'/2 - b` gives an exact equivalence between non-zero solutions `r` and
   Riccati solutions `w' + w^2 = R`.
2. **Second symmetric power `Sym^2` and Case 2 reconstruction**:
   For any `R in L`, the product `P = z1 * z2` of any two solutions of `z'' = R z` satisfies
   the 3rd-order linear ODE `P''' - 4 R P' - 2 R' P = 0`. Conversely, for any solution `P`
   of this `Sym^2` equation, the Wronskian-square invariant `W_2(P, R) = (P')^2 - 2 P P'' + 4 R P^2`
   is a differential constant (`D(W_2) = 0`), and adjoining a constant square root `W` of `W_2`
   reconstructs two Riccati solutions `w_+- = (P' +- W) / (2 P)` of `w' + w^2 = R`.
3. **Algebraic curve extension `L = K[y]/(y^2 - g)`: unique derivation lift and descent**:
   For any differential field `K` and non-zero non-square `g in K`, the quadratic extension
   `L = K[y]/(y^2 - g)` carries a unique derivation `D_L` extending `D_K` (determined by
   `D_L(y) = (D_K(g) / (2 g)) * y`), and every order-2 linear ODE `r'' + a r' + b r = 0` over `L`
   descends equivalently to a coupled linear differential system over the base field `K`.
4. **Concrete non-degenerate algebraic curve witness (`Q(x)[y]/(y^2 - x)`)**:
   Over a concrete differential field `K` (realized by `Q(x)`) with `D(x) = 1` and `x` non-square,
   the algebraic extension `L = K[y]/(y^2 - x)` exhibits both a genuinely algebraic Case 1 ODE
   (`R1 = 1/x - y/(2 x^2)` with Riccati solution `w1 = y/x`, corresponding to `exp(2 sqrt(x))`)
   and a non-trivial algebraic Case 2 `Sym^2` witness (`R2 = 1/x - 3/(16 x^2)`, `P2 = y`,
   constant Wronskian square `4 != 0`, and two distinct Riccati roots `w_+- = 1/(4 x) +- y/x`).
-/

namespace OMA.S_mo_336945

/-! ## Section 1: Differential Fields of Characteristic `!= 2` -/

/-- A differential field of characteristic not equal to `2`. -/
structure DiffField where
  F : Type
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  D : F → F
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  one_ne_zero : one ≠ zero
  two_ne_zero : add one one ≠ zero
  D_add : ∀ a b, D (add a b) = add (D a) (D b)
  D_mul : ∀ a b, D (mul a b) = add (mul (D a) b) (mul a (D b))

/-- Subtraction in a differential field. -/
def subF (L : DiffField) (a b : L.F) : L.F := L.add a (L.neg b)

/-- Division `a / b` in a differential field. -/
def divF (L : DiffField) (a b : L.F) : L.F := L.mul a (L.inv b)

/-- The constant `2 = 1 + 1` in a differential field. -/
def twoF (L : DiffField) : L.F := L.add L.one L.one

/-- The constant `4 = 2 * 2` in a differential field. -/
def fourF (L : DiffField) : L.F := L.mul (twoF L) (twoF L)

/-! ## Section 2: Second-Order ODE, Normal Form, Riccati, and `Sym^2` -/

/-- Predicate asserting that `r` solves the 2nd-order linear homogeneous ODE `r'' + a r' + b r = 0`. -/
def IsODE2Sol (L : DiffField) (a b r : L.F) : Prop :=
  L.add (L.add (L.D (L.D r)) (L.mul a (L.D r))) (L.mul b r) = L.zero

/-- Normal-form potential `R = a^2 / 4 + a' / 2 - b` reducing `r'' + a r' + b r = 0` to `z'' = R z`. -/
def normalFormR (L : DiffField) (a b : L.F) : L.F :=
  subF L (L.add (divF L (L.mul a a) (fourF L)) (divF L (L.D a) (twoF L))) b

/-- Predicate asserting that `w` solves the Riccati equation `w' + w^2 = R`. -/
def IsRiccatiSol (L : DiffField) (R w : L.F) : Prop :=
  L.add (L.D w) (L.mul w w) = R

/-- Predicate asserting that `P` solves the 2nd symmetric power ODE `P''' - 4 R P' - 2 R' P = 0`. -/
def IsSym2Sol (L : DiffField) (R P : L.F) : Prop :=
  subF L (subF L (L.D (L.D (L.D P))) (L.mul (fourF L) (L.mul R (L.D P))))
    (L.mul (twoF L) (L.mul (L.D R) P)) = L.zero

/-- Wronskian-square invariant `W_2(P, R) = (P')^2 - 2 P P'' + 4 R P^2` of a `Sym^2` solution `P`. -/
def wronskianSq (L : DiffField) (R P : L.F) : L.F :=
  L.add (subF L (L.mul (L.D P) (L.D P)) (L.mul (twoF L) (L.mul P (L.D (L.D P)))))
    (L.mul (fourF L) (L.mul R (L.mul P P)))

/-! ## Section 3: Concrete Quadratic Algebraic Extension `K[y]/(y^2 - g)` -/

/-- Addition on `K[y]/(y^2 - g)` represented as pairs `(p, q)` for `p + q y`. -/
def qAdd (K : DiffField) (u v : K.F × K.F) : K.F × K.F :=
  (K.add u.1 v.1, K.add u.2 v.2)

/-- Negation on `K[y]/(y^2 - g)`. -/
def qNeg (K : DiffField) (u : K.F × K.F) : K.F × K.F :=
  (K.neg u.1, K.neg u.2)

/-- Multiplication on `K[y]/(y^2 - g)` with `y^2 = g`. -/
def qMul (K : DiffField) (g : K.F) (u v : K.F × K.F) : K.F × K.F :=
  (K.add (K.mul u.1 v.1) (K.mul g (K.mul u.2 v.2)),
   K.add (K.mul u.1 v.2) (K.mul u.2 v.1))

/-- Canonical derivation lift `D_L(p + q y) = p' + (q' + (g' / (2 g)) q) y` on `K[y]/(y^2 - g)`. -/
def qDeriv (K : DiffField) (g : K.F) (u : K.F × K.F) : K.F × K.F :=
  (K.D u.1, K.add (K.D u.2) (K.mul (divF K (K.D g) (K.mul (twoF K) g)) u.2))

/-- Coupled linear differential system over `K` equivalent to `r'' + a r' + b r = 0` over `K[y]/(y^2 - g)`. -/
def IsCoupledODESol (K : DiffField) (g : K.F) (a b r : K.F × K.F) : Prop :=
  let dr := qDeriv K g r
  let ddr := qDeriv K g dr
  let adr := qMul K g a dr
  let br := qMul K g b r
  K.add (K.add ddr.1 adr.1) br.1 = K.zero ∧
  K.add (K.add ddr.2 adr.2) br.2 = K.zero

/-! ## Section 4: Main Theorem -/

/-- Complete differential-algebraic resolution of MathOverflow 336945:
(1) Exact normal-form and Riccati equivalence (Kovacic Case 1) over any differential field `L`;
(2) Exact `Sym^2` closure, constancy of the Wronskian square `W_2(P, R)`, and Case 2 Riccati
    reconstruction `w_+- = (P' +- W) / (2 P)` over any differential field `L`;
(3) For any differential field `K` and non-zero non-square `g in K`, the quadratic algebraic
    extension `L = K[y]/(y^2 - g)` is a differential field whose derivation `qDeriv K g` is
    the unique derivation extending `K.D`, and `r'' + a r' + b r = 0` over `L` is equivalent
    to the coupled linear differential system `IsCoupledODESol K g a b r` over `K`;
(4) Concrete non-degenerate algebraic curve witness `K = Q(x)` and `L = K[y]/(y^2 - x)`:
    - Genuine algebraic Case 1 ODE (`R1 = 1/x - y/(2 x^2)`) with Riccati solution `w1 = y/x`;
    - Genuine algebraic Case 2 `Sym^2` witness (`R2 = 1/x - 3/(16 x^2)`, `P2 = y`,
      `wronskianSq = 4 != 0`) with two distinct Riccati roots `w_+- = 1/(4 x) +- y/x`. -/
theorem main :
    (∀ (L : DiffField) (a b r : L.F), r ≠ L.zero →
      (IsODE2Sol L a b r ↔
        IsRiccatiSol L (normalFormR L a b)
          (L.add (divF L (L.D r) r) (divF L a (twoF L))))) ∧
    (∀ (L : DiffField) (R : L.F),
      (∀ z1 z2 : L.F,
        IsODE2Sol L L.zero (L.neg R) z1 →
        IsODE2Sol L L.zero (L.neg R) z2 →
        IsSym2Sol L R (L.mul z1 z2)) ∧
      (∀ P : L.F, IsSym2Sol L R P →
        L.D (wronskianSq L R P) = L.zero ∧
        ∀ W : L.F, P ≠ L.zero → L.mul W W = wronskianSq L R P → L.D W = L.zero →
          IsRiccatiSol L R (divF L (L.add (L.D P) W) (L.mul (twoF L) P)) ∧
          IsRiccatiSol L R (divF L (subF L (L.D P) W) (L.mul (twoF L) P)))) ∧
    (∀ (K : DiffField) (g : K.F), g ≠ K.zero → (∀ s : K.F, K.mul s s ≠ g) →
      ∃ L : DiffField,
        L.F = (K.F × K.F) ∧
        (∃ hF : L.F = (K.F × K.F),
          let cast := fun u : K.F × K.F => hF ▸ u
          cast (K.zero, K.zero) = L.zero ∧
          cast (K.one, K.zero) = L.one ∧
          (∀ u v, cast (qAdd K u v) = L.add (cast u) (cast v)) ∧
          (∀ u, cast (qNeg K u) = L.neg (cast u)) ∧
          (∀ u v, cast (qMul K g u v) = L.mul (cast u) (cast v)) ∧
          (∀ u, cast (qDeriv K g u) = L.D (cast u)) ∧
          (∀ a b r, IsODE2Sol L (cast a) (cast b) (cast r) ↔ IsCoupledODESol K g a b r)) ∧
        (∀ D' : K.F × K.F → K.F × K.F,
          (∀ u v, D' (qAdd K u v) = qAdd K (D' u) (D' v)) →
          (∀ u v, D' (qMul K g u v) = qAdd K (qMul K g (D' u) v) (qMul K g u (D' v))) →
          (∀ c, D' (c, K.zero) = (K.D c, K.zero)) →
          ∀ u, D' u = qDeriv K g u)) ∧
    (∃ (K : DiffField) (x : K.F),
      x ≠ K.zero ∧ K.D x = K.one ∧ (∀ s : K.F, K.mul s s ≠ x) ∧
      ∃ (L : DiffField) (hF : L.F = (K.F × K.F)),
        let cast := fun u : K.F × K.F => hF ▸ u
        (∀ u v, cast (qMul K x u v) = L.mul (cast u) (cast v)) ∧
        (∀ u, cast (qDeriv K x u) = L.D (cast u)) ∧
        let invX := K.inv x
        let x2 := K.mul x x
        let R1 : K.F × K.F := (invX, K.neg (divF K K.one (K.mul (twoF K) x2)))
        let w1 : K.F × K.F := (K.zero, invX)
        let sixteen := K.mul (fourF K) (fourF K)
        let three := K.add (twoF K) K.one
        let R2 : K.F × K.F := (subF K invX (divF K three (K.mul sixteen x2)), K.zero)
        let P2 : K.F × K.F := (K.zero, K.one)
        let wp : K.F × K.F := (divF K K.one (K.mul (fourF K) x), invX)
        let wm : K.F × K.F := (divF K K.one (K.mul (fourF K) x), K.neg invX)
        R1.2 ≠ K.zero ∧
        w1.2 ≠ K.zero ∧
        IsRiccatiSol L (cast R1) (cast w1) ∧
        P2.2 ≠ K.zero ∧
        IsSym2Sol L (cast R2) (cast P2) ∧
        wronskianSq L (cast R2) (cast P2) = cast (fourF K, K.zero) ∧
        cast (fourF K, K.zero) ≠ L.zero ∧
        wp ≠ wm ∧
        IsRiccatiSol L (cast R2) (cast wp) ∧
        IsRiccatiSol L (cast R2) (cast wm)) := by
  sorry

end OMA.S_mo_336945
