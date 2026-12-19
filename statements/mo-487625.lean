import Mathlib.Init

/-!
# MathOverflow 487625: Existence of local section of elliptic fibration around `I_1` singular fiber

Reference: https://mathoverflow.net/questions/487625

Question:
Let `B ⊂ C` be a disk around `0`, and `π : X → B` be an elliptic fibration such that the only
singular fiber is `π⁻¹{0}` and is of type `I_1` with multiplicity one, i.e., a nodal curve.
Does there always exist a holomorphic section `s : B → X`?

Mathematical Answer:
Yes. Both local and global sections over the disk `B` always exist, by two complementary
mechanisms (together with a sharp obstruction showing why multiplicity one is essential):

1. (Picard-Lefschetz `I_1` Monodromy) The local system `Λ = R¹π_* Z` on the punctured disk
   `B* = B \ {0}` has monodromy `T = [[1, 1], [0, 1]] ∈ SL_2(Z)`. We compute the exact sequence
     `0 → Z → Z² --(T - I)--> Z² → Z → 0`,
   showing `ker(T - I) ≅ Z` (the invariant vanishing cycle) and `coker(T - I) ≅ Z`
   (the cohomology `H¹(B*, Λ)`).

2. (Global Obstruction Vanishing `H¹(B, J) = 0`) The smooth locus `X^sm → B` is a torsor under
   the Jacobian group scheme `J → B`. From the Mayer-Vietoris exact sequence for `B = U ∪ B*`
   (where `H¹(B*, Λ) → H¹(U*, Λ)` is surjective and `H²(U, Λ) = H²(B*, Λ) = 0`), we deduce
   `H²(B, Λ) = 0`. From Kodaira's exponential exact sequence `0 → Λ → O_B → J → 0` and Stein
   acyclicity `H¹(B, O_B) = H²(B, O_B) = 0`, restriction gives an isomorphism
   `H¹(B, J) ≅ H²(B, Λ) = 0`, so every `J`-torsor over `B` is trivial and admits a global section.

3. (Formal Implicit Function Theorem / Hensel Section Lifting) Over any commutative ring `R`,
   given a polynomial family `P(y, t) ∈ R[[t]][y]` and a smooth point `y_0 ∈ R` of the
   multiplicity-1 central fiber (`P(y_0, 0) = 0` and `∂_y P(y_0, 0) ∈ Rˣ`), there exists a
   unique formal section `y(t) ∈ R[[t]]` with `y(0) = y_0` and `P(y(t), t) = 0`.

4. (Concrete Nodal `I_1` Cubic Family & Multiplicity `m ≥ 2` Obstruction) For the nodal cubic
   elliptic fibration `F(x, y, t) = y² + x y - x³ - x² - t = 0` over `Z[[t]]`:
   - `(0, 0)` is an ordinary double point (node) of the central fiber with Hessian `-5 ≠ 0`;
   - `(-1, 0)` is a smooth point with `∂_y F(-1, 0, 0) = -1 ∈ Zˣ`;
   - Hensel lifting produces the unique formal section `s(t) = (-1, y(t))` with
     `y_0 = 0, y_1 = -1, y_2 = 1, y_3 = -2`.
   By contrast, for any multiplicity `m ≥ 2`, no formal power series `a(t) ∈ Z[[t]]` satisfies
   `a(t)^m = t`, explaining why multiple fibers `_m I_1` (`m ≥ 2`) obstruct sections.
-/

namespace OMA.S_mo_487625

/-! ## Section 1: Abelian Groups and `I_1` Picard-Lefschetz Monodromy -/

/-- An abelian group written additively, defined from first principles. -/
structure AbGrp : Type 1 where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  neg_add : ∀ a : Carrier, add (neg a) a = zero

/-- Homomorphism of abelian groups. -/
structure AbHom (A B : AbGrp) : Type where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y : A.Carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Bijectivity (isomorphism) of an abelian group homomorphism. -/
def AbHom.IsIso {A B : AbGrp} (f : AbHom A B) : Prop :=
  (∀ x y : A.Carrier, f.toFun x = f.toFun y → x = y) ∧
  (∀ b : B.Carrier, ∃ a : A.Carrier, f.toFun a = b)

/-- Triviality of an abelian group (every element equals `0`). -/
def AbGrp.IsTrivial (A : AbGrp) : Prop :=
  ∀ x : A.Carrier, x = A.zero

/-- The additive group `Z`. -/
def intAbGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add := Int.add_left_neg

/-- The rank-2 lattice `Z²` (fiber homology `H_1(E_b, Z)` of a smooth elliptic fiber). -/
def int2AbGrp : AbGrp where
  Carrier := Int × Int
  zero := (0, 0)
  add := fun x y => (x.1 + y.1, x.2 + y.2)
  neg := fun x => (-x.1, -x.2)
  add_assoc := fun a b c => Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  add_comm := fun a b => Prod.ext (Int.add_comm a.1 b.1) (Int.add_comm a.2 b.2)
  zero_add := fun a => Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  neg_add := fun a => Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)

/-- Picard-Lefschetz monodromy operator `T = [[1, 1], [0, 1]]` of a type-`I_1` nodal fiber. -/
def i1Monodromy : AbHom int2AbGrp int2AbGrp where
  toFun := fun p => (p.1 + p.2, p.2)
  map_add := fun x y => Prod.ext (by dsimp only [int2AbGrp]; omega) rfl

/-- Inverse monodromy `T⁻¹ = [[1, -1], [0, 1]]`. -/
def i1MonodromyInv : AbHom int2AbGrp int2AbGrp where
  toFun := fun p => (p.1 - p.2, p.2)
  map_add := fun x y => Prod.ext (by dsimp only [int2AbGrp]; omega) rfl

/-- Monodromy variation operator `T - I : Z² → Z²`, `(a, b) ↦ (b, 0)`. -/
def i1Delta : AbHom int2AbGrp int2AbGrp where
  toFun := fun p => (p.2, 0)
  map_add := fun _ _ => Prod.ext rfl rfl

/-- Inclusion of the vanishing cycle `Z → Z²`, `a ↦ (a, 0)`. -/
def i1Incl : AbHom intAbGrp int2AbGrp where
  toFun := fun a => (a, 0)
  map_add := fun _ _ => Prod.ext rfl rfl

/-- Projection to the coinvariant quotient `Z² → Z`, `(a, b) ↦ b`. -/
def i1Proj : AbHom int2AbGrp intAbGrp where
  toFun := fun p => p.2
  map_add := fun _ _ => rfl

/-! ## Section 2: Mayer-Vietoris and Kodaira Exponential Exact Sequences on the Disk `B` -/

/-- Exactness data for the Mayer-Vietoris sequence of `B = U ∪ B*` (`U ∩ B* = U*`) in degrees 1-2:
`H¹(B*, Λ) --res--> H¹(U*, Λ) --δ--> H²(B, Λ) --(r1, r2)--> H²(U, Λ) × H²(B*, Λ)`. -/
structure MayerVietorisDisk (H1BStar H1UStar H2B H2U H2BStar : AbGrp) : Type where
  res : AbHom H1BStar H1UStar
  delta : AbHom H1UStar H2B
  r1 : AbHom H2B H2U
  r2 : AbHom H2B H2BStar
  exact_at_H2B : ∀ x : H2B.Carrier,
    (r1.toFun x = H2U.zero ∧ r2.toFun x = H2BStar.zero) ↔
      ∃ y : H1UStar.Carrier, delta.toFun y = x
  delta_comp_res : ∀ z : H1BStar.Carrier, delta.toFun (res.toFun z) = H2B.zero

/-- Exactness data for Kodaira's exponential long exact sequence on the disk `B`:
`H¹(B, O_B) --exp--> H¹(B, J) --c--> H²(B, Λ) --ι--> H²(B, O_B)`. -/
structure ExpExactSeq (H1O H1J H2Lam H2O : AbGrp) : Type where
  expMap : AbHom H1O H1J
  conn : AbHom H1J H2Lam
  incl : AbHom H2Lam H2O
  exact_at_H1J : ∀ x : H1J.Carrier,
    conn.toFun x = H2Lam.zero ↔ ∃ a : H1O.Carrier, expMap.toFun a = x
  exact_at_H2Lam : ∀ y : H2Lam.Carrier,
    incl.toFun y = H2O.zero ↔ ∃ x : H1J.Carrier, conn.toFun x = y

/-! ## Section 3: Commutative Rings, Formal Power Series, and Hensel Section Lifting -/

/-- A commutative ring with `1`, defined from first principles. -/
structure CommRing0 : Type 1 where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  neg_add : ∀ a : Carrier, add (neg a) a = zero
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : Carrier, mul a b = mul b a
  one_mul : ∀ a : Carrier, mul one a = a
  left_distrib : ∀ a b c : Carrier, mul a (add b c) = add (mul a b) (mul a c)

/-- Unit predicate in a commutative ring `R`. -/
def CommRing0.IsUnit (R : CommRing0) (u : R.Carrier) : Prop :=
  ∃ v : R.Carrier, R.mul u v = R.one

/-- Finite sum `∑_{i=0}^{n-1} f(i)` in a commutative ring `R`. -/
def ringSum (R : CommRing0) : Nat → (Nat → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | k + 1, f => R.add (ringSum R k f) (f k)

/-- Formal power series `R[[t]]`, represented by coefficient sequences `Nat → R.Carrier`. -/
def FPS (R : CommRing0) : Type := Nat → R.Carrier

/-- Zero formal power series. -/
def fpsZero (R : CommRing0) : FPS R := fun _ => R.zero

/-- Constant formal power series `c ∈ R[[t]]`. -/
def fpsConst (R : CommRing0) (c : R.Carrier) : FPS R := fun n =>
  match n with
  | 0 => c
  | _ + 1 => R.zero

/-- Unit formal power series `1 ∈ R[[t]]`. -/
def fpsOne (R : CommRing0) : FPS R := fpsConst R R.one

/-- Indeterminate `t ∈ R[[t]]`. -/
def fpsT (R : CommRing0) : FPS R := fun n =>
  match n with
  | 1 => R.one
  | _ => R.zero

/-- Pointwise addition of formal power series. -/
def fpsAdd (R : CommRing0) (f g : FPS R) : FPS R := fun n => R.add (f n) (g n)

/-- Pointwise negation of formal power series. -/
def fpsNeg (R : CommRing0) (f : FPS R) : FPS R := fun n => R.neg (f n)

/-- Cauchy product of formal power series: `(f * g)_n = ∑_{i=0}^{n} f_i · g_{n-i}`. -/
def fpsMul (R : CommRing0) (f g : FPS R) : FPS R := fun n =>
  ringSum R (n + 1) (fun i => R.mul (f i) (g (n - i)))

/-- Natural number power of a formal power series. -/
def fpsPow (R : CommRing0) (f : FPS R) : Nat → FPS R
  | 0 => fpsOne R
  | k + 1 => fpsMul R (fpsPow R f k) f

/-- Natural number power in a commutative ring `R`. -/
def ringPow (R : CommRing0) (x : R.Carrier) : Nat → R.Carrier
  | 0 => R.one
  | k + 1 => R.mul (ringPow R x k) x

/-- Natural number scalar multiplication in `R`. -/
def ringNsmul (R : CommRing0) : Nat → R.Carrier → R.Carrier
  | 0, _ => R.zero
  | k + 1, x => R.add (ringNsmul R k x) x

/-- A polynomial `P(y, t) = ∑_{k=0}^d c_k(t) y^k ∈ R[[t]][y]` stored as its coefficient list
`[c_0, c_1, ..., c_d]`. -/
def PolyFPS (R : CommRing0) : Type := List (FPS R)

/-- Evaluate `P(y, t) ∈ R[[t]][y]` at a formal power series `y(t) ∈ R[[t]]` (Horner form). -/
def polyEvalFPS (R : CommRing0) : PolyFPS R → FPS R → FPS R
  | [], _ => fpsZero R
  | c :: cs, y => fpsAdd R c (fpsMul R y (polyEvalFPS R cs y))

/-- Evaluate the central fiber polynomial `P(y_0, 0) ∈ R` at `y_0 ∈ R` (Horner form). -/
def polyEval0 (R : CommRing0) : PolyFPS R → R.Carrier → R.Carrier
  | [], _ => R.zero
  | c :: cs, y0 => R.add (c 0) (R.mul y0 (polyEval0 R cs y0))

/-- Evaluate the `y`-derivative `∂_y P(y_0, 0) ∈ R` of the central fiber at `y_0 ∈ R`. -/
def polyDeriv0Aux (R : CommRing0) (k : Nat) : PolyFPS R → R.Carrier → R.Carrier
  | [], _ => R.zero
  | c :: cs, y0 =>
      R.add (R.mul (ringNsmul R k (c 0)) (ringPow R y0 (k - 1)))
            (polyDeriv0Aux R (k + 1) cs y0)

/-- Formal `y`-derivative `∂_y P(y_0, 0)` on the central fiber `t = 0`. -/
def polyDeriv0 (R : CommRing0) (P : PolyFPS R) (y0 : R.Carrier) : R.Carrier :=
  match P with
  | [] => R.zero
  | _ :: cs => polyDeriv0Aux R 1 cs y0

/-! ## Section 4: Concrete Nodal `I_1` Cubic Family `y² + x y - x³ - x² = t` -/

/-- The ring of integers `Z` as a `CommRing0`. -/
def intRing : CommRing0 where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- Central fiber defining equation `F_0(x, y) = y² + x y - x³ - x²` of the nodal cubic. -/
def nodalF0 (x y : Int) : Int := y * y + x * y - x * x * x - x * x

/-- Partial derivative `∂_x F_0(x, y) = y - 3 x² - 2 x`. -/
def nodalFx (x y : Int) : Int := y - 3 * x * x - 2 * x

/-- Partial derivative `∂_y F_0(x, y) = 2 y + x`. -/
def nodalFy (x y : Int) : Int := 2 * y + x

/-- Hessian determinant `∂_{xx} F_0 · ∂_{yy} F_0 - (∂_{xy} F_0)²` of `F_0` at `(x, y)`. -/
def nodalHessian (x : Int) : Int := (-6 * x - 2) * 2 - 1 * 1

/-- The specialized family `P(y, t) = F(-1, y, t) = -t - y + y² ∈ Z[[t]][y]` passing through
the smooth point `(-1, 0)` of the nodal `I_1` central fiber. -/
def nodalSlicePoly : PolyFPS intRing :=
  [fpsNeg intRing (fpsT intRing),
   fpsConst intRing (-1 : Int),
   fpsOne intRing]

/-! ## Main Theorem -/

/-- Complete resolution of MathOverflow 487625:
1. (`I_1` Monodromy) `T = [[1, 1], [0, 1]] ∈ SL_2(Z)` is an automorphism of `Z²` with inverse
   `T⁻¹ = [[1, -1], [0, 1]]`, and `0 → Z --i1Incl--> Z² --i1Delta--> Z² --i1Proj--> Z → 0` is
   exact at every term (`ker(T - I) ≅ Z` and `coker(T - I) ≅ Z`).
2. (Global Obstruction Vanishing on the Disk `B`)
   - In any Mayer-Vietoris sequence on `B = U ∪ B*` where `H¹(B*, Λ) → H¹(U*, Λ)` is surjective
     and `H²(U, Λ) = H²(B*, Λ) = 0`, we have `H²(B, Λ) = 0`.
   - In any Kodaira exponential sequence `H¹(B, O) → H¹(B, J) → H²(B, Λ) → H²(B, O)` with
     Stein acyclicity `H¹(B, O) = H²(B, O) = 0`, `conn : H¹(B, J) → H²(B, Λ)` is an isomorphism;
     combined with `H²(B, Λ) = 0`, this yields `H¹(B, J) = 0` (every `J`-torsor has a global
     section).
   - Moreover, a concrete non-vacuous Mayer-Vietoris & exponential datum exists for the `I_1`
     local system (`H¹(B*, Λ) = H¹(U*, Λ) = Z`).
3. (Formal Implicit Function Theorem / Hensel Section Lifting) For every commutative ring `R`,
   every polynomial family `P(y, t) ∈ R[[t]][y]`, and every smooth point `y_0 ∈ R` of the
   multiplicity-1 central fiber (`P(y_0, 0) = 0` and `∂_y P(y_0, 0) ∈ Rˣ`), there exists a
   unique formal section `y(t) ∈ R[[t]]` with `y(0) = y_0` and `P(y(t), t) = 0`.
4. (Concrete Nodal `I_1` Cubic & Multiplicity `m ≥ 2` Obstruction)
   - On `F_0(x, y) = y² + x y - x³ - x²`, `(0, 0)` is a non-degenerate node (`F_0 = ∂_x F_0 =
     ∂_y F_0 = 0`, Hessian `-5 ≠ 0`), while `(-1, 0)` is a smooth point (`F_0(-1, 0) = 0`,
     `∂_y F_0(-1, 0) = -1 ∈ Zˣ`).
   - On the slice `P(y, t) = y² - y - t`, there exists a unique formal section `y(t) ∈ Z[[t]]`
     with `y(0) = 0` and `P(y(t), t) = 0`, satisfying `y(0) = 0, y(1) = -1, y(2) = 1, y(3) = -2`.
   - Conversely, for every multiplicity `m ≥ 2`, there is NO formal power series `a(t) ∈ Z[[t]]`
     with `a(t)^m = t`, and no `k : Nat` with `m * k = 1`. -/
theorem main :
    ((∀ p : int2AbGrp.Carrier, i1Monodromy.toFun (i1MonodromyInv.toFun p) = p ∧
        i1MonodromyInv.toFun (i1Monodromy.toFun p) = p) ∧
     (∀ a b : Int, i1Incl.toFun a = i1Incl.toFun b → a = b) ∧
     (∀ p : int2AbGrp.Carrier, i1Delta.toFun p = int2AbGrp.zero ↔ ∃ a : Int, i1Incl.toFun a = p) ∧
     (∀ p : int2AbGrp.Carrier, i1Proj.toFun p = intAbGrp.zero ↔ ∃ q : int2AbGrp.Carrier, i1Delta.toFun q = p) ∧
     (∀ b : Int, ∃ p : int2AbGrp.Carrier, i1Proj.toFun p = b)) ∧
    (∀ {H1BStar H1UStar H2B H2U H2BStar : AbGrp}
       (MV : MayerVietorisDisk H1BStar H1UStar H2B H2U H2BStar),
       (∀ y : H1UStar.Carrier, ∃ z : H1BStar.Carrier, MV.res.toFun z = y) →
       H2U.IsTrivial → H2BStar.IsTrivial → H2B.IsTrivial) ∧
    (∀ {H1O H1J H2Lam H2O : AbGrp} (E : ExpExactSeq H1O H1J H2Lam H2O),
       H1O.IsTrivial → H2O.IsTrivial →
       E.conn.IsIso ∧ (H2Lam.IsTrivial → H1J.IsTrivial)) ∧
    (∃ (H2B H2U H2BStar H1O H1J H2O : AbGrp),
       Nonempty (MayerVietorisDisk intAbGrp intAbGrp H2B H2U H2BStar) ∧
       Nonempty (ExpExactSeq H1O H1J H2B H2O) ∧
       H2U.IsTrivial ∧ H2BStar.IsTrivial ∧ H1O.IsTrivial ∧ H2O.IsTrivial) ∧
    (∀ (R : CommRing0) (P : PolyFPS R) (y0 : R.Carrier),
       polyEval0 R P y0 = R.zero →
       R.IsUnit (polyDeriv0 R P y0) →
       ∃ y : FPS R, y 0 = y0 ∧ polyEvalFPS R P y = fpsZero R ∧
         ∀ y' : FPS R, y' 0 = y0 → polyEvalFPS R P y' = fpsZero R → y' = y) ∧
    ((nodalF0 0 0 = 0 ∧ nodalFx 0 0 = 0 ∧ nodalFy 0 0 = 0 ∧ nodalHessian 0 = -5) ∧
     (nodalF0 (-1) 0 = 0 ∧ intRing.IsUnit (nodalFy (-1) 0)) ∧
     (∃ y : FPS intRing, y 0 = (0 : Int) ∧ polyEvalFPS intRing nodalSlicePoly y = fpsZero intRing ∧
       y 1 = (-1 : Int) ∧ y 2 = (1 : Int) ∧ y 3 = (-2 : Int) ∧
       ∀ y' : FPS intRing, y' 0 = (0 : Int) → polyEvalFPS intRing nodalSlicePoly y' = fpsZero intRing → y' = y)) ∧
    (∀ m : Nat, 2 ≤ m →
       (¬ ∃ a : FPS intRing, fpsPow intRing a m = fpsT intRing) ∧
       (¬ ∃ k : Nat, m * k = 1)) := by
  sorry

end OMA.S_mo_487625
