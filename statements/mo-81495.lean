import Mathlib.Algebra.Ring.Defs

namespace OMA.S_mo_81495

/-!
# Knot Polynomials and Representation Theory of Non-Crystallographic Coxeter Groups (mo-81495)

This formalization establishes the exact algebraic answer to mo-81495:
1. **Crystallographic Restriction for Cartan Reflection Pairs**: A `2 x 2` integer Cartan matrix
   `[[2, a], [b, 2]]` generates a reflection pair `(s_1, s_2)` whose Coxeter element `M = s_1 s_2`
   (when `M != I`) has finite order `m` if and only if `a * b in {0, 1, 2, 3}`, yielding exact
   orders `m in {2, 3, 4, 6}` (`A_1 x A_1`, `A_2`, `B_2 = C_2`, `G_2`). In particular, `I_2(5)`,
   `H_3`, `H_4`, and `I_2(p)` for `p not in {2, 3, 4, 6}` admit no integer Cartan matrix, no
   semisimple Lie algebra, and no Drinfeld-Jimbo quantum group `U_q(g)`.
2. **Realization of `I_2(5)` over the Golden-Ratio Ring `Z[phi]`**: Over `Z[phi] = Z[x]/(x^2 - x - 1)`,
   the reflection pair with `a = b = -phi` (`a * b = phi^2 = phi + 1`, solving `t^2 - 3t + 1 = 0`)
   generates a Coxeter element of exact order `5`.
3. **Character Table and Tensor-Square Decomposition of `I_2(5) = D_5`**: Explicit verification
   of the 4 irreducible characters `{1, eps, R_1, R_2}` of `D_5` over `Z[phi]`, their class-function
   invariance, pairwise orthogonality, Burnside completeness `1^2 + 1^2 + 2^2 + 2^2 = 10`, and the
   exact tensor-square decomposition `R_1 x R_1 = 1 + eps + R_2` (filling the gap between
   `B_2: 5 x 5 = 1 + 10 + 14` and `G_2: 7 x 7 = 1 + 7 + 14 + 27`).
4. **Temperley-Lieb / Fibonacci Fusion Datum at `delta = phi`**: Chebyshev quantum dimensions
   `U_n(phi)` truncate at `U_4(phi) = 0`, yielding the rank-2 Fibonacci fusion ring `tau^2 = 1 + tau`
   with quantum dimension homomorphism `tau |-> phi` and modular `S`-matrix `[[1, phi], [phi, -1]]`
   satisfying `S^2 = (1 + phi^2) I`.
-/

/-- `2 x 2` matrices over an arbitrary type `R`. -/
structure Mat2 (R : Type) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R
  deriving DecidableEq

/-- Identity `2 x 2` integer matrix. -/
def mat2OneInt : Mat2 Int := ⟨1, 0, 0, 1⟩

/-- Multiplication of `2 x 2` integer matrices. -/
def mat2MulInt (X Y : Mat2 Int) : Mat2 Int where
  a11 := X.a11 * Y.a11 + X.a12 * Y.a21
  a12 := X.a11 * Y.a12 + X.a12 * Y.a22
  a21 := X.a21 * Y.a11 + X.a22 * Y.a21
  a22 := X.a21 * Y.a12 + X.a22 * Y.a22

/-- Natural-number power of a `2 x 2` integer matrix. -/
def mat2PowInt (X : Mat2 Int) : Nat → Mat2 Int
  | 0 => mat2OneInt
  | n + 1 => mat2MulInt (mat2PowInt X n) X

/-- Trace of a `2 x 2` integer matrix. -/
def mat2TrInt (X : Mat2 Int) : Int := X.a11 + X.a22

/-- Determinant of a `2 x 2` integer matrix. -/
def mat2DetInt (X : Mat2 Int) : Int := X.a11 * X.a22 - X.a12 * X.a21

/-- First simple reflection associated to an integer Cartan matrix `[[2, a], [b, 2]]`. -/
def cartanS1Int (a : Int) : Mat2 Int := ⟨-1, -a, 0, 1⟩

/-- Second simple reflection associated to an integer Cartan matrix `[[2, a], [b, 2]]`. -/
def cartanS2Int (b : Int) : Mat2 Int := ⟨1, 0, -b, -1⟩

/-- Coxeter element `M = s_1 s_2` of an integer Cartan reflection pair. -/
def cartanCoxInt (a b : Int) : Mat2 Int := mat2MulInt (cartanS1Int a) (cartanS2Int b)

/-- The golden-ratio ring `Z[phi] = Z[x] / (x^2 - x - 1)`, where `(u, v)` represents `u + v * phi`. -/
structure ZPhi where
  re : Int
  im : Int
  deriving DecidableEq

/-- Zero in `Z[phi]`. -/
def zphiZero : ZPhi := ⟨0, 0⟩

/-- One in `Z[phi]`. -/
def zphiOne : ZPhi := ⟨1, 0⟩

/-- The golden ratio `phi` in `Z[phi]`. -/
def zphiPhi : ZPhi := ⟨0, 1⟩

/-- Addition in `Z[phi]`. -/
def zphiAdd (x y : ZPhi) : ZPhi := ⟨x.re + y.re, x.im + y.im⟩

/-- Negation in `Z[phi]`. -/
def zphiNeg (x : ZPhi) : ZPhi := ⟨-x.re, -x.im⟩

/-- Subtraction in `Z[phi]`. -/
def zphiSub (x y : ZPhi) : ZPhi := ⟨x.re - y.re, x.im - y.im⟩

/-- Multiplication in `Z[phi]` using `phi^2 = 1 + phi`. -/
def zphiMul (x y : ZPhi) : ZPhi :=
  ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩

/-- Integer embedding into `Z[phi]`. -/
def zphiOfInt (n : Int) : ZPhi := ⟨n, 0⟩

/-- Identity `2 x 2` matrix over `Z[phi]`. -/
def mat2OneZPhi : Mat2 ZPhi := ⟨zphiOne, zphiZero, zphiZero, zphiOne⟩

/-- Multiplication of `2 x 2` matrices over `Z[phi]`. -/
def mat2MulZPhi (X Y : Mat2 ZPhi) : Mat2 ZPhi where
  a11 := zphiAdd (zphiMul X.a11 Y.a11) (zphiMul X.a12 Y.a21)
  a12 := zphiAdd (zphiMul X.a11 Y.a12) (zphiMul X.a12 Y.a22)
  a21 := zphiAdd (zphiMul X.a21 Y.a11) (zphiMul X.a22 Y.a21)
  a22 := zphiAdd (zphiMul X.a21 Y.a12) (zphiMul X.a22 Y.a22)

/-- Natural-number power of a `2 x 2` matrix over `Z[phi]`. -/
def mat2PowZPhi (X : Mat2 ZPhi) : Nat → Mat2 ZPhi
  | 0 => mat2OneZPhi
  | n + 1 => mat2MulZPhi (mat2PowZPhi X n) X

/-- First reflection of the `I_2(5)` Cartan pair over `Z[phi]`. -/
def i25S1 : Mat2 ZPhi := ⟨zphiNeg zphiOne, zphiPhi, zphiZero, zphiOne⟩

/-- Second reflection of the `I_2(5)` Cartan pair over `Z[phi]`. -/
def i25S2 : Mat2 ZPhi := ⟨zphiOne, zphiZero, zphiPhi, zphiNeg zphiOne⟩

/-- Coxeter element `s_1 s_2` of `I_2(5)` over `Z[phi]`. -/
def i25Cox : Mat2 ZPhi := mat2MulZPhi i25S1 i25S2

/-- The dihedral Coxeter group `I_2(5) = D_5` of order `10`, represented as `(k, refl)` for `s^refl * r^k`. -/
structure D5 where
  rot : Fin 5
  refl : Bool
  deriving DecidableEq

/-- Identity element of `D_5`. -/
def d5One : D5 := ⟨⟨0, by decide⟩, false⟩

/-- Multiplication in `D_5` with relation `s * r = r^{-1} * s`. -/
def d5Mul (x y : D5) : D5 :=
  if y.refl then
    ⟨⟨(5 - x.rot.val + y.rot.val) % 5, Nat.mod_lt _ (by decide)⟩, !x.refl⟩
  else
    ⟨⟨(x.rot.val + y.rot.val) % 5, Nat.mod_lt _ (by decide)⟩, x.refl⟩

/-- Inverse in `D_5`. -/
def d5Inv (x : D5) : D5 :=
  if x.refl then x
  else ⟨⟨(5 - x.rot.val) % 5, Nat.mod_lt _ (by decide)⟩, false⟩

/-- Rotation generator `r` of `D_5`. -/
def d5R : D5 := ⟨⟨1, by decide⟩, false⟩

/-- Reflection generator `s` of `D_5`. -/
def d5S : D5 := ⟨⟨0, by decide⟩, true⟩

/-- Complete enumeration of the `10` elements of `D_5`. -/
def d5Elems : List D5 :=
  [ ⟨⟨0, by decide⟩, false⟩, ⟨⟨1, by decide⟩, false⟩, ⟨⟨2, by decide⟩, false⟩,
    ⟨⟨3, by decide⟩, false⟩, ⟨⟨4, by decide⟩, false⟩,
    ⟨⟨0, by decide⟩, true⟩,  ⟨⟨1, by decide⟩, true⟩,  ⟨⟨2, by decide⟩, true⟩,
    ⟨⟨3, by decide⟩, true⟩,  ⟨⟨4, by decide⟩, true⟩ ]

/-- Trivial character `1` of `D_5`. -/
def chiTriv (_ : D5) : ZPhi := zphiOne

/-- Sign character `eps` of `D_5`. -/
def chiSign (x : D5) : ZPhi := if x.refl then zphiNeg zphiOne else zphiOne

/-- Defining 2-dimensional irreducible reflection character `R_1` of `I_2(5) = D_5`. -/
def chiR1 (x : D5) : ZPhi :=
  if x.refl then zphiZero
  else match x.rot.val with
    | 0 => zphiOfInt 2
    | 1 => zphiSub zphiPhi zphiOne
    | 2 => zphiNeg zphiPhi
    | 3 => zphiNeg zphiPhi
    | _ => zphiSub zphiPhi zphiOne

/-- Galois-conjugate 2-dimensional irreducible character `R_2` of `I_2(5) = D_5`. -/
def chiR2 (x : D5) : ZPhi :=
  if x.refl then zphiZero
  else match x.rot.val with
    | 0 => zphiOfInt 2
    | 1 => zphiNeg zphiPhi
    | 2 => zphiSub zphiPhi zphiOne
    | 3 => zphiSub zphiPhi zphiOne
    | _ => zphiNeg zphiPhi

/-- Sum of a `Z[phi]`-valued list. -/
def zphiSum : List ZPhi → ZPhi
  | [] => zphiZero
  | x :: xs => zphiAdd x (zphiSum xs)

/-- Unnormalized character inner product `sum_{g in D_5} chi1(g) * chi2(g^{-1})`. -/
def d5Inner (χ₁ χ₂ : D5 → ZPhi) : ZPhi :=
  zphiSum (d5Elems.map (fun g => zphiMul (χ₁ g) (χ₂ (d5Inv g))))

/-- Chebyshev polynomials of the second kind `U_n(x)` over `Z[phi]`. -/
def chebU (x : ZPhi) : Nat → ZPhi
  | 0 => zphiOne
  | 1 => x
  | n + 2 => zphiSub (zphiMul x (chebU x (n + 1))) (chebU x n)

/-- The rank-2 Fibonacci fusion ring `Z[tau] / (tau^2 - tau - 1)`, with `(a, b)` for `a * 1 + b * tau`. -/
structure FibRing where
  c1 : Int
  cTau : Int
  deriving DecidableEq

/-- Addition in the Fibonacci fusion ring. -/
def fibAdd (x y : FibRing) : FibRing := ⟨x.c1 + y.c1, x.cTau + y.cTau⟩

/-- Multiplication in the Fibonacci fusion ring (`tau * tau = 1 + tau`). -/
def fibMul (x y : FibRing) : FibRing :=
  ⟨x.c1 * y.c1 + x.cTau * y.cTau, x.c1 * y.cTau + x.cTau * y.c1 + x.cTau * y.cTau⟩

/-- Quantum dimension homomorphism from the Fibonacci fusion ring to `Z[phi]`. -/
def fibQDim (x : FibRing) : ZPhi := ⟨x.c1, x.cTau⟩

/-- Rank-2 Fibonacci modular `S`-matrix `[[1, phi], [phi, -1]]`. -/
def fibSMatrix : Mat2 ZPhi := ⟨zphiOne, zphiPhi, zphiPhi, zphiNeg zphiOne⟩

/-- Main theorem for mo-81495: Crystallographic obstruction for non-crystallographic Coxeter groups,
`I_2(5)` realization and tensor-square decomposition, and Fibonacci modular datum. -/
theorem main :
    -- Part 1: Crystallographic restriction for integer Cartan reflection pairs
    ((∀ a b : Int,
        mat2PowInt (cartanS1Int a) 2 = mat2OneInt ∧
        mat2PowInt (cartanS2Int b) 2 = mat2OneInt ∧
        mat2TrInt (cartanCoxInt a b) = a * b - 2 ∧
        mat2DetInt (cartanCoxInt a b) = 1) ∧
     (∀ a b : Int, (a = 0 ↔ b = 0) →
        (a * b = 0 → mat2PowInt (cartanCoxInt a b) 2 = mat2OneInt) ∧
        (a * b = 1 → mat2PowInt (cartanCoxInt a b) 3 = mat2OneInt ∧
                      mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt) ∧
        (a * b = 2 → mat2PowInt (cartanCoxInt a b) 4 = mat2OneInt ∧
                      mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt ∧
                      mat2PowInt (cartanCoxInt a b) 3 ≠ mat2OneInt) ∧
        (a * b = 3 → mat2PowInt (cartanCoxInt a b) 6 = mat2OneInt ∧
                      mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt ∧
                      mat2PowInt (cartanCoxInt a b) 3 ≠ mat2OneInt ∧
                      mat2PowInt (cartanCoxInt a b) 4 ≠ mat2OneInt ∧
                      mat2PowInt (cartanCoxInt a b) 5 ≠ mat2OneInt)) ∧
     (∀ a b : Int, a * b ≠ 0 → a * b ≠ 1 → a * b ≠ 2 → a * b ≠ 3 →
        ∀ n : Nat, 1 ≤ n → mat2PowInt (cartanCoxInt a b) n ≠ mat2OneInt) ∧
     (∀ a b : Int, ∀ m : Nat, 1 ≤ m →
        cartanCoxInt a b ≠ mat2OneInt →
        mat2PowInt (cartanCoxInt a b) m = mat2OneInt →
        (∀ k : Nat, 1 ≤ k → k < m → mat2PowInt (cartanCoxInt a b) k ≠ mat2OneInt) →
        m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6) ∧
     (∀ p q : Int, q ≠ 0 → p * p - 3 * p * q + q * q ≠ 0)) ∧
    -- Part 2: Realization of I_2(5) over Z[phi]
    (mat2PowZPhi i25S1 2 = mat2OneZPhi ∧
     mat2PowZPhi i25S2 2 = mat2OneZPhi ∧
     mat2PowZPhi i25Cox 5 = mat2OneZPhi ∧
     mat2PowZPhi i25Cox 1 ≠ mat2OneZPhi ∧
     mat2PowZPhi i25Cox 2 ≠ mat2OneZPhi ∧
     mat2PowZPhi i25Cox 3 ≠ mat2OneZPhi ∧
     mat2PowZPhi i25Cox 4 ≠ mat2OneZPhi) ∧
    -- Part 3: Character table and tensor-square decomposition of I_2(5) = D_5
    (d5Elems.length = 10 ∧
     (∀ x : D5, x ∈ d5Elems) ∧
     d5Mul d5S d5S = d5One ∧
     d5Mul d5R (d5Mul d5R (d5Mul d5R (d5Mul d5R d5R))) = d5One ∧
     d5Mul d5S (d5Mul d5R d5S) = d5Inv d5R ∧
     (∀ g x : D5,
        chiTriv (d5Mul (d5Mul g x) (d5Inv g)) = chiTriv x ∧
        chiSign (d5Mul (d5Mul g x) (d5Inv g)) = chiSign x ∧
        chiR1 (d5Mul (d5Mul g x) (d5Inv g)) = chiR1 x ∧
        chiR2 (d5Mul (d5Mul g x) (d5Inv g)) = chiR2 x) ∧
     (d5Inner chiTriv chiTriv = zphiOfInt 10 ∧ d5Inner chiSign chiSign = zphiOfInt 10 ∧
      d5Inner chiR1 chiR1 = zphiOfInt 10 ∧ d5Inner chiR2 chiR2 = zphiOfInt 10 ∧
      d5Inner chiTriv chiSign = zphiZero ∧ d5Inner chiTriv chiR1 = zphiZero ∧
      d5Inner chiTriv chiR2 = zphiZero ∧ d5Inner chiSign chiR1 = zphiZero ∧
      d5Inner chiSign chiR2 = zphiZero ∧ d5Inner chiR1 chiR2 = zphiZero) ∧
     (∀ x : D5,
        zphiMul (chiR1 x) (chiR1 x) = zphiAdd (zphiAdd (chiTriv x) (chiSign x)) (chiR2 x) ∧
        zphiMul (chiR2 x) (chiR2 x) = zphiAdd (zphiAdd (chiTriv x) (chiSign x)) (chiR1 x) ∧
        zphiMul (chiR1 x) (chiR2 x) = zphiAdd (chiR1 x) (chiR2 x))) ∧
    -- Part 4: Temperley-Lieb truncation at delta = phi and Fibonacci modular datum
    (chebU zphiPhi 0 = zphiOne ∧
     chebU zphiPhi 1 = zphiPhi ∧
     chebU zphiPhi 2 = zphiPhi ∧
     chebU zphiPhi 3 = zphiOne ∧
     chebU zphiPhi 4 = zphiZero ∧
     (∀ x y : FibRing,
        fibQDim (fibAdd x y) = zphiAdd (fibQDim x) (fibQDim y) ∧
        fibQDim (fibMul x y) = zphiMul (fibQDim x) (fibQDim y) ∧
        fibMul x y = fibMul y x) ∧
     (∀ x y z : FibRing, fibMul (fibMul x y) z = fibMul x (fibMul y z)) ∧
     mat2MulZPhi fibSMatrix fibSMatrix =
       ⟨zphiAdd zphiOne (zphiMul zphiPhi zphiPhi), zphiZero,
        zphiZero, zphiAdd zphiOne (zphiMul zphiPhi zphiPhi)⟩) := by
  sorry

end OMA.S_mo_81495
