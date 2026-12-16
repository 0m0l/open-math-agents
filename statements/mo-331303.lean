import Mathlib.Logic.Basic

namespace OMA.S_mo_331303

/-- Two-by-two integer matrices acting on the rank-2 root lattice. -/
structure Mat2Z where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
deriving DecidableEq

/-- Identity 2x2 integer matrix. -/
def matIdZ : Mat2Z := ⟨1, 0, 0, 1⟩

/-- Matrix multiplication for 2x2 integer matrices. -/
def matMulZ (A B : Mat2Z) : Mat2Z :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21,
   A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21,
   A.a21 * B.a12 + A.a22 * B.a22⟩

/-- Non-negative integer power of a 2x2 integer matrix. -/
def matPowZ (A : Mat2Z) : Nat → Mat2Z
  | 0 => matIdZ
  | k + 1 => matMulZ (matPowZ A k) A

/-- Simple reflection s1 for the rank-2 generalized Cartan matrix [[2, -a], [-b, 2]]. -/
def cartanS1 (a : Nat) : Mat2Z := ⟨-1, (a : Int), 0, 1⟩

/-- Simple reflection s2 for the rank-2 generalized Cartan matrix [[2, -a], [-b, 2]]. -/
def cartanS2 (b : Nat) : Mat2Z := ⟨1, 0, (b : Int), -1⟩

/-- Coxeter element s1 * s2 for the rank-2 generalized Cartan matrix [[2, -a], [-b, 2]]. -/
def cartanRot (a b : Nat) : Mat2Z := matMulZ (cartanS1 a) (cartanS2 b)

/-- The golden-ratio ring Z[phi] = Z[x]/(x^2 - x - 1), represented as a + b * phi. -/
structure ZPhi where
  a : Int
  b : Int
deriving DecidableEq

/-- Zero element of Z[phi]. -/
def ZPhi.zero : ZPhi := ⟨0, 0⟩

/-- Multiplicative identity of Z[phi]. -/
def ZPhi.one : ZPhi := ⟨1, 0⟩

/-- The golden ratio generator phi = (1 + sqrt 5) / 2 in Z[phi]. -/
def ZPhi.phi : ZPhi := ⟨0, 1⟩

/-- Canonical ring embedding Z -> Z[phi]. -/
def ZPhi.ofInt (n : Int) : ZPhi := ⟨n, 0⟩

/-- Addition in Z[phi]. -/
def ZPhi.add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩

/-- Subtraction in Z[phi]. -/
def ZPhi.sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩

/-- Multiplication in Z[phi] using phi^2 = phi + 1. -/
def ZPhi.mul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

/-- Strong semiring positivity in Z_{>=0}[phi], implying non-negativity in R since phi > 0. -/
def ZPhi.InNatPhi (x : ZPhi) : Prop := x.a ≥ 0 ∧ x.b ≥ 0

/-- Two-by-two matrices over Z[phi]. -/
structure Mat2ZPhi where
  a11 : ZPhi
  a12 : ZPhi
  a21 : ZPhi
  a22 : ZPhi
deriving DecidableEq

/-- Identity 2x2 matrix over Z[phi]. -/
def matIdZPhi : Mat2ZPhi := ⟨ZPhi.one, ZPhi.zero, ZPhi.zero, ZPhi.one⟩

/-- Matrix multiplication over Z[phi]. -/
def matMulZPhi (A B : Mat2ZPhi) : Mat2ZPhi :=
  ⟨ZPhi.add (ZPhi.mul A.a11 B.a11) (ZPhi.mul A.a12 B.a21),
   ZPhi.add (ZPhi.mul A.a11 B.a12) (ZPhi.mul A.a12 B.a22),
   ZPhi.add (ZPhi.mul A.a21 B.a11) (ZPhi.mul A.a22 B.a21),
   ZPhi.add (ZPhi.mul A.a21 B.a12) (ZPhi.mul A.a22 B.a22)⟩

/-- Non-negative integer power of a 2x2 matrix over Z[phi]. -/
def matPowZPhi (A : Mat2ZPhi) : Nat → Mat2ZPhi
  | 0 => matIdZPhi
  | k + 1 => matMulZPhi (matPowZPhi A k) A

/-- Simple reflection s1 of the non-crystallographic dihedral group I2(5) over Z[phi]. -/
def i25S1 : Mat2ZPhi := ⟨ZPhi.ofInt (-1), ZPhi.phi, ZPhi.zero, ZPhi.one⟩

/-- Simple reflection s2 of the non-crystallographic dihedral group I2(5) over Z[phi]. -/
def i25S2 : Mat2ZPhi := ⟨ZPhi.one, ZPhi.zero, ZPhi.phi, ZPhi.ofInt (-1)⟩

/-- Coxeter element s1 * s2 of I2(5) over Z[phi]. -/
def i25Rot : Mat2ZPhi := matMulZPhi i25S1 i25S2

/-- The 10 elements of the non-crystallographic Coxeter group I2(5). -/
inductive I25
  | e | s1 | s2 | s12 | s21 | s121 | s212 | s1212 | s2121 | w0
deriving DecidableEq

/-- Coxeter length function on I2(5). -/
def lenI25 : I25 → Nat
  | .e => 0
  | .s1 | .s2 => 1
  | .s12 | .s21 => 2
  | .s121 | .s212 => 3
  | .s1212 | .s2121 => 4
  | .w0 => 5

/-- Geometric reflection representation I2(5) -> GL_2(Z[phi]). -/
def repI25 : I25 → Mat2ZPhi
  | .e => matIdZPhi
  | .s1 => i25S1
  | .s2 => i25S2
  | .s12 => matMulZPhi i25S1 i25S2
  | .s21 => matMulZPhi i25S2 i25S1
  | .s121 => matMulZPhi (matMulZPhi i25S1 i25S2) i25S1
  | .s212 => matMulZPhi (matMulZPhi i25S2 i25S1) i25S2
  | .s1212 => matMulZPhi (matMulZPhi (matMulZPhi i25S1 i25S2) i25S1) i25S2
  | .s2121 => matMulZPhi (matMulZPhi (matMulZPhi i25S2 i25S1) i25S2) i25S1
  | .w0 => matMulZPhi (matMulZPhi (matMulZPhi (matMulZPhi i25S1 i25S2) i25S1) i25S2) i25S1

/-- Right multiplication by s1 in I2(5). -/
def mulRightS1 : I25 → I25
  | .e => .s1 | .s1 => .e | .s2 => .s21 | .s12 => .s121 | .s21 => .s2
  | .s121 => .s12 | .s212 => .s2121 | .s1212 => .w0 | .s2121 => .s212 | .w0 => .s1212

/-- Right multiplication by s2 in I2(5). -/
def mulRightS2 : I25 → I25
  | .e => .s2 | .s1 => .s12 | .s2 => .e | .s12 => .s1 | .s21 => .s212
  | .s121 => .s1212 | .s212 => .s21 | .s1212 => .s121 | .s2121 => .w0 | .w0 => .s2121

/-- Group multiplication in I2(5). -/
def mulI25 (u : I25) : I25 → I25
  | .e => u
  | .s1 => mulRightS1 u
  | .s2 => mulRightS2 u
  | .s12 => mulRightS2 (mulRightS1 u)
  | .s21 => mulRightS1 (mulRightS2 u)
  | .s121 => mulRightS1 (mulRightS2 (mulRightS1 u))
  | .s212 => mulRightS2 (mulRightS1 (mulRightS2 u))
  | .s1212 => mulRightS2 (mulRightS1 (mulRightS2 (mulRightS1 u)))
  | .s2121 => mulRightS1 (mulRightS2 (mulRightS1 (mulRightS2 u)))
  | .w0 => mulRightS1 (mulRightS2 (mulRightS1 (mulRightS2 (mulRightS1 u))))

/-- Bivariate polynomials/series over Z[phi] in simple roots alpha1, alpha2. -/
abbrev Poly2 := Nat → Nat → ZPhi

/-- Coefficientwise equality of bivariate polynomials over Z[phi]. -/
def PolyEq (p q : Poly2) : Prop := ∀ i j, p i j = q i j

/-- Zero polynomial. -/
def polyZero : Poly2 := fun _ _ => ZPhi.zero

/-- Constant polynomial. -/
def polyConst (c : ZPhi) : Poly2 :=
  fun i j => match i, j with | 0, 0 => c | _, _ => ZPhi.zero

/-- Addition of bivariate polynomials over Z[phi]. -/
def polyAdd (p q : Poly2) : Poly2 := fun i j => ZPhi.add (p i j) (q i j)

/-- Subtraction of bivariate polynomials over Z[phi]. -/
def polySub (p q : Poly2) : Poly2 := fun i j => ZPhi.sub (p i j) (q i j)

/-- Finite sum of Z[phi] values over 0, ..., n - 1. -/
def sumNat (n : Nat) (f : Nat → ZPhi) : ZPhi :=
  match n with
  | 0 => ZPhi.zero
  | k + 1 => ZPhi.add (sumNat k f) (f k)

/-- Cauchy convolution multiplication of bivariate polynomials over Z[phi]. -/
def polyMul (p q : Poly2) : Poly2 :=
  fun i j => sumNat (i + 1) (fun a => sumNat (j + 1) (fun b => ZPhi.mul (p a b) (q (i - a) (j - b))))

/-- The linear polynomial v(alpha_i) in Z[phi][alpha1, alpha2] for v in I2(5). -/
def rootPoly (v : I25) (isAlpha1 : Bool) : Poly2 :=
  let M := repI25 v
  let c1 := if isAlpha1 then M.a11 else M.a12
  let c2 := if isAlpha1 then M.a21 else M.a22
  fun i j => match i, j with | 1, 0 => c1 | 0, 1 => c2 | _, _ => ZPhi.zero

/-- Homogeneity of exact total degree d. -/
def IsHomog (d : Nat) (p : Poly2) : Prop := ∀ i j, i + j ≠ d → p i j = ZPhi.zero

/-- Strong positivity: every monomial coefficient lies in Z_{>=0}[phi]. -/
def PolyInNatPhi (p : Poly2) : Prop := ∀ i j, ZPhi.InNatPhi (p i j)

/-- Sum of a Poly2-valued family over all 10 elements of I2(5). -/
def sumI25 (f : I25 → Poly2) : Poly2 :=
  polyAdd (f .e) (polyAdd (f .s1) (polyAdd (f .s2) (polyAdd (f .s12)
    (polyAdd (f .s21) (polyAdd (f .s121) (polyAdd (f .s212)
      (polyAdd (f .s1212) (polyAdd (f .s2121) (f .w0)))))))))

/-- Kostant-Kumar divided-difference characterization of the equivariant Schubert basis
    in Fun(I2(5), Z[phi][alpha1, alpha2]). -/
def IsKKSchubertBasis (xi : I25 → I25 → Poly2) : Prop :=
  (∀ v, PolyEq (xi .e v) (polyConst ZPhi.one)) ∧
  (∀ w, w ≠ .e → PolyEq (xi w .e) polyZero) ∧
  (∀ w v, PolyEq (polySub (xi w (mulI25 v .s1)) (xi w v))
    (polyMul (rootPoly v true) (if lenI25 (mulI25 w .s1) < lenI25 w then xi (mulI25 w .s1) v else polyZero))) ∧
  (∀ w v, PolyEq (polySub (xi w (mulI25 v .s2)) (xi w v))
    (polyMul (rootPoly v false) (if lenI25 (mulI25 w .s2) < lenI25 w then xi (mulI25 w .s2) v else polyZero)))

/-- Main theorem for mo-331303 (Kac-Moody groups for non-crystallographic root systems):
    (1) Crystallographic restriction: rank-2 integer generalized Cartan reflections
        satisfy (s1 s2)^m = I with m in {2, 3, 4, 6} for ab in {0, 1, 2, 3}, have
        infinite order for ab >= 4, and never realize order 5 over Z.
    (2) Non-crystallographic realization of I2(5) over Z[phi] with non-integral phi.
    (3) Existence and uniqueness of the Kostant-Kumar equivariant Schubert basis of
        H*_T(I2(5)) over Z[phi][alpha1, alpha2], together with homogeneous equivariant
        Schubert structure constants c_{u,v}^w whose every coefficient lies in Z_{>=0}[phi],
        including the strictly positive non-integral ordinary Littlewood-Richardson
        coefficient c_{s1, s1}^{s21} = phi. -/
theorem main :
    (∀ a b : Nat, (a = 0 ↔ b = 0) →
      matPowZ (cartanS1 a) 2 = matIdZ ∧
      matPowZ (cartanS2 b) 2 = matIdZ ∧
      (a * b = 0 → matPowZ (cartanRot a b) 2 = matIdZ) ∧
      (a * b = 1 → matPowZ (cartanRot a b) 3 = matIdZ ∧ cartanRot a b ≠ matIdZ) ∧
      (a * b = 2 → matPowZ (cartanRot a b) 4 = matIdZ ∧ matPowZ (cartanRot a b) 2 ≠ matIdZ) ∧
      (a * b = 3 → matPowZ (cartanRot a b) 6 = matIdZ ∧
        matPowZ (cartanRot a b) 2 ≠ matIdZ ∧ matPowZ (cartanRot a b) 3 ≠ matIdZ) ∧
      (a * b ≥ 4 → ∀ k : Nat, k ≥ 1 → matPowZ (cartanRot a b) k ≠ matIdZ) ∧
      ¬ (matPowZ (cartanRot a b) 5 = matIdZ ∧ cartanRot a b ≠ matIdZ)) ∧
    (ZPhi.mul ZPhi.phi ZPhi.phi = ZPhi.add ZPhi.phi ZPhi.one ∧
      (∀ n : Int, ZPhi.phi ≠ ZPhi.ofInt n) ∧
      (∀ u v : I25, repI25 (mulI25 u v) = matMulZPhi (repI25 u) (repI25 v)) ∧
      (∀ u v : I25, repI25 u = repI25 v → u = v) ∧
      matPowZPhi i25S1 2 = matIdZPhi ∧
      matPowZPhi i25S2 2 = matIdZPhi ∧
      matPowZPhi i25Rot 5 = matIdZPhi ∧
      matPowZPhi i25Rot 1 ≠ matIdZPhi ∧
      matPowZPhi i25Rot 2 ≠ matIdZPhi ∧
      matPowZPhi i25Rot 3 ≠ matIdZPhi ∧
      matPowZPhi i25Rot 4 ≠ matIdZPhi) ∧
    (∃ xi : I25 → I25 → Poly2,
      IsKKSchubertBasis xi ∧
      (∀ xi' : I25 → I25 → Poly2, IsKKSchubertBasis xi' → ∀ w v, PolyEq (xi' w v) (xi w v)) ∧
      (∃ c : I25 → I25 → I25 → Poly2,
        (∀ u v x : I25, PolyEq (polyMul (xi u x) (xi v x)) (sumI25 (fun w => polyMul (c u v w) (xi w x)))) ∧
        (∀ u v w : I25,
          (lenI25 u + lenI25 v < lenI25 w → PolyEq (c u v w) polyZero) ∧
          (lenI25 w ≤ lenI25 u + lenI25 v → IsHomog (lenI25 u + lenI25 v - lenI25 w) (c u v w))) ∧
        (∀ u v w : I25, PolyInNatPhi (c u v w)) ∧
        PolyEq (c .s1 .s1 .s21) (polyConst ZPhi.phi))) := by
  sorry

end OMA.S_mo_331303
