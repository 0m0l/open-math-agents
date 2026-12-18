import Mathlib.Tactic.Ring

namespace OMA.S_mo_393719

/-- An Eisenstein integer `re + im * ω` in `Z[ω]` where `ω^2 + ω + 1 = 0`,
    providing a primitive cube root of unity `ω` (`ω^3 = 1`). -/
structure Eisenstein where
  re : Int
  im : Int

/-- Zero in `Z[ω]`. -/
def Eis.zero : Eisenstein := ⟨0, 0⟩

/-- One in `Z[ω]`. -/
def Eis.one : Eisenstein := ⟨1, 0⟩

/-- The primitive cube root of unity `ω` in `Z[ω]`. -/
def Eis.omega : Eisenstein := ⟨0, 1⟩

/-- `ω^2 = -1 - ω = ω^{-1}` in `Z[ω]`. -/
def Eis.omega2 : Eisenstein := ⟨-1, -1⟩

/-- Addition in `Z[ω]`. -/
def Eis.add (x y : Eisenstein) : Eisenstein :=
  ⟨x.re + y.re, x.im + y.im⟩

/-- Subtraction in `Z[ω]`. -/
def Eis.sub (x y : Eisenstein) : Eisenstein :=
  ⟨x.re - y.re, x.im - y.im⟩

/-- Multiplication in `Z[ω]` using `ω^2 = -1 - ω`. -/
def Eis.mul (x y : Eisenstein) : Eisenstein :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩

/-- A `3 x 3` matrix over `Z[ω]`. -/
def Mat3 : Type := Fin 3 → Fin 3 → Eisenstein

/-- The scalar `3 x 3` matrix `c * I_3`. -/
def Mat3.scalar (c : Eisenstein) : Mat3 :=
  fun i j => if i.val = j.val then c else Eis.zero

/-- The `3 x 3` identity matrix `I_3`. -/
def Mat3.id : Mat3 := Mat3.scalar Eis.one

/-- Subtraction of `3 x 3` matrices. -/
def Mat3.sub (A B : Mat3) : Mat3 :=
  fun i j => Eis.sub (A i j) (B i j)

/-- Scalar multiplication of a `3 x 3` matrix by an Eisenstein integer. -/
def Mat3.smul (c : Eisenstein) (A : Mat3) : Mat3 :=
  fun i j => Eis.mul c (A i j)

/-- Multiplication of `3 x 3` matrices over `Z[ω]`. -/
def Mat3.mul (A B : Mat3) : Mat3 :=
  fun i j =>
    Eis.add (Eis.add (Eis.mul (A i ⟨0, by decide⟩) (B ⟨0, by decide⟩ j))
                     (Eis.mul (A i ⟨1, by decide⟩) (B ⟨1, by decide⟩ j)))
            (Eis.mul (A i ⟨2, by decide⟩) (B ⟨2, by decide⟩ j))

/-- The cube `A^3` of a `3 x 3` matrix. -/
def Mat3.cube (A : Mat3) : Mat3 :=
  Mat3.mul (Mat3.mul A A) A

/-- Generator `K = diag(1, ω, ω^2)` of the 3-dimensional De Concini-Kac cyclic
    representation of `U_ω(sl_2)` at the cube root of unity `ω`. -/
def Kmat : Mat3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Eis.one
  | 1, 1 => Eis.omega
  | 2, 2 => Eis.omega2
  | _, _ => Eis.zero

/-- Inverse generator `K^{-1} = diag(1, ω^2, ω)`. -/
def KinvMat : Mat3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Eis.one
  | 1, 1 => Eis.omega2
  | 2, 2 => Eis.omega
  | _, _ => Eis.zero

/-- Generator `F(b)` of the De Concini-Kac cyclic representation with
    dressing-orbit parameter `b ∈ Z[ω]`. -/
def Fmat (b : Eisenstein) : Mat3 := fun i j =>
  match i.val, j.val with
  | 1, 0 => Eis.one
  | 2, 1 => Eis.one
  | 0, 2 => b
  | _, _ => Eis.zero

/-- Generator `E(a, b)` of the De Concini-Kac cyclic representation with
    dressing-orbit parameters `a, b ∈ Z[ω]`. -/
def Emat (a b : Eisenstein) : Mat3 := fun i j =>
  match i.val, j.val with
  | 0, 1 => Eis.mul a b
  | 1, 2 => Eis.add (Eis.mul a b) Eis.one
  | 2, 0 => a
  | _, _ => Eis.zero

/-- MathOverflow 393719 (Quantum orbit method at roots of unity — De Concini-Kac
    cyclic representations and Frobenius center of `U_ω(sl_2)` at `l = 3`):
    1. `ω` is a primitive cube root of unity in `Z[ω]` with `ω - ω^2 ≠ 0`.
    2. For all dressing-orbit parameters `a, b ∈ Z[ω]`, the `3 x 3` matrices
       `K`, `K^{-1}`, `E(a, b)`, `F(b)` satisfy the exact defining relations of
       the quantum group `U_ω(sl_2)`.
    3. Their cubes `E(a, b)^3`, `F(b)^3`, `K^3` act as explicit central scalars
       parameterizing points of the Poisson-Lie dual / dressing-orbit spectrum
       `Spec(Z_0)` and commute with all `3 x 3` matrices.
    4. The representation is genuinely non-abelian (`K * F(b) ≠ F(b) * K` for
       every `b ∈ Z[ω]`). -/
theorem main :
    (Eis.mul (Eis.mul Eis.omega Eis.omega) Eis.omega = Eis.one ∧
     Eis.omega ≠ Eis.one ∧
     Eis.sub Eis.omega Eis.omega2 ≠ Eis.zero) ∧
    (∀ a b : Eisenstein,
      Mat3.mul Kmat KinvMat = Mat3.id ∧
      Mat3.mul KinvMat Kmat = Mat3.id ∧
      Mat3.mul Kmat (Emat a b) = Mat3.smul Eis.omega2 (Mat3.mul (Emat a b) Kmat) ∧
      Mat3.mul Kmat (Fmat b) = Mat3.smul Eis.omega (Mat3.mul (Fmat b) Kmat) ∧
      Mat3.smul (Eis.sub Eis.omega Eis.omega2)
        (Mat3.sub (Mat3.mul (Emat a b) (Fmat b)) (Mat3.mul (Fmat b) (Emat a b))) =
        Mat3.sub Kmat KinvMat) ∧
    (∀ a b : Eisenstein,
      Mat3.cube (Emat a b) =
        Mat3.scalar (Eis.mul (Eis.mul (Eis.mul a a) b) (Eis.add (Eis.mul a b) Eis.one)) ∧
      Mat3.cube (Fmat b) = Mat3.scalar b ∧
      Mat3.cube Kmat = Mat3.id ∧
      ∀ M : Mat3,
        Mat3.mul (Mat3.cube (Emat a b)) M = Mat3.mul M (Mat3.cube (Emat a b)) ∧
        Mat3.mul (Mat3.cube (Fmat b)) M = Mat3.mul M (Mat3.cube (Fmat b)) ∧
        Mat3.mul (Mat3.cube Kmat) M = Mat3.mul M (Mat3.cube Kmat)) ∧
    (∀ b : Eisenstein, Mat3.mul Kmat (Fmat b) ≠ Mat3.mul (Fmat b) Kmat) := by
  sorry

end OMA.S_mo_393719
