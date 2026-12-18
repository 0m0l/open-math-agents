import Mathlib.Tactic.Ring

namespace OMA.S_mo_362613

/-- A 2x2 rational matrix representing the Sen operator of a 2-dimensional
    p-adic Galois representation attached to a finite-slope overconvergent
    p-adic eigenform. -/
structure Mat2 where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

/-- The zero 2x2 matrix. -/
def Mat2.zero : Mat2 := ⟨0, 0, 0, 0⟩

/-- The 2x2 identity matrix. -/
def Mat2.id : Mat2 := ⟨1, 0, 0, 1⟩

/-- Addition of 2x2 matrices. -/
def Mat2.add (M N : Mat2) : Mat2 :=
  ⟨M.a + N.a, M.b + N.b, M.c + N.c, M.d + N.d⟩

/-- Multiplication of 2x2 matrices. -/
def Mat2.mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c,
   M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c,
   M.c * N.b + M.d * N.d⟩

/-- Natural-number powers of a 2x2 matrix. -/
def Mat2.pow (M : Mat2) : Nat → Mat2
  | 0 => Mat2.id
  | n + 1 => Mat2.mul (Mat2.pow M n) M

/-- The diagonal 2x2 matrix with diagonal entries `x` and `y`. -/
def Mat2.diag (x y : Rat) : Mat2 := ⟨x, 0, 0, y⟩

/-- The trace of a 2x2 matrix. -/
def Mat2.trace (M : Mat2) : Rat := M.a + M.d

/-- The determinant of a 2x2 matrix. -/
def Mat2.det (M : Mat2) : Rat := M.a * M.d - M.b * M.c

/-- A 2-dimensional Sen operator `Θ` has Hodge-Tate-Sen weights `{0, k - 1}`
    when its characteristic polynomial is `T (T - (k - 1))`, i.e., trace `k - 1`
    and determinant `0`. -/
def HasHodgeTateSenWeights (Θ : Mat2) (k : Nat) : Prop :=
  Θ.trace = (k : Rat) - 1 ∧ Θ.det = 0

/-- By Sen's criterion, a 2-dimensional p-adic representation is Hodge-Tate iff
    its Sen operator `Θ` is semisimple (diagonalizable) with integer eigenvalues. -/
def IsHodgeTate (Θ : Mat2) : Prop :=
  ∃ (P Q : Mat2) (w₁ w₂ : Int),
    Mat2.mul P Q = Mat2.id ∧
    Mat2.mul Q P = Mat2.id ∧
    Mat2.mul (Mat2.mul Q Θ) P = Mat2.diag (w₁ : Rat) (w₂ : Rat)

/-- A weight-1 Sen operator has finite local monodromy (as in a classical
    Deligne-Serre Artin representation) when `I + Θ` has finite multiplicative order. -/
def HasFiniteMonodromy (Θ : Mat2) : Prop :=
  ∃ m : Nat, 0 < m ∧ Mat2.pow (Mat2.add Mat2.id Θ) m = Mat2.id

/-- A weight-1 trianguline Sen operator arises as an extension of two rank-1
    weight-0 Sen modules, hence is strictly upper-triangular in a trianguline basis. -/
def IsTriangulineWeight1 (Θ : Mat2) : Prop :=
  Θ.a = 0 ∧ Θ.c = 0 ∧ Θ.d = 0

/-- MathOverflow 362613:
    For finite-slope overconvergent p-adic eigenforms of integer weight `k`:
    1. If `k > 1`, the distinct Hodge-Tate-Sen weights `{0, k - 1}` force the
       Sen operator to be semisimple, so the representation is always Hodge-Tate.
    2. If `k = 1` and the eigenform is classical (finite local monodromy), the
       representation is always Hodge-Tate.
    3. In weight `k = 1`, a Sen operator with weights `{0, 0}` is Hodge-Tate
       if and only if it is zero.
    4. Consequently, for nonclassical finite-slope overconvergent eigenforms of
       weight `1`, the associated representation is NOT necessarily Hodge-Tate:
       there exists a trianguline weight-1 Sen operator that is not Hodge-Tate. -/
theorem main :
    (∀ (k : Nat) (Θ : Mat2), 1 < k → HasHodgeTateSenWeights Θ k → IsHodgeTate Θ) ∧
    (∀ (Θ : Mat2), HasHodgeTateSenWeights Θ 1 → HasFiniteMonodromy Θ → IsHodgeTate Θ) ∧
    (∀ (Θ : Mat2), HasHodgeTateSenWeights Θ 1 → (IsHodgeTate Θ ↔ Θ = Mat2.zero)) ∧
    ¬ (∀ (Θ : Mat2), HasHodgeTateSenWeights Θ 1 → IsTriangulineWeight1 Θ → IsHodgeTate Θ) := by
  sorry

end OMA.S_mo_362613
