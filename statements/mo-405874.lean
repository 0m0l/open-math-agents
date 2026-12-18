import Mathlib.Init

/-!
# Canonical Q-Vector Space for Algebraic Varieties over Q_p (mo-405874)

Formalizes Serre's quaternionic rank-2 obstruction to attaching canonical Q-vector
spaces of the expected rank (e.g. rank 2 for H^1 of an elliptic curve) to algebraic
varieties over Q_p (or F_p-bar), in contrast to the canonical embedding R -> C:

1. **Definite Quaternion Algebra Obstruction**: For any positive integer p > 0
   (modeling the definite quaternion algebra (-1, -p)_Q, such as End^0(E) of a
   supersingular elliptic curve) and any positive denominator D > 0, no rational
   2x2 matrices I/D, J/D in M_2(Q) satisfy I^2 = -D^2 E_2, J^2 = -p D^2 E_2,
   and I J = - J I.
2. **Unconditional Non-Existence of Faithful 2D Q-Representations of Q_8**:
   Even restricting to the finite automorphism subgroup Q_8, no rational 2x2
   matrices I/D, J/D, Z/D satisfy Z^2 = D^2 E_2, Z != D E_2, I^2 = D Z,
   J^2 = D Z, and D (I J) = Z (J I).
3. **Existence Over Q(i) subset C**: Explicit 2x2 matrices over Z[i] satisfy
   I^2 = -E_2, J^2 = -E_2, I J = - J I, and I J != J I (reflecting why the
   canonical embedding R -> C yields a canonical 2D representation).
4. **Existence in Rank 4 Over Q**: For every integer p, the left regular action of
   (-1, -p)_Z on Z^4 gives explicit Z-linear operators I_4, J_4 satisfying
   I_4^2 = -id, J_4^2 = -p id, and I_4 o J_4 = -(J_4 o I_4), showing that the
   obstruction is specific to rank 2.
-/

namespace OMA.S_mo_405874

/-- 2x2 integer matrix multiplication on quadruples `(a, b, c, d)`. -/
def mat2Mul (A B : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a, b, c, d) := A
  let (e, f, g, h) := B
  (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)

/-- Scalar multiplication of a 2x2 integer matrix. -/
def mat2Scale (k : Int) (A : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a, b, c, d) := A
  (k * a, k * b, k * c, k * d)

/-- Scaled 2x2 identity matrix `k * E_2`. -/
def mat2Id (k : Int) : Int × Int × Int × Int :=
  (k, 0, 0, k)

/-- Gaussian integer multiplication on `Int × Int`. -/
def gaussMul (z w : Int × Int) : Int × Int :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Gaussian integer addition on `Int × Int`. -/
def gaussAdd (z w : Int × Int) : Int × Int :=
  (z.1 + w.1, z.2 + w.2)

/-- Gaussian integer negation on `Int × Int`. -/
def gaussNeg (z : Int × Int) : Int × Int :=
  (-z.1, -z.2)

/-- 2x2 matrix multiplication over `Z[i]`. -/
def mat2GMul
    (A B : (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int)) :
    (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int) :=
  let (a, b, c, d) := A
  let (e, f, g, h) := B
  (gaussAdd (gaussMul a e) (gaussMul b g),
   gaussAdd (gaussMul a f) (gaussMul b h),
   gaussAdd (gaussMul c e) (gaussMul d g),
   gaussAdd (gaussMul c f) (gaussMul d h))

/-- Entrywise negation of a 2x2 matrix over `Z[i]`. -/
def mat2GNeg
    (A : (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int)) :
    (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int) :=
  let (a, b, c, d) := A
  (gaussNeg a, gaussNeg b, gaussNeg c, gaussNeg d)

/-- Negated 2x2 identity matrix `-E_2` over `Z[i]`. -/
def mat2GNegId : (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int) :=
  ((-1, 0), (0, 0), (0, 0), (-1, 0))

/-- Scalar multiplication on `Z^4`. -/
def vec4Scale (k : Int) (v : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (x0, x1, x2, x3) := v
  (k * x0, k * x1, k * x2, k * x3)

/-- Main theorem establishing the quaternionic rank-2 obstruction over `Q`,
unconditional non-existence of faithful 2D `Q`-representations of `Q_8`,
existence of a 2D representation over `Z[i]`, and existence of a 4D
representation over `Z`. -/
theorem main :
    -- (1) Definite quaternion algebra (-1, -p)_Q does not embed into M_2(Q)
    (∀ (p D : Int) (I J : Int × Int × Int × Int),
      p > 0 →
      D > 0 →
      mat2Mul I I = mat2Id (-(D * D)) →
      mat2Mul J J = mat2Id (-(p * (D * D))) →
      mat2Mul I J = mat2Scale (-1) (mat2Mul J I) →
      False) ∧
    -- (2) No faithful 2D Q-representation of the quaternion group Q_8 exists
    (∀ (D : Int) (I J Z : Int × Int × Int × Int),
      D > 0 →
      mat2Mul Z Z = mat2Id (D * D) →
      Z ≠ mat2Id D →
      mat2Mul I I = mat2Scale D Z →
      mat2Mul J J = mat2Scale D Z →
      mat2Scale D (mat2Mul I J) = mat2Mul Z (mat2Mul J I) →
      False) ∧
    -- (3) Faithful 2D representation of Q_8 exists over Z[i] subset C
    (∃ I J : (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int),
      mat2GMul I I = mat2GNegId ∧
      mat2GMul J J = mat2GNegId ∧
      mat2GMul I J = mat2GNeg (mat2GMul J I) ∧
      mat2GMul I J ≠ mat2GMul J I) ∧
    -- (4) Rank-4 Z-representation of (-1, -p)_Z exists for every integer p
    (∀ p : Int,
      ∃ I4 J4 : (Int × Int × Int × Int) → (Int × Int × Int × Int),
        (∀ v, I4 (I4 v) = vec4Scale (-1) v) ∧
        (∀ v, J4 (J4 v) = vec4Scale (-p) v) ∧
        (∀ v, I4 (J4 v) = vec4Scale (-1) (J4 (I4 v)))) := by
  sorry

end OMA.S_mo_405874
