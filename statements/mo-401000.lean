import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The quadratic null ideal and the ordinary kernel of a completely positive map

Source: https://mathoverflow.net/questions/401000

The quadratic null ideal of a matrix completely positive map consists of the matrices
annihilating every Kraus range. The example below is an extreme unital completely positive
map whose quadratic null ideal is zero and whose ordinary linear kernel is nonzero.
Extremality is stated for the positive Choi matrices with identity partial trace.
-/

namespace OMA.S_mo_401000

open Matrix
open scoped BigOperators ComplexOrder

/-- Complex square matrices of a given dimension. -/
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The finite-dimensional completely positive map defined by its Kraus operators. -/
def krausMap {n m r : ℕ} (K : Fin r → Matrix (Fin n) (Fin m) ℂ)
    (A : Square n) : Square m :=
  ∑ k, (K k)ᴴ * A * K k

/-- Two Kraus matrices for the example from dimension three to dimension two. -/
noncomputable def twoKraus (k : Fin 2) : Matrix (Fin 3) (Fin 2) ℂ :=
  fun i j =>
    if k = 0 then
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 / 3 else 0
    else
      if (i = 0 ∨ i = 2) ∧ j = 1 then 2 / 3 else 0

/-- Matrices on the input-output Choi index. -/
abbrev Choi := Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ

/-- Conjugated entries of the two Kraus matrices as the columns of a single matrix. -/
noncomputable def krausColumns : Matrix (Fin 3 × Fin 2) (Fin 2) ℂ :=
  fun p k => star (twoKraus k p.1 p.2)

/-- The Choi matrix for the map `krausMap twoKraus`. -/
noncomputable def exampleChoi : Choi := krausColumns * krausColumnsᴴ

/-- Partial trace over the three-dimensional input of a Choi matrix. -/
def marginal (C : Choi) : Square 2 :=
  fun a b => ∑ i : Fin 3, C (i, a) (i, b)

/-- The quadratic nullspace is determined by the Kraus ranges. The example is an extreme
unital map for which its quadratic nullspace is strictly smaller than its linear kernel. -/
theorem main :
    (∀ (n m r : ℕ) (K : Fin r → Matrix (Fin n) (Fin m) ℂ) (A : Square n),
      krausMap K (Aᴴ * A) = 0 ↔ ∀ k, A * K k = 0) ∧
    krausMap twoKraus 1 = 1 ∧
    (∀ A : Square 3, krausMap twoKraus (Aᴴ * A) = 0 → A = 0) ∧
    (∃ A : Square 3, A ≠ 0 ∧ A.IsHermitian ∧ krausMap twoKraus A = 0 ∧
      krausMap twoKraus (A * A) ≠ 0) ∧
    (∀ (i j : Fin 3) (a b : Fin 2),
      exampleChoi (i, a) (j, b) = krausMap twoKraus (Matrix.single i j 1) a b) ∧
    exampleChoi.PosSemidef ∧ marginal exampleChoi = 1 ∧
    (∀ D E : Choi, D.PosSemidef → E.PosSemidef →
      marginal D = 1 → marginal E = 1 → D + E = exampleChoi + exampleChoi →
      D = exampleChoi ∧ E = exampleChoi) := by
  sorry

end OMA.S_mo_401000
