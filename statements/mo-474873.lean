import Mathlib

/-!
# Simultaneous compression of Hermitian matrices

Source: https://mathoverflow.net/questions/474873
Credit: Michał Jan (MathOverflow question).

To test a factorization D = d · m, put the matrix coordinates in
Fin d × Fin m. The family admits a unitary change of basis to
a_i ⊗ I_m precisely when its joint commutant contains a system of
m-by-m matrix units summing to the identity along the diagonal.
Given the units, choose an orthonormal basis of the range of a single
diagonal unit and transport it to the other ranges by the off-diagonal
units. This gives the unitary basis. The smallest d corresponds to
the largest admissible m among the divisors of D.
-/

namespace OMA.S_mo_474873

abbrev Mat (I : Type) := Matrix I I ℂ

def HasTensorForm {d m N : ℕ} (A : Fin N → Mat (Fin d × Fin m)) : Prop :=
  ∃ U : Mat (Fin d × Fin m),
    U * U.conjTranspose = 1 ∧ U.conjTranspose * U = 1 ∧
    ∃ B : Fin N → Mat (Fin d),
      (∀ i, (B i).conjTranspose = B i) ∧
      ∀ i, U * A i * U.conjTranspose = Matrix.kronecker (B i) (1 : Mat (Fin m))

def HasMatrixUnits {d m N : ℕ} (A : Fin N → Mat (Fin d × Fin m)) : Prop :=
  ∃ E : Fin m → Fin m → Mat (Fin d × Fin m),
    (∀ a b c e, E a b * E c e = if b = c then E a e else 0) ∧
    (∀ a b, (E a b).conjTranspose = E b a) ∧
    (∑ a, E a a) = 1 ∧
    ∀ i a b, E a b * A i = A i * E a b

theorem main :
    ∀ (d m N : ℕ) (A : Fin N → Mat (Fin d × Fin m)), 0 < d → 0 < m →
      (∀ i, (A i).conjTranspose = A i) →
      (HasTensorForm A ↔ HasMatrixUnits A) := by
  sorry

end OMA.S_mo_474873
