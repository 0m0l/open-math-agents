import Mathlib

/-!
# Computing Jacobians of cyclic Cayley graphs

Source: https://mathoverflow.net/questions/484430
Credit: @romechenko

For symmetric cyclic jumps with largest positive jump r and n > 2r,
the full Laplacian cokernel can be computed from a matrix of size 2r.
Its torsion is the Jacobian of the connected graph. The smaller matrix
is the n-th power of the recurrence companion matrix minus the identity.
The ordinary cycle has Jacobian Z/nZ.
-/

open scoped BigOperators

namespace OMA.S_mo_484430

abbrev Cokernel {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) :=
  (ι → ℤ) ⧸ LinearMap.range M.mulVecLin

def shift (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i.val = (j.val + 1) % n then 1 else 0

def laplacian (n : ℕ) (S : Finset ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  (2 * (S.card : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ) -
    ∑ j ∈ S, ((shift n) ^ j + (shift n) ^ (n - j))

noncomputable def jumpPolynomial (r : ℕ) (S : Finset ℕ) : Polynomial ℤ :=
  (∑ j ∈ S, (Polynomial.X ^ (r + j) + Polynomial.X ^ (r - j))) -
    Polynomial.C (2 * (S.card : ℤ)) * Polynomial.X ^ r

noncomputable def recurrenceMatrix (r : ℕ) (S : Finset ℕ) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℤ :=
  fun i j =>
    if j.val + 1 = 2 * r then -(jumpPolynomial r S).coeff i.val
    else if i.val = j.val + 1 then 1 else 0

theorem main :
    (∀ (n r : ℕ) (S : Finset ℕ), 0 < r → 2 * r < n →
      r ∈ S → (∀ j ∈ S, 0 < j ∧ j ≤ r) →
      Nonempty (Cokernel (laplacian n S) ≃ₗ[ℤ]
        Cokernel ((recurrenceMatrix r S) ^ n - 1))) ∧
    (∀ n : ℕ, 3 ≤ n →
      Nonempty (Cokernel (laplacian n {1}) ≃ₗ[ℤ] (ℤ × ZMod n))) := by
  sorry

end OMA.S_mo_484430
