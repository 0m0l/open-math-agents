import Mathlib

/-!
# A fusion matrix with a non-cyclotomic eigenvalue (mo-354079)
Source: https://mathoverflow.net/questions/354079

The asker proposes an extended cyclotomic criterion: all eigenvalues of every fusion matrix of a
unitary fusion category should be cyclotomic integers (equivalently, their characteristic
polynomials have abelian Galois group). As a test they give an integral commutative fusion ring of
rank 8 and its sixth fusion matrix `M` (written below), whose characteristic polynomial is
`x^4 (x - 20) (x^3 + 7 x^2 - 66 x - 219)` and whose Galois group is claimed to be `S_3`.

Claim proved here (the asker's computed observation, in its strongest form): `M` has a complex
eigenvalue `α` that does not lie in any cyclotomic field `Q(zeta_n)` (so `α` is not a cyclotomic
number, in particular not a cyclotomic integer). Hence this ring is excluded by the criterion.
-/

namespace OMA.S_mo_354079

theorem main :
    ∃ α : ℂ,
      (∃ v : Fin 8 → ℂ, v ≠ 0 ∧
        (!![0, 0, 0, 0, 0, 1, 0, 0;
            0, 0, 0, 0, 0, 3, 0, 0;
            0, 0, 0, 0, 0, 3, 0, 0;
            0, 0, 0, 0, 0, 4, 0, 0;
            0, 0, 0, 0, 0, 5, 0, 0;
            1, 3, 3, 4, 5, 4, 3, 10;
            0, 0, 0, 0, 0, 3, 8, 9;
            0, 0, 0, 0, 0, 10, 9, 1] : Matrix (Fin 8) (Fin 8) ℂ).mulVec v = α • v) ∧
      ∀ (n : ℕ) [NeZero n] (L : IntermediateField ℚ ℂ),
        IsCyclotomicExtension {n} ℚ L → α ∉ L := by
  sorry

end OMA.S_mo_354079
