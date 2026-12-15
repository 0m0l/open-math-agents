import Mathlib

/-!
# An effective test for linear independence of logarithms

Source: https://mathoverflow.net/questions/141139/proving-linear-independence-of-logarithms
Credit: @FahadSirafy

The logarithms are principal complex logarithms. The input size `H` bounds both
the degrees and the absolute coefficients of nonzero integer polynomials
vanishing at the given algebraic numbers.
-/

open scoped BigOperators

namespace OMA.S_mo_141139

theorem main :
    ∃ bound : ℕ × ℕ → ℕ, Computable bound ∧
      ∀ (n H : ℕ) (α : Fin n → ℂ),
        (∀ i, α i ≠ 0 ∧ ∃ P : Polynomial ℤ,
          P ≠ 0 ∧ P.eval₂ (Int.castRingHom ℂ) (α i) = 0 ∧
            P.natDegree ≤ H ∧ ∀ j, (P.coeff j).natAbs ≤ H) →
        (∀ β : Fin n → ℤ, β ≠ 0 → (∀ i, (β i).natAbs ≤ bound (n, H)) →
          (∑ i, (β i : ℂ) * Complex.log (α i)) ≠ 0) →
        LinearIndependent ℚ (fun i => Complex.log (α i)) := by
  sorry

end OMA.S_mo_141139
