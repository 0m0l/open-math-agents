import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Elementary generation over polynomial rings with division ring coefficients

Source: https://mathoverflow.net/questions/258124
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The polynomial variables commute with each other and with the coefficients.
The diagonal factor has unit entries. The elementary factors are
transvections, including their inverses by negating the off-diagonal entry.
-/

namespace OMA.S_mo_258124

/-- Adjoin n central indeterminates by iterating the one-variable polynomial ring. -/
noncomputable def polynomialRing (D : Type) [Ring D] : ℕ → Σ R : Type, Ring R
  | 0 => ⟨D, ‹Ring D›⟩
  | n + 1 =>
    let previous := polynomialRing D n
    letI := previous.2
    ⟨Polynomial previous.1, inferInstance⟩

abbrev CentralPolynomial (D : Type) [Ring D] (n : ℕ) : Type :=
  (polynomialRing D n).1

noncomputable instance (D : Type) [Ring D] (n : ℕ) : Ring (CentralPolynomial D n) :=
  (polynomialRing D n).2

theorem main :
    ∀ (D : Type) [DivisionRing D] (n m : ℕ), 3 ≤ m →
      ∀ X : (Matrix (Fin m) (Fin m) (CentralPolynomial D n))ˣ,
        ∃ (d : Fin m → (CentralPolynomial D n)ˣ)
          (factors : List (Matrix (Fin m) (Fin m) (CentralPolynomial D n))),
          (∀ T ∈ factors, ∃ (i j : Fin m) (c : CentralPolynomial D n),
            i ≠ j ∧ T = 1 + Matrix.of (fun a b => if a = i ∧ b = j then c else 0)) ∧
          (X : Matrix (Fin m) (Fin m) (CentralPolynomial D n)) =
            Matrix.diagonal (fun i => (d i : CentralPolynomial D n)) * factors.prod := by
  sorry

end OMA.S_mo_258124
