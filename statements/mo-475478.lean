import Mathlib

open MvPolynomial

namespace OMA.S_mo_475478

/-- Sum each distinct permutation of the padded exponent vector once. -/
private noncomputable def monomialSymmetric {d : ℕ} (parts : Fin d → ℕ) :
    MvPolynomial (Fin d) ℤ := by
  classical
  let exponents := Finset.univ.image (fun σ : Equiv.Perm (Fin d) => parts ∘ σ)
  exact ∑ a ∈ exponents, monomial (Finsupp.equivFunOnFinite.symm a) 1

private noncomputable def splitElementary {d : ℕ} (i : Fin d) :
    MvPolynomial (Bool × Fin d) ℤ :=
  rename (fun j => (false, j)) (esymm (Fin d) ℤ (i.val + 1)) *
    rename (fun j => (true, j)) (esymm (Fin d) ℤ (i.val + 1))

/-- Stanley's conjecture in MathOverflow 475478. In degree `d`, `d`
variables in each alphabet suffice to detect every monomial coefficient.
The elementary generators give the unique expression `P` of the input.
In a separately symmetric polynomial, each monomial symmetric basis
coefficient is the ordinary coefficient of any monomial in its orbit. -/
theorem main :
    ∀ (d : ℕ) (parts : Fin d → ℕ), (∑ i, parts i) = d →
      ∃ P : MvPolynomial (Fin d) ℤ,
        aeval (fun i : Fin d => esymm (Fin d) ℤ (i.val + 1)) P = monomialSymmetric parts ∧
        ∀ a : (Bool × Fin d) →₀ ℕ, 0 ≤ coeff a (aeval splitElementary P) := by
  sorry

end OMA.S_mo_475478
