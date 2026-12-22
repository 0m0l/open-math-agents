import Mathlib

/-!
# The number of monomials in a generic polynomial discriminant

Source: https://mathoverflow.net/questions/512386
Credit: @romechenko

The formula for OEIS A007878 groups the permutations in a Sylvester
determinant by their exponent vectors and takes a signed integer sum
within each group. This includes cancellations between terms with the
same monomial. The first column is divided by the leading coefficient.
-/

namespace OMA.S_mo_512386

open scoped BigOperators

abbrev Index (n : ℕ) := Fin (n - 1 + n)

abbrev Coefficients := MvPolynomial ℕ ℤ

noncomputable def genericPolynomial (n : ℕ) : Polynomial Coefficients :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.monomial (n - i) (MvPolynomial.X i)

/-- The modified Sylvester determinant agrees with the discriminant up
to an overall sign, which does not affect the number of monomials. -/
noncomputable def monomialCount (n : ℕ) : ℕ :=
  (Polynomial.sylvesterDeriv (genericPolynomial n)).det.support.card

def rowShift (n : ℕ) (r : Index n) : ℕ :=
  if r.val < n - 1 then r.val else r.val - (n - 1)

def entryWeight (n : ℕ) (r c : Index n) : ℤ :=
  let s := rowShift n r
  let i := c.val - s
  if c.val < s then 0
  else if r.val < n - 1 then (if i ≤ n then 1 else 0)
  else ((n - i : ℕ) : ℤ)

noncomputable def exponentVector (n : ℕ) (σ : Equiv.Perm (Index n)) : ℕ →₀ ℕ :=
  ∑ r : Index n,
    if (σ r).val = 0 then 0 else Finsupp.single ((σ r).val - rowShift n r) 1

noncomputable def signedWeight (n : ℕ) (σ : Equiv.Perm (Index n)) : ℤ :=
  (Equiv.Perm.sign σ : ℤ) * ∏ r : Index n, entryWeight n r (σ r)

noncomputable def countFormula (n : ℕ) : ℕ := by
  classical
  let permutations : Finset (Equiv.Perm (Index n)) := Finset.univ
  exact ((permutations.image (exponentVector n)).filter fun a =>
    (∑ σ ∈ permutations.filter (fun σ => exponentVector n σ = a),
      signedWeight n σ) ≠ 0).card

theorem main :
    (∀ n : ℕ, 1 ≤ n → monomialCount n = countFormula n) ∧
    List.map monomialCount [1, 2, 3, 4, 5, 6, 7] = [1, 2, 5, 16, 59, 246, 1103] := by
  sorry

end OMA.S_mo_512386
