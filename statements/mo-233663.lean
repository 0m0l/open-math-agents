import Mathlib

/-!
# Singularities of Families of Differential Equations

Source: https://mathoverflow.net/questions/233663
Credit: @yhay81

The question considers families of linear ODEs with rational coefficients and
notes the constant-coefficient example
`∂_x^n y + a_1 ∂_x^{n-1} y + ... + a_n y = 0` (`a_i ∈ ℂ`). In its second
paragraph, it states that away from the zero locus of the discriminant `Δ` of
the characteristic polynomial `p(λ) = λ^n + a_1 λ^{n-1} + ... + a_n` (i.e., when
`p` has `n` pairwise distinct complex roots `r_1, ..., r_n`), the solutions are
given by the `n` linearly independent functions `x ↦ exp(r_i x)`.

This statement formalizes that fact: for every `n : ℕ` and every injective
tuple `r : Fin n → ℂ` of roots of the monic polynomial
`p = ∏ i : Fin n, (X - C (r i)) = ∑_{k=0}^n p.coeff k * X^k`, each function
`e_i(x) = Complex.exp (r i * x)` satisfies the constant-coefficient linear ODE
`∑ k ∈ Finset.range (n + 1), p.coeff k * iteratedDeriv k e_i x = 0` for all
`x : ℂ`, and the family `i ↦ e_i` is linearly independent over `ℂ`.

Not stated here: the converse claim about nonexistence of local trivializations
along `Δ = 0` (which needs care about the chosen trivialization model) or the
general rational-coefficient family case.
-/

namespace OMA.S_mo_233663

theorem main :
    ∀ (n : ℕ) (r : Fin n → ℂ),
      Function.Injective r →
      let p : Polynomial ℂ := ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))
      let e : Fin n → ℂ → ℂ := fun i x => Complex.exp (r i * x)
      (∀ i : Fin n, ∀ x : ℂ,
        ∑ k ∈ Finset.range (n + 1), p.coeff k * iteratedDeriv k (e i) x = 0) ∧
      LinearIndependent ℂ e := by
  sorry

end OMA.S_mo_233663
