import Mathlib

/-!
# What is wrong with the argument that `A^2` is not cancellative in positive characteristic?
Source: https://mathoverflow.net/questions/325896

Let `k` be a field of prime characteristic `p`, `R = k[x₁, x₂]`, `g = x₁^p + x₂`,
`f₁ = x₁ - g^p`, `f₂ = x₂ + g^(p²) - g` (as in the question).

The asker proves `k[x₁,x₂] = k[f₁,f₂][t]` with `t ↦ g`, and `f₁^p + f₂ = 0`, and then concludes that
`Spec k[f₁,f₂] ≅ Spec k[y₁,y₂]/(y₁^p + y₂)` is not `A^1`, contradicting Abhyankar-Heinzer-Eakin.
Both computations are correct; the error is the last step: `k[y₁,y₂]/(y₁^p + y₂)` is the polynomial ring
in one variable (eliminate `y₂ = -y₁^p`), so its fraction field is `k(y₁)`, not an inseparable extension.

The claim below makes this precise: (1) `f₁^p + f₂ = 0`; (2) `k[x₁,x₂] ≅ k[f₁][g]` as a polynomial ring in
`g` over the polynomial ring in `f₁`; (3) the kernel of `y₁, y₂ ↦ f₁, f₂` is exactly `(y₁^p + y₂)`
(the asker's claim); (4) `k[y₁,y₂]/(y₁^p + y₂) ≅ k[y]`, a polynomial ring in one variable.
-/

namespace OMA.S_mo_325896

open MvPolynomial

/-- `g = x₁^p + x₂`. -/
noncomputable def g (k : Type) [Field k] (p : ℕ) : MvPolynomial (Fin 2) k := X 0 ^ p + X 1

/-- `f₁ = x₁ - g^p`. -/
noncomputable def f1 (k : Type) [Field k] (p : ℕ) : MvPolynomial (Fin 2) k := X 0 - g k p ^ p

/-- `f₂ = x₂ + g^(p²) - g`. -/
noncomputable def f2 (k : Type) [Field k] (p : ℕ) : MvPolynomial (Fin 2) k :=
  X 1 + g k p ^ (p ^ 2) - g k p

theorem main : ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
    f1 k p ^ p + f2 k p = 0 ∧
    (∃ e : Polynomial (Polynomial k) ≃ₐ[k] MvPolynomial (Fin 2) k,
      e (Polynomial.C Polynomial.X) = f1 k p ∧ e Polynomial.X = g k p) ∧
    RingHom.ker (MvPolynomial.aeval ![f1 k p, f2 k p] :
        MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) =
      Ideal.span {(X 0 ^ p + X 1 : MvPolynomial (Fin 2) k)} ∧
    Nonempty ((MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 0 ^ p + X 1 : MvPolynomial (Fin 2) k)})
      ≃ₐ[k] Polynomial k) := by
  sorry

end OMA.S_mo_325896
