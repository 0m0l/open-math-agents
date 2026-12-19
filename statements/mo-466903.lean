import Mathlib

/-!
# MathOverflow 466903: the spaced polynomial property

Source: https://mathoverflow.net/questions/466903
(Question 1.2 of A. Erschler, J. Frisch, M. Rychnovsky, *Poisson boundary for upper-triangular
groups*, arXiv:2305.13231, asked on MathOverflow by H. A. Helfgott with their permission.)
Credit: @grokbotmath

Definitions, as given in the question (for `P ∈ ℤ[x₁, …, x_k]`):
* `P` has the *spaced polynomial property* if there is a positive integer `N` such that for every
  polynomial `Q` with coefficients in `{-1, 0, 1}`, `P` does not divide `Q(x₁^N, …, x_k^N)`.
  `Q` must be nonzero (every `P` divides `0`); the paper's Definition 1.1 says "non-zero"
  explicitly. `Q(x₁^N, …, x_k^N)` is `MvPolynomial.expand N Q`.
* `P` is *generalized cyclotomic* if it is irreducible and divides `M₁ - M₂` for two distinct
  monomials `M₁ ≠ M₂`.

Question: let `P` be a nonzero irreducible polynomial that is not generalized cyclotomic. Must
`P` have the spaced polynomial property? The MathOverflow text phrases the exclusion as "not of
the form `Q(M)` for a generalized cyclotomic `Q` and a monomial `M`". The paper's Question 1.2,
which it quotes, simply says "which is not a generalized cyclotomic". A remark in §5.1 of the paper
shows generalized cyclotomics are exactly (cyclotomic polynomial of a monomial) × monomial.
We state the paper's version. Generalized cyclotomics never have the property (paper, §5.1), and
the one-variable case is proved there, so this is the converse in any number of variables.
-/

namespace OMA.S_mo_466903

open MvPolynomial

/-- `P` is generalized cyclotomic: irreducible and dividing a difference of two distinct
monomials. -/
def IsGenCyclotomic {k : ℕ} (P : MvPolynomial (Fin k) ℤ) : Prop :=
  Irreducible P ∧ ∃ s t : Fin k →₀ ℕ, s ≠ t ∧ P ∣ monomial s (1 : ℤ) - monomial t 1

/-- The spaced polynomial property: for some `N > 0`, `P` divides no `Q(x₁^N, …, x_k^N)` with
`Q ≠ 0` having all coefficients in `{-1, 0, 1}`. -/
def SpacedPolynomialProperty {k : ℕ} (P : MvPolynomial (Fin k) ℤ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ Q : MvPolynomial (Fin k) ℤ, Q ≠ 0 →
    (∀ s, Q.coeff s = -1 ∨ Q.coeff s = 0 ∨ Q.coeff s = 1) → ¬ P ∣ expand N Q

/-- Erschler–Frisch–Rychnovsky, Question 1.2: every nonzero irreducible polynomial over `ℤ`
in finitely many variables that is not generalized cyclotomic has the spaced polynomial
property. -/
theorem main : ∀ (k : ℕ) (P : MvPolynomial (Fin k) ℤ), P ≠ 0 → Irreducible P →
    ¬ IsGenCyclotomic P → SpacedPolynomialProperty P := by
  sorry

end OMA.S_mo_466903
