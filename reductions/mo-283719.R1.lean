import OMAStatements.S_mo_283719

-- Reduction mo-283719.R1 of Eta quotient minimal polynomials - how to understand patterns?
-- Credit: @cenyejinxi
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_283719_R1

/-- Degree pattern for `p % 4 = 1`: the minimal polynomial over `ℚ` of `f(i/(2p))`
has degree `(p - 1)/4` (a class-number statement about the Galois orbit of this CM value). -/
def H1 : Prop :=
  ∀ p : Nat, Nat.Prime p → p % 4 = 1 →
    (minpoly ℚ (OMA.S_mo_283719.etaQuotientF (Complex.I / (2 * p)))).natDegree = (p - 1) / 4

/-- Constant-term pattern for `p % 4 = 1`: the constant term of the minimal polynomial of
`f(i/(2p))` is `1` when `p = x^2 + 32 y^2` and `-1` otherwise (a norm computation). -/
def H2 : Prop :=
  ∀ p : Nat, Nat.Prime p → p % 4 = 1 →
    (((minpoly ℚ (OMA.S_mo_283719.etaQuotientF (Complex.I / (2 * p)))).coeff 0 = 1 ∧
      (∃ x y : Nat, p = x ^ 2 + 32 * y ^ 2)) ∨
     ((minpoly ℚ (OMA.S_mo_283719.etaQuotientF (Complex.I / (2 * p)))).coeff 0 = -1 ∧
      ¬ (∃ x y : Nat, p = x ^ 2 + 32 * y ^ 2)))

/-- Degree pattern for `p % 4 = 3`: the minimal polynomial over `ℚ` of `f(i/(2p))^4`
has degree `(p + 1)/4`. -/
def H3 : Prop :=
  ∀ p : Nat, Nat.Prime p → p % 4 = 3 →
    (minpoly ℚ ((OMA.S_mo_283719.etaQuotientF (Complex.I / (2 * p))) ^ 4)).natDegree =
      (p + 1) / 4

/-- Constant-term pattern for `p % 4 = 3`: the constant term of the minimal polynomial of
`f(i/(2p))^4` is `-1/p`. -/
def H4 : Prop :=
  ∀ p : Nat, Nat.Prime p → p % 4 = 3 →
    (minpoly ℚ ((OMA.S_mo_283719.etaQuotientF (Complex.I / (2 * p))) ^ 4)).coeff 0 =
      -1 / (p : ℚ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_283719.main := by
  intro h1 h2 h3 h4
  exact ⟨fun p hp h => ⟨h1 p hp h, h2 p hp h⟩, fun p hp h => ⟨h3 p hp h, h4 p hp h⟩⟩

end OMA.R_mo_283719_R1
