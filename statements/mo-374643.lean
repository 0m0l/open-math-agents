import Mathlib

/-!
# The partition number in the Stieltjes-constant expansion

Source: https://mathoverflow.net/questions/374643
Credit: @Agno, @Wolfgang

The first question asks why the number of monomials in the Stieltjes-constant
polynomial σᵣ* is the partition number p(r). The monomials are counted after
collecting like terms, treating the Stieltjes constants as formal variables.

Formalization notes:
* Variable k, for k ≥ 1, stands for γ_(k−1), so it has weight k. With t = 1 − s,
  the Stieltjes expansion of (s − 1)ζ(s) has the form 1 − B(t), where
  B(t) = ∑_{k≥1} γ_(k−1) t^k / (k−1)!.
* The logarithmic series in the question gives σᵣ* as r times the coefficient of
  t^r in −log(1 − B(t)). To write this coefficient as a polynomial, expand
  −log(1 − B(t)) = ∑_{j≥1} B(t)^j / j. A term of weight r is chosen by an
  ordered list of j positive weights summing to r, a composition of r.
* For each composition, the monomial exponent at variable k equals the number
  of its parts of size k. Its coefficient is r divided by the length of the
  composition and multiplied by the reciprocal factorial for each part.
* The support of the resulting rational multivariate polynomial lists precisely
  the distinct nonzero monomials. Mathlib's Nat.Partition r gives the ordinary
  integer partitions of r. At r = 0 we use the source convention σ₀* = 1.
-/

namespace OMA.S_mo_374643

/-- Exponents of the formal Stieltjes variables from an ordered composition. -/
noncomputable def exponents {r : ℕ} (c : Composition r) : ℕ →₀ ℕ :=
  (c.blocks : Multiset ℕ).toFinsupp

/-- The contribution of an ordered composition to the logarithmic coefficient. -/
def weight {r : ℕ} (c : Composition r) : ℚ :=
  (r : ℚ) / (c.length : ℚ) * (c.blocks.map fun k => (1 : ℚ) / ((k - 1).factorial : ℚ)).prod

/-- The source's σᵣ* written as a polynomial in independent Stieltjes variables. -/
noncomputable def stieltjesPolynomial (r : ℕ) : MvPolynomial ℕ ℚ :=
  if r = 0 then 1
  else ∑ c : Composition r, MvPolynomial.monomial (exponents c) (weight c)

theorem main : ∀ r : ℕ,
    (stieltjesPolynomial r).support.card = Fintype.card (Nat.Partition r) := by
  sorry

end OMA.S_mo_374643
