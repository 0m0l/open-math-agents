import Mathlib

/-!
# Bezout-type bound for multiple points in P^3 fails for three points
Source: https://mathoverflow.net/questions/140983

The asker hopes for the P^3 analogue of the plane bound: if a degree d surface passes through generic
points p_1, ..., p_n with multiplicities m_1, ..., m_n, then d^3 >= m_1^3 + ... + m_n^3 - min(m_i)^2.
We show that this inequality cannot hold as stated: for three points in general position (linearly
independent representing vectors in C^4) and equal multiplicity m >= 1, there is a nonzero homogeneous
polynomial of degree d = m (the m-th power of the plane through the three points) with multiplicity
at least m at each of the three points, and d^3 + m^2 < 3 m^3, i.e. d^3 < sum m_i^3 - min m_i^2.
Multiplicity of P at a point p is: all coefficients of P(p + v) in monomials of total degree < m vanish.
-/

namespace OMA.S_mo_140983

/-- `P` has multiplicity at least `m` at the point `p` (affine cone point): the Taylor expansion at `p`
has no monomials of total degree below `m`. -/
def HasMult (P : MvPolynomial (Fin 4) ℂ) (p : Fin 4 → ℂ) (m : ℕ) : Prop :=
  ∀ s : Fin 4 →₀ ℕ, s.degree < m →
    MvPolynomial.coeff s
      (MvPolynomial.aeval (fun i => (MvPolynomial.X i + MvPolynomial.C (p i) : MvPolynomial (Fin 4) ℂ)) P) = 0

theorem main : ∀ p : Fin 3 → (Fin 4 → ℂ), LinearIndependent ℂ p → ∀ m : ℕ, 1 ≤ m →
    ∃ (d : ℕ) (P : MvPolynomial (Fin 4) ℂ), P ≠ 0 ∧ P.IsHomogeneous d ∧
      (∀ i, HasMult P (p i) m) ∧ d ^ 3 + m ^ 2 < ∑ _i : Fin 3, m ^ 3 := by
  sorry

end OMA.S_mo_140983
