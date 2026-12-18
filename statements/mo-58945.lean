import Mathlib

/-!
# Detecting coplanarity on the blow-up of projective three-space

Source: https://mathoverflow.net/questions/58945

In the comments, the author asks how to distinguish the blow-up at four coplanar
points from the blow-up at four noncoplanar points. The proposed criterion is
that the four points are coplanar if and only if their blow-up has a nonzero
effective numerical divisor class `D` with `D · (-K_X)^2 = 0`.

Four distinct projective points are represented by nonzero, pairwise
nonproportional vectors. They lie in a plane exactly when their representative
vectors span a proper subspace of the four-dimensional vector space.

We use coordinates on the numerical divisor group of the blow-up. Write a
class as `d H - ∑ i, m_i E_i`, where `H` is the pullback of a hyperplane and
`E_i` are the four exceptional divisors. An effective divisor pushes forward
to a hypersurface of degree `d` defined by a nonzero homogeneous polynomial
`f`, with the constant polynomial allowed for the zero pushforward. If the
hypersurface has multiplicity `r_i` at point `i`, its strict transform has
coefficient `-r_i` on `E_i`. Adding an exceptional divisor with coefficient
`r_i - m_i` gives precisely the condition `m_i ≤ r_i`. The `m_i` are integers
so that pure exceptional divisors are included. The mixed intersections of
`H` and the `E_i` vanish, and `H^3 = E_i^3 = 1`. Since `-K_X = 4 H - 2 ∑ i, E_i`,
the intersection number is `16 d - 4 ∑ i, m_i`.

In a homogeneous coordinate basis whose `j`-th vector represents a point,
dehomogenization by setting `X_j = 1` gives its affine chart. For a homogeneous
polynomial of degree `d`, distinct monomials stay distinct after this
substitution. A monomial with exponent `a j` on `X_j` has affine degree
`d - a j`. Thus the multiplicity bound is expressed by `m_i + a j ≤ d` on
every support monomial in these coordinates. The bound can be tested in any
such basis, since multiplicity is the order in the maximal ideal at the point.
-/

namespace OMA.S_mo_58945

open MvPolynomial
open scoped BigOperators

abbrev V (K : Type) := Fin 4 → K
abbrev ProjectivePolynomial (K : Type) [Field K] := MvPolynomial (Fin 4) K

/-- Pull back a polynomial by the homogeneous coordinate map of a basis. -/
noncomputable def inBasis {K : Type} [Field K] (b : Module.Basis (Fin 4) K (V K)) :
    ProjectivePolynomial K →ₐ[K] ProjectivePolynomial K :=
  aeval fun j => ∑ k, C (b k j) * X k

/-- Effectivity in the coordinates `d H - ∑ i, m_i E_i`. -/
def Effective {K : Type} [Field K] (p : Fin 4 → V K) (d : ℕ) (m : Fin 4 → ℤ) : Prop :=
  ∃ f : ProjectivePolynomial K, f ≠ 0 ∧ f.IsHomogeneous d ∧
    ∀ (b : Module.Basis (Fin 4) K (V K)) (i j : Fin 4), b j = p i →
      ∀ a ∈ (inBasis b f).support, m i + (a j : ℤ) ≤ (d : ℤ)

/-- Intersection with the square of the anticanonical class. -/
def anticanonicalSquarePairing (d : ℕ) (m : Fin 4 → ℤ) : ℤ :=
  16 * (d : ℤ) - 4 * ∑ i, m i

theorem main :
    ∀ {K : Type} [Field K] (p : Fin 4 → V K), (∀ i, p i ≠ 0) →
      (∀ i j, i ≠ j → ∀ t : K, p i ≠ t • p j) →
      (Submodule.span K (Set.range p) ≠ ⊤ ↔
        ∃ (d : ℕ) (m : Fin 4 → ℤ), (d ≠ 0 ∨ m ≠ 0) ∧ Effective p d m ∧
          anticanonicalSquarePairing d m = 0) := by
  sorry

end OMA.S_mo_58945
