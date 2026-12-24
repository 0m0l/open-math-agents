import Mathlib

/-!
Source: https://mathoverflow.net/questions/295778

Compute the matrix M in the displayed Hamiltonian system for the Frobenius structure
of the A_n singularity x^(n+1), including n = 1 and n = 2. The point of the Frobenius
manifold is specified by its centered monic deformation polynomial p. This represents
the same point as the flat coordinates v of the question.

The matrix M is denoted V in equations (23)–(25) of Dubrovin's
WDVV Equations and Frobenius Manifolds (2006), with A_n given in Example 1.
We use Dubrovin's polynomial description (Geometry of 2D topological field theories,
(4.45), (4.46), (4.52), (3.63), (3.72) and (3.106)–(3.107)). At the simple
critical points q_i, the canonical coordinates are u_i = p(q_i) and the diagonal
metric is 1/p''(q_i). Choose h_i with h_i² = 1/p''(q_i), as in a normalized
canonical frame. The 2006 article uses a metric multiplied by n + 1. That
constant rescales all h_i by the same factor and cancels in Γ.
On the locus of distinct critical values, M = [Γ, diag(u)],
where Γ_ij = (∂h_i/∂u_j)/h_j for i ≠ j. Its entries are
M_ii = 0 and M_ij = (u_j - u_i) h_i h_j / (q_i - q_j)² for i ≠ j.
The formula depends on the ordering and the square-root signs in the chosen frame.
For A_1, p = x² + a has u_1 = a and M = 0. For A_2, p = x³ + ax + b has
critical points q and -q on the distinct-critical-value locus. The formula
then gives a skew-symmetric matrix with M_12² = -1/36.
-/

namespace OMA.S_mo_295778

open Polynomial

/-- The derivative of p with respect to u_j, viewed as a polynomial in x. -/
noncomputable def canonicalDirection (p : ℂ[X]) (q : ℂ) : ℂ[X] :=
  C ((p.derivative.derivative.eval q)⁻¹) * (p.derivative /ₘ (X - C q))

/-- The derivative of p''(x) at a moving critical point x in the direction D.
The velocity of x comes from differentiating the equation p'(x) = 0. -/
noncomputable def hessianVariation (p D : ℂ[X]) (x : ℂ) : ℂ :=
  D.derivative.derivative.eval x -
    p.derivative.derivative.derivative.eval x *
      (D.derivative.eval x / p.derivative.derivative.eval x)

/-- The derivative of h along D, obtained by differentiating h² p''(x) = 1. -/
noncomputable def frameVariation (p D : ℂ[X]) (x h : ℂ) : ℂ :=
  -(h * hessianVariation p D x) / (2 * p.derivative.derivative.eval x)

/-- The coefficient matrix of the isomonodromic system in a normalized canonical frame. -/
noncomputable def deformationMatrix {n : ℕ} (p : ℂ[X]) (q h : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = j then 0 else
    (p.eval (q j) - p.eval (q i)) *
      (frameVariation p (canonicalDirection p (q j)) (q i) (h i) / h j)

theorem main :
    ∀ {n : ℕ}, 0 < n → ∀ (p : ℂ[X]), p.Monic →
    p.natDegree = n + 1 → p.coeff n = 0 →
    ∀ (q h : Fin n → ℂ),
    (∀ i, p.derivative.eval (q i) = 0) →
    (∀ i, p.derivative.derivative.eval (q i) ≠ 0) →
    Function.Injective (fun i => p.eval (q i)) →
    (∀ i, h i ^ 2 = (p.derivative.derivative.eval (q i))⁻¹) →
    (∀ j, (canonicalDirection p (q j)).natDegree < n ∧
      ∀ i, (canonicalDirection p (q j)).eval (q i) = if i = j then 1 else 0) ∧
    ∀ i j, deformationMatrix p q h i j = if i = j then 0 else
      (p.eval (q j) - p.eval (q i)) * (h i * h j) / (q i - q j) ^ 2 := by sorry

end OMA.S_mo_295778
