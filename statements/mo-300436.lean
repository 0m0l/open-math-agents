import Mathlib
/-! # Computing the Euler class of a vector bundle
https://mathoverflow.net/questions/300436

For the standard block torus T of SO(2k), use the integral presentation
H*(BT; ℤ) = ℤ[x₀, …, xₖ₋₁], where xᵢ is the first Chern class of the
line associated to the i-th coordinate character (equivalently the Euler
class for the complex orientation of its underlying real plane). Each xᵢ
has degree two. We compute the Euler class of `(ℝ^(2k) × ET)/T` in this
presentation by Chern–Weil: the universal Euler polynomial is the Pfaffian
in the normalized skew-matrix convention with upper entry +xᵢ in the i-th
oriented block. The torus cohomology is torsion-free, so the real
Chern–Weil computation determines the integral class as well.
-/
namespace OMA.S_mo_300436
open MvPolynomial

/-- Pfaffian by the alternating first-row expansion of an ordered minor. -/
def pf {R : Type*} [CommRing R] (A : ℕ → ℕ → R) : ℕ → List ℕ → R
  | 0, _ => 1
  | _+1, [] => 0
  | n+1, a::l => ∑ j : Fin l.length, (-1:R)^j.val * A a (l.get j) * pf A n (l.eraseIdx j.val)

/-- Normalized curvature restricted to the standard oriented plane blocks. -/
noncomputable def torus (k : ℕ) (a b : ℕ) : MvPolynomial (Fin k) ℤ :=
  if h : a/2 < k then if a/2 = b/2 then if a < b then X ⟨a/2,h⟩ else if b < a then -X ⟨a/2,h⟩ else 0 else 0 else 0

/-- Euler class of the torus-associated bundle, in the Chern–Weil polynomial model. -/
noncomputable def eulerClassPolynomial (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  pf (torus k) k (List.range (2*k))

theorem main : ∀ k : ℕ, eulerClassPolynomial k = ∏ i : Fin k, X i := by sorry
end OMA.S_mo_300436
