import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Euclid step behind the four-dimensional lens space gluing

Source: https://mathoverflow.net/questions/389640, comment on the question (score 4):
the group SL_2(Z) acts on T^2 and hence on D^2 × T^2, and using this action one can always
force p = 0 or p' = 0 (Euclid's algorithm), which turns the space glued along
mu_2 = q mu_1 + p lambda_1 + p' lambda_1' into L(gcd(p, p'), q) × S^1.

Stated here: the algebraic step the comment relies on. For all integers p, p' there is an
element M of SL_2(Z) (`Matrix.SpecialLinearGroup (Fin 2) ℤ`) sending the longitude
coefficients (p, p') to (gcd(p, p'), 0) (`Int.gcd`, with gcd(0, 0) = 0). So the gluing
vector (q, p, p') is moved by an automorphism of T^2 to (q, gcd(p, p'), 0).

Credit: @yhay81

Not stated here: the topological identification of the glued 4-manifold with
L(gcd(p, p'), q) × S^1, and the construction of the gluing itself.
-/

namespace OMA.S_mo_389640

theorem main : ∀ p p' : ℤ, ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℤ,
    (M : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![p, p'] = ![(Int.gcd p p' : ℤ), 0] := by
  sorry

end OMA.S_mo_389640
