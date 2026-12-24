import Mathlib
/-! # Weyl orbit squares and the invariant algebra
https://mathoverflow.net/questions/372626

Type A₂ (the split group SL₃): identify the symmetric algebra of the diagonal
trace-zero Cartan with polynomials in two coordinates, the third being minus
their sum. The Weyl group permutes the three coordinates. In the chamber
with decreasing entries the rays are (2,-1,-1) and (1,1,-2); via the trace
pairing their orbit linear forms are 3 times a coordinate and minus 3 times
a coordinate, respectively. Allow arbitrary positive rescalings of both rays.
-/
namespace OMA.S_mo_372626
open MvPolynomial
abbrev A := MvPolynomial (Fin 2) ℝ
noncomputable def coord : Fin 3 → A := ![X 0, X 1, -(X 0 + X 1)]
noncomputable def act (w : Equiv.Perm (Fin 3)) : A →ₐ[ℝ] A := aeval ![coord (w 0), coord (w 1)]
noncomputable def B (s : ℝ) (i : Fin 3) : A := ∑ w : Equiv.Perm (Fin 3), (C s * coord (w i))^2

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → ∃ p : A,
    (∀ w, act w p = p) ∧ p ∉ Algebra.adjoin ℝ ({B (3*a) 0, B (-3*b) 2} : Set A) := by sorry
end OMA.S_mo_372626
