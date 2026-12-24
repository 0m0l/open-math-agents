import Mathlib

/-!
Source: https://mathoverflow.net/questions/473321
Credit: @Kay0k1

Weyl generator calculation only: Fourier rotation preserves the canonical commutator and has fourth power identity in any associative ring. Not a sheaf functor or a comparison theorem.
-/

namespace OMA.S_mo_473321

theorem main : ∀ {R : Type} [Ring R] (x d : R) (h : d*x - x*d = 1),
    let F : R × R → R × R := fun z => (z.2, -z.1)
    (-x)*d - d*(-x) = 1 ∧ F (F (x,d)) = (-x,-d) ∧ F (F (F (F (x,d)))) = (x,d) := by
  sorry

end OMA.S_mo_473321
