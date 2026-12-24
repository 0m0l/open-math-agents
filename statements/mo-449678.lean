import Mathlib

/-! # Is there a simple explicit expression of the Pontryagin square in terms of the cup product on a spin 4-manifold?
https://mathoverflow.net/questions/449678

Counterexample in the intersection ring of the spin manifold S² × S², with even cyclic coefficients. In the two sphere-factor generators, an integral lift (x,y) has square 2xy times the orientation generator. The coefficient-n self-cup is this integer modulo n, while the Pontryagin square of the reduced integral class is the integral square modulo 2n (integral-lift formula). All degree-two classes on this product lift. No function of the self-cup, in particular no choice of halving it, gives the latter operation.
-/
namespace OMA.S_mo_449678

theorem main : ∀ k : ℕ, 0 < k → ¬ ∃ f : ZMod (2*k) → ZMod (4*k),
    ∀ x y : ℤ, f ((2*x*y : ℤ) : ZMod (2*k)) = ((2*x*y : ℤ) : ZMod (4*k)) := by sorry

end OMA.S_mo_449678
