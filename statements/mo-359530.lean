import Mathlib

/-!
Source: https://mathoverflow.net/questions/359530
Credit: @Kay0k1

Generator-level Hopf identities for a skew primitive simple root E and group-like K. In commuting tensor legs the coproduct preserves the Cartan weight relation, its two triple expansions coincide, and both antipode cancellations hold. Not a full twisted Drinfeld presentation or a proof of the Serre relations.
-/

namespace OMA.S_mo_359530

theorem main :
    ∀ (R : Type) [Ring R] (k l m e f g q : R),
      k*e = q*e*k → l*f = q*f*l → l*e = e*l → k*l = l*k →
      k*q = q*k → k*f = f*k → k*m = 1 → m*k = 1 →
      (k*l)*(e+k*f) = q*(e+k*f)*(k*l) ∧
      (e+k*f)+(k*l)*g = e+k*(f+l*g) ∧
      -m*e+m*e = 0 ∧ m*(k*e) = e ∧ e+k*(-m*e) = 0 := by
  sorry

end OMA.S_mo_359530
