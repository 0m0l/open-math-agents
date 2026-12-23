import Mathlib

/-!
# A unital prime ring whose right socle is nonzero, proper, with Boolean quotient
Source: https://mathoverflow.net/questions/267367
The asker searches for a unital prime ring `R` whose right socle `Soc(R_R)` is nonzero and proper
and such that `R / Soc(R_R)` is a Boolean ring.  The claim below asserts that such a ring exists.
The right socle is the sum (supremum) of all minimal (atomic) right ideals, i.e. atoms of the
lattice of submodules of `R` over `Rᵐᵒᵖ`.  Prime means: `a R b = 0` implies `a = 0` or `b = 0`.
The socle is also asserted to be a two-sided ideal (so that the quotient ring makes sense), and the
quotient is Boolean: `r * r - r` lies in the socle for every `r`.
-/

namespace OMA.S_mo_267367

theorem main : ∃ (R : Type) (_ : Ring R),
    (∀ a b : R, (∀ x : R, a * x * b = 0) → a = 0 ∨ b = 0) ∧
    (sSup {I : Submodule Rᵐᵒᵖ R | IsAtom I}) ≠ ⊥ ∧
    (sSup {I : Submodule Rᵐᵒᵖ R | IsAtom I}) ≠ ⊤ ∧
    (∀ r s : R, s ∈ (sSup {I : Submodule Rᵐᵒᵖ R | IsAtom I}) →
        r * s ∈ (sSup {I : Submodule Rᵐᵒᵖ R | IsAtom I})) ∧
    (∀ r : R, r * r - r ∈ (sSup {I : Submodule Rᵐᵒᵖ R | IsAtom I})) := by
  sorry

end OMA.S_mo_267367
