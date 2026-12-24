import Mathlib

/-!
# An Ax-Grothendieck statement for entire functions (one variable)
Source: https://mathoverflow.net/questions/251612
The asker wants to know whether the Ax-Grothendieck theorem (injective polynomial self-maps of C^n
are surjective) has an analogue for entire functions. In one variable the analogue holds:
every injective entire function C -> C is surjective (indeed it is affine). The claim below is this
one-variable analogue. (For n >= 2 the analogue fails, by Fatou-Bieberbach domains; that is not
formalised here.)
-/

namespace OMA.S_mo_251612

theorem main : ∀ f : ℂ → ℂ, Differentiable ℂ f → Function.Injective f → Function.Surjective f := by
  sorry

end OMA.S_mo_251612
