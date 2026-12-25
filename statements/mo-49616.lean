import Mathlib

/-!
Source: https://mathoverflow.net/questions/49616
Credit: @Kay0k1

Finite discrete spaces: the trace of the induced degree-zero map counts fixed points for any self-map, including noninjective maps. No infinite-dimensional extension.
-/

namespace OMA.S_mo_49616

theorem main :
  ∀ (X : Type) [Fintype X] [DecidableEq X] (f : X → X),
    Matrix.trace (fun i j : X => if i = f j then (1 : ℤ) else 0 : Matrix X X ℤ) =
      ((Finset.univ.filter (fun i => f i = i)).card : ℤ) := by
  sorry

end OMA.S_mo_49616
