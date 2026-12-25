import Mathlib

/-!
Source: https://mathoverflow.net/questions/449650
Credit: @Kay0k1

Finite strip-count model over F2 on shared intersection generators. The ordinary and basepoint-avoiding hat differential matrices agree exactly when each excluded strip count is even. Assumes finite counts and a common strip model, not analytic identification of Floer theories.
-/

namespace OMA.S_mo_449650

theorem main :
  ∀ (X : Type) (strips : X → X → Finset ℕ) (hits : ℕ → Bool),
    (∀ x y, (strips x y).card % 2 =
      ((strips x y).filter (fun i => ¬ hits i = true)).card % 2) ↔
    ∀ x y, ((strips x y).filter (fun i => hits i = true)).card % 2 = 0 := by
  sorry

end OMA.S_mo_449650
