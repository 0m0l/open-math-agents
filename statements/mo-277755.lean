import Mathlib

/-!
Source: https://mathoverflow.net/questions/277755
Credit: @Kay0k1

Finite discrete degree-zero model: functions on any set pullback are exactly families of functions on products of matching fibers. No higher etale spectral sequence.
-/

namespace OMA.S_mo_277755

theorem main :
  ∀ (X Y S R : Type) (f : X → S) (g : Y → S),
    Nonempty (({p : X × Y // f p.1 = g p.2} → R) ≃
      ((s : S) → {x // f x = s} → {y // g y = s} → R)) := by
  sorry

end OMA.S_mo_277755
