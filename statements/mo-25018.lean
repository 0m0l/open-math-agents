import Mathlib

/-!
Source: https://mathoverflow.net/questions/25018
Credit: @Kay0k1

Split regular polygon model on field-valued points: deleting zero and infinity on each projective line gives units times the cyclic component index. This computes the smooth point set, not the Neron mapping property or group scheme.
-/

namespace OMA.S_mo_25018

theorem main :
  ∀ (K : Type) [Field K] (n : ℕ) [NeZero n],
    Nonempty ({p : Option K × ZMod n // p.1 ≠ none ∧ p.1 ≠ some 0} ≃ (Kˣ × ZMod n)) := by
  sorry

end OMA.S_mo_25018
