import Mathlib

/-!
Source: https://mathoverflow.net/questions/216025
Credit: @Kay0k1

For natural number codes with semidecidable overtwistedness, tightness is algorithmically decidable exactly when tightness is semidecidable. Post theorem reduction only; no geometric recognizer is asserted.
-/

namespace OMA.S_mo_216025

theorem main :
  ∀ T : ℕ → Prop, REPred (fun n => ¬ T n) →
    (ComputablePred T ↔ REPred T) := by
  sorry

end OMA.S_mo_216025
