import Mathlib

/-!
# Cantor's theorem for cardinals

The question proposes a set theory without full separation, 'so that Cantor's theorem may be blocked',
with a Ceiling axiom saying that `|V_λ| = |V_κ|` for all `λ > κ`, and asks whether it is clearly
inconsistent. Formalized here: Cantor's theorem in the setting of ordinary (Mathlib) set theory,
the statement the proposal is designed to block: every cardinal `|α|` satisfies `|α| < 2^|α|`.

Source: https://mathoverflow.net/questions/381258
-/

namespace OMA.S_mo_381258

theorem main : ∀ α : Type, Cardinal.mk α < 2 ^ Cardinal.mk α := by
  sorry

end OMA.S_mo_381258
