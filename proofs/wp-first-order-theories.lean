import OMAStatements.S_wp_first_order_theories

-- Adapted from the Apache-2.0 open batch PR #192158 by xor2k.

open OMA.S_wp_first_order_theories

/-- At `card = 0`, the first conjunct would give a cardinal strictly below zero. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_first_order_theories.main) := by
  intro h
  let σ : FOSignature := ⟨fun _ => ∅, fun _ => ∅⟩
  have hCard : Cardinal.mk (∅ : Set (FOFormula σ 0)) < 0 :=
    (h.1 σ ∅ 0).2.2.1
  exact not_lt_of_ge zero_le hCard
