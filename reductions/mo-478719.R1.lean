import OMAStatements.S_mo_478719

namespace OMA.R_mo_478719_R1
open OMA.S_mo_478719

/-- For one observation on an uncountable domain the exact minimax value is zero. -/
def H1 : Prop := ∀ (X : Type), Cardinal.mk ℕ < Cardinal.mk X →
  IsGreatest (guarantees X 1) 0

/-- Construct the proposed finite-output lower-bound strategies. -/
def H2 : Prop := ∀ (k n : ℕ) (X : Type), Cardinal.mk X = Cardinal.aleph k →
  ((↑(n-k : ℕ) : ℝ) / (n+1)) ∈ guarantees X n

/-- Upper bounds for the remaining sample sizes and for the countable case. -/
def H3 : Prop := ∀ (k n : ℕ) (X : Type), Cardinal.mk X = Cardinal.aleph k →
  (n ≠ 1 ∨ k = 0) → ∀ p ∈ guarantees X n, p ≤ ((↑(n-k : ℕ) : ℝ) / (n+1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_478719.main := by
  intro single lower upper k n X card
  by_cases other : n ≠ 1 ∨ k = 0
  · exact IsGreatest.isLUB ⟨lower k n X card, upper k n X card other⟩
  · push Not at other
    obtain ⟨rfl, hk⟩ := other
    have hc : Cardinal.mk ℕ < Cardinal.mk X := by
      rw [Cardinal.mk_nat, card, Cardinal.aleph0_lt_aleph]
      exact_mod_cast Nat.pos_of_ne_zero hk
    simpa [show 1-k = 0 by omega] using (single X hc).isLUB

end OMA.R_mo_478719_R1
