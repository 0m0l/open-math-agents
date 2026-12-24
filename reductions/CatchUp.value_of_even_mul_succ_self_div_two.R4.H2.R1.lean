import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R4

/-!
Reduction of step H2 of CatchUp.value_of_even_mul_succ_self_div_two.R4 (the bounded family of small replies after the
openings 1 and 2) into its three families, one hypothesis each.
-/

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4_H2_R1

open CatchUp

/-- For every N at least 4 whose total N (N + 1) / 2 is even, and every x from 2 to 7 with x ≤ N: the position whose remaining numbers are 1 to N
without 1 and x, with deficit x - 1 for the player to move, is not a loss for that player
(after the opening 1, the reply x). -/
def H1 : Prop :=
  ∀ N : ℕ, 4 ≤ N → Even (N * (N + 1) / 2) →
    ∀ x, 2 ≤ x → x ≤ 7 → x ≤ N →
      CatchUp.valueAux (((Finset.Icc 1 N).erase 1).erase x) 0 (x - 1) false ≠ CatchUp.Outcome.loss

/-- For every N at least 4 whose total N (N + 1) / 2 is even, and every x from 3 to 8 with x ≤ N: the position whose remaining numbers are 1 to N
without 2 and x, with deficit x - 2 for the player to move, is not a loss for that player
(after the opening 2, the reply x). -/
def H2 : Prop :=
  ∀ N : ℕ, 4 ≤ N → Even (N * (N + 1) / 2) →
    ∀ x, 3 ≤ x → x ≤ 8 → x ≤ N →
      CatchUp.valueAux (((Finset.Icc 1 N).erase 2).erase x) 0 (x - 2) false ≠ CatchUp.Outcome.loss

/-- For every N at least 4 whose total N (N + 1) / 2 is even, and every x from 3 to 9 with x ≤ N: the position whose remaining numbers are 1 to N
without 1 and 2 and x, with deficit x - 1 for the player to move, is not a loss for that player
(after the opening 2 followed by the pick 1, the reply x). -/
def H3 : Prop :=
  ∀ N : ℕ, 4 ≤ N → Even (N * (N + 1) / 2) →
    ∀ x, 3 ≤ x → x ≤ 9 → x ≤ N →
      CatchUp.valueAux ((((Finset.Icc 1 N).erase 2).erase 1).erase x) 0 (x - 1) false ≠ CatchUp.Outcome.loss

theorem main : H1 → H2 → H3 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4.H2 := by
  intro h1 h2 h3 N hN hev
  exact ⟨h1 N hN hev, h2 N hN hev, h3 N hN hev⟩

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4_H2_R1
