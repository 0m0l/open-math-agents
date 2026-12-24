import OMAStatements.S_oeis_a137727

/-!
# Reduction of OEIS A137727

The target asserts four **digit-frequency** facts about the sequence:

  `HasFreq 1 (17/66) ∧ HasFreq 9 (17/66) ∧ HasFreq 3 (8/33) ∧ HasFreq 7 (8/33)`

Each conjunct fixes the asymptotic frequency of one digit (`1`, `9`, `3`, `7` respectively) — note `8/33 = 16/66`, so the
four values form two equal pairs. The four claims are independent: each concerns a different digit, and establishing the
frequency of `1` says nothing about that of `3`. So the conjunction splits into four separately attackable frequency
computations, and `main` regroups them.
-/

namespace OMA.R_oeis_a137727_R1

open OMA.S_oeis_a137727

/-- The digit `1` has frequency `17/66`. -/
def H1 : Prop := HasFreq 1 (17 / 66)

/-- The digit `9` has frequency `17/66`. -/
def H2 : Prop := HasFreq 9 (17 / 66)

/-- The digit `3` has frequency `8/33`. -/
def H3 : Prop := HasFreq 3 (8 / 33)

/-- The digit `7` has frequency `8/33`. -/
def H4 : Prop := HasFreq 7 (8 / 33)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a137727.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a137727_R1
