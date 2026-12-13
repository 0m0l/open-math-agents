import OMAStatements.S_oeis_a181471

/-!
# Reduction of OEIS A181471

The target is **ten independent term values, all conditional on `EffectiveABC`**:

  `EffectiveABC → a 24 = 2371 ∧ a 25 = 2734 ∧ … ∧ a 33 = 9661`

Two things make the split honest. First, the conjunction is the *conclusion* of the implication, so the
hypothesis `EffectiveABC` is available to every part and can simply be passed through. Second, each conjunct
is a separate term value of the sequence, and the sequence's recursion means no value implies another.

So the ten conjuncts become four conditional claims, each stating that `EffectiveABC` yields its own group of
values. `main` applies all four to the same hypothesis.
-/

namespace OMA.R_oeis_a181471_R1

open OMA.S_oeis_a181471

/-- Terms 24–26, conditional on `EffectiveABC`. -/
def H1 : Prop := EffectiveABC → a 24 = 2371 ∧ a 25 = 2734 ∧ a 26 = 3360

/-- Terms 27–29, conditional on `EffectiveABC`. -/
def H2 : Prop := EffectiveABC → a 27 = 4022 ∧ a 28 = 4637 ∧ a 29 = 5575

/-- Terms 30–32, conditional on `EffectiveABC`. -/
def H3 : Prop := EffectiveABC → a 30 = 6424 ∧ a 31 = 7268 ∧ a 32 = 8351

/-- Term 33, conditional on `EffectiveABC`. -/
def H4 : Prop := EffectiveABC → a 33 = 9661

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a181471.main := by
  intro h1 h2 h3 h4 habc
  obtain ⟨p1, p2, p3⟩ := h1 habc
  obtain ⟨p4, p5, p6⟩ := h2 habc
  obtain ⟨p7, p8, p9⟩ := h3 habc
  exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, h4 habc⟩

end OMA.R_oeis_a181471_R1
