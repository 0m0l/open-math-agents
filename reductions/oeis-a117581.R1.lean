import OMAStatements.S_oeis_a117581

/-!
# Reduction of OEIS A117581

Under the hypothesis `EffectiveABC`, the target fixes **four disjoint blocks of terms**:

1. `a 21 = 2286831727304145` — a single exact value.
2. `∀ k ∈ [22, 26], a k = 9591468737351909376` — a block of five equal values.
3. `∀ k ∈ [27, 32], a k = 19316158377073923834001` — a block of six equal values.
4. `a 33 = 124225935845233319439174` — a final exact value.

The index ranges are **pairwise disjoint**, so each conjunct is an independent statement about a different finite set of
terms: establishing one block says nothing about another. Since the `EffectiveABC` hypothesis is shared, each `H` stays a
conditional of the same shape and `main` applies all four to the same hypothesis. Splitting gives four separately
attackable (and separately checkable) value computations.
-/

namespace OMA.R_oeis_a117581_R1

open OMA.S_oeis_a117581

/-- The value at `21`. -/
def H1 : Prop := EffectiveABC → a 21 = 2286831727304145

/-- The block `22..26`. -/
def H2 : Prop :=
  EffectiveABC → ∀ k : ℕ, 22 ≤ k → k ≤ 26 → a k = 9591468737351909376

/-- The block `27..32`. -/
def H3 : Prop :=
  EffectiveABC → ∀ k : ℕ, 27 ≤ k → k ≤ 32 → a k = 19316158377073923834001

/-- The value at `33`. -/
def H4 : Prop := EffectiveABC → a 33 = 124225935845233319439174

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a117581.main := by
  intro h1 h2 h3 h4 habc
  exact ⟨h1 habc, h2 habc, h3 habc, h4 habc⟩

end OMA.R_oeis_a117581_R1
