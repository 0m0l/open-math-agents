import OMAStatements.S_oeis_a179118

/-!
# Reduction of OEIS A179118

The target pairs **two concrete witnesses** with a **universal upper bound**:

1. `isRun 33237 1030 244868` — the specific run at `33237`, length `1030`, height `244868` exists.
2. `hasHeight 34266 245897` — the specific height relation at `34266` holds.
3. `∀ start length height, isRun start length height → length ≤ 1030` — no run is longer than `1030`.

These are independent: the two witnesses are point facts at fixed arguments, while (3) is a universal maximality bound
over *all* runs. Neither witness implies the bound, and the bound certainly does not produce a witness attaining it — the
pair together is exactly what makes `1030` a *maximum*, which is why both halves matter and neither alone suffices. So the
conjunction splits into two existence claims and one bound, each separately checkable; `main` regroups them.
-/

namespace OMA.R_oeis_a179118_R1

open OMA.S_oeis_a179118

/-- The concrete run witness. -/
def H1 : Prop := isRun 33237 1030 244868

/-- The concrete height witness. -/
def H2 : Prop := hasHeight 34266 245897

/-- No run exceeds length `1030`. -/
def H3 : Prop := ∀ start length height : Nat, isRun start length height → length ≤ 1030

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a179118.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a179118_R1
