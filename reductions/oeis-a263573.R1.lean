import OMAStatements.S_oeis_a263573

/-!
# Reduction of OEIS A263573

The target combines an **infinitude claim with two explicit values**:

1. `S.Infinite` — the set `S` is infinite.
2. `Nat.nth (fun n => n ∈ S) 11 = 200560490130` — the 11th element of `S` is that exact number.
3. `Nat.nth (fun n => n ∈ S) 12 = 401120980260` — and the 12th is that exact number.

Independence is clear: infinitude says nothing about any particular element (an infinite set can have any prescribed
initial segment), and each value claim is a separate arithmetic identification — indeed `a n = 401120980260` is
independent of `a n = 200560490130` given the ordering. So the split yields a nonemptiness/density obligation plus two
separate value computations, and `main` regroups them.
-/

namespace OMA.R_oeis_a263573_R1

open OMA.S_oeis_a263573

/-- The set is infinite. -/
def H1 : Prop := S.Infinite

/-- The 11th element. -/
def H2 : Prop := Nat.nth (fun n => n ∈ S) 11 = 200560490130

/-- The 12th element. -/
def H3 : Prop := Nat.nth (fun n => n ∈ S) 12 = 401120980260

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a263573.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a263573_R1
