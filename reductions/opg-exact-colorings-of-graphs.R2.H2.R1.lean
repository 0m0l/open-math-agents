import OMAReductions.R_opg_exact_colorings_of_graphs_R2

/-!
Upper range of Erickson’s exact-coloring conjecture. The adjacent strip and the
uniform four- and six-vertex constructions use different finite colorings.
A four-block loses three rainbow colors on four vertices, and a six-block loses eight on six.
The far cases distinguish shifts of the missing internal color counts.

The marked-pattern equivalence is due to @Air-crypto. The adjacent construction
builds on @i-qedaudit’s two-sided test and @ordinarybob’s homogeneous templates.
-/

namespace OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1

open OMA.S_opg_exact_colorings_of_graphs

/-- The strip immediately above twice the target palette. -/
def H1 : Prop :=
  ∀ c m : Nat, 10 < c → 3 ≤ m → 2*m < c → 2*c ≤ 5*m → ¬ P c m

/-- The far range for target palettes with an explicit uniform construction. -/
def H2 : Prop :=
  ∀ c m : Nat, 10 < c → 3 ≤ m → 5*m < 2*c → (∃ k : Nat, (m = k+1 ∨ m = k+2) ∧ ¬ ∃ n a b : Nat, 4*a+6*b ≤ n ∧ k+3*a+8*b = n*(n-1)/2) → ¬ P c m

/-- The complementary far range. -/
def H3 : Prop :=
  ∀ c m : Nat, 10 < c → 3 ≤ m → 5*m < 2*c → ¬ (∃ k : Nat, (m = k+1 ∨ m = k+2) ∧ ¬ ∃ n a b : Nat, 4*a+6*b ≤ n ∧ k+3*a+8*b = n*(n-1)/2) → ¬ P c m

theorem main : H1 → H2 → H3 → OMA.R_opg_exact_colorings_of_graphs_R2.H2 := by
  classical
  intro adjacent uniform far c m hc hm hi
  apply OMA.R_opg_exact_colorings_of_graphs_R2.avoid_iff_finite.mp
  by_cases narrow : 2*c ≤ 5*m
  · exact adjacent c m hc hm hi narrow
  have beyond : 5*m < 2*c := by omega
  by_cases member : (∃ k : Nat, (m = k+1 ∨ m = k+2) ∧ ¬ ∃ n a b : Nat, 4*a+6*b ≤ n ∧ k+3*a+8*b = n*(n-1)/2)
  · exact uniform c m hc hm beyond member
  · exact far c m hc hm beyond member

end OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1
