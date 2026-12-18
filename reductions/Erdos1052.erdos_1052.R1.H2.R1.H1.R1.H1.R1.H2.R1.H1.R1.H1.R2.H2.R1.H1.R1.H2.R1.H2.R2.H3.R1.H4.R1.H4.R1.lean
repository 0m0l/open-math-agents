import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1
import Mathlib

/-! Set aside block 1170 and balance the remaining rows of group H4. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1

open Finset
open scoped BigOperators
open private H4FourCases.group4 from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r) →
    T.filter (· ≤ 6091) = {5,11,19,31,37,43,47,61,73,127,191,487,563,1523,6091} → False

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r) →
    ∀ w ∈ ([
      (6007,{5,11,19,31,37,43,47,61,73,127,191,383,751,1531,6007}),
      (127,{5,11,19,31,37,43,47,61,71,127}),
      (751,{5,11,19,31,37,43,47,61,73,127,191,487,751}),
      (6091,{5,11,19,31,37,43,47,61,73,127,257,383,751,1523,1531,3061,4111,6091}),
      (9343,{5,11,19,31,37,43,47,61,73,127,257,383,563,1531,3061,4111,6121,8191,8221,9007,9343}),
      (6121,{5,11,19,31,37,43,47,61,73,127,281,383,761,1123,1531,1951,3061,6121}),
      (1531,{5,11,19,31,37,43,47,61,73,127,191,383,563,1531})
    ] : List (ℕ × Finset ℕ)), T.filter (· ≤ w.1) ≠ w.2

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r) →
    ∀ w ∈ ([
      (6143,{5,11,19,31,37,43,47,61,73,127,191,383,751,1531,5503,6143}),
      (487,{5,11,19,31,37,43,47,61,73,127,281,383,487}),
      (1951,{5,11,19,31,37,43,47,61,73,127,257,383,563,1531,1951}),
      (5503,{5,11,19,31,37,43,47,61,73,127,191,383,751,1523,5503}),
      (2063,{5,11,19,31,37,43,47,61,73,127,191,383,751,1531,2063}),
      (6121,{5,11,19,31,37,43,47,61,73,127,191,383,761,1531,3061,6121}),
      (6091,{5,11,19,31,37,43,47,61,73,127,191,383,751,1523,6091}),
      (751,{5,11,19,31,37,43,47,61,71,73,487,751})
    ] : List (ℕ × Finset ℕ)), T.filter (· ≤ w.1) ≠ w.2

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1.H4 := by
  intro block left right p prime high residue far T allowed balance w member
  let first : ℕ × Finset ℕ := (6091,{5,11,19,31,37,43,47,61,73,127,191,487,563,1523,6091})
  let leftRows : List (ℕ × Finset ℕ) := [
      (6007,{5,11,19,31,37,43,47,61,73,127,191,383,751,1531,6007}),
      (127,{5,11,19,31,37,43,47,61,71,127}),
      (751,{5,11,19,31,37,43,47,61,73,127,191,487,751}),
      (6091,{5,11,19,31,37,43,47,61,73,127,257,383,751,1523,1531,3061,4111,6091}),
      (9343,{5,11,19,31,37,43,47,61,73,127,257,383,563,1531,3061,4111,6121,8191,8221,9007,9343}),
      (6121,{5,11,19,31,37,43,47,61,73,127,281,383,761,1123,1531,1951,3061,6121}),
      (1531,{5,11,19,31,37,43,47,61,73,127,191,383,563,1531})
    ]
  let rightRows : List (ℕ × Finset ℕ) := [
      (6143,{5,11,19,31,37,43,47,61,73,127,191,383,751,1531,5503,6143}),
      (487,{5,11,19,31,37,43,47,61,73,127,281,383,487}),
      (1951,{5,11,19,31,37,43,47,61,73,127,257,383,563,1531,1951}),
      (5503,{5,11,19,31,37,43,47,61,73,127,191,383,751,1523,5503}),
      (2063,{5,11,19,31,37,43,47,61,73,127,191,383,751,1531,2063}),
      (6121,{5,11,19,31,37,43,47,61,73,127,191,383,761,1531,3061,6121}),
      (6091,{5,11,19,31,37,43,47,61,73,127,191,383,751,1523,6091}),
      (751,{5,11,19,31,37,43,47,61,71,73,487,751})
    ]
  have partition :
      H4FourCases.group4.toFinset = (([first] ++ leftRows) ++ rightRows).toFinset ∧
      (([first] ++ leftRows) ++ rightRows).Nodup := by
    dsimp only [first, leftRows, rightRows]
    decide +kernel
  change w ∈ H4FourCases.group4 at member
  have listed := List.mem_toFinset.mpr member
  rw [partition.1] at listed
  have cases := List.mem_toFinset.mp listed
  simp only [List.mem_append, List.mem_singleton] at cases
  rcases cases with (same | leftMember) | rightMember
  · subst w
    exact block p prime high residue far T allowed balance
  · exact left p prime high residue far T allowed balance w leftMember
  · exact right p prime high residue far T allowed balance w rightMember

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1
