import OMAReductions.R_oeis_a332664_R1

namespace OMA.R_oeis_a332664_R1_H1_R1

open OMA.S_oeis_a332664

/-- Exact classification through 4095. -/
def H1 : Prop :=
  (∀ m : ℕ, m ≤ 4095 → (m ∈ NotRep 3 ↔ m ∈ ({23, 71} : Finset ℕ))) ∧
  (∀ m : ℕ, m ≤ 4095 → (m ∈ NotRep 4 ↔
    m ∈ ({23, 44, 71, 79, 215, 383, 863, 1439, 1583, 1727, 1759, 1919, 2159, 2543} : Finset ℕ)))

/-- Representability by both sums beyond the finite range. -/
def H2 : Prop :=
  ∀ m : ℕ, 4095 < m → m ∉ NotRep 3 ∧ m ∉ NotRep 4

theorem main : H1 → H2 → OMA.R_oeis_a332664_R1.H1 := by
  intro finite tail
  let exceptions3 : Finset ℕ := {23, 71}
  let exceptions4 : Finset ℕ :=
    {23, 44, 71, 79, 215, 383, 863, 1439, 1583, 1727, 1759, 1919, 2159, 2543}
  have h3 : NotRep 3 = (exceptions3 : Set ℕ) := by
    ext m
    by_cases hm : m ≤ 4095
    · exact finite.1 m hm
    · have hnot : m ∉ exceptions3 := by
        simp only [exceptions3, Finset.mem_insert, Finset.mem_singleton]
        omega
      exact iff_of_false (tail m (by omega)).1 hnot
  have h4 : NotRep 4 = (exceptions4 : Set ℕ) := by
    ext m
    by_cases hm : m ≤ 4095
    · exact finite.2 m hm
    · have hnot : m ∉ exceptions4 := by
        simp only [exceptions4, Finset.mem_insert, Finset.mem_singleton]
        omega
      exact iff_of_false (tail m (by omega)).2 hnot
  change (NotRep 3).ncard = 2 ∧ (NotRep 4).ncard = 14
  rw [h3, h4, Set.ncard_coe_finset, Set.ncard_coe_finset] <;> decide +kernel

end OMA.R_oeis_a332664_R1_H1_R1
