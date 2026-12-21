import OMAReductions.R_oeis_a332664_R1

namespace OMA.R_oeis_a332664_R1_H3_R1

open OMA.S_oeis_a332664

/-- Counts of exceptions through 69631 for exponent 7 and 360447 for exponent 8. -/
def H1 : Prop :=
  (Set.ncard {m : ℕ | m < 69632 ∧ m ∈ NotRep 7} = 109) ∧
  (Set.ncard {m : ℕ | m < 360448 ∧ m ∈ NotRep 8} = 245)

/-- Representability beyond the finite range. -/
def H2 : Prop :=
  (∀ m : ℕ, 69632 ≤ m → m ∉ NotRep 7) ∧
  (∀ m : ℕ, 360448 ≤ m → m ∉ NotRep 8)

theorem main : H1 → H2 → OMA.R_oeis_a332664_R1.H3 := by
  intro finite tail
  have he7 : NotRep 7 = {m : ℕ | m < 69632 ∧ m ∈ NotRep 7} := by
    ext m
    change (m ∈ NotRep 7) ↔ (m < 69632 ∧ m ∈ NotRep 7)
    constructor
    · intro hm
      by_cases hcut : m < 69632
      · exact ⟨hcut, hm⟩
      · exact False.elim (tail.1 m (by omega) hm)
    · exact And.right
  have he8 : NotRep 8 = {m : ℕ | m < 360448 ∧ m ∈ NotRep 8} := by
    ext m
    change (m ∈ NotRep 8) ↔ (m < 360448 ∧ m ∈ NotRep 8)
    constructor
    · intro hm
      by_cases hcut : m < 360448
      · exact ⟨hcut, hm⟩
      · exact False.elim (tail.2 m (by omega) hm)
    · exact And.right
  change (NotRep 7).ncard = 109 ∧ (NotRep 8).ncard = 245
  rw [he7, he8]
  exact finite

end OMA.R_oeis_a332664_R1_H3_R1
