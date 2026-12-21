import OMAReductions.R_oeis_a332664_R1

namespace OMA.R_oeis_a332664_R1_H4_R1

open OMA.S_oeis_a332664

/-- Counts of exceptions through 614399 for exponent 9. -/
def H1 : Prop :=
  Set.ncard {m : ℕ | m < 614400 ∧ m ∈ NotRep 9} = 381

/-- Representability beyond the finite range. -/
def H2 : Prop :=
  ∀ m : ℕ, 614400 ≤ m → m ∉ NotRep 9

theorem main : H1 → H2 → OMA.R_oeis_a332664_R1.H4 := by
  intro finite tail
  have he9 : NotRep 9 = {m : ℕ | m < 614400 ∧ m ∈ NotRep 9} := by
    ext m
    change (m ∈ NotRep 9) ↔ (m < 614400 ∧ m ∈ NotRep 9)
    constructor
    · intro hm
      by_cases hcut : m < 614400
      · exact ⟨hcut, hm⟩
      · exact False.elim (tail m (by omega) hm)
    · exact And.right
  change (NotRep 9).ncard = 381
  rw [he9]
  exact finite

end OMA.R_oeis_a332664_R1_H4_R1
