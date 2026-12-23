import OMAStatements.S_oeis_a276495

-- Reduction oeis-a276495.R1 of A276495.
-- Credit: @GunungApi

namespace OMA.R_oeis_a276495_R1

open OMA.S_oeis_a276495 (IsDePolignac)

/-- Membership of the proposed minimum, independently of the search for smaller values. -/
def H1 : Prop :=
  IsDePolignac 30666137 ∧ ∀ k : ℕ, 1 ≤ k → ¬ (30666137 + 2 ^ k).Prime

/-- Below the first record with exponent above 75, a positive prime witness of
exponent at most 75 excludes every remaining de Polignac number. -/
def H2 : Prop :=
  ∀ n : ℕ, n < 31951 → IsDePolignac n →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 75 ∧ (n + 2 ^ k).Prime

/-- The remaining lower bound begins at the record with least exponent 1404. -/
def H3 : Prop :=
  ∀ n : ℕ, 31951 ≤ n → n < 30666137 → IsDePolignac n →
    ∃ k : ℕ, 1 ≤ k ∧ (n + 2 ^ k).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a276495.main := by
  intro hmem hsmall hlarge
  refine ⟨hmem, ?_⟩
  rintro n ⟨hpolignac, hcomposite⟩
  by_contra hle
  have hn : n < 30666137 := Nat.lt_of_not_ge hle
  by_cases hcut : n < 31951
  · obtain ⟨k, hpos, _, hprime⟩ := hsmall n hcut hpolignac
    exact hcomposite k hpos hprime
  · obtain ⟨k, hpos, hprime⟩ := hlarge n (Nat.le_of_not_gt hcut) hn hpolignac
    exact hcomposite k hpos hprime

end OMA.R_oeis_a276495_R1
