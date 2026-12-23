import OMAReductions.R_oeis_a325638_R1

-- Reduction oeis-a325638.R1.H2.R1 of step oeis-a325638.R1.H2
-- Credit: @mrcoven94

namespace OMA.R_oeis_a325638_R1_H2_R1

open OMA.S_oeis_a325638

/-- The divisor sum from the multiplier one case is the ordinary perfect-number condition. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → Odd m → ¬ IsSquare m → sigma m ≠ 2 * m

/-- The remaining cases involve a carryless multiplier with at least two binary digits. -/
def H2 : Prop :=
  ∀ m k : ℕ, 0 < m → Odd m → ¬ IsSquare m → 2 ≤ k → clmul (2 * m) k ≠ sigma m

theorem main : H1 → H2 → OMA.R_oeis_a325638_R1.H2 := by
  rintro hperfect hcarry m hm ⟨k, hk⟩ hns
  rcases Nat.even_or_odd m with heven | hodd
  · exact heven
  · exfalso
    rcases k with _ | k
    · have hmem : 1 ∈ Nat.divisors m := Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩
      have hpos : 1 ≤ sigma m := Finset.single_le_sum (fun d _ => Nat.zero_le d) hmem
      simp [clmul, cl] at hk
      omega
    · rcases k with _ | k
      · exact hperfect m hm hodd hns (by simpa [clmul, cl] using hk.symm)
      · exact hcarry m (k + 2) hm hodd hns (by omega) hk

end OMA.R_oeis_a325638_R1_H2_R1
