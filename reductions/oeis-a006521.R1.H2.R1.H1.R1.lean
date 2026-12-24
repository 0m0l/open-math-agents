import OMAReductions.R_oeis_a006521_R1_H2_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a006521.R1.H2.R1 at B = 4.
  For every B ≤ 4, p = 5 and m = 5 satisfy B < 5, 5.Prime, 5 divides the prime-power
  product over q ∈ [2, 5] (since 5 ∣ 2^4 - 1 = 15), 5 ∣ 3^5 + 2 = 245, and in ZMod 5
  we have (3 : ZMod 5) = (-2 : ZMod 5) so their multiplicative orders agree.
  The leftover is every B > 4.
-/

namespace OMA.R_oeis_a006521_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 4 → ∃ p : ℕ, B < p ∧ p.Prime ∧
    ∃ m ∈ (∏ q ∈ (Finset.Icc 2 p).filter Nat.Prime,
        q ^ ((2 ^ (q - 1) - 1).factorization q)).divisors,
      0 < m ∧ (m : ℤ) ∣ 3 ^ m + 2 ∧ p ∣ m ∧
        orderOf (3 : ZMod m.minFac) = orderOf (-2 : ZMod m.minFac)

def H2 : Prop :=
  ∀ B : ℕ, 4 < B → ∃ p : ℕ, B < p ∧ p.Prime ∧
    ∃ m ∈ (∏ q ∈ (Finset.Icc 2 p).filter Nat.Prime,
        q ^ ((2 ^ (q - 1) - 1).factorization q)).divisors,
      0 < m ∧ (m : ℤ) ∣ 3 ^ m + 2 ∧ p ∣ m ∧
        orderOf (3 : ZMod m.minFac) = orderOf (-2 : ZMod m.minFac)

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨5, by omega, by norm_num, 5, ?_, by omega, by norm_num, dvd_rfl, ?_⟩
  · rw [Nat.mem_divisors]
    refine ⟨?_, ?_⟩
    · have h5mem : 5 ∈ (Finset.Icc 2 5).filter Nat.Prime := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, le_rfl⟩, by norm_num⟩
      have hpos : 1 ≤ (2 ^ (5 - 1) - 1).factorization 5 := by
        have hd : 5 ∣ 2 ^ (5 - 1) - 1 := by norm_num
        have hne : 2 ^ (5 - 1) - 1 ≠ 0 := by norm_num
        exact Nat.Prime.dvd_iff_one_le_factorization (by norm_num) hne |>.mp hd
      exact (dvd_pow_self 5 (by omega : (2 ^ (5 - 1) - 1).factorization 5 ≠ 0)).trans
        (Finset.dvd_prod_of_mem _ h5mem)
    · exact Finset.prod_ne_zero_iff.mpr fun q hq =>
        pow_ne_zero _ (Finset.mem_filter.mp hq).2.ne_zero
  · have hm : (5 : ℕ).minFac = 5 := (by norm_num : (5 : ℕ).Prime).minFac_eq
    rw [hm]
    have h3 : (3 : ZMod 5) = (-2 : ZMod 5) := by decide
    rw [h3]

theorem main : H1 → H2 → OMA.R_oeis_a006521_R1_H2_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 4 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a006521_R1_H2_R1_H1_R1
