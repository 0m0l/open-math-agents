import OMAReductions.R_oeis_a059998_R1
import Mathlib

-- Reduction oeis-a059998.R1.H2.R2 of step oeis-a059998.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_oeis_a059998_R1_H2_R2

/- Sieve both summands at the cube root of the even remainder m.
   A surviving composite has only two prime factors with multiplicity:
   three factors would have product greater than m. Count ordered pairs
   by their left endpoint. Both estimates use the same local denominator
   so no uniform estimate for the singular series is required. -/

/-- Lower bound for the prime left endpoints among the sifted pairs. -/
def H1 : Prop :=
  ∀ m : ℕ, 1004 ≤ m → m % 2 = 0 →
    let S := (Finset.Icc 2 (m - 2)).filter fun p =>
      m < (Nat.minFac p) ^ 3 ∧ m < (Nat.minFac (m - p)) ^ 3
    S.card ≤ 3 * (S.filter fun p => Nat.Prime p).card

/-- Strict upper bound for the mixed prime-composite pairs. -/
def H2 : Prop :=
  ∀ m : ℕ, 1004 ≤ m → m % 2 = 0 →
    let S := (Finset.Icc 2 (m - 2)).filter fun p =>
      m < (Nat.minFac p) ^ 3 ∧ m < (Nat.minFac (m - p)) ^ 3
    3 * (S.filter fun p => Nat.Prime p ∧ ¬ Nat.Prime (m - p)).card < S.card

theorem main : H1 → H2 → OMA.R_oeis_a059998_R1.H2 := by
  intro lower loss n _ hn
  obtain ⟨r, hr, hm, he⟩ :
      ∃ r : ℕ, Nat.Prime r ∧ 1004 ≤ n - r ∧ (n - r) % 2 = 0 := by
    by_cases h : n % 2 = 0
    · exact ⟨2, Nat.prime_two, by omega, by omega⟩
    · exact ⟨3, Nat.prime_three, by omega, by omega⟩
  let m := n - r
  have hmr : m + r = n := by unfold m; omega
  let S := (Finset.Icc 2 (m - 2)).filter fun p =>
    m < (Nat.minFac p) ^ 3 ∧ m < (Nat.minFac (m - p)) ^ 3
  have hlow : S.card ≤ 3 * (S.filter fun p => Nat.Prime p).card :=
    lower m hm he
  have hbad : 3 * (S.filter fun p => Nat.Prime p ∧ ¬ Nat.Prime (m - p)).card <
      S.card := loss m hm he
  by_contra hnone
  have hsub : (S.filter fun p => Nat.Prime p) ⊆
      (S.filter fun p => Nat.Prime p ∧ ¬ Nat.Prime (m - p)) := by
    intro p hp
    obtain ⟨hs, hprime⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hs, hprime, ?_⟩
    intro hq
    have hbound : p ≤ m - 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
    exact hnone ⟨p, m - p, r, hprime, hq, hr, by omega⟩
  exact (not_lt_of_ge (hlow.trans (Nat.mul_le_mul_left 3
    (Finset.card_le_card hsub)))) hbad

end OMA.R_oeis_a059998_R1_H2_R2
