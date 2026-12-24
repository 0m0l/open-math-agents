import OMAReductions.R_mo_304251_R1_H2_R1

namespace OMA.R_mo_304251_R1_H2_R1_H2_R1

open OMA.S_mo_304251

/-- In the bounded range, only the prime divisibility test is needed. -/
def H1 : Prop :=
  ∀ k m : ℕ, 9 ≤ k → k ≤ 251 → Odd k → ¬ k.Prime → k ≤ m →
    (∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ k → k < 2 * p →
      let s := k - p
      let x := (m : ℤ) + 1
      (p : ℤ) ∣ ∑ j ∈ Finset.range (s + 1),
        (-1 : ℤ) ^ (s + j) * (s.choose j : ℤ) ^ 3 *
          (∏ r ∈ Finset.range j, (x + (s : ℤ) + (r : ℤ) + 1)) *
          (∏ r ∈ Finset.range (s - j), (x - (s : ℤ) - (r : ℤ) - 1))) →
    racahSum k m ≠ 0

/-- The remaining odd indices. -/
def H2 : Prop :=
  ∀ k m : ℕ, 251 < k → Odd k → ¬ k.Prime →
    k + 5 ≤ m → 2 * (m + 1) < k ^ 2 →
    6 ∣ (k + m + 1).choose (2 * k + 1) →
    (m - k) * (m + k + 2) ∣ (3 * k + 1).descFactorial k →
    (∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ k → k < 2 * p →
      let s := k - p
      let x := (m : ℤ) + 1
      (p : ℤ) ∣ ∑ j ∈ Finset.range (s + 1),
        (-1 : ℤ) ^ (s + j) * (s.choose j : ℤ) ^ 3 *
          (∏ r ∈ Finset.range j, (x + (s : ℤ) + (r : ℤ) + 1)) *
          (∏ r ∈ Finset.range (s - j), (x - (s : ℤ) - (r : ℤ) - 1))) →
    racahSum k m ≠ 0

theorem main : H1 → H2 → OMA.R_mo_304251_R1_H2_R1.H2 := by
  intro small large k m hk odd composite hm window six divisor residues
  rcases le_or_gt k 251 with h | h
  · exact small k m hk h odd composite (by omega) residues
  · exact large k m h odd composite hm window six divisor residues

end OMA.R_mo_304251_R1_H2_R1_H2_R1
