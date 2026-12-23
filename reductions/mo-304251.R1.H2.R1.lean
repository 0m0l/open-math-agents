import OMAReductions.R_mo_304251_R1

namespace OMA.R_mo_304251_R1_H2_R1

open OMA.S_mo_304251

/-- Every zero gives a prime divisibility condition at the smaller index. -/
def H1 : Prop :=
  ∀ k m p : ℕ, k ≤ m → p.Prime → 7 ≤ p → p ≤ k → k < 2 * p →
    racahSum k m = 0 →
    let s := k - p
    let x := (m : ℤ) + 1
    (p : ℤ) ∣ ∑ j ∈ Finset.range (s + 1),
      (-1 : ℤ) ^ (s + j) * (s.choose j : ℤ) ^ 3 *
        (∏ r ∈ Finset.range j, (x + (s : ℤ) + (r : ℤ) + 1)) *
        (∏ r ∈ Finset.range (s - j), (x - (s : ℤ) - (r : ℤ) - 1))

/-- In the odd window, impose the additional prime divisibility test. -/
def H2 : Prop :=
  ∀ k m : ℕ, 9 ≤ k → Odd k → ¬ k.Prime →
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

theorem main : H1 → H2 → OMA.R_mo_304251_R1.H2 := by
  intro transfer odd k m h₁ h₂ h₃ h₄ h₅ h₆ h₇ hz
  exact odd k m h₁ h₂ h₃ h₄ h₅ h₆ h₇ (fun p hp hs hpk hkp =>
    transfer k m p (by omega) hp hs hpk hkp hz) hz

end OMA.R_mo_304251_R1_H2_R1
