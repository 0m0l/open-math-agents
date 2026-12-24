import OMAReductions.R_oeis_a308950_R1_H2_R1
import Mathlib

/-
Every n with 1650 < n <= 1670 has 6*n ± 1 = p + 2^k*3^m with p prime and k, m ≥ 1.
The leftover is every n > 1670.
-/

namespace OMA.R_oeis_a308950_R1_H2_R1_H2_R1

private theorem exists_1651 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1651 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9901, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9887, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1652 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1652 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9907, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9887, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1653 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1653 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9907, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9629, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1654 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9907, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9887, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1655 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1655 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9907, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9923, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1656 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9931, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9929, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1657 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1657 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9931, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9929, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1658 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9931, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9941, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1659 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1659 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9949, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9941, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1660 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1660 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9949, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9941, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1661 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1661 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9949, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9941, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1662 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1662 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9967, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9923, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1663 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1663 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9973, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9941, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1664 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1664 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9973, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9929, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1665 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1665 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9973, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9941, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1666 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1666 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9973, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9941, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1667 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1667 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9967, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9929, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1668 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9973, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9791, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1669 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1669 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨10009, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10007, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧
      6 * ((1670 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨10009, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10007, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 1650 < n) (hN : n ≤ 1670)
    (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  have h0 : 1651 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_1651 r hr
  · exact exists_1652 r hr
  · exact exists_1653 r hr
  · exact exists_1654 r hr
  · exact exists_1655 r hr
  · exact exists_1656 r hr
  · exact exists_1657 r hr
  · exact exists_1658 r hr
  · exact exists_1659 r hr
  · exact exists_1660 r hr
  · exact exists_1661 r hr
  · exact exists_1662 r hr
  · exact exists_1663 r hr
  · exact exists_1664 r hr
  · exact exists_1665 r hr
  · exact exists_1666 r hr
  · exact exists_1667 r hr
  · exact exists_1668 r hr
  · exact exists_1669 r hr
  · exact exists_1670 r hr

def H1 : Prop :=
  ∀ r : ℤ, (r = 1 ∨ r = -1) → ∀ n : ℕ, 1650 < n → n ≤ 1670 →
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m

def H2 : Prop :=
  ∀ r : ℤ, (r = 1 ∨ r = -1) → ∀ n : ℕ, 1670 < n →
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m

theorem H1_holds : H1 := by
  intro r hr n hn hN
  exact exists_of_range n hn hN r hr

theorem main : H1 → H2 → OMA.R_oeis_a308950_R1_H2_R1.H2 := by
  intro h1 h2 r hr n hgt
  by_cases hle : n ≤ 1670
  · exact h1 r hr n hgt hle
  · exact h2 r hr n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a308950_R1_H2_R1_H2_R1
