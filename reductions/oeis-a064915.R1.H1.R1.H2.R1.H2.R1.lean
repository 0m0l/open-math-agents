import OMAReductions.R_oeis_a064915_R1_H1_R1_H2_R1
import Mathlib

/-
Every odd n with 1800 < n <= 1820 is p + 4*q for primes p and q.
Even inputs in that range are impossible. The leftover is every odd n > 1820.
-/

namespace OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1

private theorem exists_1801 (ho : 1801 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1801 = p + q * 2 ^ 2 :=
  ⟨1789, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1802 (ho : 1802 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1802 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1803 (ho : 1803 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1803 = p + q * 2 ^ 2 :=
  ⟨1783, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1804 (ho : 1804 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1804 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1805 (ho : 1805 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1805 = p + q * 2 ^ 2 :=
  ⟨1777, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1806 (ho : 1806 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1806 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1807 (ho : 1807 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1807 = p + q * 2 ^ 2 :=
  ⟨1787, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1808 (ho : 1808 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1808 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1809 (ho : 1809 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1809 = p + q * 2 ^ 2 :=
  ⟨1801, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1810 (ho : 1810 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1810 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1811 (ho : 1811 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1811 = p + q * 2 ^ 2 :=
  ⟨1783, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1812 (ho : 1812 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1812 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1813 (ho : 1813 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1813 = p + q * 2 ^ 2 :=
  ⟨1801, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1814 (ho : 1814 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1814 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1815 (ho : 1815 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1815 = p + q * 2 ^ 2 :=
  ⟨1787, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1816 (ho : 1816 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1816 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1817 (ho : 1817 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1817 = p + q * 2 ^ 2 :=
  ⟨1789, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1818 (ho : 1818 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1818 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1819 (ho : 1819 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1819 = p + q * 2 ^ 2 :=
  ⟨1811, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1820 (ho : 1820 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1820 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)

private theorem exists_of_range (n : ℕ) (hn : 1800 < n) (hN : n ≤ 1820) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  have h0 : 1801 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_1801 ho
  · exact exists_1802 ho
  · exact exists_1803 ho
  · exact exists_1804 ho
  · exact exists_1805 ho
  · exact exists_1806 ho
  · exact exists_1807 ho
  · exact exists_1808 ho
  · exact exists_1809 ho
  · exact exists_1810 ho
  · exact exists_1811 ho
  · exact exists_1812 ho
  · exact exists_1813 ho
  · exact exists_1814 ho
  · exact exists_1815 ho
  · exact exists_1816 ho
  · exact exists_1817 ho
  · exact exists_1818 ho
  · exact exists_1819 ho
  · exact exists_1820 ho

def H1 : Prop :=
  ∀ n : ℕ, 1800 < n → n ≤ 1820 → n % 2 = 1 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 1820 < n → n % 2 = 1 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hgt ho
  by_cases hle : n ≤ 1820
  · exact h1 n hgt hle ho
  · exact h2 n (Nat.lt_of_not_ge hle) ho

end OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1
