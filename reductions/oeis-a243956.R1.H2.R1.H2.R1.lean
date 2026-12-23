import OMAReductions.R_oeis_a243956_R1_H2_R1
import Mathlib

/-
Every n with 1851 < n <= 1863 is a sum of two centers of a prime pair (6k-1, 6k+1).
The leftover is every n > 1863.
-/

namespace OMA.R_oeis_a243956_R1_H2_R1_H2_R1

private theorem at_1852 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1852 ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime :=
  ⟨7, 1845, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1853 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1853 ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime :=
  ⟨10, 1843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1854 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1854 ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime :=
  ⟨1, 1853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1855 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1855 ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime :=
  ⟨2, 1853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1856 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1856 ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime :=
  ⟨3, 1853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1857 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1857 ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime :=
  ⟨12, 1845, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1858 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1858 ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime :=
  ⟨5, 1853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1859 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1859 ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime :=
  ⟨137, 1722, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1860 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1860 ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime :=
  ⟨7, 1853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1861 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1861 ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime :=
  ⟨1, 1860, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1862 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1862 ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime :=
  ⟨2, 1860, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1863 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1863 ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime :=
  ⟨1, 1862, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem band (n : ℕ) (h701 : 701 < n) (hgt : 1851 < n) (hle : n ≤ 1863) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  have h0 : 1852 ≤ n := Nat.succ_le_of_lt hgt
  interval_cases n
  · exact at_1852
  · exact at_1853
  · exact at_1854
  · exact at_1855
  · exact at_1856
  · exact at_1857
  · exact at_1858
  · exact at_1859
  · exact at_1860
  · exact at_1861
  · exact at_1862
  · exact at_1863

def H1 : Prop :=
  ∀ n : ℕ, 701 < n → 1851 < n → n ≤ 1863 →
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 701 < n → 1863 < n →
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime

theorem H1_holds : H1 := by
  intro n h701 hgt hle
  exact band n h701 hgt hle

theorem main : H1 → H2 → OMA.R_oeis_a243956_R1_H2_R1.H2 := by
  intro h1 h2 n h701 hgt
  by_cases hle : n ≤ 1863
  · exact h1 n h701 hgt hle
  · exact h2 n h701 (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a243956_R1_H2_R1_H2_R1
