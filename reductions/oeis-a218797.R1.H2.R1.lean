import OMAReductions.R_oeis_a218797_R1
import Mathlib

/-
  Every n with 1828 < n ≤ 1978 has 2n-1 = p+q+r with p ≤ q ≤ r all prime
  and p²+q²+r² prime. The leftover is the same claim for every n > 1978.
-/

namespace OMA.R_oeis_a218797_R1_H2_R1

private theorem exists_1829 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1829 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 17, 3637, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1830 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1830 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 73, 3583, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1831 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1831 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 191, 3467, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1832 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1832 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 23, 3637, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1833 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1833 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 103, 3559, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1834 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1834 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 257, 3407, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1835 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1835 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 29, 3637, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1836 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1836 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 37, 3631, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1837 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1837 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 11, 3659, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1838 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1838 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 79, 3593, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1839 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1839 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 37, 3637, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1840 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1840 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 3, 3673, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1841 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1841 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 7, 3671, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1842 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1842 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 7, 3673, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1843 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1843 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 5, 3677, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1844 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1844 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 7, 3677, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1845 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1845 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 73, 3613, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1846 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1846 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 17, 3671, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1847 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1847 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 17, 3673, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1848 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1848 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 151, 3541, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1849 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1849 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 23, 3671, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1850 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1850 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 53, 3643, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1851 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1851 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 151, 3547, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1852 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1852 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 3, 3697, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1853 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1853 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 331, 3371, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1854 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1854 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 73, 3631, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1855 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1855 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 383, 3323, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1856 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1856 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 11, 3697, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1857 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1857 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 13, 3697, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1858 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1858 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 11, 3701, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1859 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1859 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 17, 3697, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1860 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1860 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 7, 3709, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1861 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1861 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 179, 3539, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1862 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1862 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 61, 3659, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1863 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1863 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 31, 3691, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1864 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1864 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 101, 3623, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1865 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1865 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 17, 3709, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1866 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1866 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 31, 3697, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1867 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1867 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 59, 3671, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1868 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1868 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 5, 3727, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1869 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1869 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 7, 3727, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1870 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1870 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 347, 3389, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1871 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1871 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 19, 3719, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1872 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1872 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 13, 3727, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1873 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1873 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 443, 3299, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1874 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1874 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 11, 3733, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1875 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1875 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 7, 3739, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1876 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1876 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 47, 3701, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1877 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1877 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 17, 3733, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1878 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1878 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 19, 3733, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1879 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1879 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 617, 3137, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1880 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1880 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 163, 3593, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1881 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1881 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 367, 3391, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1882 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1882 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 89, 3671, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1883 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1883 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 61, 3701, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1884 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1884 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 31, 3733, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1885 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1885 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 47, 3719, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1886 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1886 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 29, 3739, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1887 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1887 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 37, 3733, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1888 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1888 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 11, 3761, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1889 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1889 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 7, 3767, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1890 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1890 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 103, 3673, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1891 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1891 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 239, 3539, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1892 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1892 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 71, 3709, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1893 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1893 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 13, 3769, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1894 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1894 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 647, 3137, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1895 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1895 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 59, 3727, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1896 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1896 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 397, 3391, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1897 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1897 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 131, 3659, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1898 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1898 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 23, 3769, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1899 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1899 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 67, 3727, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1900 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1900 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 137, 3659, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1901 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1901 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 239, 3559, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1902 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1902 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 31, 3769, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1903 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1903 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 5, 3797, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1904 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1904 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 11, 3793, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1905 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1905 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 37, 3769, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1906 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1906 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 11, 3797, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1907 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1907 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 31, 3779, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1908 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1908 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 73, 3739, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1909 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1909 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 11, 3803, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1910 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1910 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 89, 3727, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1911 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1911 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 271, 3547, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1912 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1912 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 23, 3797, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1913 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1913 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 29, 3793, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1914 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1914 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 31, 3793, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1915 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1915 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 3, 3823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1916 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1916 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 7, 3821, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1917 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1917 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 271, 3559, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1918 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1918 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 509, 3323, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1919 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1919 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 11, 3823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1920 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1920 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 43, 3793, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1921 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1921 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 71, 3767, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1922 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1922 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 7, 3833, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1923 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1923 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 73, 3769, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1924 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1924 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 11, 3833, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1925 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1925 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 307, 3539, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1926 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1926 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 151, 3697, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1927 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1927 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 149, 3701, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1928 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1928 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 29, 3823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1929 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1929 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 3, 3851, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1930 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1930 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 3, 3853, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1931 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1931 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 227, 3631, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1932 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1932 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 7, 3853, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1933 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1933 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 29, 3833, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1934 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1934 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 31, 3833, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1935 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1935 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 229, 3637, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1936 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1936 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 17, 3851, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1937 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1937 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 7, 3863, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1938 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1938 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 409, 3463, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1939 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1939 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 257, 3617, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1940 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1940 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 23, 3853, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1941 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1941 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 241, 3637, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1942 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1942 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 347, 3533, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1943 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1943 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 31, 3851, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1944 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1944 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 541, 3343, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1945 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1945 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 53, 3833, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1946 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1946 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 251, 3637, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1947 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1947 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 13, 3877, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1948 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1948 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 11, 3881, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1949 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1949 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 127, 3767, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1950 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1950 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 43, 3853, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1951 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1951 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 101, 3797, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1952 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1952 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 103, 3797, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1953 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1953 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 433, 3469, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1954 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1954 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 227, 3677, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1955 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1955 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 29, 3877, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1956 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1956 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 199, 3709, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1957 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1957 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 29, 3881, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1958 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1958 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 31, 3881, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1959 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1959 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 3, 3911, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1960 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1960 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 53, 3863, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1961 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1961 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 7, 3911, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1962 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1962 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 3, 3917, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1963 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1963 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 389, 3533, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1964 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1964 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 71, 3853, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1965 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1965 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 73, 3853, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1966 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1966 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 5, 3923, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1967 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1967 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 11, 3919, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1968 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1968 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 43, 3889, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1969 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1969 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 131, 3803, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1970 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1970 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 7, 3929, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1971 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1971 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 211, 3727, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1972 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1972 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 107, 3833, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1973 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1973 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 53, 3889, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1974 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1974 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 487, 3457, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1975 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1975 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 179, 3767, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1976 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1976 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 17, 3931, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1977 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1977 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 7, 3943, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1978 :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1978 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  refine ⟨3, 23, 3929, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem exists_block_1829_1848 (n : ℕ) (hlo : 1829 ≤ n) (hhi : n ≤ 1848) (h1715 : 1715 ≤ n) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  interval_cases n
  · exact exists_1829
  · exact exists_1830
  · exact exists_1831
  · exact exists_1832
  · exact exists_1833
  · exact exists_1834
  · exact exists_1835
  · exact exists_1836
  · exact exists_1837
  · exact exists_1838
  · exact exists_1839
  · exact exists_1840
  · exact exists_1841
  · exact exists_1842
  · exact exists_1843
  · exact exists_1844
  · exact exists_1845
  · exact exists_1846
  · exact exists_1847
  · exact exists_1848
private theorem exists_block_1849_1868 (n : ℕ) (hlo : 1849 ≤ n) (hhi : n ≤ 1868) (h1715 : 1715 ≤ n) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  interval_cases n
  · exact exists_1849
  · exact exists_1850
  · exact exists_1851
  · exact exists_1852
  · exact exists_1853
  · exact exists_1854
  · exact exists_1855
  · exact exists_1856
  · exact exists_1857
  · exact exists_1858
  · exact exists_1859
  · exact exists_1860
  · exact exists_1861
  · exact exists_1862
  · exact exists_1863
  · exact exists_1864
  · exact exists_1865
  · exact exists_1866
  · exact exists_1867
  · exact exists_1868
private theorem exists_block_1869_1888 (n : ℕ) (hlo : 1869 ≤ n) (hhi : n ≤ 1888) (h1715 : 1715 ≤ n) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  interval_cases n
  · exact exists_1869
  · exact exists_1870
  · exact exists_1871
  · exact exists_1872
  · exact exists_1873
  · exact exists_1874
  · exact exists_1875
  · exact exists_1876
  · exact exists_1877
  · exact exists_1878
  · exact exists_1879
  · exact exists_1880
  · exact exists_1881
  · exact exists_1882
  · exact exists_1883
  · exact exists_1884
  · exact exists_1885
  · exact exists_1886
  · exact exists_1887
  · exact exists_1888
private theorem exists_block_1889_1908 (n : ℕ) (hlo : 1889 ≤ n) (hhi : n ≤ 1908) (h1715 : 1715 ≤ n) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  interval_cases n
  · exact exists_1889
  · exact exists_1890
  · exact exists_1891
  · exact exists_1892
  · exact exists_1893
  · exact exists_1894
  · exact exists_1895
  · exact exists_1896
  · exact exists_1897
  · exact exists_1898
  · exact exists_1899
  · exact exists_1900
  · exact exists_1901
  · exact exists_1902
  · exact exists_1903
  · exact exists_1904
  · exact exists_1905
  · exact exists_1906
  · exact exists_1907
  · exact exists_1908
private theorem exists_block_1909_1928 (n : ℕ) (hlo : 1909 ≤ n) (hhi : n ≤ 1928) (h1715 : 1715 ≤ n) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  interval_cases n
  · exact exists_1909
  · exact exists_1910
  · exact exists_1911
  · exact exists_1912
  · exact exists_1913
  · exact exists_1914
  · exact exists_1915
  · exact exists_1916
  · exact exists_1917
  · exact exists_1918
  · exact exists_1919
  · exact exists_1920
  · exact exists_1921
  · exact exists_1922
  · exact exists_1923
  · exact exists_1924
  · exact exists_1925
  · exact exists_1926
  · exact exists_1927
  · exact exists_1928
private theorem exists_block_1929_1948 (n : ℕ) (hlo : 1929 ≤ n) (hhi : n ≤ 1948) (h1715 : 1715 ≤ n) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  interval_cases n
  · exact exists_1929
  · exact exists_1930
  · exact exists_1931
  · exact exists_1932
  · exact exists_1933
  · exact exists_1934
  · exact exists_1935
  · exact exists_1936
  · exact exists_1937
  · exact exists_1938
  · exact exists_1939
  · exact exists_1940
  · exact exists_1941
  · exact exists_1942
  · exact exists_1943
  · exact exists_1944
  · exact exists_1945
  · exact exists_1946
  · exact exists_1947
  · exact exists_1948
private theorem exists_block_1949_1968 (n : ℕ) (hlo : 1949 ≤ n) (hhi : n ≤ 1968) (h1715 : 1715 ≤ n) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  interval_cases n
  · exact exists_1949
  · exact exists_1950
  · exact exists_1951
  · exact exists_1952
  · exact exists_1953
  · exact exists_1954
  · exact exists_1955
  · exact exists_1956
  · exact exists_1957
  · exact exists_1958
  · exact exists_1959
  · exact exists_1960
  · exact exists_1961
  · exact exists_1962
  · exact exists_1963
  · exact exists_1964
  · exact exists_1965
  · exact exists_1966
  · exact exists_1967
  · exact exists_1968
private theorem exists_block_1969_1978 (n : ℕ) (hlo : 1969 ≤ n) (hhi : n ≤ 1978) (h1715 : 1715 ≤ n) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  interval_cases n
  · exact exists_1969
  · exact exists_1970
  · exact exists_1971
  · exact exists_1972
  · exact exists_1973
  · exact exists_1974
  · exact exists_1975
  · exact exists_1976
  · exact exists_1977
  · exact exists_1978

private theorem exists_of_range (n : ℕ) (hn : 1828 < n) (hN : n ≤ 1978) (h1715 : 1715 ≤ n) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  have hlo : 1829 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 1978 := hN
  rcases Nat.lt_or_ge n 1849 with hcut1849 | hcut1849
  · exact exists_block_1829_1848 n hlo (Nat.lt_succ_iff.mp hcut1849) h1715
  rcases Nat.lt_or_ge n 1869 with hcut1869 | hcut1869
  · exact exists_block_1849_1868 n hcut1849 (Nat.lt_succ_iff.mp hcut1869) h1715
  rcases Nat.lt_or_ge n 1889 with hcut1889 | hcut1889
  · exact exists_block_1869_1888 n hcut1869 (Nat.lt_succ_iff.mp hcut1889) h1715
  rcases Nat.lt_or_ge n 1909 with hcut1909 | hcut1909
  · exact exists_block_1889_1908 n hcut1889 (Nat.lt_succ_iff.mp hcut1909) h1715
  rcases Nat.lt_or_ge n 1929 with hcut1929 | hcut1929
  · exact exists_block_1909_1928 n hcut1909 (Nat.lt_succ_iff.mp hcut1929) h1715
  rcases Nat.lt_or_ge n 1949 with hcut1949 | hcut1949
  · exact exists_block_1929_1948 n hcut1929 (Nat.lt_succ_iff.mp hcut1949) h1715
  rcases Nat.lt_or_ge n 1969 with hcut1969 | hcut1969
  · exact exists_block_1949_1968 n hcut1949 (Nat.lt_succ_iff.mp hcut1969) h1715
  exact exists_block_1969_1978 n hcut1969 hhi h1715

def H1 : Prop :=
  ∀ n : ℕ, 1715 ≤ n → 1828 < n → n ≤ 1978 →
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
        Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 1715 ≤ n → 1978 < n →
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
        Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2)

theorem H1_holds : H1 := by
  intro n h1715 hn hN
  exact exists_of_range n hn hN h1715

theorem main : H1 → H2 → OMA.R_oeis_a218797_R1.H2 := by
  intro h1 h2 n h1715 hn
  rcases Nat.lt_or_ge 1978 n with h | h
  · exact h2 n h1715 h
  · exact h1 n h1715 hn h

end OMA.R_oeis_a218797_R1_H2_R1
