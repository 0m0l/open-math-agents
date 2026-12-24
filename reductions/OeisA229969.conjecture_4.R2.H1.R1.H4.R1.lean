import OMAReductions.R_OeisA229969_conjecture_4_R2_H1_R1
import Mathlib

/-
  Every n with 1800 < n ≤ 1950: if n ≢ 3 mod 5 there is 0 < y < n - 3 with 2y + 1 and 6y(n-3-y) ± 1 prime.
  The leftover is every n > 1950.
-/

namespace OMA.R_OeisA229969_conjecture_4_R2_H1_R1_H4_R1

private theorem exists_1801 (hm : 1801 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1801 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1801 - 3 - y) - 1).Prime ∧ (6 * y * (1801 - 3 - y) + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1802 (hm : 1802 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1802 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1802 - 3 - y) - 1).Prime ∧ (6 * y * (1802 - 3 - y) + 1).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1803 (hm : 1803 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1803 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1803 - 3 - y) - 1).Prime ∧ (6 * y * (1803 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1804 (hm : 1804 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1804 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1804 - 3 - y) - 1).Prime ∧ (6 * y * (1804 - 3 - y) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1805 (hm : 1805 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1805 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1805 - 3 - y) - 1).Prime ∧ (6 * y * (1805 - 3 - y) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1806 (hm : 1806 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1806 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1806 - 3 - y) - 1).Prime ∧ (6 * y * (1806 - 3 - y) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1807 (hm : 1807 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1807 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1807 - 3 - y) - 1).Prime ∧ (6 * y * (1807 - 3 - y) + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1808 (hm : 1808 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1808 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1808 - 3 - y) - 1).Prime ∧ (6 * y * (1808 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1809 (hm : 1809 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1809 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1809 - 3 - y) - 1).Prime ∧ (6 * y * (1809 - 3 - y) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1810 (hm : 1810 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1810 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1810 - 3 - y) - 1).Prime ∧ (6 * y * (1810 - 3 - y) + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1811 (hm : 1811 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1811 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1811 - 3 - y) - 1).Prime ∧ (6 * y * (1811 - 3 - y) + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1812 (hm : 1812 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1812 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1812 - 3 - y) - 1).Prime ∧ (6 * y * (1812 - 3 - y) + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1813 (hm : 1813 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1813 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1813 - 3 - y) - 1).Prime ∧ (6 * y * (1813 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1814 (hm : 1814 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1814 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1814 - 3 - y) - 1).Prime ∧ (6 * y * (1814 - 3 - y) + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1815 (hm : 1815 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1815 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1815 - 3 - y) - 1).Prime ∧ (6 * y * (1815 - 3 - y) + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1816 (hm : 1816 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1816 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1816 - 3 - y) - 1).Prime ∧ (6 * y * (1816 - 3 - y) + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1817 (hm : 1817 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1817 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1817 - 3 - y) - 1).Prime ∧ (6 * y * (1817 - 3 - y) + 1).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1818 (hm : 1818 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1818 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1818 - 3 - y) - 1).Prime ∧ (6 * y * (1818 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1819 (hm : 1819 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1819 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1819 - 3 - y) - 1).Prime ∧ (6 * y * (1819 - 3 - y) + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1820 (hm : 1820 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1820 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1820 - 3 - y) - 1).Prime ∧ (6 * y * (1820 - 3 - y) + 1).Prime :=
  ⟨153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1821 (hm : 1821 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1821 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1821 - 3 - y) - 1).Prime ∧ (6 * y * (1821 - 3 - y) + 1).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1822 (hm : 1822 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1822 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1822 - 3 - y) - 1).Prime ∧ (6 * y * (1822 - 3 - y) + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1823 (hm : 1823 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1823 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1823 - 3 - y) - 1).Prime ∧ (6 * y * (1823 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1824 (hm : 1824 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1824 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1824 - 3 - y) - 1).Prime ∧ (6 * y * (1824 - 3 - y) + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1825 (hm : 1825 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1825 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1825 - 3 - y) - 1).Prime ∧ (6 * y * (1825 - 3 - y) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1826 (hm : 1826 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1826 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1826 - 3 - y) - 1).Prime ∧ (6 * y * (1826 - 3 - y) + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1827 (hm : 1827 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1827 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1827 - 3 - y) - 1).Prime ∧ (6 * y * (1827 - 3 - y) + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1828 (hm : 1828 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1828 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1828 - 3 - y) - 1).Prime ∧ (6 * y * (1828 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1829 (hm : 1829 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1829 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1829 - 3 - y) - 1).Prime ∧ (6 * y * (1829 - 3 - y) + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1830 (hm : 1830 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1830 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1830 - 3 - y) - 1).Prime ∧ (6 * y * (1830 - 3 - y) + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1831 (hm : 1831 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1831 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1831 - 3 - y) - 1).Prime ∧ (6 * y * (1831 - 3 - y) + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1832 (hm : 1832 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1832 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1832 - 3 - y) - 1).Prime ∧ (6 * y * (1832 - 3 - y) + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1833 (hm : 1833 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1833 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1833 - 3 - y) - 1).Prime ∧ (6 * y * (1833 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1834 (hm : 1834 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1834 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1834 - 3 - y) - 1).Prime ∧ (6 * y * (1834 - 3 - y) + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1835 (hm : 1835 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1835 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1835 - 3 - y) - 1).Prime ∧ (6 * y * (1835 - 3 - y) + 1).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1836 (hm : 1836 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1836 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1836 - 3 - y) - 1).Prime ∧ (6 * y * (1836 - 3 - y) + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1837 (hm : 1837 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1837 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1837 - 3 - y) - 1).Prime ∧ (6 * y * (1837 - 3 - y) + 1).Prime :=
  ⟨44, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1838 (hm : 1838 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1838 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1838 - 3 - y) - 1).Prime ∧ (6 * y * (1838 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1839 (hm : 1839 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1839 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1839 - 3 - y) - 1).Prime ∧ (6 * y * (1839 - 3 - y) + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1840 (hm : 1840 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1840 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1840 - 3 - y) - 1).Prime ∧ (6 * y * (1840 - 3 - y) + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1841 (hm : 1841 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1841 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1841 - 3 - y) - 1).Prime ∧ (6 * y * (1841 - 3 - y) + 1).Prime :=
  ⟨81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1842 (hm : 1842 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1842 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1842 - 3 - y) - 1).Prime ∧ (6 * y * (1842 - 3 - y) + 1).Prime :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1843 (hm : 1843 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1843 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1843 - 3 - y) - 1).Prime ∧ (6 * y * (1843 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1844 (hm : 1844 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1844 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1844 - 3 - y) - 1).Prime ∧ (6 * y * (1844 - 3 - y) + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1845 (hm : 1845 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1845 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1845 - 3 - y) - 1).Prime ∧ (6 * y * (1845 - 3 - y) + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1846 (hm : 1846 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1846 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1846 - 3 - y) - 1).Prime ∧ (6 * y * (1846 - 3 - y) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1847 (hm : 1847 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1847 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1847 - 3 - y) - 1).Prime ∧ (6 * y * (1847 - 3 - y) + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1848 (hm : 1848 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1848 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1848 - 3 - y) - 1).Prime ∧ (6 * y * (1848 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1849 (hm : 1849 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1849 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1849 - 3 - y) - 1).Prime ∧ (6 * y * (1849 - 3 - y) + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1850 (hm : 1850 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1850 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1850 - 3 - y) - 1).Prime ∧ (6 * y * (1850 - 3 - y) + 1).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1851 (hm : 1851 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1851 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1851 - 3 - y) - 1).Prime ∧ (6 * y * (1851 - 3 - y) + 1).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1852 (hm : 1852 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1852 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1852 - 3 - y) - 1).Prime ∧ (6 * y * (1852 - 3 - y) + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1853 (hm : 1853 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1853 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1853 - 3 - y) - 1).Prime ∧ (6 * y * (1853 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1854 (hm : 1854 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1854 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1854 - 3 - y) - 1).Prime ∧ (6 * y * (1854 - 3 - y) + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1855 (hm : 1855 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1855 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1855 - 3 - y) - 1).Prime ∧ (6 * y * (1855 - 3 - y) + 1).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1856 (hm : 1856 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1856 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1856 - 3 - y) - 1).Prime ∧ (6 * y * (1856 - 3 - y) + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1857 (hm : 1857 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1857 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1857 - 3 - y) - 1).Prime ∧ (6 * y * (1857 - 3 - y) + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1858 (hm : 1858 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1858 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1858 - 3 - y) - 1).Prime ∧ (6 * y * (1858 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1859 (hm : 1859 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1859 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1859 - 3 - y) - 1).Prime ∧ (6 * y * (1859 - 3 - y) + 1).Prime :=
  ⟨81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1860 (hm : 1860 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1860 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1860 - 3 - y) - 1).Prime ∧ (6 * y * (1860 - 3 - y) + 1).Prime :=
  ⟨245, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1861 (hm : 1861 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1861 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1861 - 3 - y) - 1).Prime ∧ (6 * y * (1861 - 3 - y) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1862 (hm : 1862 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1862 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1862 - 3 - y) - 1).Prime ∧ (6 * y * (1862 - 3 - y) + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1863 (hm : 1863 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1863 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1863 - 3 - y) - 1).Prime ∧ (6 * y * (1863 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1864 (hm : 1864 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1864 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1864 - 3 - y) - 1).Prime ∧ (6 * y * (1864 - 3 - y) + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1865 (hm : 1865 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1865 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1865 - 3 - y) - 1).Prime ∧ (6 * y * (1865 - 3 - y) + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1866 (hm : 1866 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1866 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1866 - 3 - y) - 1).Prime ∧ (6 * y * (1866 - 3 - y) + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1867 (hm : 1867 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1867 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1867 - 3 - y) - 1).Prime ∧ (6 * y * (1867 - 3 - y) + 1).Prime :=
  ⟨65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1868 (hm : 1868 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1868 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1868 - 3 - y) - 1).Prime ∧ (6 * y * (1868 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1869 (hm : 1869 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1869 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1869 - 3 - y) - 1).Prime ∧ (6 * y * (1869 - 3 - y) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1870 (hm : 1870 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1870 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1870 - 3 - y) - 1).Prime ∧ (6 * y * (1870 - 3 - y) + 1).Prime :=
  ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1871 (hm : 1871 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1871 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1871 - 3 - y) - 1).Prime ∧ (6 * y * (1871 - 3 - y) + 1).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1872 (hm : 1872 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1872 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1872 - 3 - y) - 1).Prime ∧ (6 * y * (1872 - 3 - y) + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1873 (hm : 1873 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1873 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1873 - 3 - y) - 1).Prime ∧ (6 * y * (1873 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1874 (hm : 1874 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1874 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1874 - 3 - y) - 1).Prime ∧ (6 * y * (1874 - 3 - y) + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1875 (hm : 1875 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1875 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1875 - 3 - y) - 1).Prime ∧ (6 * y * (1875 - 3 - y) + 1).Prime :=
  ⟨98, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1876 (hm : 1876 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1876 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1876 - 3 - y) - 1).Prime ∧ (6 * y * (1876 - 3 - y) + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1877 (hm : 1877 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1877 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1877 - 3 - y) - 1).Prime ∧ (6 * y * (1877 - 3 - y) + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1878 (hm : 1878 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1878 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1878 - 3 - y) - 1).Prime ∧ (6 * y * (1878 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1879 (hm : 1879 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1879 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1879 - 3 - y) - 1).Prime ∧ (6 * y * (1879 - 3 - y) + 1).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1880 (hm : 1880 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1880 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1880 - 3 - y) - 1).Prime ∧ (6 * y * (1880 - 3 - y) + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1881 (hm : 1881 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1881 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1881 - 3 - y) - 1).Prime ∧ (6 * y * (1881 - 3 - y) + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1882 (hm : 1882 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1882 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1882 - 3 - y) - 1).Prime ∧ (6 * y * (1882 - 3 - y) + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1883 (hm : 1883 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1883 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1883 - 3 - y) - 1).Prime ∧ (6 * y * (1883 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1884 (hm : 1884 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1884 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1884 - 3 - y) - 1).Prime ∧ (6 * y * (1884 - 3 - y) + 1).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1885 (hm : 1885 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1885 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1885 - 3 - y) - 1).Prime ∧ (6 * y * (1885 - 3 - y) + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1886 (hm : 1886 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1886 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1886 - 3 - y) - 1).Prime ∧ (6 * y * (1886 - 3 - y) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1887 (hm : 1887 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1887 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1887 - 3 - y) - 1).Prime ∧ (6 * y * (1887 - 3 - y) + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1888 (hm : 1888 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1888 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1888 - 3 - y) - 1).Prime ∧ (6 * y * (1888 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1889 (hm : 1889 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1889 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1889 - 3 - y) - 1).Prime ∧ (6 * y * (1889 - 3 - y) + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1890 (hm : 1890 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1890 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1890 - 3 - y) - 1).Prime ∧ (6 * y * (1890 - 3 - y) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1891 (hm : 1891 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1891 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1891 - 3 - y) - 1).Prime ∧ (6 * y * (1891 - 3 - y) + 1).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1892 (hm : 1892 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1892 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1892 - 3 - y) - 1).Prime ∧ (6 * y * (1892 - 3 - y) + 1).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1893 (hm : 1893 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1893 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1893 - 3 - y) - 1).Prime ∧ (6 * y * (1893 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1894 (hm : 1894 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1894 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1894 - 3 - y) - 1).Prime ∧ (6 * y * (1894 - 3 - y) + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1895 (hm : 1895 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1895 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1895 - 3 - y) - 1).Prime ∧ (6 * y * (1895 - 3 - y) + 1).Prime :=
  ⟨119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1896 (hm : 1896 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1896 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1896 - 3 - y) - 1).Prime ∧ (6 * y * (1896 - 3 - y) + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1897 (hm : 1897 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1897 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1897 - 3 - y) - 1).Prime ∧ (6 * y * (1897 - 3 - y) + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1898 (hm : 1898 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1898 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1898 - 3 - y) - 1).Prime ∧ (6 * y * (1898 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1899 (hm : 1899 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1899 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1899 - 3 - y) - 1).Prime ∧ (6 * y * (1899 - 3 - y) + 1).Prime :=
  ⟨210, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1900 (hm : 1900 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1900 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1900 - 3 - y) - 1).Prime ∧ (6 * y * (1900 - 3 - y) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1901 (hm : 1901 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1901 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1901 - 3 - y) - 1).Prime ∧ (6 * y * (1901 - 3 - y) + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1902 (hm : 1902 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1902 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1902 - 3 - y) - 1).Prime ∧ (6 * y * (1902 - 3 - y) + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1903 (hm : 1903 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1903 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1903 - 3 - y) - 1).Prime ∧ (6 * y * (1903 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1904 (hm : 1904 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1904 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1904 - 3 - y) - 1).Prime ∧ (6 * y * (1904 - 3 - y) + 1).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1905 (hm : 1905 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1905 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1905 - 3 - y) - 1).Prime ∧ (6 * y * (1905 - 3 - y) + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1906 (hm : 1906 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1906 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1906 - 3 - y) - 1).Prime ∧ (6 * y * (1906 - 3 - y) + 1).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1907 (hm : 1907 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1907 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1907 - 3 - y) - 1).Prime ∧ (6 * y * (1907 - 3 - y) + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1908 (hm : 1908 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1908 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1908 - 3 - y) - 1).Prime ∧ (6 * y * (1908 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1909 (hm : 1909 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1909 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1909 - 3 - y) - 1).Prime ∧ (6 * y * (1909 - 3 - y) + 1).Prime :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1910 (hm : 1910 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1910 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1910 - 3 - y) - 1).Prime ∧ (6 * y * (1910 - 3 - y) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1911 (hm : 1911 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1911 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1911 - 3 - y) - 1).Prime ∧ (6 * y * (1911 - 3 - y) + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1912 (hm : 1912 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1912 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1912 - 3 - y) - 1).Prime ∧ (6 * y * (1912 - 3 - y) + 1).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1913 (hm : 1913 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1913 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1913 - 3 - y) - 1).Prime ∧ (6 * y * (1913 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1914 (hm : 1914 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1914 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1914 - 3 - y) - 1).Prime ∧ (6 * y * (1914 - 3 - y) + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1915 (hm : 1915 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1915 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1915 - 3 - y) - 1).Prime ∧ (6 * y * (1915 - 3 - y) + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1916 (hm : 1916 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1916 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1916 - 3 - y) - 1).Prime ∧ (6 * y * (1916 - 3 - y) + 1).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1917 (hm : 1917 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1917 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1917 - 3 - y) - 1).Prime ∧ (6 * y * (1917 - 3 - y) + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1918 (hm : 1918 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1918 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1918 - 3 - y) - 1).Prime ∧ (6 * y * (1918 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1919 (hm : 1919 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1919 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1919 - 3 - y) - 1).Prime ∧ (6 * y * (1919 - 3 - y) + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1920 (hm : 1920 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1920 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1920 - 3 - y) - 1).Prime ∧ (6 * y * (1920 - 3 - y) + 1).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1921 (hm : 1921 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1921 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1921 - 3 - y) - 1).Prime ∧ (6 * y * (1921 - 3 - y) + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1922 (hm : 1922 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1922 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1922 - 3 - y) - 1).Prime ∧ (6 * y * (1922 - 3 - y) + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1923 (hm : 1923 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1923 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1923 - 3 - y) - 1).Prime ∧ (6 * y * (1923 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1924 (hm : 1924 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1924 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1924 - 3 - y) - 1).Prime ∧ (6 * y * (1924 - 3 - y) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1925 (hm : 1925 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1925 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1925 - 3 - y) - 1).Prime ∧ (6 * y * (1925 - 3 - y) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1926 (hm : 1926 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1926 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1926 - 3 - y) - 1).Prime ∧ (6 * y * (1926 - 3 - y) + 1).Prime :=
  ⟨140, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1927 (hm : 1927 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1927 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1927 - 3 - y) - 1).Prime ∧ (6 * y * (1927 - 3 - y) + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1928 (hm : 1928 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1928 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1928 - 3 - y) - 1).Prime ∧ (6 * y * (1928 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1929 (hm : 1929 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1929 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1929 - 3 - y) - 1).Prime ∧ (6 * y * (1929 - 3 - y) + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1930 (hm : 1930 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1930 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1930 - 3 - y) - 1).Prime ∧ (6 * y * (1930 - 3 - y) + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1931 (hm : 1931 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1931 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1931 - 3 - y) - 1).Prime ∧ (6 * y * (1931 - 3 - y) + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1932 (hm : 1932 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1932 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1932 - 3 - y) - 1).Prime ∧ (6 * y * (1932 - 3 - y) + 1).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1933 (hm : 1933 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1933 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1933 - 3 - y) - 1).Prime ∧ (6 * y * (1933 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1934 (hm : 1934 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1934 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1934 - 3 - y) - 1).Prime ∧ (6 * y * (1934 - 3 - y) + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1935 (hm : 1935 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1935 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1935 - 3 - y) - 1).Prime ∧ (6 * y * (1935 - 3 - y) + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1936 (hm : 1936 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1936 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1936 - 3 - y) - 1).Prime ∧ (6 * y * (1936 - 3 - y) + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1937 (hm : 1937 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1937 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1937 - 3 - y) - 1).Prime ∧ (6 * y * (1937 - 3 - y) + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1938 (hm : 1938 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1938 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1938 - 3 - y) - 1).Prime ∧ (6 * y * (1938 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1939 (hm : 1939 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1939 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1939 - 3 - y) - 1).Prime ∧ (6 * y * (1939 - 3 - y) + 1).Prime :=
  ⟨56, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1940 (hm : 1940 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1940 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1940 - 3 - y) - 1).Prime ∧ (6 * y * (1940 - 3 - y) + 1).Prime :=
  ⟨204, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1941 (hm : 1941 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1941 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1941 - 3 - y) - 1).Prime ∧ (6 * y * (1941 - 3 - y) + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1942 (hm : 1942 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1942 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1942 - 3 - y) - 1).Prime ∧ (6 * y * (1942 - 3 - y) + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1943 (hm : 1943 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1943 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1943 - 3 - y) - 1).Prime ∧ (6 * y * (1943 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1944 (hm : 1944 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1944 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1944 - 3 - y) - 1).Prime ∧ (6 * y * (1944 - 3 - y) + 1).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1945 (hm : 1945 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1945 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1945 - 3 - y) - 1).Prime ∧ (6 * y * (1945 - 3 - y) + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1946 (hm : 1946 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1946 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1946 - 3 - y) - 1).Prime ∧ (6 * y * (1946 - 3 - y) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1947 (hm : 1947 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1947 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1947 - 3 - y) - 1).Prime ∧ (6 * y * (1947 - 3 - y) + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1948 (hm : 1948 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1948 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1948 - 3 - y) - 1).Prime ∧ (6 * y * (1948 - 3 - y) + 1).Prime :=
  absurd hm (by decide)
private theorem exists_1949 (hm : 1949 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1949 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1949 - 3 - y) - 1).Prime ∧ (6 * y * (1949 - 3 - y) + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1950 (hm : 1950 % 5 ≠ 3) : ∃ y : ℕ, 0 < y ∧ y < 1950 - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (1950 - 3 - y) - 1).Prime ∧ (6 * y * (1950 - 3 - y) + 1).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1801_1820 (n : ℕ) (hlo : 1801 ≤ n) (hhi : n ≤ 1820) (hm : n % 5 ≠ 3) :
    ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime := by
  interval_cases n
  · exact exists_1801 hm
  · exact exists_1802 hm
  · exact exists_1803 hm
  · exact exists_1804 hm
  · exact exists_1805 hm
  · exact exists_1806 hm
  · exact exists_1807 hm
  · exact exists_1808 hm
  · exact exists_1809 hm
  · exact exists_1810 hm
  · exact exists_1811 hm
  · exact exists_1812 hm
  · exact exists_1813 hm
  · exact exists_1814 hm
  · exact exists_1815 hm
  · exact exists_1816 hm
  · exact exists_1817 hm
  · exact exists_1818 hm
  · exact exists_1819 hm
  · exact exists_1820 hm
private theorem exists_block_1821_1840 (n : ℕ) (hlo : 1821 ≤ n) (hhi : n ≤ 1840) (hm : n % 5 ≠ 3) :
    ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime := by
  interval_cases n
  · exact exists_1821 hm
  · exact exists_1822 hm
  · exact exists_1823 hm
  · exact exists_1824 hm
  · exact exists_1825 hm
  · exact exists_1826 hm
  · exact exists_1827 hm
  · exact exists_1828 hm
  · exact exists_1829 hm
  · exact exists_1830 hm
  · exact exists_1831 hm
  · exact exists_1832 hm
  · exact exists_1833 hm
  · exact exists_1834 hm
  · exact exists_1835 hm
  · exact exists_1836 hm
  · exact exists_1837 hm
  · exact exists_1838 hm
  · exact exists_1839 hm
  · exact exists_1840 hm
private theorem exists_block_1841_1860 (n : ℕ) (hlo : 1841 ≤ n) (hhi : n ≤ 1860) (hm : n % 5 ≠ 3) :
    ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime := by
  interval_cases n
  · exact exists_1841 hm
  · exact exists_1842 hm
  · exact exists_1843 hm
  · exact exists_1844 hm
  · exact exists_1845 hm
  · exact exists_1846 hm
  · exact exists_1847 hm
  · exact exists_1848 hm
  · exact exists_1849 hm
  · exact exists_1850 hm
  · exact exists_1851 hm
  · exact exists_1852 hm
  · exact exists_1853 hm
  · exact exists_1854 hm
  · exact exists_1855 hm
  · exact exists_1856 hm
  · exact exists_1857 hm
  · exact exists_1858 hm
  · exact exists_1859 hm
  · exact exists_1860 hm
private theorem exists_block_1861_1880 (n : ℕ) (hlo : 1861 ≤ n) (hhi : n ≤ 1880) (hm : n % 5 ≠ 3) :
    ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime := by
  interval_cases n
  · exact exists_1861 hm
  · exact exists_1862 hm
  · exact exists_1863 hm
  · exact exists_1864 hm
  · exact exists_1865 hm
  · exact exists_1866 hm
  · exact exists_1867 hm
  · exact exists_1868 hm
  · exact exists_1869 hm
  · exact exists_1870 hm
  · exact exists_1871 hm
  · exact exists_1872 hm
  · exact exists_1873 hm
  · exact exists_1874 hm
  · exact exists_1875 hm
  · exact exists_1876 hm
  · exact exists_1877 hm
  · exact exists_1878 hm
  · exact exists_1879 hm
  · exact exists_1880 hm
private theorem exists_block_1881_1900 (n : ℕ) (hlo : 1881 ≤ n) (hhi : n ≤ 1900) (hm : n % 5 ≠ 3) :
    ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime := by
  interval_cases n
  · exact exists_1881 hm
  · exact exists_1882 hm
  · exact exists_1883 hm
  · exact exists_1884 hm
  · exact exists_1885 hm
  · exact exists_1886 hm
  · exact exists_1887 hm
  · exact exists_1888 hm
  · exact exists_1889 hm
  · exact exists_1890 hm
  · exact exists_1891 hm
  · exact exists_1892 hm
  · exact exists_1893 hm
  · exact exists_1894 hm
  · exact exists_1895 hm
  · exact exists_1896 hm
  · exact exists_1897 hm
  · exact exists_1898 hm
  · exact exists_1899 hm
  · exact exists_1900 hm
private theorem exists_block_1901_1920 (n : ℕ) (hlo : 1901 ≤ n) (hhi : n ≤ 1920) (hm : n % 5 ≠ 3) :
    ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime := by
  interval_cases n
  · exact exists_1901 hm
  · exact exists_1902 hm
  · exact exists_1903 hm
  · exact exists_1904 hm
  · exact exists_1905 hm
  · exact exists_1906 hm
  · exact exists_1907 hm
  · exact exists_1908 hm
  · exact exists_1909 hm
  · exact exists_1910 hm
  · exact exists_1911 hm
  · exact exists_1912 hm
  · exact exists_1913 hm
  · exact exists_1914 hm
  · exact exists_1915 hm
  · exact exists_1916 hm
  · exact exists_1917 hm
  · exact exists_1918 hm
  · exact exists_1919 hm
  · exact exists_1920 hm
private theorem exists_block_1921_1940 (n : ℕ) (hlo : 1921 ≤ n) (hhi : n ≤ 1940) (hm : n % 5 ≠ 3) :
    ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime := by
  interval_cases n
  · exact exists_1921 hm
  · exact exists_1922 hm
  · exact exists_1923 hm
  · exact exists_1924 hm
  · exact exists_1925 hm
  · exact exists_1926 hm
  · exact exists_1927 hm
  · exact exists_1928 hm
  · exact exists_1929 hm
  · exact exists_1930 hm
  · exact exists_1931 hm
  · exact exists_1932 hm
  · exact exists_1933 hm
  · exact exists_1934 hm
  · exact exists_1935 hm
  · exact exists_1936 hm
  · exact exists_1937 hm
  · exact exists_1938 hm
  · exact exists_1939 hm
  · exact exists_1940 hm
private theorem exists_block_1941_1950 (n : ℕ) (hlo : 1941 ≤ n) (hhi : n ≤ 1950) (hm : n % 5 ≠ 3) :
    ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime := by
  interval_cases n
  · exact exists_1941 hm
  · exact exists_1942 hm
  · exact exists_1943 hm
  · exact exists_1944 hm
  · exact exists_1945 hm
  · exact exists_1946 hm
  · exact exists_1947 hm
  · exact exists_1948 hm
  · exact exists_1949 hm
  · exact exists_1950 hm

private theorem exists_of_range (n : ℕ) (hn : 1800 < n) (hN : n ≤ 1950) (hm : n % 5 ≠ 3) :
    ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime := by
  rcases Nat.lt_or_ge n 1821 with h1821 | h1821
  · exact exists_block_1801_1820 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1821) hm
  rcases Nat.lt_or_ge n 1841 with h1841 | h1841
  · exact exists_block_1821_1840 n h1821 (Nat.lt_succ_iff.mp h1841) hm
  rcases Nat.lt_or_ge n 1861 with h1861 | h1861
  · exact exists_block_1841_1860 n h1841 (Nat.lt_succ_iff.mp h1861) hm
  rcases Nat.lt_or_ge n 1881 with h1881 | h1881
  · exact exists_block_1861_1880 n h1861 (Nat.lt_succ_iff.mp h1881) hm
  rcases Nat.lt_or_ge n 1901 with h1901 | h1901
  · exact exists_block_1881_1900 n h1881 (Nat.lt_succ_iff.mp h1901) hm
  rcases Nat.lt_or_ge n 1921 with h1921 | h1921
  · exact exists_block_1901_1920 n h1901 (Nat.lt_succ_iff.mp h1921) hm
  rcases Nat.lt_or_ge n 1941 with h1941 | h1941
  · exact exists_block_1921_1940 n h1921 (Nat.lt_succ_iff.mp h1941) hm
  exact exists_block_1941_1950 n h1941 hN hm

def H1 : Prop :=
  ∀ n : ℕ, 1800 < n → n ≤ 1950 → n % 5 ≠ 3 → ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1950 < n → n % 5 ≠ 3 → ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN hm
  exact exists_of_range n hn hN hm

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_4_R2_H1_R1.H4 := by
  intro h1 h2 n hl hm
  rcases Nat.lt_or_ge 1950 n with h | h
  · exact h2 n h hm
  · exact h1 n hl h hm

end OMA.R_OeisA229969_conjecture_4_R2_H1_R1_H4_R1
