import OMAReductions.R_oeis_a242441_R1
import Mathlib

/-
  Every n with 1848 < n ≤ 1998 satisfies the leftover claim H2 of oeis-a242441.R1, by explicit witnesses.
  The leftover is every n > 1998.
-/

namespace OMA.R_oeis_a242441_R1_H2_R1

private theorem exists_1849 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1849 ∧ p.Prime ∧ p < 1849 ∧ k ^ 2 * p ≡ 1 [MOD 1849] :=
  ⟨4, 809, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1850 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1850 ∧ p.Prime ∧ p < 1850 ∧ k ^ 2 * p ≡ 1 [MOD 1850] :=
  ⟨3, 1439, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1851 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1851 ∧ p.Prime ∧ p < 1851 ∧ k ^ 2 * p ≡ 1 [MOD 1851] :=
  ⟨2, 463, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1852 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1852 ∧ p.Prime ∧ p < 1852 ∧ k ^ 2 * p ≡ 1 [MOD 1852] :=
  ⟨11, 1301, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1853 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1853 ∧ p.Prime ∧ p < 1853 ∧ k ^ 2 * p ≡ 1 [MOD 1853] :=
  ⟨5, 593, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1854 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1854 ∧ p.Prime ∧ p < 1854 ∧ k ^ 2 * p ≡ 1 [MOD 1854] :=
  ⟨7, 1627, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1855 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1855 ∧ p.Prime ∧ p < 1855 ∧ k ^ 2 * p ≡ 1 [MOD 1855] :=
  ⟨8, 29, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1856 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1856 ∧ p.Prime ∧ p < 1856 ∧ k ^ 2 * p ≡ 1 [MOD 1856] :=
  ⟨7, 1553, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1857 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1857 ∧ p.Prime ∧ p < 1857 ∧ k ^ 2 * p ≡ 1 [MOD 1857] :=
  ⟨4, 1741, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1858 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1858 ∧ p.Prime ∧ p < 1858 ∧ k ^ 2 * p ≡ 1 [MOD 1858] :=
  ⟨5, 223, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1859 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1859 ∧ p.Prime ∧ p < 1859 ∧ k ^ 2 * p ≡ 1 [MOD 1859] :=
  ⟨6, 1291, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1860 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1860 ∧ p.Prime ∧ p < 1860 ∧ k ^ 2 * p ≡ 1 [MOD 1860] :=
  ⟨11, 661, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1861 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1861 ∧ p.Prime ∧ p < 1861 ∧ k ^ 2 * p ≡ 1 [MOD 1861] :=
  ⟨4, 349, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1862 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1862 ∧ p.Prime ∧ p < 1862 ∧ k ^ 2 * p ≡ 1 [MOD 1862] :=
  ⟨5, 149, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1863 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1863 ∧ p.Prime ∧ p < 1863 ∧ k ^ 2 * p ≡ 1 [MOD 1863] :=
  ⟨13, 463, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1864 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1864 ∧ p.Prime ∧ p < 1864 ∧ k ^ 2 * p ≡ 1 [MOD 1864] :=
  ⟨3, 1657, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1865 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1865 ∧ p.Prime ∧ p < 1865 ∧ k ^ 2 * p ≡ 1 [MOD 1865] :=
  ⟨2, 1399, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1866 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1866 ∧ p.Prime ∧ p < 1866 ∧ k ^ 2 * p ≡ 1 [MOD 1866] :=
  ⟨7, 457, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1867 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1867 ∧ p.Prime ∧ p < 1867 ∧ k ^ 2 * p ≡ 1 [MOD 1867] :=
  ⟨2, 467, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1868 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1868 ∧ p.Prime ∧ p < 1868 ∧ k ^ 2 * p ≡ 1 [MOD 1868] :=
  ⟨3, 1453, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1869 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1869 ∧ p.Prime ∧ p < 1869 ∧ k ^ 2 * p ≡ 1 [MOD 1869] :=
  ⟨8, 1723, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1870 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1870 ∧ p.Prime ∧ p < 1870 ∧ k ^ 2 * p ≡ 1 [MOD 1870] :=
  ⟨3, 1039, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1871 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1871 ∧ p.Prime ∧ p < 1871 ∧ k ^ 2 * p ≡ 1 [MOD 1871] :=
  ⟨7, 1451, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1872 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1872 ∧ p.Prime ∧ p < 1872 ∧ k ^ 2 * p ≡ 1 [MOD 1872] :=
  ⟨11, 1609, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1873 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1873 ∧ p.Prime ∧ p < 1873 ∧ k ^ 2 * p ≡ 1 [MOD 1873] :=
  ⟨8, 439, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1874 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1874 ∧ p.Prime ∧ p < 1874 ∧ k ^ 2 * p ≡ 1 [MOD 1874] :=
  ⟨9, 509, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1875 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1875 ∧ p.Prime ∧ p < 1875 ∧ k ^ 2 * p ≡ 1 [MOD 1875] :=
  ⟨11, 31, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1876 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1876 ∧ p.Prime ∧ p < 1876 ∧ k ^ 2 * p ≡ 1 [MOD 1876] :=
  ⟨5, 1801, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1877 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1877 ∧ p.Prime ∧ p < 1877 ∧ k ^ 2 * p ≡ 1 [MOD 1877] :=
  ⟨12, 1499, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1878 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1878 ∧ p.Prime ∧ p < 1878 ∧ k ^ 2 * p ≡ 1 [MOD 1878] :=
  ⟨5, 601, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1879 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1879 ∧ p.Prime ∧ p < 1879 ∧ k ^ 2 * p ≡ 1 [MOD 1879] :=
  ⟨16, 1123, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1880 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1880 ∧ p.Prime ∧ p < 1880 ∧ k ^ 2 * p ≡ 1 [MOD 1880] :=
  ⟨13, 89, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1881 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1881 ∧ p.Prime ∧ p < 1881 ∧ k ^ 2 * p ≡ 1 [MOD 1881] :=
  ⟨4, 823, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1882 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1882 ∧ p.Prime ∧ p < 1882 ∧ k ^ 2 * p ≡ 1 [MOD 1882] :=
  ⟨33, 1367, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1883 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1883 ∧ p.Prime ∧ p < 1883 ∧ k ^ 2 * p ≡ 1 [MOD 1883] :=
  ⟨16, 331, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1884 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1884 ∧ p.Prime ∧ p < 1884 ∧ k ^ 2 * p ≡ 1 [MOD 1884] :=
  ⟨5, 829, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1885 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1885 ∧ p.Prime ∧ p < 1885 ∧ k ^ 2 * p ≡ 1 [MOD 1885] :=
  ⟨3, 419, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1886 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1886 ∧ p.Prime ∧ p < 1886 ∧ k ^ 2 * p ≡ 1 [MOD 1886] :=
  ⟨9, 163, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1887 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1887 ∧ p.Prime ∧ p < 1887 ∧ k ^ 2 * p ≡ 1 [MOD 1887] :=
  ⟨5, 151, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1888 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1888 ∧ p.Prime ∧ p < 1888 ∧ k ^ 2 * p ≡ 1 [MOD 1888] :=
  ⟨3, 1049, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1889 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1889 ∧ p.Prime ∧ p < 1889 ∧ k ^ 2 * p ≡ 1 [MOD 1889] :=
  ⟨6, 997, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1890 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1890 ∧ p.Prime ∧ p < 1890 ∧ k ^ 2 * p ≡ 1 [MOD 1890] :=
  ⟨17, 739, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1891 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1891 ∧ p.Prime ∧ p < 1891 ∧ k ^ 2 * p ≡ 1 [MOD 1891] :=
  ⟨9, 607, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1892 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1892 ∧ p.Prime ∧ p < 1892 ∧ k ^ 2 * p ≡ 1 [MOD 1892] :=
  ⟨13, 1433, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1893 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1893 ∧ p.Prime ∧ p < 1893 ∧ k ^ 2 * p ≡ 1 [MOD 1893] :=
  ⟨16, 1087, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1894 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1894 ∧ p.Prime ∧ p < 1894 ∧ k ^ 2 * p ≡ 1 [MOD 1894] :=
  ⟨3, 421, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1895 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1895 ∧ p.Prime ∧ p < 1895 ∧ k ^ 2 * p ≡ 1 [MOD 1895] :=
  ⟨11, 971, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1896 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1896 ∧ p.Prime ∧ p < 1896 ∧ k ^ 2 * p ≡ 1 [MOD 1896] :=
  ⟨17, 433, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1897 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1897 ∧ p.Prime ∧ p < 1897 ∧ k ^ 2 * p ≡ 1 [MOD 1897] :=
  ⟨2, 1423, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1898 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1898 ∧ p.Prime ∧ p < 1898 ∧ k ^ 2 * p ≡ 1 [MOD 1898] :=
  ⟨3, 211, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1899 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1899 ∧ p.Prime ∧ p < 1899 ∧ k ^ 2 * p ≡ 1 [MOD 1899] :=
  ⟨4, 1543, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1900 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1900 ∧ p.Prime ∧ p < 1900 ∧ k ^ 2 * p ≡ 1 [MOD 1900] :=
  ⟨7, 349, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1901 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1901 ∧ p.Prime ∧ p < 1901 ∧ k ^ 2 * p ≡ 1 [MOD 1901] :=
  ⟨4, 1307, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1902 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1902 ∧ p.Prime ∧ p < 1902 ∧ k ^ 2 * p ≡ 1 [MOD 1902] :=
  ⟨11, 1399, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1903 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1903 ∧ p.Prime ∧ p < 1903 ∧ k ^ 2 * p ≡ 1 [MOD 1903] :=
  ⟨9, 47, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1904 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1904 ∧ p.Prime ∧ p < 1904 ∧ k ^ 2 * p ≡ 1 [MOD 1904] :=
  ⟨3, 1481, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1905 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1905 ∧ p.Prime ∧ p < 1905 ∧ k ^ 2 * p ≡ 1 [MOD 1905] :=
  ⟨2, 1429, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1906 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1906 ∧ p.Prime ∧ p < 1906 ∧ k ^ 2 * p ≡ 1 [MOD 1906] :=
  ⟨7, 389, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1907 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1907 ∧ p.Prime ∧ p < 1907 ∧ k ^ 2 * p ≡ 1 [MOD 1907] :=
  ⟨6, 53, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1908 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1908 ∧ p.Prime ∧ p < 1908 ∧ k ^ 2 * p ≡ 1 [MOD 1908] :=
  ⟨5, 229, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1909 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1909 ∧ p.Prime ∧ p < 1909 ∧ k ^ 2 * p ≡ 1 [MOD 1909] :=
  ⟨3, 1697, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1910 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1910 ∧ p.Prime ∧ p < 1910 ∧ k ^ 2 * p ≡ 1 [MOD 1910] :=
  ⟨13, 599, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1911 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1911 ∧ p.Prime ∧ p < 1911 ∧ k ^ 2 * p ≡ 1 [MOD 1911] :=
  ⟨11, 1453, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1912 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1912 ∧ p.Prime ∧ p < 1912 ∧ k ^ 2 * p ≡ 1 [MOD 1912] :=
  ⟨7, 1873, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1913 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1913 ∧ p.Prime ∧ p < 1913 ∧ k ^ 2 * p ≡ 1 [MOD 1913] :=
  ⟨7, 937, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1914 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1914 ∧ p.Prime ∧ p < 1914 ∧ k ^ 2 * p ≡ 1 [MOD 1914] :=
  ⟨13, 487, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1915 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1915 ∧ p.Prime ∧ p < 1915 ∧ k ^ 2 * p ≡ 1 [MOD 1915] :=
  ⟨2, 479, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1916 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1916 ∧ p.Prime ∧ p < 1916 ∧ k ^ 2 * p ≡ 1 [MOD 1916] :=
  ⟨9, 1301, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1917 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1917 ∧ p.Prime ∧ p < 1917 ∧ k ^ 2 * p ≡ 1 [MOD 1917] :=
  ⟨7, 313, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1918 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1918 ∧ p.Prime ∧ p < 1918 ∧ k ^ 2 * p ≡ 1 [MOD 1918] :=
  ⟨5, 1381, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1919 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1919 ∧ p.Prime ∧ p < 1919 ∧ k ^ 2 * p ≡ 1 [MOD 1919] :=
  ⟨3, 853, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1920 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1920 ∧ p.Prime ∧ p < 1920 ∧ k ^ 2 * p ≡ 1 [MOD 1920] :=
  ⟨7, 1489, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1921 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1921 ∧ p.Prime ∧ p < 1921 ∧ k ^ 2 * p ≡ 1 [MOD 1921] :=
  ⟨4, 1801, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1922 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1922 ∧ p.Prime ∧ p < 1922 ∧ k ^ 2 * p ≡ 1 [MOD 1922] :=
  ⟨5, 1307, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1923 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1923 ∧ p.Prime ∧ p < 1923 ∧ k ^ 2 * p ≡ 1 [MOD 1923] :=
  ⟨4, 601, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1924 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1924 ∧ p.Prime ∧ p < 1924 ∧ k ^ 2 * p ≡ 1 [MOD 1924] :=
  ⟨3, 1069, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1925 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1925 ∧ p.Prime ∧ p < 1925 ∧ k ^ 2 * p ≡ 1 [MOD 1925] :=
  ⟨29, 911, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1926 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1926 ∧ p.Prime ∧ p < 1926 ∧ k ^ 2 * p ≡ 1 [MOD 1926] :=
  ⟨13, 661, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1927 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1927 ∧ p.Prime ∧ p < 1927 ∧ k ^ 2 * p ≡ 1 [MOD 1927] :=
  ⟨8, 271, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1928 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1928 ∧ p.Prime ∧ p < 1928 ∧ k ^ 2 * p ≡ 1 [MOD 1928] :=
  ⟨3, 857, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1929 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1929 ∧ p.Prime ∧ p < 1929 ∧ k ^ 2 * p ≡ 1 [MOD 1929] :=
  ⟨2, 1447, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1930 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1930 ∧ p.Prime ∧ p < 1930 ∧ k ^ 2 * p ≡ 1 [MOD 1930] :=
  ⟨7, 709, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1931 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1931 ∧ p.Prime ∧ p < 1931 ∧ k ^ 2 * p ≡ 1 [MOD 1931] :=
  ⟨16, 1667, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1932 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1932 ∧ p.Prime ∧ p < 1932 ∧ k ^ 2 * p ≡ 1 [MOD 1932] :=
  ⟨5, 541, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1933 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1933 ∧ p.Prime ∧ p < 1933 ∧ k ^ 2 * p ≡ 1 [MOD 1933] :=
  ⟨32, 353, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1934 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1934 ∧ p.Prime ∧ p < 1934 ∧ k ^ 2 * p ≡ 1 [MOD 1934] :=
  ⟨13, 103, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1935 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1935 ∧ p.Prime ∧ p < 1935 ∧ k ^ 2 * p ≡ 1 [MOD 1935] :=
  ⟨7, 79, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1936 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1936 ∧ p.Prime ∧ p < 1936 ∧ k ^ 2 * p ≡ 1 [MOD 1936] :=
  ⟨3, 1721, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1937 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1937 ∧ p.Prime ∧ p < 1937 ∧ k ^ 2 * p ≡ 1 [MOD 1937] :=
  ⟨2, 1453, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1938 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1938 ∧ p.Prime ∧ p < 1938 ∧ k ^ 2 * p ≡ 1 [MOD 1938] :=
  ⟨5, 1783, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1939 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1939 ∧ p.Prime ∧ p < 1939 ∧ k ^ 2 * p ≡ 1 [MOD 1939] :=
  ⟨3, 431, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1940 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1940 ∧ p.Prime ∧ p < 1940 ∧ k ^ 2 * p ≡ 1 [MOD 1940] :=
  ⟨7, 1069, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1941 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1941 ∧ p.Prime ∧ p < 1941 ∧ k ^ 2 * p ≡ 1 [MOD 1941] :=
  ⟨5, 1087, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1942 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1942 ∧ p.Prime ∧ p < 1942 ∧ k ^ 2 * p ≡ 1 [MOD 1942] :=
  ⟨5, 1709, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1943 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1943 ∧ p.Prime ∧ p < 1943 ∧ k ^ 2 * p ≡ 1 [MOD 1943] :=
  ⟨4, 1093, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1944 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1944 ∧ p.Prime ∧ p < 1944 ∧ k ^ 2 * p ≡ 1 [MOD 1944] :=
  ⟨11, 241, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1945 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1945 ∧ p.Prime ∧ p < 1945 ∧ k ^ 2 * p ≡ 1 [MOD 1945] :=
  ⟨2, 1459, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1946 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1946 ∧ p.Prime ∧ p < 1946 ∧ k ^ 2 * p ≡ 1 [MOD 1946] :=
  ⟨11, 193, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1947 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1947 ∧ p.Prime ∧ p < 1947 ∧ k ^ 2 * p ≡ 1 [MOD 1947] :=
  ⟨2, 487, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1948 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1948 ∧ p.Prime ∧ p < 1948 ∧ k ^ 2 * p ≡ 1 [MOD 1948] :=
  ⟨3, 433, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1949 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1949 ∧ p.Prime ∧ p < 1949 ∧ k ^ 2 * p ≡ 1 [MOD 1949] :=
  ⟨6, 379, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1950 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1950 ∧ p.Prime ∧ p < 1950 ∧ k ^ 2 * p ≡ 1 [MOD 1950] :=
  ⟨7, 199, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1951 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1951 ∧ p.Prime ∧ p < 1951 ∧ k ^ 2 * p ≡ 1 [MOD 1951] :=
  ⟨5, 1873, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1952 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1952 ∧ p.Prime ∧ p < 1952 ∧ k ^ 2 * p ≡ 1 [MOD 1952] :=
  ⟨5, 937, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1953 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1953 ∧ p.Prime ∧ p < 1953 ∧ k ^ 2 * p ≡ 1 [MOD 1953] :=
  ⟨4, 1831, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1954 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1954 ∧ p.Prime ∧ p < 1954 ∧ k ^ 2 * p ≡ 1 [MOD 1954] :=
  ⟨9, 193, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1955 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1955 ∧ p.Prime ∧ p < 1955 ∧ k ^ 2 * p ≡ 1 [MOD 1955] :=
  ⟨8, 1619, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1956 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1956 ∧ p.Prime ∧ p < 1956 ∧ k ^ 2 * p ≡ 1 [MOD 1956] :=
  ⟨5, 313, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1957 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1957 ∧ p.Prime ∧ p < 1957 ∧ k ^ 2 * p ≡ 1 [MOD 1957] :=
  ⟨4, 367, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1958 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1958 ∧ p.Prime ∧ p < 1958 ∧ k ^ 2 * p ≡ 1 [MOD 1958] :=
  ⟨3, 1523, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1959 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1959 ∧ p.Prime ∧ p < 1959 ∧ k ^ 2 * p ≡ 1 [MOD 1959] :=
  ⟨16, 1783, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1960 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1960 ∧ p.Prime ∧ p < 1960 ∧ k ^ 2 * p ≡ 1 [MOD 1960] :=
  ⟨13, 1009, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1961 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1961 ∧ p.Prime ∧ p < 1961 ∧ k ^ 2 * p ≡ 1 [MOD 1961] :=
  ⟨2, 1471, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1962 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1962 ∧ p.Prime ∧ p < 1962 ∧ k ^ 2 * p ≡ 1 [MOD 1962] :=
  ⟨5, 157, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1963 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1963 ∧ p.Prime ∧ p < 1963 ∧ k ^ 2 * p ≡ 1 [MOD 1963] :=
  ⟨2, 491, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1964 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1964 ∧ p.Prime ∧ p < 1964 ∧ k ^ 2 * p ≡ 1 [MOD 1964] :=
  ⟨9, 97, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1965 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1965 ∧ p.Prime ∧ p < 1965 ∧ k ^ 2 * p ≡ 1 [MOD 1965] :=
  ⟨8, 829, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1966 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1966 ∧ p.Prime ∧ p < 1966 ∧ k ^ 2 * p ≡ 1 [MOD 1966] :=
  ⟨13, 349, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1967 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1967 ∧ p.Prime ∧ p < 1967 ∧ k ^ 2 * p ≡ 1 [MOD 1967] :=
  ⟨24, 823, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1968 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1968 ∧ p.Prime ∧ p < 1968 ∧ k ^ 2 * p ≡ 1 [MOD 1968] :=
  ⟨7, 241, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1969 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1969 ∧ p.Prime ∧ p < 1969 ∧ k ^ 2 * p ≡ 1 [MOD 1969] :=
  ⟨23, 67, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1970 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1970 ∧ p.Prime ∧ p < 1970 ∧ k ^ 2 * p ≡ 1 [MOD 1970] :=
  ⟨11, 521, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1971 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1971 ∧ p.Prime ∧ p < 1971 ∧ k ^ 2 * p ≡ 1 [MOD 1971] :=
  ⟨7, 1609, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1972 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1972 ∧ p.Prime ∧ p < 1972 ∧ k ^ 2 * p ≡ 1 [MOD 1972] :=
  ⟨3, 1753, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1973 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1973 ∧ p.Prime ∧ p < 1973 ∧ k ^ 2 * p ≡ 1 [MOD 1973] :=
  ⟨3, 877, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1974 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1974 ∧ p.Prime ∧ p < 1974 ∧ k ^ 2 * p ≡ 1 [MOD 1974] :=
  ⟨5, 79, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1975 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1975 ∧ p.Prime ∧ p < 1975 ∧ k ^ 2 * p ≡ 1 [MOD 1975] :=
  ⟨3, 439, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1976 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1976 ∧ p.Prime ∧ p < 1976 ∧ k ^ 2 * p ≡ 1 [MOD 1976] :=
  ⟨9, 1049, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1977 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1977 ∧ p.Prime ∧ p < 1977 ∧ k ^ 2 * p ≡ 1 [MOD 1977] :=
  ⟨2, 1483, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1978 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1978 ∧ p.Prime ∧ p < 1978 ∧ k ^ 2 * p ≡ 1 [MOD 1978] :=
  ⟨31, 883, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1979 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1979 ∧ p.Prime ∧ p < 1979 ∧ k ^ 2 * p ≡ 1 [MOD 1979] :=
  ⟨7, 727, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1980 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1980 ∧ p.Prime ∧ p < 1980 ∧ k ^ 2 * p ≡ 1 [MOD 1980] :=
  ⟨17, 829, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1981 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1981 ∧ p.Prime ∧ p < 1981 ∧ k ^ 2 * p ≡ 1 [MOD 1981] :=
  ⟨5, 317, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1982 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1982 ∧ p.Prime ∧ p < 1982 ∧ k ^ 2 * p ≡ 1 [MOD 1982] :=
  ⟨3, 881, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1983 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1983 ∧ p.Prime ∧ p < 1983 ∧ k ^ 2 * p ≡ 1 [MOD 1983] :=
  ⟨8, 31, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1984 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1984 ∧ p.Prime ∧ p < 1984 ∧ k ^ 2 * p ≡ 1 [MOD 1984] :=
  ⟨11, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1985 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1985 ∧ p.Prime ∧ p < 1985 ∧ k ^ 2 * p ≡ 1 [MOD 1985] :=
  ⟨2, 1489, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1986 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1986 ∧ p.Prime ∧ p < 1986 ∧ k ^ 2 * p ≡ 1 [MOD 1986] :=
  ⟨7, 1297, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1987 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1987 ∧ p.Prime ∧ p < 1987 ∧ k ^ 2 * p ≡ 1 [MOD 1987] :=
  ⟨16, 163, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1988 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1988 ∧ p.Prime ∧ p < 1988 ∧ k ^ 2 * p ≡ 1 [MOD 1988] :=
  ⟨9, 1129, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1989 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1989 ∧ p.Prime ∧ p < 1989 ∧ k ^ 2 * p ≡ 1 [MOD 1989] :=
  ⟨4, 373, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1990 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1990 ∧ p.Prime ∧ p < 1990 ∧ k ^ 2 * p ≡ 1 [MOD 1990] :=
  ⟨7, 1259, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1991 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1991 ∧ p.Prime ∧ p < 1991 ∧ k ^ 2 * p ≡ 1 [MOD 1991] :=
  ⟨6, 719, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1992 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1992 ∧ p.Prime ∧ p < 1992 ∧ k ^ 2 * p ≡ 1 [MOD 1992] :=
  ⟨5, 1753, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1993 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1993 ∧ p.Prime ∧ p < 1993 ∧ k ^ 2 * p ≡ 1 [MOD 1993] :=
  ⟨3, 443, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1994 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1994 ∧ p.Prime ∧ p < 1994 ∧ k ^ 2 * p ≡ 1 [MOD 1994] :=
  ⟨13, 59, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1995 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1995 ∧ p.Prime ∧ p < 1995 ∧ k ^ 2 * p ≡ 1 [MOD 1995] :=
  ⟨2, 499, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1996 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1996 ∧ p.Prime ∧ p < 1996 ∧ k ^ 2 * p ≡ 1 [MOD 1996] :=
  ⟨3, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1997 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1997 ∧ p.Prime ∧ p < 1997 ∧ k ^ 2 * p ≡ 1 [MOD 1997] :=
  ⟨4, 1373, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1998 :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1998 ∧ p.Prime ∧ p < 1998 ∧ k ^ 2 * p ≡ 1 [MOD 1998] :=
  ⟨5, 1039, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_block_1849_1868 (n : ℕ) (hlo : 1849 ≤ n) (hhi : n ≤ 1868) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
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
private theorem exists_block_1869_1888 (n : ℕ) (hlo : 1869 ≤ n) (hhi : n ≤ 1888) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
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
private theorem exists_block_1889_1908 (n : ℕ) (hlo : 1889 ≤ n) (hhi : n ≤ 1908) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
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
private theorem exists_block_1909_1928 (n : ℕ) (hlo : 1909 ≤ n) (hhi : n ≤ 1928) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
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
private theorem exists_block_1929_1948 (n : ℕ) (hlo : 1929 ≤ n) (hhi : n ≤ 1948) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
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
private theorem exists_block_1949_1968 (n : ℕ) (hlo : 1949 ≤ n) (hhi : n ≤ 1968) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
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
private theorem exists_block_1969_1988 (n : ℕ) (hlo : 1969 ≤ n) (hhi : n ≤ 1988) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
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
  · exact exists_1979
  · exact exists_1980
  · exact exists_1981
  · exact exists_1982
  · exact exists_1983
  · exact exists_1984
  · exact exists_1985
  · exact exists_1986
  · exact exists_1987
  · exact exists_1988
private theorem exists_block_1989_1998 (n : ℕ) (hlo : 1989 ≤ n) (hhi : n ≤ 1998) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_1989
  · exact exists_1990
  · exact exists_1991
  · exact exists_1992
  · exact exists_1993
  · exact exists_1994
  · exact exists_1995
  · exact exists_1996
  · exact exists_1997
  · exact exists_1998

private theorem exists_of_range (n : ℕ) (hn : 1848 < n) (hN : n ≤ 1998) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  rcases Nat.lt_or_ge n 1869 with h1869 | h1869
  · exact exists_block_1849_1868 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1869)
  rcases Nat.lt_or_ge n 1889 with h1889 | h1889
  · exact exists_block_1869_1888 n h1869 (Nat.lt_succ_iff.mp h1889)
  rcases Nat.lt_or_ge n 1909 with h1909 | h1909
  · exact exists_block_1889_1908 n h1889 (Nat.lt_succ_iff.mp h1909)
  rcases Nat.lt_or_ge n 1929 with h1929 | h1929
  · exact exists_block_1909_1928 n h1909 (Nat.lt_succ_iff.mp h1929)
  rcases Nat.lt_or_ge n 1949 with h1949 | h1949
  · exact exists_block_1929_1948 n h1929 (Nat.lt_succ_iff.mp h1949)
  rcases Nat.lt_or_ge n 1969 with h1969 | h1969
  · exact exists_block_1949_1968 n h1949 (Nat.lt_succ_iff.mp h1969)
  rcases Nat.lt_or_ge n 1989 with h1989 | h1989
  · exact exists_block_1969_1988 n h1969 (Nat.lt_succ_iff.mp h1989)
  exact exists_block_1989_1998 n h1989 hN

def H1 : Prop :=
  ∀ n : ℕ, 1848 < n → n ≤ 1998 →
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

def H2 : Prop :=
  ∀ n : ℕ, 1998 < n →
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a242441_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 1998 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a242441_R1_H2_R1
