import OMAReductions.R_oeis_a025064_R1_H2_R2
import Mathlib

/-
  Every even m with 1848 < m ≤ 1998 such that m + 1 has no divisor d with 1 < d and d * d < m + 1 is Representable, by explicit witnesses.
  The leftover is every such m > 1998.
-/

namespace OMA.R_oeis_a025064_R1_H2_R2_H2_R1

private theorem exists_1849 (hp1 : 1849 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1849 + 1 ∧ d ∣ 1849 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1849 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1850 (hp1 : 1850 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1850 + 1 ∧ d ∣ 1850 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1850 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1851 (hp1 : 1851 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1851 + 1 ∧ d ∣ 1851 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1851 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1852 (hp1 : 1852 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1852 + 1 ∧ d ∣ 1852 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1852 = a * b + b * c + a * c :=
  by exact absurd ⟨17, by decide, by decide, by decide⟩ hp2
private theorem exists_1853 (hp1 : 1853 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1853 + 1 ∧ d ∣ 1853 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1853 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1854 (hp1 : 1854 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1854 + 1 ∧ d ∣ 1854 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1854 = a * b + b * c + a * c :=
  by exact absurd ⟨5, by decide, by decide, by decide⟩ hp2
private theorem exists_1855 (hp1 : 1855 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1855 + 1 ∧ d ∣ 1855 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1855 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1856 (hp1 : 1856 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1856 + 1 ∧ d ∣ 1856 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1856 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1857 (hp1 : 1857 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1857 + 1 ∧ d ∣ 1857 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1857 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1858 (hp1 : 1858 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1858 + 1 ∧ d ∣ 1858 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1858 = a * b + b * c + a * c :=
  by exact absurd ⟨11, by decide, by decide, by decide⟩ hp2
private theorem exists_1859 (hp1 : 1859 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1859 + 1 ∧ d ∣ 1859 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1859 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1860 (hp1 : 1860 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1860 + 1 ∧ d ∣ 1860 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1860 = a * b + b * c + a * c :=
  by exact ⟨2, 6, 231, by decide, by decide, by decide, by decide⟩
private theorem exists_1861 (hp1 : 1861 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1861 + 1 ∧ d ∣ 1861 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1861 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1862 (hp1 : 1862 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1862 + 1 ∧ d ∣ 1862 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1862 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1863 (hp1 : 1863 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1863 + 1 ∧ d ∣ 1863 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1863 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1864 (hp1 : 1864 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1864 + 1 ∧ d ∣ 1864 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1864 = a * b + b * c + a * c :=
  by exact absurd ⟨5, by decide, by decide, by decide⟩ hp2
private theorem exists_1865 (hp1 : 1865 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1865 + 1 ∧ d ∣ 1865 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1865 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1866 (hp1 : 1866 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1866 + 1 ∧ d ∣ 1866 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1866 = a * b + b * c + a * c :=
  by exact ⟨2, 3, 372, by decide, by decide, by decide, by decide⟩
private theorem exists_1867 (hp1 : 1867 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1867 + 1 ∧ d ∣ 1867 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1867 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1868 (hp1 : 1868 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1868 + 1 ∧ d ∣ 1868 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1868 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1869 (hp1 : 1869 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1869 + 1 ∧ d ∣ 1869 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1869 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1870 (hp1 : 1870 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1870 + 1 ∧ d ∣ 1870 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1870 = a * b + b * c + a * c :=
  by exact ⟨4, 19, 78, by decide, by decide, by decide, by decide⟩
private theorem exists_1871 (hp1 : 1871 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1871 + 1 ∧ d ∣ 1871 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1871 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1872 (hp1 : 1872 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1872 + 1 ∧ d ∣ 1872 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1872 = a * b + b * c + a * c :=
  by exact ⟨2, 5, 266, by decide, by decide, by decide, by decide⟩
private theorem exists_1873 (hp1 : 1873 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1873 + 1 ∧ d ∣ 1873 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1873 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1874 (hp1 : 1874 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1874 + 1 ∧ d ∣ 1874 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1874 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1875 (hp1 : 1875 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1875 + 1 ∧ d ∣ 1875 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1875 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1876 (hp1 : 1876 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1876 + 1 ∧ d ∣ 1876 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1876 = a * b + b * c + a * c :=
  by exact ⟨2, 3, 374, by decide, by decide, by decide, by decide⟩
private theorem exists_1877 (hp1 : 1877 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1877 + 1 ∧ d ∣ 1877 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1877 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1878 (hp1 : 1878 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1878 + 1 ∧ d ∣ 1878 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1878 = a * b + b * c + a * c :=
  by exact ⟨3, 14, 108, by decide, by decide, by decide, by decide⟩
private theorem exists_1879 (hp1 : 1879 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1879 + 1 ∧ d ∣ 1879 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1879 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1880 (hp1 : 1880 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1880 + 1 ∧ d ∣ 1880 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1880 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1881 (hp1 : 1881 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1881 + 1 ∧ d ∣ 1881 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1881 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1882 (hp1 : 1882 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1882 + 1 ∧ d ∣ 1882 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1882 = a * b + b * c + a * c :=
  by exact absurd ⟨7, by decide, by decide, by decide⟩ hp2
private theorem exists_1883 (hp1 : 1883 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1883 + 1 ∧ d ∣ 1883 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1883 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1884 (hp1 : 1884 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1884 + 1 ∧ d ∣ 1884 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1884 = a * b + b * c + a * c :=
  by exact absurd ⟨5, by decide, by decide, by decide⟩ hp2
private theorem exists_1885 (hp1 : 1885 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1885 + 1 ∧ d ∣ 1885 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1885 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1886 (hp1 : 1886 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1886 + 1 ∧ d ∣ 1886 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1886 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1887 (hp1 : 1887 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1887 + 1 ∧ d ∣ 1887 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1887 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1888 (hp1 : 1888 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1888 + 1 ∧ d ∣ 1888 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1888 = a * b + b * c + a * c :=
  by exact ⟨2, 9, 170, by decide, by decide, by decide, by decide⟩
private theorem exists_1889 (hp1 : 1889 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1889 + 1 ∧ d ∣ 1889 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1889 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1890 (hp1 : 1890 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1890 + 1 ∧ d ∣ 1890 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1890 = a * b + b * c + a * c :=
  by exact absurd ⟨31, by decide, by decide, by decide⟩ hp2
private theorem exists_1891 (hp1 : 1891 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1891 + 1 ∧ d ∣ 1891 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1891 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1892 (hp1 : 1892 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1892 + 1 ∧ d ∣ 1892 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1892 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1893 (hp1 : 1893 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1893 + 1 ∧ d ∣ 1893 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1893 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1894 (hp1 : 1894 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1894 + 1 ∧ d ∣ 1894 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1894 = a * b + b * c + a * c :=
  by exact absurd ⟨5, by decide, by decide, by decide⟩ hp2
private theorem exists_1895 (hp1 : 1895 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1895 + 1 ∧ d ∣ 1895 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1895 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1896 (hp1 : 1896 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1896 + 1 ∧ d ∣ 1896 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1896 = a * b + b * c + a * c :=
  by exact absurd ⟨7, by decide, by decide, by decide⟩ hp2
private theorem exists_1897 (hp1 : 1897 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1897 + 1 ∧ d ∣ 1897 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1897 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1898 (hp1 : 1898 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1898 + 1 ∧ d ∣ 1898 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1898 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1899 (hp1 : 1899 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1899 + 1 ∧ d ∣ 1899 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1899 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1900 (hp1 : 1900 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1900 + 1 ∧ d ∣ 1900 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1900 = a * b + b * c + a * c :=
  by exact ⟨2, 5, 270, by decide, by decide, by decide, by decide⟩
private theorem exists_1901 (hp1 : 1901 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1901 + 1 ∧ d ∣ 1901 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1901 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1902 (hp1 : 1902 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1902 + 1 ∧ d ∣ 1902 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1902 = a * b + b * c + a * c :=
  by exact absurd ⟨11, by decide, by decide, by decide⟩ hp2
private theorem exists_1903 (hp1 : 1903 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1903 + 1 ∧ d ∣ 1903 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1903 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1904 (hp1 : 1904 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1904 + 1 ∧ d ∣ 1904 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1904 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1905 (hp1 : 1905 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1905 + 1 ∧ d ∣ 1905 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1905 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1906 (hp1 : 1906 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1906 + 1 ∧ d ∣ 1906 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1906 = a * b + b * c + a * c :=
  by exact ⟨2, 3, 380, by decide, by decide, by decide, by decide⟩
private theorem exists_1907 (hp1 : 1907 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1907 + 1 ∧ d ∣ 1907 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1907 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1908 (hp1 : 1908 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1908 + 1 ∧ d ∣ 1908 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1908 = a * b + b * c + a * c :=
  by exact absurd ⟨23, by decide, by decide, by decide⟩ hp2
private theorem exists_1909 (hp1 : 1909 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1909 + 1 ∧ d ∣ 1909 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1909 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1910 (hp1 : 1910 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1910 + 1 ∧ d ∣ 1910 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1910 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1911 (hp1 : 1911 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1911 + 1 ∧ d ∣ 1911 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1911 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1912 (hp1 : 1912 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1912 + 1 ∧ d ∣ 1912 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1912 = a * b + b * c + a * c :=
  by exact ⟨3, 14, 110, by decide, by decide, by decide, by decide⟩
private theorem exists_1913 (hp1 : 1913 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1913 + 1 ∧ d ∣ 1913 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1913 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1914 (hp1 : 1914 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1914 + 1 ∧ d ∣ 1914 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1914 = a * b + b * c + a * c :=
  by exact absurd ⟨5, by decide, by decide, by decide⟩ hp2
private theorem exists_1915 (hp1 : 1915 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1915 + 1 ∧ d ∣ 1915 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1915 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1916 (hp1 : 1916 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1916 + 1 ∧ d ∣ 1916 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1916 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1917 (hp1 : 1917 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1917 + 1 ∧ d ∣ 1917 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1917 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1918 (hp1 : 1918 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1918 + 1 ∧ d ∣ 1918 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1918 = a * b + b * c + a * c :=
  by exact absurd ⟨19, by decide, by decide, by decide⟩ hp2
private theorem exists_1919 (hp1 : 1919 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1919 + 1 ∧ d ∣ 1919 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1919 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1920 (hp1 : 1920 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1920 + 1 ∧ d ∣ 1920 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1920 = a * b + b * c + a * c :=
  by exact absurd ⟨17, by decide, by decide, by decide⟩ hp2
private theorem exists_1921 (hp1 : 1921 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1921 + 1 ∧ d ∣ 1921 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1921 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1922 (hp1 : 1922 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1922 + 1 ∧ d ∣ 1922 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1922 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1923 (hp1 : 1923 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1923 + 1 ∧ d ∣ 1923 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1923 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1924 (hp1 : 1924 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1924 + 1 ∧ d ∣ 1924 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1924 = a * b + b * c + a * c :=
  by exact absurd ⟨5, by decide, by decide, by decide⟩ hp2
private theorem exists_1925 (hp1 : 1925 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1925 + 1 ∧ d ∣ 1925 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1925 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1926 (hp1 : 1926 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1926 + 1 ∧ d ∣ 1926 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1926 = a * b + b * c + a * c :=
  by exact absurd ⟨41, by decide, by decide, by decide⟩ hp2
private theorem exists_1927 (hp1 : 1927 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1927 + 1 ∧ d ∣ 1927 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1927 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1928 (hp1 : 1928 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1928 + 1 ∧ d ∣ 1928 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1928 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1929 (hp1 : 1929 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1929 + 1 ∧ d ∣ 1929 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1929 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1930 (hp1 : 1930 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1930 + 1 ∧ d ∣ 1930 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1930 = a * b + b * c + a * c :=
  by exact ⟨3, 4, 274, by decide, by decide, by decide, by decide⟩
private theorem exists_1931 (hp1 : 1931 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1931 + 1 ∧ d ∣ 1931 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1931 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1932 (hp1 : 1932 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1932 + 1 ∧ d ∣ 1932 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1932 = a * b + b * c + a * c :=
  by exact ⟨2, 6, 240, by decide, by decide, by decide, by decide⟩
private theorem exists_1933 (hp1 : 1933 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1933 + 1 ∧ d ∣ 1933 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1933 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1934 (hp1 : 1934 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1934 + 1 ∧ d ∣ 1934 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1934 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1935 (hp1 : 1935 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1935 + 1 ∧ d ∣ 1935 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1935 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1936 (hp1 : 1936 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1936 + 1 ∧ d ∣ 1936 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1936 = a * b + b * c + a * c :=
  by exact absurd ⟨13, by decide, by decide, by decide⟩ hp2
private theorem exists_1937 (hp1 : 1937 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1937 + 1 ∧ d ∣ 1937 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1937 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1938 (hp1 : 1938 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1938 + 1 ∧ d ∣ 1938 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1938 = a * b + b * c + a * c :=
  by exact absurd ⟨7, by decide, by decide, by decide⟩ hp2
private theorem exists_1939 (hp1 : 1939 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1939 + 1 ∧ d ∣ 1939 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1939 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1940 (hp1 : 1940 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1940 + 1 ∧ d ∣ 1940 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1940 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1941 (hp1 : 1941 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1941 + 1 ∧ d ∣ 1941 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1941 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1942 (hp1 : 1942 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1942 + 1 ∧ d ∣ 1942 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1942 = a * b + b * c + a * c :=
  by exact absurd ⟨29, by decide, by decide, by decide⟩ hp2
private theorem exists_1943 (hp1 : 1943 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1943 + 1 ∧ d ∣ 1943 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1943 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1944 (hp1 : 1944 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1944 + 1 ∧ d ∣ 1944 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1944 = a * b + b * c + a * c :=
  by exact absurd ⟨5, by decide, by decide, by decide⟩ hp2
private theorem exists_1945 (hp1 : 1945 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1945 + 1 ∧ d ∣ 1945 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1945 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1946 (hp1 : 1946 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1946 + 1 ∧ d ∣ 1946 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1946 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1947 (hp1 : 1947 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1947 + 1 ∧ d ∣ 1947 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1947 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1948 (hp1 : 1948 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1948 + 1 ∧ d ∣ 1948 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1948 = a * b + b * c + a * c :=
  by exact ⟨2, 6, 242, by decide, by decide, by decide, by decide⟩
private theorem exists_1949 (hp1 : 1949 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1949 + 1 ∧ d ∣ 1949 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1949 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1950 (hp1 : 1950 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1950 + 1 ∧ d ∣ 1950 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1950 = a * b + b * c + a * c :=
  by exact ⟨5, 20, 74, by decide, by decide, by decide, by decide⟩
private theorem exists_1951 (hp1 : 1951 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1951 + 1 ∧ d ∣ 1951 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1951 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1952 (hp1 : 1952 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1952 + 1 ∧ d ∣ 1952 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1952 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1953 (hp1 : 1953 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1953 + 1 ∧ d ∣ 1953 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1953 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1954 (hp1 : 1954 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1954 + 1 ∧ d ∣ 1954 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1954 = a * b + b * c + a * c :=
  by exact absurd ⟨5, by decide, by decide, by decide⟩ hp2
private theorem exists_1955 (hp1 : 1955 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1955 + 1 ∧ d ∣ 1955 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1955 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1956 (hp1 : 1956 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1956 + 1 ∧ d ∣ 1956 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1956 = a * b + b * c + a * c :=
  by exact absurd ⟨19, by decide, by decide, by decide⟩ hp2
private theorem exists_1957 (hp1 : 1957 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1957 + 1 ∧ d ∣ 1957 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1957 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1958 (hp1 : 1958 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1958 + 1 ∧ d ∣ 1958 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1958 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1959 (hp1 : 1959 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1959 + 1 ∧ d ∣ 1959 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1959 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1960 (hp1 : 1960 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1960 + 1 ∧ d ∣ 1960 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1960 = a * b + b * c + a * c :=
  by exact absurd ⟨37, by decide, by decide, by decide⟩ hp2
private theorem exists_1961 (hp1 : 1961 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1961 + 1 ∧ d ∣ 1961 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1961 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1962 (hp1 : 1962 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1962 + 1 ∧ d ∣ 1962 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1962 = a * b + b * c + a * c :=
  by exact absurd ⟨13, by decide, by decide, by decide⟩ hp2
private theorem exists_1963 (hp1 : 1963 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1963 + 1 ∧ d ∣ 1963 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1963 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1964 (hp1 : 1964 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1964 + 1 ∧ d ∣ 1964 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1964 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1965 (hp1 : 1965 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1965 + 1 ∧ d ∣ 1965 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1965 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1966 (hp1 : 1966 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1966 + 1 ∧ d ∣ 1966 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1966 = a * b + b * c + a * c :=
  by exact absurd ⟨7, by decide, by decide, by decide⟩ hp2
private theorem exists_1967 (hp1 : 1967 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1967 + 1 ∧ d ∣ 1967 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1967 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1968 (hp1 : 1968 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1968 + 1 ∧ d ∣ 1968 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1968 = a * b + b * c + a * c :=
  by exact absurd ⟨11, by decide, by decide, by decide⟩ hp2
private theorem exists_1969 (hp1 : 1969 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1969 + 1 ∧ d ∣ 1969 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1969 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1970 (hp1 : 1970 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1970 + 1 ∧ d ∣ 1970 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1970 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1971 (hp1 : 1971 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1971 + 1 ∧ d ∣ 1971 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1971 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1972 (hp1 : 1972 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1972 + 1 ∧ d ∣ 1972 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1972 = a * b + b * c + a * c :=
  by exact ⟨2, 6, 245, by decide, by decide, by decide, by decide⟩
private theorem exists_1973 (hp1 : 1973 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1973 + 1 ∧ d ∣ 1973 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1973 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1974 (hp1 : 1974 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1974 + 1 ∧ d ∣ 1974 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1974 = a * b + b * c + a * c :=
  by exact absurd ⟨5, by decide, by decide, by decide⟩ hp2
private theorem exists_1975 (hp1 : 1975 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1975 + 1 ∧ d ∣ 1975 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1975 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1976 (hp1 : 1976 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1976 + 1 ∧ d ∣ 1976 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1976 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1977 (hp1 : 1977 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1977 + 1 ∧ d ∣ 1977 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1977 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1978 (hp1 : 1978 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1978 + 1 ∧ d ∣ 1978 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1978 = a * b + b * c + a * c :=
  by exact ⟨6, 13, 100, by decide, by decide, by decide, by decide⟩
private theorem exists_1979 (hp1 : 1979 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1979 + 1 ∧ d ∣ 1979 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1979 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1980 (hp1 : 1980 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1980 + 1 ∧ d ∣ 1980 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1980 = a * b + b * c + a * c :=
  by exact absurd ⟨7, by decide, by decide, by decide⟩ hp2
private theorem exists_1981 (hp1 : 1981 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1981 + 1 ∧ d ∣ 1981 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1981 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1982 (hp1 : 1982 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1982 + 1 ∧ d ∣ 1982 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1982 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1983 (hp1 : 1983 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1983 + 1 ∧ d ∣ 1983 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1983 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1984 (hp1 : 1984 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1984 + 1 ∧ d ∣ 1984 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1984 = a * b + b * c + a * c :=
  by exact absurd ⟨5, by decide, by decide, by decide⟩ hp2
private theorem exists_1985 (hp1 : 1985 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1985 + 1 ∧ d ∣ 1985 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1985 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1986 (hp1 : 1986 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1986 + 1 ∧ d ∣ 1986 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1986 = a * b + b * c + a * c :=
  by exact ⟨2, 3, 396, by decide, by decide, by decide, by decide⟩
private theorem exists_1987 (hp1 : 1987 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1987 + 1 ∧ d ∣ 1987 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1987 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1988 (hp1 : 1988 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1988 + 1 ∧ d ∣ 1988 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1988 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1989 (hp1 : 1989 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1989 + 1 ∧ d ∣ 1989 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1989 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1990 (hp1 : 1990 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1990 + 1 ∧ d ∣ 1990 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1990 = a * b + b * c + a * c :=
  by exact absurd ⟨11, by decide, by decide, by decide⟩ hp2
private theorem exists_1991 (hp1 : 1991 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1991 + 1 ∧ d ∣ 1991 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1991 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1992 (hp1 : 1992 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1992 + 1 ∧ d ∣ 1992 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1992 = a * b + b * c + a * c :=
  by exact ⟨3, 20, 84, by decide, by decide, by decide, by decide⟩
private theorem exists_1993 (hp1 : 1993 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1993 + 1 ∧ d ∣ 1993 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1993 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1994 (hp1 : 1994 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1994 + 1 ∧ d ∣ 1994 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1994 = a * b + b * c + a * c :=
  by exact absurd ⟨3, by decide, by decide, by decide⟩ hp2
private theorem exists_1995 (hp1 : 1995 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1995 + 1 ∧ d ∣ 1995 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1995 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1996 (hp1 : 1996 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1996 + 1 ∧ d ∣ 1996 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1996 = a * b + b * c + a * c :=
  by exact ⟨2, 3, 398, by decide, by decide, by decide, by decide⟩
private theorem exists_1997 (hp1 : 1997 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1997 + 1 ∧ d ∣ 1997 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1997 = a * b + b * c + a * c :=
  by exact absurd hp1 (by decide)
private theorem exists_1998 (hp1 : 1998 % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < 1998 + 1 ∧ d ∣ 1998 + 1)) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 1998 = a * b + b * c + a * c :=
  by exact ⟨2, 5, 284, by decide, by decide, by decide, by decide⟩
private theorem exists_block_1849_1868 (m : ℕ) (hlo : 1849 ≤ m) (hhi : m ≤ 1868) (hp1 : m % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < m + 1 ∧ d ∣ m + 1)) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ m = a * b + b * c + a * c := by
  interval_cases m
  · exact exists_1849 hp1 hp2
  · exact exists_1850 hp1 hp2
  · exact exists_1851 hp1 hp2
  · exact exists_1852 hp1 hp2
  · exact exists_1853 hp1 hp2
  · exact exists_1854 hp1 hp2
  · exact exists_1855 hp1 hp2
  · exact exists_1856 hp1 hp2
  · exact exists_1857 hp1 hp2
  · exact exists_1858 hp1 hp2
  · exact exists_1859 hp1 hp2
  · exact exists_1860 hp1 hp2
  · exact exists_1861 hp1 hp2
  · exact exists_1862 hp1 hp2
  · exact exists_1863 hp1 hp2
  · exact exists_1864 hp1 hp2
  · exact exists_1865 hp1 hp2
  · exact exists_1866 hp1 hp2
  · exact exists_1867 hp1 hp2
  · exact exists_1868 hp1 hp2
private theorem exists_block_1869_1888 (m : ℕ) (hlo : 1869 ≤ m) (hhi : m ≤ 1888) (hp1 : m % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < m + 1 ∧ d ∣ m + 1)) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ m = a * b + b * c + a * c := by
  interval_cases m
  · exact exists_1869 hp1 hp2
  · exact exists_1870 hp1 hp2
  · exact exists_1871 hp1 hp2
  · exact exists_1872 hp1 hp2
  · exact exists_1873 hp1 hp2
  · exact exists_1874 hp1 hp2
  · exact exists_1875 hp1 hp2
  · exact exists_1876 hp1 hp2
  · exact exists_1877 hp1 hp2
  · exact exists_1878 hp1 hp2
  · exact exists_1879 hp1 hp2
  · exact exists_1880 hp1 hp2
  · exact exists_1881 hp1 hp2
  · exact exists_1882 hp1 hp2
  · exact exists_1883 hp1 hp2
  · exact exists_1884 hp1 hp2
  · exact exists_1885 hp1 hp2
  · exact exists_1886 hp1 hp2
  · exact exists_1887 hp1 hp2
  · exact exists_1888 hp1 hp2
private theorem exists_block_1889_1908 (m : ℕ) (hlo : 1889 ≤ m) (hhi : m ≤ 1908) (hp1 : m % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < m + 1 ∧ d ∣ m + 1)) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ m = a * b + b * c + a * c := by
  interval_cases m
  · exact exists_1889 hp1 hp2
  · exact exists_1890 hp1 hp2
  · exact exists_1891 hp1 hp2
  · exact exists_1892 hp1 hp2
  · exact exists_1893 hp1 hp2
  · exact exists_1894 hp1 hp2
  · exact exists_1895 hp1 hp2
  · exact exists_1896 hp1 hp2
  · exact exists_1897 hp1 hp2
  · exact exists_1898 hp1 hp2
  · exact exists_1899 hp1 hp2
  · exact exists_1900 hp1 hp2
  · exact exists_1901 hp1 hp2
  · exact exists_1902 hp1 hp2
  · exact exists_1903 hp1 hp2
  · exact exists_1904 hp1 hp2
  · exact exists_1905 hp1 hp2
  · exact exists_1906 hp1 hp2
  · exact exists_1907 hp1 hp2
  · exact exists_1908 hp1 hp2
private theorem exists_block_1909_1928 (m : ℕ) (hlo : 1909 ≤ m) (hhi : m ≤ 1928) (hp1 : m % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < m + 1 ∧ d ∣ m + 1)) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ m = a * b + b * c + a * c := by
  interval_cases m
  · exact exists_1909 hp1 hp2
  · exact exists_1910 hp1 hp2
  · exact exists_1911 hp1 hp2
  · exact exists_1912 hp1 hp2
  · exact exists_1913 hp1 hp2
  · exact exists_1914 hp1 hp2
  · exact exists_1915 hp1 hp2
  · exact exists_1916 hp1 hp2
  · exact exists_1917 hp1 hp2
  · exact exists_1918 hp1 hp2
  · exact exists_1919 hp1 hp2
  · exact exists_1920 hp1 hp2
  · exact exists_1921 hp1 hp2
  · exact exists_1922 hp1 hp2
  · exact exists_1923 hp1 hp2
  · exact exists_1924 hp1 hp2
  · exact exists_1925 hp1 hp2
  · exact exists_1926 hp1 hp2
  · exact exists_1927 hp1 hp2
  · exact exists_1928 hp1 hp2
private theorem exists_block_1929_1948 (m : ℕ) (hlo : 1929 ≤ m) (hhi : m ≤ 1948) (hp1 : m % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < m + 1 ∧ d ∣ m + 1)) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ m = a * b + b * c + a * c := by
  interval_cases m
  · exact exists_1929 hp1 hp2
  · exact exists_1930 hp1 hp2
  · exact exists_1931 hp1 hp2
  · exact exists_1932 hp1 hp2
  · exact exists_1933 hp1 hp2
  · exact exists_1934 hp1 hp2
  · exact exists_1935 hp1 hp2
  · exact exists_1936 hp1 hp2
  · exact exists_1937 hp1 hp2
  · exact exists_1938 hp1 hp2
  · exact exists_1939 hp1 hp2
  · exact exists_1940 hp1 hp2
  · exact exists_1941 hp1 hp2
  · exact exists_1942 hp1 hp2
  · exact exists_1943 hp1 hp2
  · exact exists_1944 hp1 hp2
  · exact exists_1945 hp1 hp2
  · exact exists_1946 hp1 hp2
  · exact exists_1947 hp1 hp2
  · exact exists_1948 hp1 hp2
private theorem exists_block_1949_1968 (m : ℕ) (hlo : 1949 ≤ m) (hhi : m ≤ 1968) (hp1 : m % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < m + 1 ∧ d ∣ m + 1)) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ m = a * b + b * c + a * c := by
  interval_cases m
  · exact exists_1949 hp1 hp2
  · exact exists_1950 hp1 hp2
  · exact exists_1951 hp1 hp2
  · exact exists_1952 hp1 hp2
  · exact exists_1953 hp1 hp2
  · exact exists_1954 hp1 hp2
  · exact exists_1955 hp1 hp2
  · exact exists_1956 hp1 hp2
  · exact exists_1957 hp1 hp2
  · exact exists_1958 hp1 hp2
  · exact exists_1959 hp1 hp2
  · exact exists_1960 hp1 hp2
  · exact exists_1961 hp1 hp2
  · exact exists_1962 hp1 hp2
  · exact exists_1963 hp1 hp2
  · exact exists_1964 hp1 hp2
  · exact exists_1965 hp1 hp2
  · exact exists_1966 hp1 hp2
  · exact exists_1967 hp1 hp2
  · exact exists_1968 hp1 hp2
private theorem exists_block_1969_1988 (m : ℕ) (hlo : 1969 ≤ m) (hhi : m ≤ 1988) (hp1 : m % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < m + 1 ∧ d ∣ m + 1)) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ m = a * b + b * c + a * c := by
  interval_cases m
  · exact exists_1969 hp1 hp2
  · exact exists_1970 hp1 hp2
  · exact exists_1971 hp1 hp2
  · exact exists_1972 hp1 hp2
  · exact exists_1973 hp1 hp2
  · exact exists_1974 hp1 hp2
  · exact exists_1975 hp1 hp2
  · exact exists_1976 hp1 hp2
  · exact exists_1977 hp1 hp2
  · exact exists_1978 hp1 hp2
  · exact exists_1979 hp1 hp2
  · exact exists_1980 hp1 hp2
  · exact exists_1981 hp1 hp2
  · exact exists_1982 hp1 hp2
  · exact exists_1983 hp1 hp2
  · exact exists_1984 hp1 hp2
  · exact exists_1985 hp1 hp2
  · exact exists_1986 hp1 hp2
  · exact exists_1987 hp1 hp2
  · exact exists_1988 hp1 hp2
private theorem exists_block_1989_1998 (m : ℕ) (hlo : 1989 ≤ m) (hhi : m ≤ 1998) (hp1 : m % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < m + 1 ∧ d ∣ m + 1)) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ m = a * b + b * c + a * c := by
  interval_cases m
  · exact exists_1989 hp1 hp2
  · exact exists_1990 hp1 hp2
  · exact exists_1991 hp1 hp2
  · exact exists_1992 hp1 hp2
  · exact exists_1993 hp1 hp2
  · exact exists_1994 hp1 hp2
  · exact exists_1995 hp1 hp2
  · exact exists_1996 hp1 hp2
  · exact exists_1997 hp1 hp2
  · exact exists_1998 hp1 hp2

private theorem exists_of_range (m : ℕ) (hn : 1848 < m) (hN : m ≤ 1998) (hp1 : m % 2 = 0) (hp2 : (¬ ∃ d : ℕ, 1 < d ∧ d * d < m + 1 ∧ d ∣ m + 1)) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ m = a * b + b * c + a * c := by
  rcases Nat.lt_or_ge m 1869 with h1869 | h1869
  · exact exists_block_1849_1868 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1869) hp1 hp2
  rcases Nat.lt_or_ge m 1889 with h1889 | h1889
  · exact exists_block_1869_1888 m h1869 (Nat.lt_succ_iff.mp h1889) hp1 hp2
  rcases Nat.lt_or_ge m 1909 with h1909 | h1909
  · exact exists_block_1889_1908 m h1889 (Nat.lt_succ_iff.mp h1909) hp1 hp2
  rcases Nat.lt_or_ge m 1929 with h1929 | h1929
  · exact exists_block_1909_1928 m h1909 (Nat.lt_succ_iff.mp h1929) hp1 hp2
  rcases Nat.lt_or_ge m 1949 with h1949 | h1949
  · exact exists_block_1929_1948 m h1929 (Nat.lt_succ_iff.mp h1949) hp1 hp2
  rcases Nat.lt_or_ge m 1969 with h1969 | h1969
  · exact exists_block_1949_1968 m h1949 (Nat.lt_succ_iff.mp h1969) hp1 hp2
  rcases Nat.lt_or_ge m 1989 with h1989 | h1989
  · exact exists_block_1969_1988 m h1969 (Nat.lt_succ_iff.mp h1989) hp1 hp2
  exact exists_block_1989_1998 m h1989 hN hp1 hp2

def H1 : Prop :=
  ∀ m : ℕ, 1848 < m → m ≤ 1998 → m % 2 = 0 → (¬ ∃ d : ℕ, 1 < d ∧ d * d < m + 1 ∧ d ∣ m + 1) → ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ m = a * b + b * c + a * c

def H2 : Prop :=
  ∀ m : ℕ, 1998 < m → m % 2 = 0 → (¬ ∃ d : ℕ, 1 < d ∧ d * d < m + 1 ∧ d ∣ m + 1) → ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ m = a * b + b * c + a * c

theorem H1_holds : H1 := by
  intro m hn hN hp1 hp2
  exact exists_of_range m hn hN hp1 hp2

theorem main : H1 → H2 → OMA.R_oeis_a025064_R1_H2_R2.H2 := by
  intro h1 h2 m hn hp1 hp2
  rcases Nat.lt_or_ge 1998 m with h | h
  · exact h2 m h hp1 hp2
  · exact h1 m hn h hp1 hp2

end OMA.R_oeis_a025064_R1_H2_R2_H2_R1
