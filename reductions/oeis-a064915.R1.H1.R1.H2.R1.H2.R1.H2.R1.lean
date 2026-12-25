import OMAReductions.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 1820 < n ≤ 1970 satisfies the leftover claim H2 of oeis-a064915.R1.H1.R1.H2.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 1970.
-/

namespace OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1821 (ho : 1821 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1821 = p + q * 2 ^ 2 :=
  ⟨1801, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1822 (ho : 1822 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1822 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1823 (ho : 1823 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1823 = p + q * 2 ^ 2 :=
  ⟨1811, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1824 (ho : 1824 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1824 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1825 (ho : 1825 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1825 = p + q * 2 ^ 2 :=
  ⟨1733, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1826 (ho : 1826 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1826 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1827 (ho : 1827 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1827 = p + q * 2 ^ 2 :=
  ⟨1783, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1828 (ho : 1828 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1828 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1829 (ho : 1829 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1829 = p + q * 2 ^ 2 :=
  ⟨1801, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1830 (ho : 1830 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1830 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1831 (ho : 1831 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1831 = p + q * 2 ^ 2 :=
  ⟨1823, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1832 (ho : 1832 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1832 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1833 (ho : 1833 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1833 = p + q * 2 ^ 2 :=
  ⟨1789, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1834 (ho : 1834 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1834 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1835 (ho : 1835 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1835 = p + q * 2 ^ 2 :=
  ⟨1823, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1836 (ho : 1836 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1836 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1837 (ho : 1837 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1837 = p + q * 2 ^ 2 :=
  ⟨1721, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1838 (ho : 1838 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1838 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1839 (ho : 1839 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1839 = p + q * 2 ^ 2 :=
  ⟨1831, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1840 (ho : 1840 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1840 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1841 (ho : 1841 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1841 = p + q * 2 ^ 2 :=
  ⟨1789, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1842 (ho : 1842 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1842 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1843 (ho : 1843 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1843 = p + q * 2 ^ 2 :=
  ⟨1831, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1844 (ho : 1844 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1844 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1845 (ho : 1845 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1845 = p + q * 2 ^ 2 :=
  ⟨1801, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1846 (ho : 1846 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1846 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1847 (ho : 1847 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1847 = p + q * 2 ^ 2 :=
  ⟨1723, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1848 (ho : 1848 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1848 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1849 (ho : 1849 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1849 = p + q * 2 ^ 2 :=
  ⟨1733, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1850 (ho : 1850 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1850 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1851 (ho : 1851 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1851 = p + q * 2 ^ 2 :=
  ⟨1831, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1852 (ho : 1852 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1852 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1853 (ho : 1853 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1853 = p + q * 2 ^ 2 :=
  ⟨1801, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1854 (ho : 1854 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1854 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1855 (ho : 1855 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1855 = p + q * 2 ^ 2 :=
  ⟨1847, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1856 (ho : 1856 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1856 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1857 (ho : 1857 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1857 = p + q * 2 ^ 2 :=
  ⟨1789, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1858 (ho : 1858 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1858 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1859 (ho : 1859 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1859 = p + q * 2 ^ 2 :=
  ⟨1847, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1860 (ho : 1860 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1860 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1861 (ho : 1861 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1861 = p + q * 2 ^ 2 :=
  ⟨1697, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1862 (ho : 1862 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1862 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1863 (ho : 1863 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1863 = p + q * 2 ^ 2 :=
  ⟨1811, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1864 (ho : 1864 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1864 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1865 (ho : 1865 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1865 = p + q * 2 ^ 2 :=
  ⟨1789, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1866 (ho : 1866 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1866 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1867 (ho : 1867 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1867 = p + q * 2 ^ 2 :=
  ⟨1847, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1868 (ho : 1868 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1868 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1869 (ho : 1869 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1869 = p + q * 2 ^ 2 :=
  ⟨1861, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1870 (ho : 1870 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1870 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1871 (ho : 1871 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1871 = p + q * 2 ^ 2 :=
  ⟨1747, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1872 (ho : 1872 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1872 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1873 (ho : 1873 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1873 = p + q * 2 ^ 2 :=
  ⟨1861, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1874 (ho : 1874 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1874 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1875 (ho : 1875 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1875 = p + q * 2 ^ 2 :=
  ⟨1867, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1876 (ho : 1876 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1876 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1877 (ho : 1877 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1877 = p + q * 2 ^ 2 :=
  ⟨1801, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1878 (ho : 1878 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1878 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1879 (ho : 1879 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1879 = p + q * 2 ^ 2 :=
  ⟨1871, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1880 (ho : 1880 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1880 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1881 (ho : 1881 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1881 = p + q * 2 ^ 2 :=
  ⟨1873, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1882 (ho : 1882 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1882 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1883 (ho : 1883 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1883 = p + q * 2 ^ 2 :=
  ⟨1871, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1884 (ho : 1884 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1884 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1885 (ho : 1885 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1885 = p + q * 2 ^ 2 :=
  ⟨1877, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1886 (ho : 1886 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1886 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1887 (ho : 1887 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1887 = p + q * 2 ^ 2 :=
  ⟨1879, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1888 (ho : 1888 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1888 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1889 (ho : 1889 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1889 = p + q * 2 ^ 2 :=
  ⟨1877, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1890 (ho : 1890 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1890 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1891 (ho : 1891 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1891 = p + q * 2 ^ 2 :=
  ⟨1879, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1892 (ho : 1892 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1892 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1893 (ho : 1893 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1893 = p + q * 2 ^ 2 :=
  ⟨1873, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1894 (ho : 1894 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1894 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1895 (ho : 1895 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1895 = p + q * 2 ^ 2 :=
  ⟨1867, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1896 (ho : 1896 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1896 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1897 (ho : 1897 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1897 = p + q * 2 ^ 2 :=
  ⟨1889, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1898 (ho : 1898 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1898 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1899 (ho : 1899 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1899 = p + q * 2 ^ 2 :=
  ⟨1879, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1900 (ho : 1900 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1900 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1901 (ho : 1901 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1901 = p + q * 2 ^ 2 :=
  ⟨1889, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1902 (ho : 1902 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1902 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1903 (ho : 1903 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1903 = p + q * 2 ^ 2 :=
  ⟨1811, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1904 (ho : 1904 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1904 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1905 (ho : 1905 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1905 = p + q * 2 ^ 2 :=
  ⟨1877, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1906 (ho : 1906 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1906 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1907 (ho : 1907 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1907 = p + q * 2 ^ 2 :=
  ⟨1879, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1908 (ho : 1908 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1908 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1909 (ho : 1909 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1909 = p + q * 2 ^ 2 :=
  ⟨1901, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1910 (ho : 1910 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1910 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1911 (ho : 1911 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1911 = p + q * 2 ^ 2 :=
  ⟨1867, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1912 (ho : 1912 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1912 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1913 (ho : 1913 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1913 = p + q * 2 ^ 2 :=
  ⟨1901, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1914 (ho : 1914 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1914 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1915 (ho : 1915 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1915 = p + q * 2 ^ 2 :=
  ⟨1907, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1916 (ho : 1916 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1916 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1917 (ho : 1917 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1917 = p + q * 2 ^ 2 :=
  ⟨1889, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1918 (ho : 1918 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1918 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1919 (ho : 1919 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1919 = p + q * 2 ^ 2 :=
  ⟨1907, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1920 (ho : 1920 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1920 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1921 (ho : 1921 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1921 = p + q * 2 ^ 2 :=
  ⟨1913, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1922 (ho : 1922 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1922 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1923 (ho : 1923 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1923 = p + q * 2 ^ 2 :=
  ⟨1879, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1924 (ho : 1924 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1924 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1925 (ho : 1925 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1925 = p + q * 2 ^ 2 :=
  ⟨1913, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1926 (ho : 1926 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1926 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1927 (ho : 1927 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1927 = p + q * 2 ^ 2 :=
  ⟨1907, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1928 (ho : 1928 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1928 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1929 (ho : 1929 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1929 = p + q * 2 ^ 2 :=
  ⟨1901, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1930 (ho : 1930 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1930 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1931 (ho : 1931 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1931 = p + q * 2 ^ 2 :=
  ⟨1879, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1932 (ho : 1932 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1932 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1933 (ho : 1933 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1933 = p + q * 2 ^ 2 :=
  ⟨1913, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1934 (ho : 1934 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1934 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1935 (ho : 1935 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1935 = p + q * 2 ^ 2 :=
  ⟨1907, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1936 (ho : 1936 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1936 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1937 (ho : 1937 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1937 = p + q * 2 ^ 2 :=
  ⟨1861, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1938 (ho : 1938 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1938 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1939 (ho : 1939 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1939 = p + q * 2 ^ 2 :=
  ⟨1931, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1940 (ho : 1940 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1940 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1941 (ho : 1941 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1941 = p + q * 2 ^ 2 :=
  ⟨1933, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1942 (ho : 1942 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1942 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1943 (ho : 1943 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1943 = p + q * 2 ^ 2 :=
  ⟨1931, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1944 (ho : 1944 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1944 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1945 (ho : 1945 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1945 = p + q * 2 ^ 2 :=
  ⟨1933, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1946 (ho : 1946 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1946 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1947 (ho : 1947 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1947 = p + q * 2 ^ 2 :=
  ⟨1879, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1948 (ho : 1948 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1948 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1949 (ho : 1949 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1949 = p + q * 2 ^ 2 :=
  ⟨1873, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1950 (ho : 1950 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1950 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1951 (ho : 1951 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1951 = p + q * 2 ^ 2 :=
  ⟨1931, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1952 (ho : 1952 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1952 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1953 (ho : 1953 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1953 = p + q * 2 ^ 2 :=
  ⟨1933, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1954 (ho : 1954 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1954 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1955 (ho : 1955 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1955 = p + q * 2 ^ 2 :=
  ⟨1879, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1956 (ho : 1956 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1956 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1957 (ho : 1957 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1957 = p + q * 2 ^ 2 :=
  ⟨1949, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1958 (ho : 1958 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1958 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1959 (ho : 1959 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1959 = p + q * 2 ^ 2 :=
  ⟨1951, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1960 (ho : 1960 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1960 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1961 (ho : 1961 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1961 = p + q * 2 ^ 2 :=
  ⟨1949, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1962 (ho : 1962 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1962 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1963 (ho : 1963 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1963 = p + q * 2 ^ 2 :=
  ⟨1951, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1964 (ho : 1964 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1964 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1965 (ho : 1965 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1965 = p + q * 2 ^ 2 :=
  ⟨1913, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1966 (ho : 1966 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1966 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1967 (ho : 1967 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1967 = p + q * 2 ^ 2 :=
  ⟨1723, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1968 (ho : 1968 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1968 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1969 (ho : 1969 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1969 = p + q * 2 ^ 2 :=
  ⟨1949, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1970 (ho : 1970 % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1970 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_block_1821_1840 (n : ℕ) (hlo : 1821 ≤ n) (hhi : n ≤ 1840) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1821 ho
  · exact exists_1822 ho
  · exact exists_1823 ho
  · exact exists_1824 ho
  · exact exists_1825 ho
  · exact exists_1826 ho
  · exact exists_1827 ho
  · exact exists_1828 ho
  · exact exists_1829 ho
  · exact exists_1830 ho
  · exact exists_1831 ho
  · exact exists_1832 ho
  · exact exists_1833 ho
  · exact exists_1834 ho
  · exact exists_1835 ho
  · exact exists_1836 ho
  · exact exists_1837 ho
  · exact exists_1838 ho
  · exact exists_1839 ho
  · exact exists_1840 ho
private theorem exists_block_1841_1860 (n : ℕ) (hlo : 1841 ≤ n) (hhi : n ≤ 1860) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1841 ho
  · exact exists_1842 ho
  · exact exists_1843 ho
  · exact exists_1844 ho
  · exact exists_1845 ho
  · exact exists_1846 ho
  · exact exists_1847 ho
  · exact exists_1848 ho
  · exact exists_1849 ho
  · exact exists_1850 ho
  · exact exists_1851 ho
  · exact exists_1852 ho
  · exact exists_1853 ho
  · exact exists_1854 ho
  · exact exists_1855 ho
  · exact exists_1856 ho
  · exact exists_1857 ho
  · exact exists_1858 ho
  · exact exists_1859 ho
  · exact exists_1860 ho
private theorem exists_block_1861_1880 (n : ℕ) (hlo : 1861 ≤ n) (hhi : n ≤ 1880) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1861 ho
  · exact exists_1862 ho
  · exact exists_1863 ho
  · exact exists_1864 ho
  · exact exists_1865 ho
  · exact exists_1866 ho
  · exact exists_1867 ho
  · exact exists_1868 ho
  · exact exists_1869 ho
  · exact exists_1870 ho
  · exact exists_1871 ho
  · exact exists_1872 ho
  · exact exists_1873 ho
  · exact exists_1874 ho
  · exact exists_1875 ho
  · exact exists_1876 ho
  · exact exists_1877 ho
  · exact exists_1878 ho
  · exact exists_1879 ho
  · exact exists_1880 ho
private theorem exists_block_1881_1900 (n : ℕ) (hlo : 1881 ≤ n) (hhi : n ≤ 1900) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1881 ho
  · exact exists_1882 ho
  · exact exists_1883 ho
  · exact exists_1884 ho
  · exact exists_1885 ho
  · exact exists_1886 ho
  · exact exists_1887 ho
  · exact exists_1888 ho
  · exact exists_1889 ho
  · exact exists_1890 ho
  · exact exists_1891 ho
  · exact exists_1892 ho
  · exact exists_1893 ho
  · exact exists_1894 ho
  · exact exists_1895 ho
  · exact exists_1896 ho
  · exact exists_1897 ho
  · exact exists_1898 ho
  · exact exists_1899 ho
  · exact exists_1900 ho
private theorem exists_block_1901_1920 (n : ℕ) (hlo : 1901 ≤ n) (hhi : n ≤ 1920) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1901 ho
  · exact exists_1902 ho
  · exact exists_1903 ho
  · exact exists_1904 ho
  · exact exists_1905 ho
  · exact exists_1906 ho
  · exact exists_1907 ho
  · exact exists_1908 ho
  · exact exists_1909 ho
  · exact exists_1910 ho
  · exact exists_1911 ho
  · exact exists_1912 ho
  · exact exists_1913 ho
  · exact exists_1914 ho
  · exact exists_1915 ho
  · exact exists_1916 ho
  · exact exists_1917 ho
  · exact exists_1918 ho
  · exact exists_1919 ho
  · exact exists_1920 ho
private theorem exists_block_1921_1940 (n : ℕ) (hlo : 1921 ≤ n) (hhi : n ≤ 1940) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1921 ho
  · exact exists_1922 ho
  · exact exists_1923 ho
  · exact exists_1924 ho
  · exact exists_1925 ho
  · exact exists_1926 ho
  · exact exists_1927 ho
  · exact exists_1928 ho
  · exact exists_1929 ho
  · exact exists_1930 ho
  · exact exists_1931 ho
  · exact exists_1932 ho
  · exact exists_1933 ho
  · exact exists_1934 ho
  · exact exists_1935 ho
  · exact exists_1936 ho
  · exact exists_1937 ho
  · exact exists_1938 ho
  · exact exists_1939 ho
  · exact exists_1940 ho
private theorem exists_block_1941_1960 (n : ℕ) (hlo : 1941 ≤ n) (hhi : n ≤ 1960) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1941 ho
  · exact exists_1942 ho
  · exact exists_1943 ho
  · exact exists_1944 ho
  · exact exists_1945 ho
  · exact exists_1946 ho
  · exact exists_1947 ho
  · exact exists_1948 ho
  · exact exists_1949 ho
  · exact exists_1950 ho
  · exact exists_1951 ho
  · exact exists_1952 ho
  · exact exists_1953 ho
  · exact exists_1954 ho
  · exact exists_1955 ho
  · exact exists_1956 ho
  · exact exists_1957 ho
  · exact exists_1958 ho
  · exact exists_1959 ho
  · exact exists_1960 ho
private theorem exists_block_1961_1970 (n : ℕ) (hlo : 1961 ≤ n) (hhi : n ≤ 1970) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1961 ho
  · exact exists_1962 ho
  · exact exists_1963 ho
  · exact exists_1964 ho
  · exact exists_1965 ho
  · exact exists_1966 ho
  · exact exists_1967 ho
  · exact exists_1968 ho
  · exact exists_1969 ho
  · exact exists_1970 ho

private theorem exists_of_range (n : ℕ) (hn : 1820 < n) (hN : n ≤ 1970) (ho : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  rcases Nat.lt_or_ge n 1841 with h1841 | h1841
  · exact exists_block_1821_1840 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1841) ho
  rcases Nat.lt_or_ge n 1861 with h1861 | h1861
  · exact exists_block_1841_1860 n h1841 (Nat.lt_succ_iff.mp h1861) ho
  rcases Nat.lt_or_ge n 1881 with h1881 | h1881
  · exact exists_block_1861_1880 n h1861 (Nat.lt_succ_iff.mp h1881) ho
  rcases Nat.lt_or_ge n 1901 with h1901 | h1901
  · exact exists_block_1881_1900 n h1881 (Nat.lt_succ_iff.mp h1901) ho
  rcases Nat.lt_or_ge n 1921 with h1921 | h1921
  · exact exists_block_1901_1920 n h1901 (Nat.lt_succ_iff.mp h1921) ho
  rcases Nat.lt_or_ge n 1941 with h1941 | h1941
  · exact exists_block_1921_1940 n h1921 (Nat.lt_succ_iff.mp h1941) ho
  rcases Nat.lt_or_ge n 1961 with h1961 | h1961
  · exact exists_block_1941_1960 n h1941 (Nat.lt_succ_iff.mp h1961) ho
  exact exists_block_1961_1970 n h1961 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 1820 < n → n ≤ 1970 → n % 2 = 1 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 1970 < n → n % 2 = 1 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn ho
  rcases Nat.lt_or_ge 1970 n with h | h
  · exact h2 n h ho
  · exact h1 n hn h ho

end OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1
