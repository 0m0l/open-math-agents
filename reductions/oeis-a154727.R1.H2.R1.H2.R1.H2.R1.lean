import OMAReductions.R_oeis_a154727_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 1900 < n ≤ 2050: there are primes p < n < q with p + q = 2n.
  The leftover is every n > 2050.
-/

namespace OMA.R_oeis_a154727_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1901 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1901 ∧ 1901 < q ∧ p + q = 2 * 1901 :=
  ⟨1889, 1913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1902 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1902 ∧ 1902 < q ∧ p + q = 2 * 1902 :=
  ⟨1873, 1931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1903 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1903 ∧ 1903 < q ∧ p + q = 2 * 1903 :=
  ⟨1873, 1933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1904 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1904 ∧ 1904 < q ∧ p + q = 2 * 1904 :=
  ⟨1901, 1907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1905 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1905 ∧ 1905 < q ∧ p + q = 2 * 1905 :=
  ⟨1879, 1931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1906 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1906 ∧ 1906 < q ∧ p + q = 2 * 1906 :=
  ⟨1879, 1933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1907 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1907 ∧ 1907 < q ∧ p + q = 2 * 1907 :=
  ⟨1901, 1913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1908 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1908 ∧ 1908 < q ∧ p + q = 2 * 1908 :=
  ⟨1867, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1909 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1909 ∧ 1909 < q ∧ p + q = 2 * 1909 :=
  ⟨1867, 1951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1910 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1910 ∧ 1910 < q ∧ p + q = 2 * 1910 :=
  ⟨1907, 1913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1911 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1911 ∧ 1911 < q ∧ p + q = 2 * 1911 :=
  ⟨1889, 1933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1912 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1912 ∧ 1912 < q ∧ p + q = 2 * 1912 :=
  ⟨1873, 1951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1913 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1913 ∧ 1913 < q ∧ p + q = 2 * 1913 :=
  ⟨1877, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1914 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1914 ∧ 1914 < q ∧ p + q = 2 * 1914 :=
  ⟨1879, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1915 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1915 ∧ 1915 < q ∧ p + q = 2 * 1915 :=
  ⟨1879, 1951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1916 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1916 ∧ 1916 < q ∧ p + q = 2 * 1916 :=
  ⟨1901, 1931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1917 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1917 ∧ 1917 < q ∧ p + q = 2 * 1917 :=
  ⟨1901, 1933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1918 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1918 ∧ 1918 < q ∧ p + q = 2 * 1918 :=
  ⟨1783, 2053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1919 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1919 ∧ 1919 < q ∧ p + q = 2 * 1919 :=
  ⟨1907, 1931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1920 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1920 ∧ 1920 < q ∧ p + q = 2 * 1920 :=
  ⟨1907, 1933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1921 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1921 ∧ 1921 < q ∧ p + q = 2 * 1921 :=
  ⟨1831, 2011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1922 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1922 ∧ 1922 < q ∧ p + q = 2 * 1922 :=
  ⟨1913, 1931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1923 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1923 ∧ 1923 < q ∧ p + q = 2 * 1923 :=
  ⟨1913, 1933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1924 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1924 ∧ 1924 < q ∧ p + q = 2 * 1924 :=
  ⟨1861, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1925 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1925 ∧ 1925 < q ∧ p + q = 2 * 1925 :=
  ⟨1901, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1926 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1926 ∧ 1926 < q ∧ p + q = 2 * 1926 :=
  ⟨1901, 1951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1927 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1927 ∧ 1927 < q ∧ p + q = 2 * 1927 :=
  ⟨1867, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1928 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1928 ∧ 1928 < q ∧ p + q = 2 * 1928 :=
  ⟨1907, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1929 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1929 ∧ 1929 < q ∧ p + q = 2 * 1929 :=
  ⟨1907, 1951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1930 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1930 ∧ 1930 < q ∧ p + q = 2 * 1930 :=
  ⟨1873, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1931 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1931 ∧ 1931 < q ∧ p + q = 2 * 1931 :=
  ⟨1913, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1932 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1932 ∧ 1932 < q ∧ p + q = 2 * 1932 :=
  ⟨1931, 1933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1933 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1933 ∧ 1933 < q ∧ p + q = 2 * 1933 :=
  ⟨1879, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1934 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1934 ∧ 1934 < q ∧ p + q = 2 * 1934 :=
  ⟨1889, 1979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1935 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1935 ∧ 1935 < q ∧ p + q = 2 * 1935 :=
  ⟨1877, 1993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1936 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1936 ∧ 1936 < q ∧ p + q = 2 * 1936 :=
  ⟨1879, 1993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1937 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1937 ∧ 1937 < q ∧ p + q = 2 * 1937 :=
  ⟨1901, 1973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1938 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1938 ∧ 1938 < q ∧ p + q = 2 * 1938 :=
  ⟨1889, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1939 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1939 ∧ 1939 < q ∧ p + q = 2 * 1939 :=
  ⟨1879, 1999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1940 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1940 ∧ 1940 < q ∧ p + q = 2 * 1940 :=
  ⟨1931, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1941 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1941 ∧ 1941 < q ∧ p + q = 2 * 1941 :=
  ⟨1933, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1942 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1942 ∧ 1942 < q ∧ p + q = 2 * 1942 :=
  ⟨1933, 1951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1943 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1943 ∧ 1943 < q ∧ p + q = 2 * 1943 :=
  ⟨1913, 1973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1944 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1944 ∧ 1944 < q ∧ p + q = 2 * 1944 :=
  ⟨1901, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1945 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1945 ∧ 1945 < q ∧ p + q = 2 * 1945 :=
  ⟨1879, 2011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1946 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1946 ∧ 1946 < q ∧ p + q = 2 * 1946 :=
  ⟨1913, 1979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1947 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1947 ∧ 1947 < q ∧ p + q = 2 * 1947 :=
  ⟨1907, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1948 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1948 ∧ 1948 < q ∧ p + q = 2 * 1948 :=
  ⟨1879, 2017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1949 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1949 ∧ 1949 < q ∧ p + q = 2 * 1949 :=
  ⟨1901, 1997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1950 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1950 ∧ 1950 < q ∧ p + q = 2 * 1950 :=
  ⟨1949, 1951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1951 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1951 ∧ 1951 < q ∧ p + q = 2 * 1951 :=
  ⟨1873, 2029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1952 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1952 ∧ 1952 < q ∧ p + q = 2 * 1952 :=
  ⟨1931, 1973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1953 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1953 ∧ 1953 < q ∧ p + q = 2 * 1953 :=
  ⟨1933, 1973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1954 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1954 ∧ 1954 < q ∧ p + q = 2 * 1954 :=
  ⟨1879, 2029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1955 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1955 ∧ 1955 < q ∧ p + q = 2 * 1955 :=
  ⟨1931, 1979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1956 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1956 ∧ 1956 < q ∧ p + q = 2 * 1956 :=
  ⟨1933, 1979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1957 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1957 ∧ 1957 < q ∧ p + q = 2 * 1957 :=
  ⟨1861, 2053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1958 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1958 ∧ 1958 < q ∧ p + q = 2 * 1958 :=
  ⟨1913, 2003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1959 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1959 ∧ 1959 < q ∧ p + q = 2 * 1959 :=
  ⟨1931, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1960 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1960 ∧ 1960 < q ∧ p + q = 2 * 1960 :=
  ⟨1933, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1961 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1961 ∧ 1961 < q ∧ p + q = 2 * 1961 :=
  ⟨1949, 1973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1962 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1962 ∧ 1962 < q ∧ p + q = 2 * 1962 :=
  ⟨1951, 1973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1963 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1963 ∧ 1963 < q ∧ p + q = 2 * 1963 :=
  ⟨1933, 1993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1964 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1964 ∧ 1964 < q ∧ p + q = 2 * 1964 :=
  ⟨1949, 1979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1965 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1965 ∧ 1965 < q ∧ p + q = 2 * 1965 :=
  ⟨1951, 1979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1966 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1966 ∧ 1966 < q ∧ p + q = 2 * 1966 :=
  ⟨1933, 1999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1967 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1967 ∧ 1967 < q ∧ p + q = 2 * 1967 :=
  ⟨1931, 2003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1968 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1968 ∧ 1968 < q ∧ p + q = 2 * 1968 :=
  ⟨1949, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1969 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1969 ∧ 1969 < q ∧ p + q = 2 * 1969 :=
  ⟨1951, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1970 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1970 ∧ 1970 < q ∧ p + q = 2 * 1970 :=
  ⟨1913, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1971 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1971 ∧ 1971 < q ∧ p + q = 2 * 1971 :=
  ⟨1949, 1993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1972 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1972 ∧ 1972 < q ∧ p + q = 2 * 1972 :=
  ⟨1951, 1993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1973 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1973 ∧ 1973 < q ∧ p + q = 2 * 1973 :=
  ⟨1949, 1997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1974 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1974 ∧ 1974 < q ∧ p + q = 2 * 1974 :=
  ⟨1951, 1997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1975 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1975 ∧ 1975 < q ∧ p + q = 2 * 1975 :=
  ⟨1951, 1999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1976 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1976 ∧ 1976 < q ∧ p + q = 2 * 1976 :=
  ⟨1973, 1979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1977 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1977 ∧ 1977 < q ∧ p + q = 2 * 1977 :=
  ⟨1951, 2003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1978 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1978 ∧ 1978 < q ∧ p + q = 2 * 1978 :=
  ⟨1873, 2083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1979 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1979 ∧ 1979 < q ∧ p + q = 2 * 1979 :=
  ⟨1931, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1980 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1980 ∧ 1980 < q ∧ p + q = 2 * 1980 :=
  ⟨1973, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1981 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1981 ∧ 1981 < q ∧ p + q = 2 * 1981 :=
  ⟨1951, 2011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1982 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1982 ∧ 1982 < q ∧ p + q = 2 * 1982 :=
  ⟨1901, 2063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1983 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1983 ∧ 1983 < q ∧ p + q = 2 * 1983 :=
  ⟨1979, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1984 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1984 ∧ 1984 < q ∧ p + q = 2 * 1984 :=
  ⟨1951, 2017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1985 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1985 ∧ 1985 < q ∧ p + q = 2 * 1985 :=
  ⟨1973, 1997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1986 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1986 ∧ 1986 < q ∧ p + q = 2 * 1986 :=
  ⟨1979, 1993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1987 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1987 ∧ 1987 < q ∧ p + q = 2 * 1987 :=
  ⟨1861, 2113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1988 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1988 ∧ 1988 < q ∧ p + q = 2 * 1988 :=
  ⟨1979, 1997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1989 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1989 ∧ 1989 < q ∧ p + q = 2 * 1989 :=
  ⟨1979, 1999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1990 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1990 ∧ 1990 < q ∧ p + q = 2 * 1990 :=
  ⟨1987, 1993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1991 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1991 ∧ 1991 < q ∧ p + q = 2 * 1991 :=
  ⟨1979, 2003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1992 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1992 ∧ 1992 < q ∧ p + q = 2 * 1992 :=
  ⟨1987, 1997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1993 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1993 ∧ 1993 < q ∧ p + q = 2 * 1993 :=
  ⟨1987, 1999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1994 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1994 ∧ 1994 < q ∧ p + q = 2 * 1994 :=
  ⟨1949, 2039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1995 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1995 ∧ 1995 < q ∧ p + q = 2 * 1995 :=
  ⟨1993, 1997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1996 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1996 ∧ 1996 < q ∧ p + q = 2 * 1996 :=
  ⟨1993, 1999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1997 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1997 ∧ 1997 < q ∧ p + q = 2 * 1997 :=
  ⟨1931, 2063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1998 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1998 ∧ 1998 < q ∧ p + q = 2 * 1998 :=
  ⟨1997, 1999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1999 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1999 ∧ 1999 < q ∧ p + q = 2 * 1999 :=
  ⟨1987, 2011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2000 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2000 ∧ 2000 < q ∧ p + q = 2 * 2000 :=
  ⟨1997, 2003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2001 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2001 ∧ 2001 < q ∧ p + q = 2 * 2001 :=
  ⟨1999, 2003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2002 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2002 ∧ 2002 < q ∧ p + q = 2 * 2002 :=
  ⟨1993, 2011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2003 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2003 ∧ 2003 < q ∧ p + q = 2 * 2003 :=
  ⟨1979, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2004 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2004 ∧ 2004 < q ∧ p + q = 2 * 2004 :=
  ⟨1997, 2011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2005 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2005 ∧ 2005 < q ∧ p + q = 2 * 2005 :=
  ⟨1999, 2011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2006 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2006 ∧ 2006 < q ∧ p + q = 2 * 2006 :=
  ⟨1973, 2039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2007 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2007 ∧ 2007 < q ∧ p + q = 2 * 2007 :=
  ⟨2003, 2011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2008 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2008 ∧ 2008 < q ∧ p + q = 2 * 2008 :=
  ⟨1999, 2017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2009 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2009 ∧ 2009 < q ∧ p + q = 2 * 2009 :=
  ⟨1979, 2039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2010 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2010 ∧ 2010 < q ∧ p + q = 2 * 2010 :=
  ⟨2003, 2017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2011 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2011 ∧ 2011 < q ∧ p + q = 2 * 2011 :=
  ⟨1993, 2029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2012 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2012 ∧ 2012 < q ∧ p + q = 2 * 2012 :=
  ⟨1997, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2013 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2013 ∧ 2013 < q ∧ p + q = 2 * 2013 :=
  ⟨1999, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2014 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2014 ∧ 2014 < q ∧ p + q = 2 * 2014 :=
  ⟨2011, 2017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2015 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2015 ∧ 2015 < q ∧ p + q = 2 * 2015 :=
  ⟨2003, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2016 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2016 ∧ 2016 < q ∧ p + q = 2 * 2016 :=
  ⟨2003, 2029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2017 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2017 ∧ 2017 < q ∧ p + q = 2 * 2017 :=
  ⟨1951, 2083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2018 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2018 ∧ 2018 < q ∧ p + q = 2 * 2018 :=
  ⟨1997, 2039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2019 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2019 ∧ 2019 < q ∧ p + q = 2 * 2019 :=
  ⟨2011, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2020 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2020 ∧ 2020 < q ∧ p + q = 2 * 2020 :=
  ⟨2011, 2029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2021 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2021 ∧ 2021 < q ∧ p + q = 2 * 2021 :=
  ⟨2003, 2039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2022 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2022 ∧ 2022 < q ∧ p + q = 2 * 2022 :=
  ⟨2017, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2023 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2023 ∧ 2023 < q ∧ p + q = 2 * 2023 :=
  ⟨2017, 2029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2024 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2024 ∧ 2024 < q ∧ p + q = 2 * 2024 :=
  ⟨1979, 2069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2025 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2025 ∧ 2025 < q ∧ p + q = 2 * 2025 :=
  ⟨2011, 2039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2026 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2026 ∧ 2026 < q ∧ p + q = 2 * 2026 :=
  ⟨1999, 2053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2027 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2027 ∧ 2027 < q ∧ p + q = 2 * 2027 :=
  ⟨1973, 2081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2028 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2028 ∧ 2028 < q ∧ p + q = 2 * 2028 :=
  ⟨2027, 2029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2029 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2029 ∧ 2029 < q ∧ p + q = 2 * 2029 :=
  ⟨1879, 2179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2030 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2030 ∧ 2030 < q ∧ p + q = 2 * 2030 :=
  ⟨1997, 2063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2031 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2031 ∧ 2031 < q ∧ p + q = 2 * 2031 :=
  ⟨1999, 2063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2032 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2032 ∧ 2032 < q ∧ p + q = 2 * 2032 :=
  ⟨2011, 2053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2033 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2033 ∧ 2033 < q ∧ p + q = 2 * 2033 :=
  ⟨2027, 2039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2034 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2034 ∧ 2034 < q ∧ p + q = 2 * 2034 :=
  ⟨2029, 2039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2035 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2035 ∧ 2035 < q ∧ p + q = 2 * 2035 :=
  ⟨2017, 2053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2036 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2036 ∧ 2036 < q ∧ p + q = 2 * 2036 :=
  ⟨2003, 2069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2037 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2037 ∧ 2037 < q ∧ p + q = 2 * 2037 :=
  ⟨2011, 2063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2038 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2038 ∧ 2038 < q ∧ p + q = 2 * 2038 :=
  ⟨1993, 2083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2039 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2039 ∧ 2039 < q ∧ p + q = 2 * 2039 :=
  ⟨1997, 2081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2040 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2040 ∧ 2040 < q ∧ p + q = 2 * 2040 :=
  ⟨2027, 2053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2041 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2041 ∧ 2041 < q ∧ p + q = 2 * 2041 :=
  ⟨2029, 2053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2042 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2042 ∧ 2042 < q ∧ p + q = 2 * 2042 :=
  ⟨2003, 2081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2043 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2043 ∧ 2043 < q ∧ p + q = 2 * 2043 :=
  ⟨2017, 2069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2044 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2044 ∧ 2044 < q ∧ p + q = 2 * 2044 :=
  ⟨1999, 2089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2045 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2045 ∧ 2045 < q ∧ p + q = 2 * 2045 :=
  ⟨2027, 2063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2046 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2046 ∧ 2046 < q ∧ p + q = 2 * 2046 :=
  ⟨2039, 2053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2047 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2047 ∧ 2047 < q ∧ p + q = 2 * 2047 :=
  ⟨2011, 2083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2048 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2048 ∧ 2048 < q ∧ p + q = 2 * 2048 :=
  ⟨2027, 2069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2049 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2049 ∧ 2049 < q ∧ p + q = 2 * 2049 :=
  ⟨2029, 2069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2050 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2050 ∧ 2050 < q ∧ p + q = 2 * 2050 :=
  ⟨2017, 2083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1901_1920 (n : ℕ) (hlo : 1901 ≤ n) (hhi : n ≤ 1920) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1901
  · exact exists_1902
  · exact exists_1903
  · exact exists_1904
  · exact exists_1905
  · exact exists_1906
  · exact exists_1907
  · exact exists_1908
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
private theorem exists_block_1921_1940 (n : ℕ) (hlo : 1921 ≤ n) (hhi : n ≤ 1940) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1921
  · exact exists_1922
  · exact exists_1923
  · exact exists_1924
  · exact exists_1925
  · exact exists_1926
  · exact exists_1927
  · exact exists_1928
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
private theorem exists_block_1941_1960 (n : ℕ) (hlo : 1941 ≤ n) (hhi : n ≤ 1960) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1941
  · exact exists_1942
  · exact exists_1943
  · exact exists_1944
  · exact exists_1945
  · exact exists_1946
  · exact exists_1947
  · exact exists_1948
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
private theorem exists_block_1961_1980 (n : ℕ) (hlo : 1961 ≤ n) (hhi : n ≤ 1980) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1961
  · exact exists_1962
  · exact exists_1963
  · exact exists_1964
  · exact exists_1965
  · exact exists_1966
  · exact exists_1967
  · exact exists_1968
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
private theorem exists_block_1981_2000 (n : ℕ) (hlo : 1981 ≤ n) (hhi : n ≤ 2000) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1981
  · exact exists_1982
  · exact exists_1983
  · exact exists_1984
  · exact exists_1985
  · exact exists_1986
  · exact exists_1987
  · exact exists_1988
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
  · exact exists_1999
  · exact exists_2000
private theorem exists_block_2001_2020 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 2020) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_2001
  · exact exists_2002
  · exact exists_2003
  · exact exists_2004
  · exact exists_2005
  · exact exists_2006
  · exact exists_2007
  · exact exists_2008
  · exact exists_2009
  · exact exists_2010
  · exact exists_2011
  · exact exists_2012
  · exact exists_2013
  · exact exists_2014
  · exact exists_2015
  · exact exists_2016
  · exact exists_2017
  · exact exists_2018
  · exact exists_2019
  · exact exists_2020
private theorem exists_block_2021_2040 (n : ℕ) (hlo : 2021 ≤ n) (hhi : n ≤ 2040) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_2021
  · exact exists_2022
  · exact exists_2023
  · exact exists_2024
  · exact exists_2025
  · exact exists_2026
  · exact exists_2027
  · exact exists_2028
  · exact exists_2029
  · exact exists_2030
  · exact exists_2031
  · exact exists_2032
  · exact exists_2033
  · exact exists_2034
  · exact exists_2035
  · exact exists_2036
  · exact exists_2037
  · exact exists_2038
  · exact exists_2039
  · exact exists_2040
private theorem exists_block_2041_2050 (n : ℕ) (hlo : 2041 ≤ n) (hhi : n ≤ 2050) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_2041
  · exact exists_2042
  · exact exists_2043
  · exact exists_2044
  · exact exists_2045
  · exact exists_2046
  · exact exists_2047
  · exact exists_2048
  · exact exists_2049
  · exact exists_2050

private theorem exists_of_range (n : ℕ) (hn : 1900 < n) (hN : n ≤ 2050) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  rcases Nat.lt_or_ge n 1921 with h1921 | h1921
  · exact exists_block_1901_1920 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1921)
  rcases Nat.lt_or_ge n 1941 with h1941 | h1941
  · exact exists_block_1921_1940 n h1921 (Nat.lt_succ_iff.mp h1941)
  rcases Nat.lt_or_ge n 1961 with h1961 | h1961
  · exact exists_block_1941_1960 n h1941 (Nat.lt_succ_iff.mp h1961)
  rcases Nat.lt_or_ge n 1981 with h1981 | h1981
  · exact exists_block_1961_1980 n h1961 (Nat.lt_succ_iff.mp h1981)
  rcases Nat.lt_or_ge n 2001 with h2001 | h2001
  · exact exists_block_1981_2000 n h1981 (Nat.lt_succ_iff.mp h2001)
  rcases Nat.lt_or_ge n 2021 with h2021 | h2021
  · exact exists_block_2001_2020 n h2001 (Nat.lt_succ_iff.mp h2021)
  rcases Nat.lt_or_ge n 2041 with h2041 | h2041
  · exact exists_block_2021_2040 n h2021 (Nat.lt_succ_iff.mp h2041)
  exact exists_block_2041_2050 n h2041 hN

def H1 : Prop :=
  ∀ n : ℕ, 1900 < n → n ≤ 2050 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 2050 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a154727_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 2050 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a154727_R1_H2_R1_H2_R1_H2_R1
