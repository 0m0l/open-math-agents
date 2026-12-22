import OMAReductions.R_oeis_a219923_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 1923 < n ≤ 2073 satisfies the leftover claim of oeis-a219923.R1.H2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (1773 < n ≤ 1923).
  The leftover is every n > 2073.
-/

namespace OMA.R_oeis_a219923_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1924 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1924 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1920, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1925 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1925 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1926 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1926 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1922, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1927 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1927 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1928 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1928 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨108, 1820, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1929 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1929 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1925, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1930 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1930 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1900, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1931 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1931 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨150, 1781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1932 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1932 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨42, 1890, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1933 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1933 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨108, 1825, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1934 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1934 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨60, 1874, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1935 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1935 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1936 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1936 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨42, 1894, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1937 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1937 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1938 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1938 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1934, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1939 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1939 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1940 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1940 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1934, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1941 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1941 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1942 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1942 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨72, 1870, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1943 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1943 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1944 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1944 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1926, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1945 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1945 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1946 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1946 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨42, 1904, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1947 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1947 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1948 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1948 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1930, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1949 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1949 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1950 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1950 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1946, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1951 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1951 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨42, 1909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1952 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1952 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1922, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1953 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1953 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1935, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1954 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1954 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1950, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1955 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1955 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1956 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1956 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1926, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1957 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1957 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1945, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1958 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1958 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨108, 1850, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1959 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1959 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1955, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1960 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1960 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1956, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1961 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1961 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1962 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1962 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1956, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1963 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1963 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1964 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1964 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1958, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1965 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1965 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1966 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1966 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨72, 1894, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1967 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1967 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨60, 1907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1968 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1968 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1950, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1969 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1969 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1970 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1970 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1958, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1971 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1971 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1972 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1972 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1966, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1973 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1973 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1955, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1974 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1974 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1970, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1975 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1975 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1976 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1976 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1964, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1977 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1977 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1965, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1978 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1978 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1948, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1979 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1979 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1980 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1980 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1976, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1981 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1981 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1982 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1982 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨102, 1880, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1983 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1983 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨60, 1923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1984 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1984 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1954, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1985 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1985 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1986 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1986 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1980, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1987 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1987 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1988 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1988 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1970, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1989 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1989 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1985, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1990 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1990 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1991 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1991 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1992 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1992 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1993 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1993 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1994 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1994 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1988, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1995 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1995 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1996 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1996 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1992, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1997 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1997 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1998 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1998 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1968, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1999 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1999 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2000 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2000 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1994, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2001 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2001 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2002 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2002 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨462, 1540, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2003 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2003 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨60, 1943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2004 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2004 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 2000, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2005 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2005 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨42, 1963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2006 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2006 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 2000, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2007 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2007 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1995, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2008 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2008 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 2004, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2009 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2009 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨42, 1967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2010 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2010 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 2004, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2011 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2011 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 2007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2012 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2012 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨180, 1832, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2013 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2013 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 2009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2014 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2014 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 2008, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2015 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2015 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 2009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2016 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2016 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 2012, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2017 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2017 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 2011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2018 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2018 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨60, 1958, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2019 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2019 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨150, 1869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2020 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2020 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 2014, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2021 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2021 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 2015, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2022 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2022 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨60, 1962, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2023 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2023 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨1320, 703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2024 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2024 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨150, 1874, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2025 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2025 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 2019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2026 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2026 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 2014, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2027 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2027 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨42, 1985, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2028 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2028 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 2024, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2029 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2029 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 2017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2030 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2030 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨108, 1922, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2031 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2031 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2032 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2032 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 2020, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2033 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2033 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 2003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2034 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2034 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 2028, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2035 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2035 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 2031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2036 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2036 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 2018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2037 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2037 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 2031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2038 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2038 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 2034, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2039 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2039 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2040 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2040 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 2028, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2041 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2041 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 2035, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2042 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2042 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 2012, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2043 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2043 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 2025, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2044 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2044 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 2026, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2045 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2045 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 2039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2046 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2046 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 2040, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2047 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2047 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 2017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2048 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2048 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 2018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2049 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2049 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 2045, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2050 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2050 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 2046, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2051 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2051 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 2033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2052 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2052 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨30, 2022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2053 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2053 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨150, 1903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2054 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2054 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 2042, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2055 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2055 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 2043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2056 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2056 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 2052, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2057 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2057 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 2045, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2058 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2058 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 2054, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2059 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2059 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨18, 2041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2060 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2060 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨102, 1958, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2061 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2061 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 2049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2062 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2062 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 2050, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2063 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2063 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨150, 1913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2064 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2064 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 2060, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2065 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2065 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 2059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2066 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2066 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 2054, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2067 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2067 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 2061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2068 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2068 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨150, 1918, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2069 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2069 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨12, 2057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2070 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2070 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 2066, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2071 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2071 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 2065, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2072 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2072 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨6, 2066, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2073 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2073 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime :=
  ⟨4, 2069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1924_1943 (n : ℕ) (hlo : 1924 ≤ n) (hhi : n ≤ 1943) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1941
  · exact exists_1942
  · exact exists_1943
private theorem exists_block_1944_1963 (n : ℕ) (hlo : 1944 ≤ n) (hhi : n ≤ 1963) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1961
  · exact exists_1962
  · exact exists_1963
private theorem exists_block_1964_1983 (n : ℕ) (hlo : 1964 ≤ n) (hhi : n ≤ 1983) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1981
  · exact exists_1982
  · exact exists_1983
private theorem exists_block_1984_2003 (n : ℕ) (hlo : 1984 ≤ n) (hhi : n ≤ 2003) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_2001
  · exact exists_2002
  · exact exists_2003
private theorem exists_block_2004_2023 (n : ℕ) (hlo : 2004 ≤ n) (hhi : n ≤ 2023) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_2021
  · exact exists_2022
  · exact exists_2023
private theorem exists_block_2024_2043 (n : ℕ) (hlo : 2024 ≤ n) (hhi : n ≤ 2043) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_2041
  · exact exists_2042
  · exact exists_2043
private theorem exists_block_2044_2063 (n : ℕ) (hlo : 2044 ≤ n) (hhi : n ≤ 2063) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_2044
  · exact exists_2045
  · exact exists_2046
  · exact exists_2047
  · exact exists_2048
  · exact exists_2049
  · exact exists_2050
  · exact exists_2051
  · exact exists_2052
  · exact exists_2053
  · exact exists_2054
  · exact exists_2055
  · exact exists_2056
  · exact exists_2057
  · exact exists_2058
  · exact exists_2059
  · exact exists_2060
  · exact exists_2061
  · exact exists_2062
  · exact exists_2063
private theorem exists_block_2064_2073 (n : ℕ) (hlo : 2064 ≤ n) (hhi : n ≤ 2073) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_2064
  · exact exists_2065
  · exact exists_2066
  · exact exists_2067
  · exact exists_2068
  · exact exists_2069
  · exact exists_2070
  · exact exists_2071
  · exact exists_2072
  · exact exists_2073

private theorem exists_of_range (n : ℕ) (hn : 1923 < n) (hN : n ≤ 2073) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  rcases Nat.lt_or_ge n 1944 with h1944 | h1944
  · exact exists_block_1924_1943 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1944)
  rcases Nat.lt_or_ge n 1964 with h1964 | h1964
  · exact exists_block_1944_1963 n h1944 (Nat.lt_succ_iff.mp h1964)
  rcases Nat.lt_or_ge n 1984 with h1984 | h1984
  · exact exists_block_1964_1983 n h1964 (Nat.lt_succ_iff.mp h1984)
  rcases Nat.lt_or_ge n 2004 with h2004 | h2004
  · exact exists_block_1984_2003 n h1984 (Nat.lt_succ_iff.mp h2004)
  rcases Nat.lt_or_ge n 2024 with h2024 | h2024
  · exact exists_block_2004_2023 n h2004 (Nat.lt_succ_iff.mp h2024)
  rcases Nat.lt_or_ge n 2044 with h2044 | h2044
  · exact exists_block_2024_2043 n h2024 (Nat.lt_succ_iff.mp h2044)
  rcases Nat.lt_or_ge n 2064 with h2064 | h2064
  · exact exists_block_2044_2063 n h2044 (Nat.lt_succ_iff.mp h2064)
  exact exists_block_2064_2073 n h2064 hN

def H1 : Prop :=
  ∀ n : ℕ, 1923 < n → n ≤ 2073 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2073 < n → 623 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a219923_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hl hx0
  rcases Nat.lt_or_ge 2073 n with h | h
  · exact h2 n h hx0
  · exact h1 n hl h

end OMA.R_oeis_a219923_R1_H2_R1_H2_R1_H2_R1
