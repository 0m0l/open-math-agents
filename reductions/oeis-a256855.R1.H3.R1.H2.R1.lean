import OMAReductions.R_oeis_a256855_R1_H3_R1
import Mathlib

/-
  Every n with 2000 < n ≤ 2150 is x(3x+1)/2 + 3y(3y+1)/2 + z(3z+1)/2 with x, y ≥ 0 and z an integer.
  The leftover is every n > 2150.
-/

namespace OMA.R_oeis_a256855_R1_H3_R1_H2_R1

private theorem exists_2001 : ∃ x y : ℕ, ∃ z : ℤ, (2001 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 12, -30, by norm_num⟩
private theorem exists_2002 : ∃ x y : ℕ, ∃ z : ℤ, (2002 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 9, -33, by norm_num⟩
private theorem exists_2003 : ∃ x y : ℕ, ∃ z : ℤ, (2003 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 12, -30, by norm_num⟩
private theorem exists_2004 : ∃ x y : ℕ, ∃ z : ℤ, (2004 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 4, -36, by norm_num⟩
private theorem exists_2005 : ∃ x y : ℕ, ∃ z : ℤ, (2005 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 17, 21, by norm_num⟩
private theorem exists_2006 : ∃ x y : ℕ, ∃ z : ℤ, (2006 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 20, -11, by norm_num⟩
private theorem exists_2007 : ∃ x y : ℕ, ∃ z : ℤ, (2007 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 3, 36, by norm_num⟩
private theorem exists_2008 : ∃ x y : ℕ, ∃ z : ℤ, (2008 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 20, -11, by norm_num⟩
private theorem exists_2009 : ∃ x y : ℕ, ∃ z : ℤ, (2009 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 3, 36, by norm_num⟩
private theorem exists_2010 : ∃ x y : ℕ, ∃ z : ℤ, (2010 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 14, 27, by norm_num⟩
private theorem exists_2011 : ∃ x y : ℕ, ∃ z : ℤ, (2011 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 4, -36, by norm_num⟩
private theorem exists_2012 : ∃ x y : ℕ, ∃ z : ℤ, (2012 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 14, 27, by norm_num⟩
private theorem exists_2013 : ∃ x y : ℕ, ∃ z : ℤ, (2013 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 20, -11, by norm_num⟩
private theorem exists_2014 : ∃ x y : ℕ, ∃ z : ℤ, (2014 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 3, 36, by norm_num⟩
private theorem exists_2015 : ∃ x y : ℕ, ∃ z : ℤ, (2015 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨5, 5, 35, by norm_num⟩
private theorem exists_2016 : ∃ x y : ℕ, ∃ z : ℤ, (2016 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 21, 0, by norm_num⟩
private theorem exists_2017 : ∃ x y : ℕ, ∃ z : ℤ, (2017 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 8, -34, by norm_num⟩
private theorem exists_2018 : ∃ x y : ℕ, ∃ z : ℤ, (2018 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 11, 31, by norm_num⟩
private theorem exists_2019 : ∃ x y : ℕ, ∃ z : ℤ, (2019 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 8, -34, by norm_num⟩
private theorem exists_2020 : ∃ x y : ℕ, ∃ z : ℤ, (2020 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 11, 31, by norm_num⟩
private theorem exists_2021 : ∃ x y : ℕ, ∃ z : ℤ, (2021 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 21, -2, by norm_num⟩
private theorem exists_2022 : ∃ x y : ℕ, ∃ z : ℤ, (2022 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 3, 36, by norm_num⟩
private theorem exists_2023 : ∃ x y : ℕ, ∃ z : ℤ, (2023 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 21, 2, by norm_num⟩
private theorem exists_2024 : ∃ x y : ℕ, ∃ z : ℤ, (2024 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 8, -34, by norm_num⟩
private theorem exists_2025 : ∃ x y : ℕ, ∃ z : ℤ, (2025 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 21, 2, by norm_num⟩
private theorem exists_2026 : ∃ x y : ℕ, ∃ z : ℤ, (2026 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 6, 35, by norm_num⟩
private theorem exists_2027 : ∃ x y : ℕ, ∃ z : ℤ, (2027 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 13, -29, by norm_num⟩
private theorem exists_2028 : ∃ x y : ℕ, ∃ z : ℤ, (2028 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 9, 33, by norm_num⟩
private theorem exists_2029 : ∃ x y : ℕ, ∃ z : ℤ, (2029 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 19, -16, by norm_num⟩
private theorem exists_2030 : ∃ x y : ℕ, ∃ z : ℤ, (2030 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 9, 33, by norm_num⟩
private theorem exists_2031 : ∃ x y : ℕ, ∃ z : ℤ, (2031 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 12, 30, by norm_num⟩
private theorem exists_2032 : ∃ x y : ℕ, ∃ z : ℤ, (2032 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 8, -34, by norm_num⟩
private theorem exists_2033 : ∃ x y : ℕ, ∃ z : ℤ, (2033 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 12, 30, by norm_num⟩
private theorem exists_2034 : ∃ x y : ℕ, ∃ z : ℤ, (2034 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 13, -29, by norm_num⟩
private theorem exists_2035 : ∃ x y : ℕ, ∃ z : ℤ, (2035 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 0, -37, by norm_num⟩
private theorem exists_2036 : ∃ x y : ℕ, ∃ z : ℤ, (2036 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 15, -26, by norm_num⟩
private theorem exists_2037 : ∃ x y : ℕ, ∃ z : ℤ, (2037 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 0, -37, by norm_num⟩
private theorem exists_2038 : ∃ x y : ℕ, ∃ z : ℤ, (2038 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 21, -4, by norm_num⟩
private theorem exists_2039 : ∃ x y : ℕ, ∃ z : ℤ, (2039 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨6, 7, 34, by norm_num⟩
private theorem exists_2040 : ∃ x y : ℕ, ∃ z : ℤ, (2040 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 4, 36, by norm_num⟩
private theorem exists_2041 : ∃ x y : ℕ, ∃ z : ℤ, (2041 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 1, -37, by norm_num⟩
private theorem exists_2042 : ∃ x y : ℕ, ∃ z : ℤ, (2042 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 21, 4, by norm_num⟩
private theorem exists_2043 : ∃ x y : ℕ, ∃ z : ℤ, (2043 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 1, -37, by norm_num⟩
private theorem exists_2044 : ∃ x y : ℕ, ∃ z : ℤ, (2044 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 21, 4, by norm_num⟩
private theorem exists_2045 : ∃ x y : ℕ, ∃ z : ℤ, (2045 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 19, 16, by norm_num⟩
private theorem exists_2046 : ∃ x y : ℕ, ∃ z : ℤ, (2046 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 5, -36, by norm_num⟩
private theorem exists_2047 : ∃ x y : ℕ, ∃ z : ℤ, (2047 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 19, 16, by norm_num⟩
private theorem exists_2048 : ∃ x y : ℕ, ∃ z : ℤ, (2048 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 5, -36, by norm_num⟩
private theorem exists_2049 : ∃ x y : ℕ, ∃ z : ℤ, (2049 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 21, 4, by norm_num⟩
private theorem exists_2050 : ∃ x y : ℕ, ∃ z : ℤ, (2050 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 0, -37, by norm_num⟩
private theorem exists_2051 : ∃ x y : ℕ, ∃ z : ℤ, (2051 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 7, -35, by norm_num⟩
private theorem exists_2052 : ∃ x y : ℕ, ∃ z : ℤ, (2052 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 16, 24, by norm_num⟩
private theorem exists_2053 : ∃ x y : ℕ, ∃ z : ℤ, (2053 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 7, -35, by norm_num⟩
private theorem exists_2054 : ∃ x y : ℕ, ∃ z : ℤ, (2054 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 16, 24, by norm_num⟩
private theorem exists_2055 : ∃ x y : ℕ, ∃ z : ℤ, (2055 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 4, 36, by norm_num⟩
private theorem exists_2056 : ∃ x y : ℕ, ∃ z : ℤ, (2056 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 2, -37, by norm_num⟩
private theorem exists_2057 : ∃ x y : ℕ, ∃ z : ℤ, (2057 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 21, 4, by norm_num⟩
private theorem exists_2058 : ∃ x y : ℕ, ∃ z : ℤ, (2058 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 2, -37, by norm_num⟩
private theorem exists_2059 : ∃ x y : ℕ, ∃ z : ℤ, (2059 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 16, 24, by norm_num⟩
private theorem exists_2060 : ∃ x y : ℕ, ∃ z : ℤ, (2060 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 19, 16, by norm_num⟩
private theorem exists_2061 : ∃ x y : ℕ, ∃ z : ℤ, (2061 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 5, -36, by norm_num⟩
private theorem exists_2062 : ∃ x y : ℕ, ∃ z : ℤ, (2062 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 15, 26, by norm_num⟩
private theorem exists_2063 : ∃ x y : ℕ, ∃ z : ℤ, (2063 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 17, 22, by norm_num⟩
private theorem exists_2064 : ∃ x y : ℕ, ∃ z : ℤ, (2064 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 15, 26, by norm_num⟩
private theorem exists_2065 : ∃ x y : ℕ, ∃ z : ℤ, (2065 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 14, -28, by norm_num⟩
private theorem exists_2066 : ∃ x y : ℕ, ∃ z : ℤ, (2066 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 7, -35, by norm_num⟩
private theorem exists_2067 : ∃ x y : ℕ, ∃ z : ℤ, (2067 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 21, -6, by norm_num⟩
private theorem exists_2068 : ∃ x y : ℕ, ∃ z : ℤ, (2068 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨4, 21, 4, by norm_num⟩
private theorem exists_2069 : ∃ x y : ℕ, ∃ z : ℤ, (2069 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 21, -6, by norm_num⟩
private theorem exists_2070 : ∃ x y : ℕ, ∃ z : ℤ, (2070 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 17, 22, by norm_num⟩
private theorem exists_2071 : ∃ x y : ℕ, ∃ z : ℤ, (2071 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 2, -37, by norm_num⟩
private theorem exists_2072 : ∃ x y : ℕ, ∃ z : ℤ, (2072 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 0, 37, by norm_num⟩
private theorem exists_2073 : ∃ x y : ℕ, ∃ z : ℤ, (2073 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 21, 6, by norm_num⟩
private theorem exists_2074 : ∃ x y : ℕ, ∃ z : ℤ, (2074 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 0, 37, by norm_num⟩
private theorem exists_2075 : ∃ x y : ℕ, ∃ z : ℤ, (2075 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 18, -20, by norm_num⟩
private theorem exists_2076 : ∃ x y : ℕ, ∃ z : ℤ, (2076 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨5, 15, -26, by norm_num⟩
private theorem exists_2077 : ∃ x y : ℕ, ∃ z : ℤ, (2077 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 20, -13, by norm_num⟩
private theorem exists_2078 : ∃ x y : ℕ, ∃ z : ℤ, (2078 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 1, 37, by norm_num⟩
private theorem exists_2079 : ∃ x y : ℕ, ∃ z : ℤ, (2079 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 20, -13, by norm_num⟩
private theorem exists_2080 : ∃ x y : ℕ, ∃ z : ℤ, (2080 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 3, -37, by norm_num⟩
private theorem exists_2081 : ∃ x y : ℕ, ∃ z : ℤ, (2081 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 11, -32, by norm_num⟩
private theorem exists_2082 : ∃ x y : ℕ, ∃ z : ℤ, (2082 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 5, 36, by norm_num⟩
private theorem exists_2083 : ∃ x y : ℕ, ∃ z : ℤ, (2083 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 11, -32, by norm_num⟩
private theorem exists_2084 : ∃ x y : ℕ, ∃ z : ℤ, (2084 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 5, 36, by norm_num⟩
private theorem exists_2085 : ∃ x y : ℕ, ∃ z : ℤ, (2085 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 1, 37, by norm_num⟩
private theorem exists_2086 : ∃ x y : ℕ, ∃ z : ℤ, (2086 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 7, 35, by norm_num⟩
private theorem exists_2087 : ∃ x y : ℕ, ∃ z : ℤ, (2087 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 3, -37, by norm_num⟩
private theorem exists_2088 : ∃ x y : ℕ, ∃ z : ℤ, (2088 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 7, 35, by norm_num⟩
private theorem exists_2089 : ∃ x y : ℕ, ∃ z : ℤ, (2089 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 5, 36, by norm_num⟩
private theorem exists_2090 : ∃ x y : ℕ, ∃ z : ℤ, (2090 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 20, 13, by norm_num⟩
private theorem exists_2091 : ∃ x y : ℕ, ∃ z : ℤ, (2091 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨4, 14, -28, by norm_num⟩
private theorem exists_2092 : ∃ x y : ℕ, ∃ z : ℤ, (2092 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 12, -31, by norm_num⟩
private theorem exists_2093 : ∃ x y : ℕ, ∃ z : ℤ, (2093 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 2, 37, by norm_num⟩
private theorem exists_2094 : ∃ x y : ℕ, ∃ z : ℤ, (2094 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 12, -31, by norm_num⟩
private theorem exists_2095 : ∃ x y : ℕ, ∃ z : ℤ, (2095 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 9, -34, by norm_num⟩
private theorem exists_2096 : ∃ x y : ℕ, ∃ z : ℤ, (2096 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 11, -32, by norm_num⟩
private theorem exists_2097 : ∃ x y : ℕ, ∃ z : ℤ, (2097 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 6, -36, by norm_num⟩
private theorem exists_2098 : ∃ x y : ℕ, ∃ z : ℤ, (2098 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨4, 0, 37, by norm_num⟩
private theorem exists_2099 : ∃ x y : ℕ, ∃ z : ℤ, (2099 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 6, -36, by norm_num⟩
private theorem exists_2100 : ∃ x y : ℕ, ∃ z : ℤ, (2100 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 2, 37, by norm_num⟩
private theorem exists_2101 : ∃ x y : ℕ, ∃ z : ℤ, (2101 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 16, -25, by norm_num⟩
private theorem exists_2102 : ∃ x y : ℕ, ∃ z : ℤ, (2102 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 9, -34, by norm_num⟩
private theorem exists_2103 : ∃ x y : ℕ, ∃ z : ℤ, (2103 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 16, -25, by norm_num⟩
private theorem exists_2104 : ∃ x y : ℕ, ∃ z : ℤ, (2104 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 6, -36, by norm_num⟩
private theorem exists_2105 : ∃ x y : ℕ, ∃ z : ℤ, (2105 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 20, 13, by norm_num⟩
private theorem exists_2106 : ∃ x y : ℕ, ∃ z : ℤ, (2106 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨4, 3, -37, by norm_num⟩
private theorem exists_2107 : ∃ x y : ℕ, ∃ z : ℤ, (2107 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 12, -31, by norm_num⟩
private theorem exists_2108 : ∃ x y : ℕ, ∃ z : ℤ, (2108 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 17, -23, by norm_num⟩
private theorem exists_2109 : ∃ x y : ℕ, ∃ z : ℤ, (2109 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨6, 16, 24, by norm_num⟩
private theorem exists_2110 : ∃ x y : ℕ, ∃ z : ℤ, (2110 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 17, -23, by norm_num⟩
private theorem exists_2111 : ∃ x y : ℕ, ∃ z : ℤ, (2111 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨9, 10, -32, by norm_num⟩
private theorem exists_2112 : ∃ x y : ℕ, ∃ z : ℤ, (2112 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 6, -36, by norm_num⟩
private theorem exists_2113 : ∃ x y : ℕ, ∃ z : ℤ, (2113 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 4, -37, by norm_num⟩
private theorem exists_2114 : ∃ x y : ℕ, ∃ z : ℤ, (2114 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨11, 18, 17, by norm_num⟩
private theorem exists_2115 : ∃ x y : ℕ, ∃ z : ℤ, (2115 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 10, 33, by norm_num⟩
private theorem exists_2116 : ∃ x y : ℕ, ∃ z : ℤ, (2116 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 21, 8, by norm_num⟩
private theorem exists_2117 : ∃ x y : ℕ, ∃ z : ℤ, (2117 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 3, 37, by norm_num⟩
private theorem exists_2118 : ∃ x y : ℕ, ∃ z : ℤ, (2118 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 21, 8, by norm_num⟩
private theorem exists_2119 : ∃ x y : ℕ, ∃ z : ℤ, (2119 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 3, 37, by norm_num⟩
private theorem exists_2120 : ∃ x y : ℕ, ∃ z : ℤ, (2120 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 8, -35, by norm_num⟩
private theorem exists_2121 : ∃ x y : ℕ, ∃ z : ℤ, (2121 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨4, 9, -34, by norm_num⟩
private theorem exists_2122 : ∃ x y : ℕ, ∃ z : ℤ, (2122 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 8, -35, by norm_num⟩
private theorem exists_2123 : ∃ x y : ℕ, ∃ z : ℤ, (2123 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 12, 31, by norm_num⟩
private theorem exists_2124 : ∃ x y : ℕ, ∃ z : ℤ, (2124 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 3, 37, by norm_num⟩
private theorem exists_2125 : ∃ x y : ℕ, ∃ z : ℤ, (2125 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 12, 31, by norm_num⟩
private theorem exists_2126 : ∃ x y : ℕ, ∃ z : ℤ, (2126 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 16, 25, by norm_num⟩
private theorem exists_2127 : ∃ x y : ℕ, ∃ z : ℤ, (2127 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 8, -35, by norm_num⟩
private theorem exists_2128 : ∃ x y : ℕ, ∃ z : ℤ, (2128 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 16, 25, by norm_num⟩
private theorem exists_2129 : ∃ x y : ℕ, ∃ z : ℤ, (2129 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 9, 34, by norm_num⟩
private theorem exists_2130 : ∃ x y : ℕ, ∃ z : ℤ, (2130 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 19, -18, by norm_num⟩
private theorem exists_2131 : ∃ x y : ℕ, ∃ z : ℤ, (2131 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 17, 23, by norm_num⟩
private theorem exists_2132 : ∃ x y : ℕ, ∃ z : ℤ, (2132 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 19, -18, by norm_num⟩
private theorem exists_2133 : ∃ x y : ℕ, ∃ z : ℤ, (2133 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 6, 36, by norm_num⟩
private theorem exists_2134 : ∃ x y : ℕ, ∃ z : ℤ, (2134 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨4, 17, -23, by norm_num⟩
private theorem exists_2135 : ∃ x y : ℕ, ∃ z : ℤ, (2135 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 6, 36, by norm_num⟩
private theorem exists_2136 : ∃ x y : ℕ, ∃ z : ℤ, (2136 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 18, -21, by norm_num⟩
private theorem exists_2137 : ∃ x y : ℕ, ∃ z : ℤ, (2137 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 19, -18, by norm_num⟩
private theorem exists_2138 : ∃ x y : ℕ, ∃ z : ℤ, (2138 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 18, -21, by norm_num⟩
private theorem exists_2139 : ∃ x y : ℕ, ∃ z : ℤ, (2139 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨4, 4, -37, by norm_num⟩
private theorem exists_2140 : ∃ x y : ℕ, ∃ z : ℤ, (2140 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 6, 36, by norm_num⟩
private theorem exists_2141 : ∃ x y : ℕ, ∃ z : ℤ, (2141 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 16, 25, by norm_num⟩
private theorem exists_2142 : ∃ x y : ℕ, ∃ z : ℤ, (2142 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 15, 27, by norm_num⟩
private theorem exists_2143 : ∃ x y : ℕ, ∃ z : ℤ, (2143 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 18, -21, by norm_num⟩
private theorem exists_2144 : ∃ x y : ℕ, ∃ z : ℤ, (2144 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 15, 27, by norm_num⟩
private theorem exists_2145 : ∃ x y : ℕ, ∃ z : ℤ, (2145 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 13, 30, by norm_num⟩
private theorem exists_2146 : ∃ x y : ℕ, ∃ z : ℤ, (2146 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 17, 23, by norm_num⟩
private theorem exists_2147 : ∃ x y : ℕ, ∃ z : ℤ, (2147 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 0, -38, by norm_num⟩
private theorem exists_2148 : ∃ x y : ℕ, ∃ z : ℤ, (2148 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 19, 18, by norm_num⟩
private theorem exists_2149 : ∃ x y : ℕ, ∃ z : ℤ, (2149 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 0, -38, by norm_num⟩
private theorem exists_2150 : ∃ x y : ℕ, ∃ z : ℤ, (2150 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 4, 37, by norm_num⟩
private theorem exists_block_2001_2020 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 2020) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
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
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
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
private theorem exists_block_2041_2060 (n : ℕ) (hlo : 2041 ≤ n) (hhi : n ≤ 2060) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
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
private theorem exists_block_2061_2080 (n : ℕ) (hlo : 2061 ≤ n) (hhi : n ≤ 2080) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact exists_2061
  · exact exists_2062
  · exact exists_2063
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
  · exact exists_2074
  · exact exists_2075
  · exact exists_2076
  · exact exists_2077
  · exact exists_2078
  · exact exists_2079
  · exact exists_2080
private theorem exists_block_2081_2100 (n : ℕ) (hlo : 2081 ≤ n) (hhi : n ≤ 2100) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact exists_2081
  · exact exists_2082
  · exact exists_2083
  · exact exists_2084
  · exact exists_2085
  · exact exists_2086
  · exact exists_2087
  · exact exists_2088
  · exact exists_2089
  · exact exists_2090
  · exact exists_2091
  · exact exists_2092
  · exact exists_2093
  · exact exists_2094
  · exact exists_2095
  · exact exists_2096
  · exact exists_2097
  · exact exists_2098
  · exact exists_2099
  · exact exists_2100
private theorem exists_block_2101_2120 (n : ℕ) (hlo : 2101 ≤ n) (hhi : n ≤ 2120) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact exists_2101
  · exact exists_2102
  · exact exists_2103
  · exact exists_2104
  · exact exists_2105
  · exact exists_2106
  · exact exists_2107
  · exact exists_2108
  · exact exists_2109
  · exact exists_2110
  · exact exists_2111
  · exact exists_2112
  · exact exists_2113
  · exact exists_2114
  · exact exists_2115
  · exact exists_2116
  · exact exists_2117
  · exact exists_2118
  · exact exists_2119
  · exact exists_2120
private theorem exists_block_2121_2140 (n : ℕ) (hlo : 2121 ≤ n) (hhi : n ≤ 2140) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact exists_2121
  · exact exists_2122
  · exact exists_2123
  · exact exists_2124
  · exact exists_2125
  · exact exists_2126
  · exact exists_2127
  · exact exists_2128
  · exact exists_2129
  · exact exists_2130
  · exact exists_2131
  · exact exists_2132
  · exact exists_2133
  · exact exists_2134
  · exact exists_2135
  · exact exists_2136
  · exact exists_2137
  · exact exists_2138
  · exact exists_2139
  · exact exists_2140
private theorem exists_block_2141_2150 (n : ℕ) (hlo : 2141 ≤ n) (hhi : n ≤ 2150) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact exists_2141
  · exact exists_2142
  · exact exists_2143
  · exact exists_2144
  · exact exists_2145
  · exact exists_2146
  · exact exists_2147
  · exact exists_2148
  · exact exists_2149
  · exact exists_2150

private theorem exists_of_range (n : ℕ) (hn : 2000 < n) (hN : n ≤ 2150) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
  rcases Nat.lt_or_ge n 2021 with h2021 | h2021
  · exact exists_block_2001_2020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2021)
  rcases Nat.lt_or_ge n 2041 with h2041 | h2041
  · exact exists_block_2021_2040 n h2021 (Nat.lt_succ_iff.mp h2041)
  rcases Nat.lt_or_ge n 2061 with h2061 | h2061
  · exact exists_block_2041_2060 n h2041 (Nat.lt_succ_iff.mp h2061)
  rcases Nat.lt_or_ge n 2081 with h2081 | h2081
  · exact exists_block_2061_2080 n h2061 (Nat.lt_succ_iff.mp h2081)
  rcases Nat.lt_or_ge n 2101 with h2101 | h2101
  · exact exists_block_2081_2100 n h2081 (Nat.lt_succ_iff.mp h2101)
  rcases Nat.lt_or_ge n 2121 with h2121 | h2121
  · exact exists_block_2101_2120 n h2101 (Nat.lt_succ_iff.mp h2121)
  rcases Nat.lt_or_ge n 2141 with h2141 | h2141
  · exact exists_block_2121_2140 n h2121 (Nat.lt_succ_iff.mp h2141)
  exact exists_block_2141_2150 n h2141 hN

def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 2150 → ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2

def H2 : Prop :=
  ∀ n : ℕ, 2150 < n → ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a256855_R1_H3_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 2150 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a256855_R1_H3_R1_H2_R1
