import OMAReductions.R_OeisA229969_conjecture_4_R1_H2_R1
import Mathlib

/-
  Every n with 2004 < n ≤ 2154 is x + y + z with x ∈ {3, 6}, y, z > 0, 2y + 1 and 2xyz ± 1 prime.
  The leftover is every n > 2154.
-/

namespace OMA.R_OeisA229969_conjecture_4_R1_H2_R1_H2_R1

private theorem exists_2005 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2005 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 35, 1967, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2006 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2006 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 48, 1955, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2007 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2007 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 20, 1984, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2008 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2008 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 30, 1975, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2009 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2009 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 9, 1997, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2010 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2010 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 29, 1978, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2011 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2011 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 1, 2007, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2012 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2012 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 3, 2006, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2013 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2013 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 95, 1915, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2014 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2014 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 2, 2009, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2015 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2015 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 18, 1994, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2016 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2016 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 1, 2012, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2017 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2017 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 26, 1988, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2018 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2018 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 15, 2000, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2019 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2019 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 9, 2007, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2020 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2020 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 2, 2015, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2021 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2021 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 21, 1997, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2022 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2022 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 1, 2018, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2023 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2023 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 35, 1985, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2024 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2024 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 15, 2006, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2025 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2025 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 3, 2019, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2026 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2026 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 65, 1958, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2027 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2027 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 6, 2018, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2028 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2028 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 905, 1120, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2029 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2029 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 14, 2012, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2030 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2030 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 5, 2022, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2031 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2031 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 1, 2027, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2032 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2032 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 3, 2026, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2033 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2033 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 380, 1650, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2034 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2034 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 11, 2020, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2035 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2035 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 168, 1864, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2036 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2036 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 2, 2031, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2037 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2037 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 21, 2013, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2038 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2038 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 5, 2030, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2039 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2039 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 15, 2021, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2040 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2040 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 2, 2035, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2041 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2041 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 113, 1925, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2042 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2042 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 9, 2030, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2043 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2043 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 125, 1915, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2044 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2044 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 1, 2040, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2045 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2045 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 14, 2028, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2046 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2046 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 1, 2042, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2047 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2047 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 63, 1981, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2048 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2048 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 35, 2010, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2049 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2049 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 20, 2026, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2050 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2050 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 3, 2044, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2051 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2051 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 96, 1952, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2052 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2052 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 50, 1999, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2053 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2053 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 260, 1790, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2054 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2054 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 5, 2046, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2055 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2055 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 9, 2043, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2056 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2056 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 3, 2050, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2057 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2057 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 5, 2049, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2058 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2058 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 75, 1980, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2059 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2059 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 120, 1936, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2060 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2060 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 5, 2052, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2061 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2061 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 63, 1995, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2062 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2062 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 111, 1948, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2063 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2063 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 65, 1995, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2064 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2064 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 90, 1971, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2065 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2065 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 39, 2023, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2066 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2066 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 8, 2055, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2067 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2067 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 1, 2063, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2068 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2068 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 740, 1325, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2069 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2069 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 6, 2060, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2070 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2070 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 98, 1969, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2071 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2071 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 18, 2050, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2072 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2072 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 8, 2061, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2073 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2073 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 330, 1740, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2074 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2074 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 5, 2066, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2075 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2075 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 30, 2042, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2076 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2076 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 6, 2067, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2077 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2077 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 119, 1955, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2078 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2078 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 95, 1980, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2079 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2079 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 5, 2071, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2080 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2080 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 14, 2063, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2081 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2081 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 5, 2073, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2082 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2082 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 9, 2070, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2083 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2083 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 140, 1940, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2084 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2084 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 35, 2046, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2085 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2085 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 33, 2049, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2086 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2086 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 11, 2072, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2087 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2087 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 29, 2055, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2088 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2088 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 15, 2070, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2089 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2089 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 11, 2075, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2090 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2090 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 15, 2072, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2091 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2091 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 2, 2086, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2092 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2092 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 3, 2086, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2093 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2093 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 75, 2015, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2094 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2094 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 1, 2090, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2095 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2095 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 20, 2072, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2096 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2096 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 30, 2063, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2097 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2097 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 6, 2088, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2098 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2098 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 125, 1970, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2099 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2099 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 26, 2070, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2100 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2100 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 3, 2094, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2101 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2101 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 15, 2083, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2102 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2102 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 99, 2000, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2103 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2103 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 1955, 145, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2104 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2104 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 35, 2066, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2105 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2105 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 3, 2099, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2106 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2106 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 1, 2102, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2107 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2107 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 5, 2099, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2108 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2108 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 165, 1940, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2109 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2109 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 5, 2101, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2110 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2110 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 18, 2089, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2111 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2111 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 8, 2100, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2112 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2112 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 6, 2103, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2113 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2113 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 65, 2045, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2114 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2114 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 2, 2109, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2115 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2115 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 75, 2037, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2116 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2116 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 36, 2077, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2117 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2117 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 11, 2103, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2118 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2118 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 95, 2020, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2119 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2119 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 9, 2107, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2120 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2120 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 44, 2073, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2121 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2121 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 5, 2113, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2122 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2122 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 5, 2114, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2123 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2123 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 320, 1800, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2124 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2124 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 21, 2100, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2125 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2125 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 18, 2104, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2126 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2126 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 56, 2067, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2127 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2127 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 11, 2113, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2128 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2128 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 5, 2120, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2129 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2129 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 11, 2115, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2130 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2130 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 63, 2064, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2131 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2131 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 5, 2123, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2132 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2132 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 44, 2085, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2133 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2133 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 105, 2025, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2134 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2134 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 26, 2105, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2135 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2135 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 9, 2123, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2136 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2136 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 5, 2128, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2137 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2137 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 15, 2119, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2138 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2138 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 140, 1995, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2139 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2139 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 14, 2122, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2140 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2140 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 20, 2117, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2141 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2141 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 1, 2137, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2142 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2142 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 3, 2136, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2143 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2143 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 15, 2125, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2144 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2144 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 15, 2126, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2145 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2145 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 33, 2109, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2146 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2146 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 51, 2092, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2147 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2147 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 69, 2075, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2148 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2148 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 165, 1980, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2149 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2149 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 26, 2120, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2150 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2150 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 320, 1827, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2151 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2151 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 3, 2145, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2152 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2152 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 35, 2114, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2153 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2153 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 120, 2030, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2154 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = 2154 ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime :=
  ⟨3, 119, 2032, by norm_num, by norm_num, by norm_num, Or.inl rfl, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2005_2024 (n : ℕ) (hlo : 2005 ≤ n) (hhi : n ≤ 2024) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime := by
  interval_cases n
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
  · exact exists_2024
private theorem exists_block_2025_2044 (n : ℕ) (hlo : 2025 ≤ n) (hhi : n ≤ 2044) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime := by
  interval_cases n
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
  · exact exists_2044
private theorem exists_block_2045_2064 (n : ℕ) (hlo : 2045 ≤ n) (hhi : n ≤ 2064) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime := by
  interval_cases n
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
  · exact exists_2064
private theorem exists_block_2065_2084 (n : ℕ) (hlo : 2065 ≤ n) (hhi : n ≤ 2084) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime := by
  interval_cases n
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
  · exact exists_2081
  · exact exists_2082
  · exact exists_2083
  · exact exists_2084
private theorem exists_block_2085_2104 (n : ℕ) (hlo : 2085 ≤ n) (hhi : n ≤ 2104) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime := by
  interval_cases n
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
  · exact exists_2101
  · exact exists_2102
  · exact exists_2103
  · exact exists_2104
private theorem exists_block_2105_2124 (n : ℕ) (hlo : 2105 ≤ n) (hhi : n ≤ 2124) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime := by
  interval_cases n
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
  · exact exists_2121
  · exact exists_2122
  · exact exists_2123
  · exact exists_2124
private theorem exists_block_2125_2144 (n : ℕ) (hlo : 2125 ≤ n) (hhi : n ≤ 2144) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime := by
  interval_cases n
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
  · exact exists_2141
  · exact exists_2142
  · exact exists_2143
  · exact exists_2144
private theorem exists_block_2145_2154 (n : ℕ) (hlo : 2145 ≤ n) (hhi : n ≤ 2154) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime := by
  interval_cases n
  · exact exists_2145
  · exact exists_2146
  · exact exists_2147
  · exact exists_2148
  · exact exists_2149
  · exact exists_2150
  · exact exists_2151
  · exact exists_2152
  · exact exists_2153
  · exact exists_2154

private theorem exists_of_range (n : ℕ) (hn : 2004 < n) (hN : n ≤ 2154) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime := by
  rcases Nat.lt_or_ge n 2025 with h2025 | h2025
  · exact exists_block_2005_2024 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2025)
  rcases Nat.lt_or_ge n 2045 with h2045 | h2045
  · exact exists_block_2025_2044 n h2025 (Nat.lt_succ_iff.mp h2045)
  rcases Nat.lt_or_ge n 2065 with h2065 | h2065
  · exact exists_block_2045_2064 n h2045 (Nat.lt_succ_iff.mp h2065)
  rcases Nat.lt_or_ge n 2085 with h2085 | h2085
  · exact exists_block_2065_2084 n h2065 (Nat.lt_succ_iff.mp h2085)
  rcases Nat.lt_or_ge n 2105 with h2105 | h2105
  · exact exists_block_2085_2104 n h2085 (Nat.lt_succ_iff.mp h2105)
  rcases Nat.lt_or_ge n 2125 with h2125 | h2125
  · exact exists_block_2105_2124 n h2105 (Nat.lt_succ_iff.mp h2125)
  rcases Nat.lt_or_ge n 2145 with h2145 | h2145
  · exact exists_block_2125_2144 n h2125 (Nat.lt_succ_iff.mp h2145)
  exact exists_block_2145_2154 n h2145 hN

def H1 : Prop :=
  ∀ n : ℕ, 2004 < n → n ≤ 2154 → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2154 < n → n > 4 → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_4_R1_H2_R1.H2 := by
  intro h1 h2 n hg hl
  rcases Nat.lt_or_ge 2154 n with h | h
  · exact h2 n h hg
  · exact h1 n hl h

end OMA.R_OeisA229969_conjecture_4_R1_H2_R1_H2_R1
