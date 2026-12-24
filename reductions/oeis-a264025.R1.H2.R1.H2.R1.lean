import OMAReductions.R_oeis_a264025_R1_H2_R1
import Mathlib

/-
  Every n with 2001 ≤ n ≤ 2150 satisfies oeis-a264025.R1.H2.R1.H2.
  The leftover is every n > 2150.
-/

namespace OMA.R_oeis_a264025_R1_H2_R1_H2_R1

private theorem exists_2001 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2001 ∧ u % 4 = 1 ∧ 8 * (2001 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 125, 19, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2002 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2002 ∧ u % 4 = 1 ∧ 8 * (2002 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 37, 121, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2003 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2003 ∧ u % 4 = 1 ∧ 8 * (2003 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 57, 113, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2004 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2004 ∧ u % 4 = 1 ∧ 8 * (2004 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 37, 121, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2005 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2005 ∧ u % 4 = 1 ∧ 8 * (2005 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 53, 115, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2006 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2006 ∧ u % 4 = 1 ∧ 8 * (2006 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 61, 111, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2007 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2007 ∧ u % 4 = 1 ∧ 8 * (2007 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 53, 115, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2008 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2008 ∧ u % 4 = 1 ∧ 8 * (2008 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 61, 111, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2009 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2009 ∧ u % 4 = 1 ∧ 8 * (2009 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 21, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2010 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2010 ∧ u % 4 = 1 ∧ 8 * (2010 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 53, 115, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2011 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2011 ∧ u % 4 = 1 ∧ 8 * (2011 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 21, 125, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2012 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2012 ∧ u % 4 = 1 ∧ 8 * (2012 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 49, 117, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2013 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2013 ∧ u % 4 = 1 ∧ 8 * (2013 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 125, 19, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2014 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2014 ∧ u % 4 = 1 ∧ 8 * (2014 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 65, 109, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2015 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2015 ∧ u % 4 = 1 ∧ 8 * (2015 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 61, 111, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2016 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2016 ∧ u % 4 = 1 ∧ 8 * (2016 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 65, 109, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2017 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2017 ∧ u % 4 = 1 ∧ 8 * (2017 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 1, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2018 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2018 ∧ u % 4 = 1 ∧ 8 * (2018 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 21, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2019 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2019 ∧ u % 4 = 1 ∧ 8 * (2019 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 1, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2020 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2020 ∧ u % 4 = 1 ∧ 8 * (2020 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 5, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2021 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2021 ∧ u % 4 = 1 ∧ 8 * (2021 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 121, 39, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2022 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2022 ∧ u % 4 = 1 ∧ 8 * (2022 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 5, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2023 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2023 ∧ u % 4 = 1 ∧ 8 * (2023 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 121, 39, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2024 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2024 ∧ u % 4 = 1 ∧ 8 * (2024 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 45, 119, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2025 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2025 ∧ u % 4 = 1 ∧ 8 * (2025 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 5, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2026 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2026 ∧ u % 4 = 1 ∧ 8 * (2026 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 89, 91, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2027 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2027 ∧ u % 4 = 1 ∧ 8 * (2027 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 9, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2028 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2028 ∧ u % 4 = 1 ∧ 8 * (2028 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 33, 123, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2029 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2029 ∧ u % 4 = 1 ∧ 8 * (2029 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 9, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2030 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2030 ∧ u % 4 = 1 ∧ 8 * (2030 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 33, 123, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2031 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2031 ∧ u % 4 = 1 ∧ 8 * (2031 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 89, 91, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2032 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2032 ∧ u % 4 = 1 ∧ 8 * (2032 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 25, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2033 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2033 ∧ u % 4 = 1 ∧ 8 * (2033 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 33, 123, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2034 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2034 ∧ u % 4 = 1 ∧ 8 * (2034 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 25, 125, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2035 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2035 ∧ u % 4 = 1 ∧ 8 * (2035 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 89, 91, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2036 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2036 ∧ u % 4 = 1 ∧ 8 * (2036 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 9, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2037 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2037 ∧ u % 4 = 1 ∧ 8 * (2037 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 117, 51, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2038 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2038 ∧ u % 4 = 1 ∧ 8 * (2038 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 13, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2039 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2039 ∧ u % 4 = 1 ∧ 8 * (2039 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 117, 51, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2040 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2040 ∧ u % 4 = 1 ∧ 8 * (2040 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 13, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2041 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2041 ∧ u % 4 = 1 ∧ 8 * (2041 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 41, 121, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2042 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2042 ∧ u % 4 = 1 ∧ 8 * (2042 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 117, 51, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2043 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2043 ∧ u % 4 = 1 ∧ 8 * (2043 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 41, 121, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2044 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2044 ∧ u % 4 = 1 ∧ 8 * (2044 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 45, 119, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2045 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2045 ∧ u % 4 = 1 ∧ 8 * (2045 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 73, 105, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2046 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2046 ∧ u % 4 = 1 ∧ 8 * (2046 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 81, 99, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2047 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2047 ∧ u % 4 = 1 ∧ 8 * (2047 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 109, 67, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2048 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2048 ∧ u % 4 = 1 ∧ 8 * (2048 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 81, 99, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2049 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2049 ∧ u % 4 = 1 ∧ 8 * (2049 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 109, 67, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2050 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2050 ∧ u % 4 = 1 ∧ 8 * (2050 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 73, 105, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2051 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2051 ∧ u % 4 = 1 ∧ 8 * (2051 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 81, 99, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2052 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2052 ∧ u % 4 = 1 ∧ 8 * (2052 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 109, 67, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2053 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2053 ∧ u % 4 = 1 ∧ 8 * (2053 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 17, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2054 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2054 ∧ u % 4 = 1 ∧ 8 * (2054 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 73, 105, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2055 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2055 ∧ u % 4 = 1 ∧ 8 * (2055 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 17, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2056 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2056 ∧ u % 4 = 1 ∧ 8 * (2056 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 101, 79, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2057 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2057 ∧ u % 4 = 1 ∧ 8 * (2057 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 117, 51, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2058 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2058 ∧ u % 4 = 1 ∧ 8 * (2058 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 101, 79, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2059 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2059 ∧ u % 4 = 1 ∧ 8 * (2059 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 29, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2060 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2060 ∧ u % 4 = 1 ∧ 8 * (2060 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 57, 115, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2061 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2061 ∧ u % 4 = 1 ∧ 8 * (2061 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 29, 125, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2062 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2062 ∧ u % 4 = 1 ∧ 8 * (2062 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 61, 113, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2063 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2063 ∧ u % 4 = 1 ∧ 8 * (2063 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 37, 123, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2064 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2064 ∧ u % 4 = 1 ∧ 8 * (2064 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 61, 113, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2065 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2065 ∧ u % 4 = 1 ∧ 8 * (2065 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 37, 123, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2066 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2066 ∧ u % 4 = 1 ∧ 8 * (2066 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 81, 99, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2067 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2067 ∧ u % 4 = 1 ∧ 8 * (2067 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 61, 113, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2068 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2068 ∧ u % 4 = 1 ∧ 8 * (2068 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 77, 103, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2069 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2069 ∧ u % 4 = 1 ∧ 8 * (2069 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 65, 111, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2070 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2070 ∧ u % 4 = 1 ∧ 8 * (2070 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 77, 103, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2071 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2071 ∧ u % 4 = 1 ∧ 8 * (2071 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 49, 119, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2072 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2072 ∧ u % 4 = 1 ∧ 8 * (2072 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 21, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2073 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2073 ∧ u % 4 = 1 ∧ 8 * (2073 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 49, 119, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2074 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2074 ∧ u % 4 = 1 ∧ 8 * (2074 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 125, 31, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2075 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2075 ∧ u % 4 = 1 ∧ 8 * (2075 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨10, 121, 39, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2076 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2076 ∧ u % 4 = 1 ∧ 8 * (2076 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 125, 31, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2077 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2077 ∧ u % 4 = 1 ∧ 8 * (2077 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 21, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2078 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2078 ∧ u % 4 = 1 ∧ 8 * (2078 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 65, 111, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2079 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2079 ∧ u % 4 = 1 ∧ 8 * (2079 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 125, 31, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2080 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2080 ∧ u % 4 = 1 ∧ 8 * (2080 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 85, 97, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2081 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2081 ∧ u % 4 = 1 ∧ 8 * (2081 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 1, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2082 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2082 ∧ u % 4 = 1 ∧ 8 * (2082 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 105, 75, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2083 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2083 ∧ u % 4 = 1 ∧ 8 * (2083 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 1, 129, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2084 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2084 ∧ u % 4 = 1 ∧ 8 * (2084 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 5, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2085 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2085 ∧ u % 4 = 1 ∧ 8 * (2085 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 85, 97, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2086 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2086 ∧ u % 4 = 1 ∧ 8 * (2086 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 5, 129, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2087 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2087 ∧ u % 4 = 1 ∧ 8 * (2087 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 129, 7, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2088 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2088 ∧ u % 4 = 1 ∧ 8 * (2088 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 125, 31, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2089 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2089 ∧ u % 4 = 1 ∧ 8 * (2089 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 129, 7, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2090 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2090 ∧ u % 4 = 1 ∧ 8 * (2090 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 33, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2091 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2091 ∧ u % 4 = 1 ∧ 8 * (2091 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 9, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2092 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2092 ∧ u % 4 = 1 ∧ 8 * (2092 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 33, 125, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2093 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2093 ∧ u % 4 = 1 ∧ 8 * (2093 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 113, 63, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2094 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2094 ∧ u % 4 = 1 ∧ 8 * (2094 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 85, 97, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2095 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2095 ∧ u % 4 = 1 ∧ 8 * (2095 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 25, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2096 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2096 ∧ u % 4 = 1 ∧ 8 * (2096 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 81, 101, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2097 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2097 ∧ u % 4 = 1 ∧ 8 * (2097 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 25, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2098 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2098 ∧ u % 4 = 1 ∧ 8 * (2098 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 73, 107, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2099 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2099 ∧ u % 4 = 1 ∧ 8 * (2099 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 33, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2100 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2100 ∧ u % 4 = 1 ∧ 8 * (2100 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 73, 107, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2101 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2101 ∧ u % 4 = 1 ∧ 8 * (2101 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 81, 101, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2102 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2102 ∧ u % 4 = 1 ∧ 8 * (2102 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 13, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2103 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2103 ∧ u % 4 = 1 ∧ 8 * (2103 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 73, 107, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2104 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2104 ∧ u % 4 = 1 ∧ 8 * (2104 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 13, 129, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2105 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2105 ∧ u % 4 = 1 ∧ 8 * (2105 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 81, 101, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2106 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2106 ∧ u % 4 = 1 ∧ 8 * (2106 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨11, 41, 121, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2107 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2107 ∧ u % 4 = 1 ∧ 8 * (2107 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 121, 47, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2108 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2108 ∧ u % 4 = 1 ∧ 8 * (2108 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨7, 1, 129, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2109 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2109 ∧ u % 4 = 1 ∧ 8 * (2109 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 129, 15, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2110 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2110 ∧ u % 4 = 1 ∧ 8 * (2110 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 81, 101, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2111 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2111 ∧ u % 4 = 1 ∧ 8 * (2111 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 129, 15, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2112 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2112 ∧ u % 4 = 1 ∧ 8 * (2112 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 121, 47, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2113 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2113 ∧ u % 4 = 1 ∧ 8 * (2113 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 113, 63, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2114 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2114 ∧ u % 4 = 1 ∧ 8 * (2114 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 129, 15, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2115 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2115 ∧ u % 4 = 1 ∧ 8 * (2115 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 25, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2116 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2116 ∧ u % 4 = 1 ∧ 8 * (2116 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 109, 71, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2117 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2117 ∧ u % 4 = 1 ∧ 8 * (2117 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 17, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2118 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2118 ∧ u % 4 = 1 ∧ 8 * (2118 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 57, 117, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2119 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2119 ∧ u % 4 = 1 ∧ 8 * (2119 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 61, 115, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2120 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2120 ∧ u % 4 = 1 ∧ 8 * (2120 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 77, 105, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2121 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2121 ∧ u % 4 = 1 ∧ 8 * (2121 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 61, 115, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2122 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2122 ∧ u % 4 = 1 ∧ 8 * (2122 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 29, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2123 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2123 ∧ u % 4 = 1 ∧ 8 * (2123 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 97, 87, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2124 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2124 ∧ u % 4 = 1 ∧ 8 * (2124 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 29, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2125 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2125 ∧ u % 4 = 1 ∧ 8 * (2125 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 37, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2126 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2126 ∧ u % 4 = 1 ∧ 8 * (2126 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 129, 19, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2127 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2127 ∧ u % 4 = 1 ∧ 8 * (2127 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 37, 125, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2128 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2128 ∧ u % 4 = 1 ∧ 8 * (2128 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 129, 19, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2129 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2129 ∧ u % 4 = 1 ∧ 8 * (2129 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 85, 99, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2130 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2130 ∧ u % 4 = 1 ∧ 8 * (2130 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 37, 125, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2131 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2131 ∧ u % 4 = 1 ∧ 8 * (2131 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 49, 121, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2132 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2132 ∧ u % 4 = 1 ∧ 8 * (2132 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 97, 87, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2133 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2133 ∧ u % 4 = 1 ∧ 8 * (2133 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 49, 121, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2134 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2134 ∧ u % 4 = 1 ∧ 8 * (2134 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 85, 99, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2135 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2135 ∧ u % 4 = 1 ∧ 8 * (2135 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 129, 19, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2136 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2136 ∧ u % 4 = 1 ∧ 8 * (2136 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 21, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2137 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2137 ∧ u % 4 = 1 ∧ 8 * (2137 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 101, 83, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2138 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2138 ∧ u % 4 = 1 ∧ 8 * (2138 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 21, 129, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2139 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2139 ∧ u % 4 = 1 ∧ 8 * (2139 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 101, 83, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2140 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2140 ∧ u % 4 = 1 ∧ 8 * (2140 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 49, 121, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2141 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2141 ∧ u % 4 = 1 ∧ 8 * (2141 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 21, 129, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2142 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2142 ∧ u % 4 = 1 ∧ 8 * (2142 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 101, 83, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2143 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2143 ∧ u % 4 = 1 ∧ 8 * (2143 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 85, 99, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2144 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2144 ∧ u % 4 = 1 ∧ 8 * (2144 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 125, 39, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2145 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2145 ∧ u % 4 = 1 ∧ 8 * (2145 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 45, 123, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2146 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2146 ∧ u % 4 = 1 ∧ 8 * (2146 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 1, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2147 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2147 ∧ u % 4 = 1 ∧ 8 * (2147 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 81, 103, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2148 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2148 ∧ u % 4 = 1 ∧ 8 * (2148 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 1, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2149 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2149 ∧ u % 4 = 1 ∧ 8 * (2149 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 5, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2150 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2150 ∧ u % 4 = 1 ∧ 8 * (2150 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 45, 123, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2001_2020 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 2020) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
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
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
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
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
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
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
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
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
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
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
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
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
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
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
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
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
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
  ∀ n : ℕ, 2000 < n → n ≤ 2150 → ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 2150 < n → ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a264025_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 2150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a264025_R1_H2_R1_H2_R1
