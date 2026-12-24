import OMAReductions.R_OeisA262824_conjecture_5_R1_H2_R1_H2_R1
import Mathlib

/-
  Every m with 2001 ≤ m ≤ 2150 satisfies OeisA262824 H1.
  The leftover is every m > 2150.
-/

namespace OMA.R_OeisA262824_conjecture_5_R1_H2_R1_H2_R1_H1_R1

private theorem exists_2001 : ∃ a b c : ℕ, ∃ t : Fin 6, 2001 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨0, 10, 1, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2002 : ∃ a b c : ℕ, ∃ t : Fin 6, 2002 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨1, 10, 0, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2003 : ∃ a b c : ℕ, ∃ t : Fin 6, 2003 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨1, 10, 1, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2004 : ∃ a b c : ℕ, ∃ t : Fin 6, 2004 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨0, 10, 0, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2005 : ∃ a b c : ℕ, ∃ t : Fin 6, 2005 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨11, 6, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2006 : ∃ a b c : ℕ, ∃ t : Fin 6, 2006 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨1, 10, 0, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2007 : ∃ a b c : ℕ, ∃ t : Fin 6, 2007 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨1, 10, 1, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2008 : ∃ a b c : ℕ, ∃ t : Fin 6, 2008 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨0, 10, 2, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2009 : ∃ a b c : ℕ, ∃ t : Fin 6, 2009 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨2, 10, 1, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2010 : ∃ a b c : ℕ, ∃ t : Fin 6, 2010 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨1, 10, 2, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2011 : ∃ a b c : ℕ, ∃ t : Fin 6, 2011 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨22, 5, 9, ⟨2, by decide⟩, by norm_num⟩
private theorem exists_2012 : ∃ a b c : ℕ, ∃ t : Fin 6, 2012 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨13, 9, 6, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2013 : ∃ a b c : ℕ, ∃ t : Fin 6, 2013 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨2, 10, 1, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2014 : ∃ a b c : ℕ, ∃ t : Fin 6, 2014 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨1, 10, 2, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2015 : ∃ a b c : ℕ, ∃ t : Fin 6, 2015 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨18, 8, 7, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2016 : ∃ a b c : ℕ, ∃ t : Fin 6, 2016 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨2, 10, 2, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2017 : ∃ a b c : ℕ, ∃ t : Fin 6, 2017 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨0, 7, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2018 : ∃ a b c : ℕ, ∃ t : Fin 6, 2018 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨3, 10, 0, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2019 : ∃ a b c : ℕ, ∃ t : Fin 6, 2019 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨1, 7, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2020 : ∃ a b c : ℕ, ∃ t : Fin 6, 2020 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨5, 9, 8, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2021 : ∃ a b c : ℕ, ∃ t : Fin 6, 2021 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨0, 7, 11, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2022 : ∃ a b c : ℕ, ∃ t : Fin 6, 2022 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨22, 3, 10, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2023 : ∃ a b c : ℕ, ∃ t : Fin 6, 2023 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨1, 7, 11, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2024 : ∃ a b c : ℕ, ∃ t : Fin 6, 2024 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨0, 8, 10, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2025 : ∃ a b c : ℕ, ∃ t : Fin 6, 2025 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨2, 7, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2026 : ∃ a b c : ℕ, ∃ t : Fin 6, 2026 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨1, 8, 10, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2027 : ∃ a b c : ℕ, ∃ t : Fin 6, 2027 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨0, 10, 3, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2028 : ∃ a b c : ℕ, ∃ t : Fin 6, 2028 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨5, 5, 12, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2029 : ∃ a b c : ℕ, ∃ t : Fin 6, 2029 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨1, 10, 3, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2030 : ∃ a b c : ℕ, ∃ t : Fin 6, 2030 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨1, 8, 10, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2031 : ∃ a b c : ℕ, ∃ t : Fin 6, 2031 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨15, 5, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2032 : ∃ a b c : ℕ, ∃ t : Fin 6, 2032 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨2, 8, 10, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2033 : ∃ a b c : ℕ, ∃ t : Fin 6, 2033 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨4, 10, 1, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2034 : ∃ a b c : ℕ, ∃ t : Fin 6, 2034 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨16, 9, 4, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2035 : ∃ a b c : ℕ, ∃ t : Fin 6, 2035 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨2, 10, 3, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2036 : ∃ a b c : ℕ, ∃ t : Fin 6, 2036 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨17, 9, 0, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2037 : ∃ a b c : ℕ, ∃ t : Fin 6, 2037 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨17, 4, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2038 : ∃ a b c : ℕ, ∃ t : Fin 6, 2038 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨26, 7, 0, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2039 : ∃ a b c : ℕ, ∃ t : Fin 6, 2039 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨26, 7, 1, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2040 : ∃ a b c : ℕ, ∃ t : Fin 6, 2040 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨4, 10, 2, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2041 : ∃ a b c : ℕ, ∃ t : Fin 6, 2041 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨12, 8, 9, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2042 : ∃ a b c : ℕ, ∃ t : Fin 6, 2042 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨3, 8, 10, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2043 : ∃ a b c : ℕ, ∃ t : Fin 6, 2043 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨11, 9, 7, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2044 : ∃ a b c : ℕ, ∃ t : Fin 6, 2044 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨17, 9, 2, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2045 : ∃ a b c : ℕ, ∃ t : Fin 6, 2045 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨3, 10, 3, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2046 : ∃ a b c : ℕ, ∃ t : Fin 6, 2046 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨26, 7, 2, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2047 : ∃ a b c : ℕ, ∃ t : Fin 6, 2047 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨31, 0, 5, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2048 : ∃ a b c : ℕ, ∃ t : Fin 6, 2048 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨16, 8, 8, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2049 : ∃ a b c : ℕ, ∃ t : Fin 6, 2049 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨4, 7, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2050 : ∃ a b c : ℕ, ∃ t : Fin 6, 2050 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨5, 10, 0, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2051 : ∃ a b c : ℕ, ∃ t : Fin 6, 2051 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨5, 10, 1, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2052 : ∃ a b c : ℕ, ∃ t : Fin 6, 2052 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨16, 8, 8, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2053 : ∃ a b c : ℕ, ∃ t : Fin 6, 2053 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨19, 0, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2054 : ∃ a b c : ℕ, ∃ t : Fin 6, 2054 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨24, 7, 6, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2055 : ∃ a b c : ℕ, ∃ t : Fin 6, 2055 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨19, 1, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2056 : ∃ a b c : ℕ, ∃ t : Fin 6, 2056 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨4, 8, 10, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2057 : ∃ a b c : ℕ, ∃ t : Fin 6, 2057 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨29, 5, 5, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2058 : ∃ a b c : ℕ, ∃ t : Fin 6, 2058 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨5, 10, 2, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2059 : ∃ a b c : ℕ, ∃ t : Fin 6, 2059 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨4, 10, 3, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2060 : ∃ a b c : ℕ, ∃ t : Fin 6, 2060 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨23, 1, 10, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2061 : ∃ a b c : ℕ, ∃ t : Fin 6, 2061 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨25, 7, 5, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2062 : ∃ a b c : ℕ, ∃ t : Fin 6, 2062 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨5, 10, 2, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2063 : ∃ a b c : ℕ, ∃ t : Fin 6, 2063 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨17, 9, 3, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2064 : ∃ a b c : ℕ, ∃ t : Fin 6, 2064 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨0, 10, 4, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2065 : ∃ a b c : ℕ, ∃ t : Fin 6, 2065 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨26, 7, 3, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2066 : ∃ a b c : ℕ, ∃ t : Fin 6, 2066 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨1, 10, 4, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2067 : ∃ a b c : ℕ, ∃ t : Fin 6, 2067 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨5, 7, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2068 : ∃ a b c : ℕ, ∃ t : Fin 6, 2068 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨7, 9, 8, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2069 : ∃ a b c : ℕ, ∃ t : Fin 6, 2069 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨19, 2, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2070 : ∃ a b c : ℕ, ∃ t : Fin 6, 2070 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨12, 3, 12, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2071 : ∃ a b c : ℕ, ∃ t : Fin 6, 2071 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨5, 7, 11, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2072 : ∃ a b c : ℕ, ∃ t : Fin 6, 2072 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨2, 10, 4, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2073 : ∃ a b c : ℕ, ∃ t : Fin 6, 2073 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨6, 10, 1, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2074 : ∃ a b c : ℕ, ∃ t : Fin 6, 2074 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨5, 8, 10, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2075 : ∃ a b c : ℕ, ∃ t : Fin 6, 2075 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨32, 0, 3, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2076 : ∃ a b c : ℕ, ∃ t : Fin 6, 2076 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨7, 5, 12, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2077 : ∃ a b c : ℕ, ∃ t : Fin 6, 2077 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨5, 10, 3, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2078 : ∃ a b c : ℕ, ∃ t : Fin 6, 2078 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨14, 7, 10, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2079 : ∃ a b c : ℕ, ∃ t : Fin 6, 2079 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨29, 3, 7, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2080 : ∃ a b c : ℕ, ∃ t : Fin 6, 2080 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨6, 10, 2, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2081 : ∃ a b c : ℕ, ∃ t : Fin 6, 2081 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨26, 0, 9, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2082 : ∃ a b c : ℕ, ∃ t : Fin 6, 2082 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨3, 10, 4, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2083 : ∃ a b c : ℕ, ∃ t : Fin 6, 2083 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨23, 8, 1, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2084 : ∃ a b c : ℕ, ∃ t : Fin 6, 2084 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨6, 10, 2, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2085 : ∃ a b c : ℕ, ∃ t : Fin 6, 2085 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨26, 0, 9, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2086 : ∃ a b c : ℕ, ∃ t : Fin 6, 2086 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨3, 10, 4, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2087 : ∃ a b c : ℕ, ∃ t : Fin 6, 2087 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨23, 7, 7, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2088 : ∃ a b c : ℕ, ∃ t : Fin 6, 2088 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨0, 8, 10, ⟨2, by decide⟩, by norm_num⟩
private theorem exists_2089 : ∃ a b c : ℕ, ∃ t : Fin 6, 2089 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨6, 7, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2090 : ∃ a b c : ℕ, ∃ t : Fin 6, 2090 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨23, 8, 2, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2091 : ∃ a b c : ℕ, ∃ t : Fin 6, 2091 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨13, 8, 9, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2092 : ∃ a b c : ℕ, ∃ t : Fin 6, 2092 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨5, 5, 12, ⟨2, by decide⟩, by norm_num⟩
private theorem exists_2093 : ∃ a b c : ℕ, ∃ t : Fin 6, 2093 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨16, 5, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2094 : ∃ a b c : ℕ, ∃ t : Fin 6, 2094 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨23, 8, 2, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2095 : ∃ a b c : ℕ, ∃ t : Fin 6, 2095 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨16, 9, 5, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2096 : ∃ a b c : ℕ, ∃ t : Fin 6, 2096 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨4, 10, 4, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2097 : ∃ a b c : ℕ, ∃ t : Fin 6, 2097 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨26, 2, 9, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2098 : ∃ a b c : ℕ, ∃ t : Fin 6, 2098 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨7, 10, 0, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2099 : ∃ a b c : ℕ, ∃ t : Fin 6, 2099 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨6, 10, 3, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2100 : ∃ a b c : ℕ, ∃ t : Fin 6, 2100 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨17, 9, 4, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2101 : ∃ a b c : ℕ, ∃ t : Fin 6, 2101 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨13, 6, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2102 : ∃ a b c : ℕ, ∃ t : Fin 6, 2102 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨26, 7, 4, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2103 : ∃ a b c : ℕ, ∃ t : Fin 6, 2103 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨32, 3, 1, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2104 : ∃ a b c : ℕ, ∃ t : Fin 6, 2104 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨17, 9, 4, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2105 : ∃ a b c : ℕ, ∃ t : Fin 6, 2105 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨13, 6, 11, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2106 : ∃ a b c : ℕ, ∃ t : Fin 6, 2106 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨7, 10, 2, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2107 : ∃ a b c : ℕ, ∃ t : Fin 6, 2107 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨18, 4, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2108 : ∃ a b c : ℕ, ∃ t : Fin 6, 2108 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨17, 9, 2, ⟨2, by decide⟩, by norm_num⟩
private theorem exists_2109 : ∃ a b c : ℕ, ∃ t : Fin 6, 2109 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨23, 8, 3, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2110 : ∃ a b c : ℕ, ∃ t : Fin 6, 2110 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨32, 3, 2, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2111 : ∃ a b c : ℕ, ∃ t : Fin 6, 2111 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨18, 4, 11, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2112 : ∃ a b c : ℕ, ∃ t : Fin 6, 2112 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨23, 3, 10, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2113 : ∃ a b c : ℕ, ∃ t : Fin 6, 2113 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨23, 8, 3, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2114 : ∃ a b c : ℕ, ∃ t : Fin 6, 2114 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨5, 10, 4, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2115 : ∃ a b c : ℕ, ∃ t : Fin 6, 2115 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨7, 7, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2116 : ∃ a b c : ℕ, ∃ t : Fin 6, 2116 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨23, 3, 10, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2117 : ∃ a b c : ℕ, ∃ t : Fin 6, 2117 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨22, 8, 5, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2118 : ∃ a b c : ℕ, ∃ t : Fin 6, 2118 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨5, 10, 4, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2119 : ∃ a b c : ℕ, ∃ t : Fin 6, 2119 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨7, 7, 11, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2120 : ∃ a b c : ℕ, ∃ t : Fin 6, 2120 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨13, 3, 12, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2121 : ∃ a b c : ℕ, ∃ t : Fin 6, 2121 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨22, 8, 5, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2122 : ∃ a b c : ℕ, ∃ t : Fin 6, 2122 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨7, 8, 10, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2123 : ∃ a b c : ℕ, ∃ t : Fin 6, 2123 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨4, 10, 3, ⟨2, by decide⟩, by norm_num⟩
private theorem exists_2124 : ∃ a b c : ℕ, ∃ t : Fin 6, 2124 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨15, 9, 6, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2125 : ∃ a b c : ℕ, ∃ t : Fin 6, 2125 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨0, 10, 5, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2126 : ∃ a b c : ℕ, ∃ t : Fin 6, 2126 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨7, 8, 10, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2127 : ∃ a b c : ℕ, ∃ t : Fin 6, 2127 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨1, 10, 5, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2128 : ∃ a b c : ℕ, ∃ t : Fin 6, 2128 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨8, 10, 0, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2129 : ∃ a b c : ℕ, ∃ t : Fin 6, 2129 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨8, 10, 1, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2130 : ∃ a b c : ℕ, ∃ t : Fin 6, 2130 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨1, 10, 4, ⟨2, by decide⟩, by norm_num⟩
private theorem exists_2131 : ∃ a b c : ℕ, ∃ t : Fin 6, 2131 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨20, 0, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2132 : ∃ a b c : ℕ, ∃ t : Fin 6, 2132 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨9, 9, 8, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2133 : ∃ a b c : ℕ, ∃ t : Fin 6, 2133 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨2, 10, 5, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2134 : ∃ a b c : ℕ, ∃ t : Fin 6, 2134 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨28, 3, 8, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2135 : ∃ a b c : ℕ, ∃ t : Fin 6, 2135 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨26, 3, 9, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2136 : ∃ a b c : ℕ, ∃ t : Fin 6, 2136 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨6, 10, 4, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2137 : ∃ a b c : ℕ, ∃ t : Fin 6, 2137 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨19, 7, 9, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2138 : ∃ a b c : ℕ, ∃ t : Fin 6, 2138 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨31, 0, 6, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2139 : ∃ a b c : ℕ, ∃ t : Fin 6, 2139 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨13, 9, 7, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2140 : ∃ a b c : ℕ, ∃ t : Fin 6, 2140 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨9, 5, 12, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2141 : ∃ a b c : ℕ, ∃ t : Fin 6, 2141 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨29, 6, 3, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2142 : ∃ a b c : ℕ, ∃ t : Fin 6, 2142 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨31, 0, 6, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2143 : ∃ a b c : ℕ, ∃ t : Fin 6, 2143 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨3, 10, 5, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2144 : ∃ a b c : ℕ, ∃ t : Fin 6, 2144 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨12, 4, 12, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2145 : ∃ a b c : ℕ, ∃ t : Fin 6, 2145 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨8, 7, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2146 : ∃ a b c : ℕ, ∃ t : Fin 6, 2146 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨23, 8, 4, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2147 : ∃ a b c : ℕ, ∃ t : Fin 6, 2147 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨20, 2, 11, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2148 : ∃ a b c : ℕ, ∃ t : Fin 6, 2148 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨29, 5, 6, ⟨0, by decide⟩, by norm_num⟩
private theorem exists_2149 : ∃ a b c : ℕ, ∃ t : Fin 6, 2149 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨8, 7, 11, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_2150 : ∃ a b c : ℕ, ∃ t : Fin 6, 2150 = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 :=
  ⟨23, 8, 4, ⟨1, by decide⟩, by norm_num⟩
private theorem exists_block_2001_2020 (m : ℕ) (hlo : 2001 ≤ m) (hhi : m ≤ 2020) :
    ∃ a b c : ℕ, ∃ t : Fin 6, m = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 := by
  interval_cases m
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
private theorem exists_block_2021_2040 (m : ℕ) (hlo : 2021 ≤ m) (hhi : m ≤ 2040) :
    ∃ a b c : ℕ, ∃ t : Fin 6, m = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 := by
  interval_cases m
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
private theorem exists_block_2041_2060 (m : ℕ) (hlo : 2041 ≤ m) (hhi : m ≤ 2060) :
    ∃ a b c : ℕ, ∃ t : Fin 6, m = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 := by
  interval_cases m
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
private theorem exists_block_2061_2080 (m : ℕ) (hlo : 2061 ≤ m) (hhi : m ≤ 2080) :
    ∃ a b c : ℕ, ∃ t : Fin 6, m = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 := by
  interval_cases m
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
private theorem exists_block_2081_2100 (m : ℕ) (hlo : 2081 ≤ m) (hhi : m ≤ 2100) :
    ∃ a b c : ℕ, ∃ t : Fin 6, m = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 := by
  interval_cases m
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
private theorem exists_block_2101_2120 (m : ℕ) (hlo : 2101 ≤ m) (hhi : m ≤ 2120) :
    ∃ a b c : ℕ, ∃ t : Fin 6, m = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 := by
  interval_cases m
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
private theorem exists_block_2121_2140 (m : ℕ) (hlo : 2121 ≤ m) (hhi : m ≤ 2140) :
    ∃ a b c : ℕ, ∃ t : Fin 6, m = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 := by
  interval_cases m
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
private theorem exists_block_2141_2150 (m : ℕ) (hlo : 2141 ≤ m) (hhi : m ≤ 2150) :
    ∃ a b c : ℕ, ∃ t : Fin 6, m = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 := by
  interval_cases m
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

private theorem exists_of_range (m : ℕ) (hn : 2000 < m) (hN : m ≤ 2150) :
    ∃ a b c : ℕ, ∃ t : Fin 6, m = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4 := by
  rcases Nat.lt_or_ge m 2021 with h2021 | h2021
  · exact exists_block_2001_2020 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2021)
  rcases Nat.lt_or_ge m 2041 with h2041 | h2041
  · exact exists_block_2021_2040 m h2021 (Nat.lt_succ_iff.mp h2041)
  rcases Nat.lt_or_ge m 2061 with h2061 | h2061
  · exact exists_block_2041_2060 m h2041 (Nat.lt_succ_iff.mp h2061)
  rcases Nat.lt_or_ge m 2081 with h2081 | h2081
  · exact exists_block_2061_2080 m h2061 (Nat.lt_succ_iff.mp h2081)
  rcases Nat.lt_or_ge m 2101 with h2101 | h2101
  · exact exists_block_2081_2100 m h2081 (Nat.lt_succ_iff.mp h2101)
  rcases Nat.lt_or_ge m 2121 with h2121 | h2121
  · exact exists_block_2101_2120 m h2101 (Nat.lt_succ_iff.mp h2121)
  rcases Nat.lt_or_ge m 2141 with h2141 | h2141
  · exact exists_block_2121_2140 m h2121 (Nat.lt_succ_iff.mp h2141)
  exact exists_block_2141_2150 m h2141 hN

def H1 : Prop :=
  ∀ m : ℕ, 2000 < m → m ≤ 2150 → ∃ a b c : ℕ, ∃ t : Fin 6, m = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4

def H2 : Prop :=
  ∀ m : ℕ, 2150 < m → ∃ a b c : ℕ, ∃ t : Fin 6, m = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4

theorem H1_holds : H1 := by
  intro m hm hN
  exact exists_of_range m hm hN

theorem main : H1 → H2 → OMA.R_OeisA262824_conjecture_5_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hm
  rcases Nat.lt_or_ge 2150 m with h | h
  · exact h2 m h
  · exact h1 m hm h

end OMA.R_OeisA262824_conjecture_5_R1_H2_R1_H2_R1_H1_R1
