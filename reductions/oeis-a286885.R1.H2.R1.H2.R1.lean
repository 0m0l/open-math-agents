import OMAReductions.R_oeis_a286885_R1_H2_R1
import Mathlib

/-
  Every composite 6n+1 with 2000 < n ≤ 2200 is x^2 + 3y^2 + 54z^2.
  The leftover is every n > 2200.
-/

namespace OMA.R_oeis_a286885_R1_H2_R1_H2_R1

private theorem exists_2001 (hnp : ¬ (6 * 2001 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2001 + 1 :=
  absurd (by norm_num : (6 * 2001 + 1).Prime) hnp
private theorem exists_2002 (_ : ¬ (6 * 2002 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2002 + 1 :=
  ⟨86, 39, 1, by norm_num⟩
private theorem exists_2003 (_ : ¬ (6 * 2003 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2003 + 1 :=
  ⟨79, 42, 3, by norm_num⟩
private theorem exists_2004 (_ : ¬ (6 * 2004 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2004 + 1 :=
  ⟨85, 40, 0, by norm_num⟩
private theorem exists_2005 (_ : ¬ (6 * 2005 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2005 + 1 :=
  ⟨58, 51, 4, by norm_num⟩
private theorem exists_2006 (hnp : ¬ (6 * 2006 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2006 + 1 :=
  absurd (by norm_num : (6 * 2006 + 1).Prime) hnp
private theorem exists_2007 (hnp : ¬ (6 * 2007 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2007 + 1 :=
  absurd (by norm_num : (6 * 2007 + 1).Prime) hnp
private theorem exists_2008 (hnp : ¬ (6 * 2008 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2008 + 1 :=
  absurd (by norm_num : (6 * 2008 + 1).Prime) hnp
private theorem exists_2009 (_ : ¬ (6 * 2009 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2009 + 1 :=
  ⟨26, 61, 2, by norm_num⟩
private theorem exists_2010 (_ : ¬ (6 * 2010 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2010 + 1 :=
  ⟨103, 22, 0, by norm_num⟩
private theorem exists_2011 (_ : ¬ (6 * 2011 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2011 + 1 :=
  ⟨88, 37, 2, by norm_num⟩
private theorem exists_2012 (hnp : ¬ (6 * 2012 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2012 + 1 :=
  absurd (by norm_num : (6 * 2012 + 1).Prime) hnp
private theorem exists_2013 (_ : ¬ (6 * 2013 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2013 + 1 :=
  ⟨85, 40, 1, by norm_num⟩
private theorem exists_2014 (_ : ¬ (6 * 2014 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2014 + 1 :=
  ⟨106, 11, 3, by norm_num⟩
private theorem exists_2015 (_ : ¬ (6 * 2015 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2015 + 1 :=
  ⟨107, 14, 1, by norm_num⟩
private theorem exists_2016 (hnp : ¬ (6 * 2016 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2016 + 1 :=
  absurd (by norm_num : (6 * 2016 + 1).Prime) hnp
private theorem exists_2017 (_ : ¬ (6 * 2017 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2017 + 1 :=
  ⟨110, 1, 0, by norm_num⟩
private theorem exists_2018 (hnp : ¬ (6 * 2018 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2018 + 1 :=
  absurd (by norm_num : (6 * 2018 + 1).Prime) hnp
private theorem exists_2019 (_ : ¬ (6 * 2019 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2019 + 1 :=
  ⟨103, 22, 1, by norm_num⟩
private theorem exists_2020 (_ : ¬ (6 * 2020 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2020 + 1 :=
  ⟨43, 56, 4, by norm_num⟩
private theorem exists_2021 (_ : ¬ (6 * 2021 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2021 + 1 :=
  ⟨110, 3, 0, by norm_num⟩
private theorem exists_2022 (_ : ¬ (6 * 2022 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2022 + 1 :=
  ⟨62, 51, 3, by norm_num⟩
private theorem exists_2023 (_ : ¬ (6 * 2023 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2023 + 1 :=
  ⟨104, 21, 0, by norm_num⟩
private theorem exists_2024 (_ : ¬ (6 * 2024 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2024 + 1 :=
  ⟨109, 4, 2, by norm_num⟩
private theorem exists_2025 (_ : ¬ (6 * 2025 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2025 + 1 :=
  ⟨95, 32, 1, by norm_num⟩
private theorem exists_2026 (hnp : ¬ (6 * 2026 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2026 + 1 :=
  absurd (by norm_num : (6 * 2026 + 1).Prime) hnp
private theorem exists_2027 (hnp : ¬ (6 * 2027 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2027 + 1 :=
  absurd (by norm_num : (6 * 2027 + 1).Prime) hnp
private theorem exists_2028 (_ : ¬ (6 * 2028 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2028 + 1 :=
  ⟨91, 36, 0, by norm_num⟩
private theorem exists_2029 (_ : ¬ (6 * 2029 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2029 + 1 :=
  ⟨110, 5, 0, by norm_num⟩
private theorem exists_2030 (_ : ¬ (6 * 2030 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2030 + 1 :=
  ⟨109, 10, 0, by norm_num⟩
private theorem exists_2031 (_ : ¬ (6 * 2031 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2031 + 1 :=
  ⟨100, 27, 0, by norm_num⟩
private theorem exists_2032 (_ : ¬ (6 * 2032 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2032 + 1 :=
  ⟨104, 21, 1, by norm_num⟩
private theorem exists_2033 (_ : ¬ (6 * 2033 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2033 + 1 :=
  ⟨71, 44, 5, by norm_num⟩
private theorem exists_2034 (_ : ¬ (6 * 2034 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2034 + 1 :=
  ⟨109, 6, 2, by norm_num⟩
private theorem exists_2035 (hnp : ¬ (6 * 2035 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2035 + 1 :=
  absurd (by norm_num : (6 * 2035 + 1).Prime) hnp
private theorem exists_2036 (_ : ¬ (6 * 2036 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2036 + 1 :=
  ⟨107, 16, 0, by norm_num⟩
private theorem exists_2037 (_ : ¬ (6 * 2037 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2037 + 1 :=
  ⟨91, 36, 1, by norm_num⟩
private theorem exists_2038 (_ : ¬ (6 * 2038 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2038 + 1 :=
  ⟨101, 26, 0, by norm_num⟩
private theorem exists_2039 (_ : ¬ (6 * 2039 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2039 + 1 :=
  ⟨109, 10, 1, by norm_num⟩
private theorem exists_2040 (hnp : ¬ (6 * 2040 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2040 + 1 :=
  absurd (by norm_num : (6 * 2040 + 1).Prime) hnp
private theorem exists_2041 (_ : ¬ (6 * 2041 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2041 + 1 :=
  ⟨110, 7, 0, by norm_num⟩
private theorem exists_2042 (hnp : ¬ (6 * 2042 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2042 + 1 :=
  absurd (by norm_num : (6 * 2042 + 1).Prime) hnp
private theorem exists_2043 (_ : ¬ (6 * 2043 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2043 + 1 :=
  ⟨40, 59, 2, by norm_num⟩
private theorem exists_2044 (_ : ¬ (6 * 2044 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2044 + 1 :=
  ⟨56, 55, 1, by norm_num⟩
private theorem exists_2045 (_ : ¬ (6 * 2045 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2045 + 1 :=
  ⟨82, 43, 0, by norm_num⟩
private theorem exists_2046 (hnp : ¬ (6 * 2046 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2046 + 1 :=
  absurd (by norm_num : (6 * 2046 + 1).Prime) hnp
private theorem exists_2047 (_ : ¬ (6 * 2047 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2047 + 1 :=
  ⟨101, 26, 1, by norm_num⟩
private theorem exists_2048 (hnp : ¬ (6 * 2048 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2048 + 1 :=
  absurd (by norm_num : (6 * 2048 + 1).Prime) hnp
private theorem exists_2049 (_ : ¬ (6 * 2049 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2049 + 1 :=
  ⟨73, 48, 1, by norm_num⟩
private theorem exists_2050 (hnp : ¬ (6 * 2050 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2050 + 1 :=
  absurd (by norm_num : (6 * 2050 + 1).Prime) hnp
private theorem exists_2051 (_ : ¬ (6 * 2051 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2051 + 1 :=
  ⟨88, 39, 0, by norm_num⟩
private theorem exists_2052 (_ : ¬ (6 * 2052 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2052 + 1 :=
  ⟨109, 12, 0, by norm_num⟩
private theorem exists_2053 (_ : ¬ (6 * 2053 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2053 + 1 :=
  ⟨106, 19, 0, by norm_num⟩
private theorem exists_2054 (_ : ¬ (6 * 2054 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2054 + 1 :=
  ⟨82, 43, 1, by norm_num⟩
private theorem exists_2055 (_ : ¬ (6 * 2055 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2055 + 1 :=
  ⟨77, 46, 1, by norm_num⟩
private theorem exists_2056 (_ : ¬ (6 * 2056 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2056 + 1 :=
  ⟨103, 24, 0, by norm_num⟩
private theorem exists_2057 (hnp : ¬ (6 * 2057 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2057 + 1 :=
  absurd (by norm_num : (6 * 2057 + 1).Prime) hnp
private theorem exists_2058 (_ : ¬ (6 * 2058 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2058 + 1 :=
  ⟨46, 57, 3, by norm_num⟩
private theorem exists_2059 (_ : ¬ (6 * 2059 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2059 + 1 :=
  ⟨47, 58, 1, by norm_num⟩
private theorem exists_2060 (_ : ¬ (6 * 2060 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2060 + 1 :=
  ⟨88, 39, 1, by norm_num⟩
private theorem exists_2061 (_ : ¬ (6 * 2061 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2061 + 1 :=
  ⟨109, 12, 1, by norm_num⟩
private theorem exists_2062 (hnp : ¬ (6 * 2062 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2062 + 1 :=
  absurd (by norm_num : (6 * 2062 + 1).Prime) hnp
private theorem exists_2063 (hnp : ¬ (6 * 2063 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2063 + 1 :=
  absurd (by norm_num : (6 * 2063 + 1).Prime) hnp
private theorem exists_2064 (_ : ¬ (6 * 2064 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2064 + 1 :=
  ⟨91, 36, 2, by norm_num⟩
private theorem exists_2065 (hnp : ¬ (6 * 2065 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2065 + 1 :=
  absurd (by norm_num : (6 * 2065 + 1).Prime) hnp
private theorem exists_2066 (_ : ¬ (6 * 2066 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2066 + 1 :=
  ⟨110, 9, 1, by norm_num⟩
private theorem exists_2067 (_ : ¬ (6 * 2067 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2067 + 1 :=
  ⟨104, 23, 0, by norm_num⟩
private theorem exists_2068 (hnp : ¬ (6 * 2068 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2068 + 1 :=
  absurd (by norm_num : (6 * 2068 + 1).Prime) hnp
private theorem exists_2069 (_ : ¬ (6 * 2069 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2069 + 1 :=
  ⟨109, 4, 3, by norm_num⟩
private theorem exists_2070 (hnp : ¬ (6 * 2070 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2070 + 1 :=
  absurd (by norm_num : (6 * 2070 + 1).Prime) hnp
private theorem exists_2071 (_ : ¬ (6 * 2071 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2071 + 1 :=
  ⟨68, 51, 0, by norm_num⟩
private theorem exists_2072 (hnp : ¬ (6 * 2072 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2072 + 1 :=
  absurd (by norm_num : (6 * 2072 + 1).Prime) hnp
private theorem exists_2073 (_ : ¬ (6 * 2073 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2073 + 1 :=
  ⟨86, 41, 0, by norm_num⟩
private theorem exists_2074 (_ : ¬ (6 * 2074 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2074 + 1 :=
  ⟨22, 63, 1, by norm_num⟩
private theorem exists_2075 (hnp : ¬ (6 * 2075 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2075 + 1 :=
  absurd (by norm_num : (6 * 2075 + 1).Prime) hnp
private theorem exists_2076 (hnp : ¬ (6 * 2076 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2076 + 1 :=
  absurd (by norm_num : (6 * 2076 + 1).Prime) hnp
private theorem exists_2077 (_ : ¬ (6 * 2077 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2077 + 1 :=
  ⟨110, 11, 0, by norm_num⟩
private theorem exists_2078 (_ : ¬ (6 * 2078 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2078 + 1 :=
  ⟨109, 14, 0, by norm_num⟩
private theorem exists_2079 (_ : ¬ (6 * 2079 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2079 + 1 :=
  ⟨80, 45, 0, by norm_num⟩
private theorem exists_2080 (_ : ¬ (6 * 2080 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2080 + 1 :=
  ⟨97, 32, 0, by norm_num⟩
private theorem exists_2081 (hnp : ¬ (6 * 2081 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2081 + 1 :=
  absurd (by norm_num : (6 * 2081 + 1).Prime) hnp
private theorem exists_2082 (_ : ¬ (6 * 2082 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2082 + 1 :=
  ⟨95, 34, 0, by norm_num⟩
private theorem exists_2083 (_ : ¬ (6 * 2083 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2083 + 1 :=
  ⟨49, 54, 5, by norm_num⟩
private theorem exists_2084 (_ : ¬ (6 * 2084 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2084 + 1 :=
  ⟨52, 57, 1, by norm_num⟩
private theorem exists_2085 (hnp : ¬ (6 * 2085 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2085 + 1 :=
  absurd (by norm_num : (6 * 2085 + 1).Prime) hnp
private theorem exists_2086 (hnp : ¬ (6 * 2086 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2086 + 1 :=
  absurd (by norm_num : (6 * 2086 + 1).Prime) hnp
private theorem exists_2087 (_ : ¬ (6 * 2087 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2087 + 1 :=
  ⟨100, 29, 0, by norm_num⟩
private theorem exists_2088 (_ : ¬ (6 * 2088 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2088 + 1 :=
  ⟨80, 45, 1, by norm_num⟩
private theorem exists_2089 (_ : ¬ (6 * 2089 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2089 + 1 :=
  ⟨97, 32, 1, by norm_num⟩
private theorem exists_2090 (hnp : ¬ (6 * 2090 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2090 + 1 :=
  absurd (by norm_num : (6 * 2090 + 1).Prime) hnp
private theorem exists_2091 (hnp : ¬ (6 * 2091 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2091 + 1 :=
  absurd (by norm_num : (6 * 2091 + 1).Prime) hnp
private theorem exists_2092 (hnp : ¬ (6 * 2092 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2092 + 1 :=
  absurd (by norm_num : (6 * 2092 + 1).Prime) hnp
private theorem exists_2093 (_ : ¬ (6 * 2093 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2093 + 1 :=
  ⟨106, 21, 0, by norm_num⟩
private theorem exists_2094 (_ : ¬ (6 * 2094 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2094 + 1 :=
  ⟨94, 35, 1, by norm_num⟩
private theorem exists_2095 (_ : ¬ (6 * 2095 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2095 + 1 :=
  ⟨112, 3, 0, by norm_num⟩
private theorem exists_2096 (hnp : ¬ (6 * 2096 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2096 + 1 :=
  absurd (by norm_num : (6 * 2096 + 1).Prime) hnp
private theorem exists_2097 (hnp : ¬ (6 * 2097 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2097 + 1 :=
  absurd (by norm_num : (6 * 2097 + 1).Prime) hnp
private theorem exists_2098 (hnp : ¬ (6 * 2098 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2098 + 1 :=
  absurd (by norm_num : (6 * 2098 + 1).Prime) hnp
private theorem exists_2099 (_ : ¬ (6 * 2099 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2099 + 1 :=
  ⟨71, 50, 1, by norm_num⟩
private theorem exists_2100 (hnp : ¬ (6 * 2100 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2100 + 1 :=
  absurd (by norm_num : (6 * 2100 + 1).Prime) hnp
private theorem exists_2101 (_ : ¬ (6 * 2101 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2101 + 1 :=
  ⟨110, 13, 0, by norm_num⟩
private theorem exists_2102 (hnp : ¬ (6 * 2102 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2102 + 1 :=
  absurd (by norm_num : (6 * 2102 + 1).Prime) hnp
private theorem exists_2103 (hnp : ¬ (6 * 2103 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2103 + 1 :=
  absurd (by norm_num : (6 * 2103 + 1).Prime) hnp
private theorem exists_2104 (_ : ¬ (6 * 2104 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2104 + 1 :=
  ⟨112, 3, 1, by norm_num⟩
private theorem exists_2105 (_ : ¬ (6 * 2105 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2105 + 1 :=
  ⟨17, 64, 1, by norm_num⟩
private theorem exists_2106 (hnp : ¬ (6 * 2106 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2106 + 1 :=
  absurd (by norm_num : (6 * 2106 + 1).Prime) hnp
private theorem exists_2107 (_ : ¬ (6 * 2107 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2107 + 1 :=
  ⟨79, 46, 1, by norm_num⟩
private theorem exists_2108 (_ : ¬ (6 * 2108 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2108 + 1 :=
  ⟨109, 16, 0, by norm_num⟩
private theorem exists_2109 (_ : ¬ (6 * 2109 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2109 + 1 :=
  ⟨67, 52, 1, by norm_num⟩
private theorem exists_2110 (_ : ¬ (6 * 2110 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2110 + 1 :=
  ⟨110, 13, 1, by norm_num⟩
private theorem exists_2111 (_ : ¬ (6 * 2111 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2111 + 1 :=
  ⟨91, 38, 1, by norm_num⟩
private theorem exists_2112 (_ : ¬ (6 * 2112 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2112 + 1 :=
  ⟨112, 5, 1, by norm_num⟩
private theorem exists_2113 (_ : ¬ (6 * 2113 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2113 + 1 :=
  ⟨74, 49, 0, by norm_num⟩
private theorem exists_2114 (_ : ¬ (6 * 2114 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2114 + 1 :=
  ⟨109, 14, 2, by norm_num⟩
private theorem exists_2115 (_ : ¬ (6 * 2115 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2115 + 1 :=
  ⟨112, 7, 0, by norm_num⟩
private theorem exists_2116 (hnp : ¬ (6 * 2116 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2116 + 1 :=
  absurd (by norm_num : (6 * 2116 + 1).Prime) hnp
private theorem exists_2117 (hnp : ¬ (6 * 2117 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2117 + 1 :=
  absurd (by norm_num : (6 * 2117 + 1).Prime) hnp
private theorem exists_2118 (_ : ¬ (6 * 2118 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2118 + 1 :=
  ⟨95, 34, 2, by norm_num⟩
private theorem exists_2119 (_ : ¬ (6 * 2119 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2119 + 1 :=
  ⟨101, 26, 3, by norm_num⟩
private theorem exists_2120 (hnp : ¬ (6 * 2120 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2120 + 1 :=
  absurd (by norm_num : (6 * 2120 + 1).Prime) hnp
private theorem exists_2121 (_ : ¬ (6 * 2121 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2121 + 1 :=
  ⟨94, 35, 2, by norm_num⟩
private theorem exists_2122 (_ : ¬ (6 * 2122 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2122 + 1 :=
  ⟨74, 49, 1, by norm_num⟩
private theorem exists_2123 (hnp : ¬ (6 * 2123 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2123 + 1 :=
  absurd (by norm_num : (6 * 2123 + 1).Prime) hnp
private theorem exists_2124 (_ : ¬ (6 * 2124 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2124 + 1 :=
  ⟨112, 7, 1, by norm_num⟩
private theorem exists_2125 (_ : ¬ (6 * 2125 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2125 + 1 :=
  ⟨83, 44, 1, by norm_num⟩
private theorem exists_2126 (hnp : ¬ (6 * 2126 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2126 + 1 :=
  absurd (by norm_num : (6 * 2126 + 1).Prime) hnp
private theorem exists_2127 (hnp : ¬ (6 * 2127 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2127 + 1 :=
  absurd (by norm_num : (6 * 2127 + 1).Prime) hnp
private theorem exists_2128 (_ : ¬ (6 * 2128 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2128 + 1 :=
  ⟨113, 0, 0, by norm_num⟩
private theorem exists_2129 (_ : ¬ (6 * 2129 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2129 + 1 :=
  ⟨110, 15, 0, by norm_num⟩
private theorem exists_2130 (hnp : ¬ (6 * 2130 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2130 + 1 :=
  absurd (by norm_num : (6 * 2130 + 1).Prime) hnp
private theorem exists_2131 (_ : ¬ (6 * 2131 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2131 + 1 :=
  ⟨112, 9, 0, by norm_num⟩
private theorem exists_2132 (_ : ¬ (6 * 2132 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2132 + 1 :=
  ⟨8, 65, 1, by norm_num⟩
private theorem exists_2133 (hnp : ¬ (6 * 2133 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2133 + 1 :=
  absurd (by norm_num : (6 * 2133 + 1).Prime) hnp
private theorem exists_2134 (_ : ¬ (6 * 2134 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2134 + 1 :=
  ⟨79, 46, 2, by norm_num⟩
private theorem exists_2135 (_ : ¬ (6 * 2135 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2135 + 1 :=
  ⟨35, 62, 1, by norm_num⟩
private theorem exists_2136 (_ : ¬ (6 * 2136 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2136 + 1 :=
  ⟨113, 4, 0, by norm_num⟩
private theorem exists_2137 (hnp : ¬ (6 * 2137 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2137 + 1 :=
  absurd (by norm_num : (6 * 2137 + 1).Prime) hnp
private theorem exists_2138 (hnp : ¬ (6 * 2138 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2138 + 1 :=
  absurd (by norm_num : (6 * 2138 + 1).Prime) hnp
private theorem exists_2139 (_ : ¬ (6 * 2139 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2139 + 1 :=
  ⟨113, 2, 1, by norm_num⟩
private theorem exists_2140 (hnp : ¬ (6 * 2140 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2140 + 1 :=
  absurd (by norm_num : (6 * 2140 + 1).Prime) hnp
private theorem exists_2141 (_ : ¬ (6 * 2141 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2141 + 1 :=
  ⟨107, 4, 5, by norm_num⟩
private theorem exists_2142 (hnp : ¬ (6 * 2142 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2142 + 1 :=
  absurd (by norm_num : (6 * 2142 + 1).Prime) hnp
private theorem exists_2143 (_ : ¬ (6 * 2143 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2143 + 1 :=
  ⟨29, 62, 3, by norm_num⟩
private theorem exists_2144 (_ : ¬ (6 * 2144 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2144 + 1 :=
  ⟨109, 16, 2, by norm_num⟩
private theorem exists_2145 (_ : ¬ (6 * 2145 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2145 + 1 :=
  ⟨98, 33, 0, by norm_num⟩
private theorem exists_2146 (_ : ¬ (6 * 2146 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2146 + 1 :=
  ⟨113, 6, 0, by norm_num⟩
private theorem exists_2147 (_ : ¬ (6 * 2147 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2147 + 1 :=
  ⟨100, 31, 0, by norm_num⟩
private theorem exists_2148 (hnp : ¬ (6 * 2148 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2148 + 1 :=
  absurd (by norm_num : (6 * 2148 + 1).Prime) hnp
private theorem exists_2149 (_ : ¬ (6 * 2149 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2149 + 1 :=
  ⟨77, 48, 1, by norm_num⟩
private theorem exists_2150 (_ : ¬ (6 * 2150 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2150 + 1 :=
  ⟨107, 22, 0, by norm_num⟩
private theorem exists_2151 (hnp : ¬ (6 * 2151 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2151 + 1 :=
  absurd (by norm_num : (6 * 2151 + 1).Prime) hnp
private theorem exists_2152 (_ : ¬ (6 * 2152 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2152 + 1 :=
  ⟨95, 36, 0, by norm_num⟩
private theorem exists_2153 (hnp : ¬ (6 * 2153 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2153 + 1 :=
  absurd (by norm_num : (6 * 2153 + 1).Prime) hnp
private theorem exists_2154 (_ : ¬ (6 * 2154 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2154 + 1 :=
  ⟨98, 33, 1, by norm_num⟩
private theorem exists_2155 (_ : ¬ (6 * 2155 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2155 + 1 :=
  ⟨32, 63, 0, by norm_num⟩
private theorem exists_2156 (_ : ¬ (6 * 2156 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2156 + 1 :=
  ⟨100, 31, 1, by norm_num⟩
private theorem exists_2157 (_ : ¬ (6 * 2157 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2157 + 1 :=
  ⟨94, 37, 0, by norm_num⟩
private theorem exists_2158 (_ : ¬ (6 * 2158 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2158 + 1 :=
  ⟨110, 11, 3, by norm_num⟩
private theorem exists_2159 (_ : ¬ (6 * 2159 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2159 + 1 :=
  ⟨107, 22, 1, by norm_num⟩
private theorem exists_2160 (_ : ¬ (6 * 2160 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2160 + 1 :=
  ⟨113, 8, 0, by norm_num⟩
private theorem exists_2161 (hnp : ¬ (6 * 2161 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2161 + 1 :=
  absurd (by norm_num : (6 * 2161 + 1).Prime) hnp
private theorem exists_2162 (hnp : ¬ (6 * 2162 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2162 + 1 :=
  absurd (by norm_num : (6 * 2162 + 1).Prime) hnp
private theorem exists_2163 (hnp : ¬ (6 * 2163 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2163 + 1 :=
  absurd (by norm_num : (6 * 2163 + 1).Prime) hnp
private theorem exists_2164 (_ : ¬ (6 * 2164 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2164 + 1 :=
  ⟨32, 63, 1, by norm_num⟩
private theorem exists_2165 (_ : ¬ (6 * 2165 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2165 + 1 :=
  ⟨110, 15, 2, by norm_num⟩
private theorem exists_2166 (_ : ¬ (6 * 2166 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2166 + 1 :=
  ⟨94, 37, 1, by norm_num⟩
private theorem exists_2167 (hnp : ¬ (6 * 2167 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2167 + 1 :=
  absurd (by norm_num : (6 * 2167 + 1).Prime) hnp
private theorem exists_2168 (hnp : ¬ (6 * 2168 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2168 + 1 :=
  absurd (by norm_num : (6 * 2168 + 1).Prime) hnp
private theorem exists_2169 (_ : ¬ (6 * 2169 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2169 + 1 :=
  ⟨113, 8, 1, by norm_num⟩
private theorem exists_2170 (_ : ¬ (6 * 2170 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2170 + 1 :=
  ⟨110, 17, 1, by norm_num⟩
private theorem exists_2171 (_ : ¬ (6 * 2171 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2171 + 1 :=
  ⟨92, 39, 0, by norm_num⟩
private theorem exists_2172 (hnp : ¬ (6 * 2172 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2172 + 1 :=
  absurd (by norm_num : (6 * 2172 + 1).Prime) hnp
private theorem exists_2173 (_ : ¬ (6 * 2173 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2173 + 1 :=
  ⟨106, 23, 2, by norm_num⟩
private theorem exists_2174 (_ : ¬ (6 * 2174 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2174 + 1 :=
  ⟨73, 50, 2, by norm_num⟩
private theorem exists_2175 (_ : ¬ (6 * 2175 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2175 + 1 :=
  ⟨112, 13, 0, by norm_num⟩
private theorem exists_2176 (_ : ¬ (6 * 2176 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2176 + 1 :=
  ⟨104, 27, 1, by norm_num⟩
private theorem exists_2177 (hnp : ¬ (6 * 2177 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2177 + 1 :=
  absurd (by norm_num : (6 * 2177 + 1).Prime) hnp
private theorem exists_2178 (_ : ¬ (6 * 2178 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2178 + 1 :=
  ⟨113, 10, 0, by norm_num⟩
private theorem exists_2179 (_ : ¬ (6 * 2179 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2179 + 1 :=
  ⟨20, 65, 0, by norm_num⟩
private theorem exists_2180 (_ : ¬ (6 * 2180 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2180 + 1 :=
  ⟨109, 20, 0, by norm_num⟩
private theorem exists_2181 (_ : ¬ (6 * 2181 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2181 + 1 :=
  ⟨85, 44, 1, by norm_num⟩
private theorem exists_2182 (hnp : ¬ (6 * 2182 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2182 + 1 :=
  absurd (by norm_num : (6 * 2182 + 1).Prime) hnp
private theorem exists_2183 (hnp : ¬ (6 * 2183 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2183 + 1 :=
  absurd (by norm_num : (6 * 2183 + 1).Prime) hnp
private theorem exists_2184 (_ : ¬ (6 * 2184 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2184 + 1 :=
  ⟨112, 13, 1, by norm_num⟩
private theorem exists_2185 (_ : ¬ (6 * 2185 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2185 + 1 :=
  ⟨106, 25, 0, by norm_num⟩
private theorem exists_2186 (_ : ¬ (6 * 2186 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2186 + 1 :=
  ⟨55, 58, 0, by norm_num⟩
private theorem exists_2187 (_ : ¬ (6 * 2187 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2187 + 1 :=
  ⟨113, 10, 1, by norm_num⟩
private theorem exists_2188 (_ : ¬ (6 * 2188 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2188 + 1 :=
  ⟨61, 56, 0, by norm_num⟩
private theorem exists_2189 (_ : ¬ (6 * 2189 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2189 + 1 :=
  ⟨109, 20, 1, by norm_num⟩
private theorem exists_2190 (_ : ¬ (6 * 2190 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2190 + 1 :=
  ⟨77, 46, 4, by norm_num⟩
private theorem exists_2191 (hnp : ¬ (6 * 2191 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2191 + 1 :=
  absurd (by norm_num : (6 * 2191 + 1).Prime) hnp
private theorem exists_2192 (_ : ¬ (6 * 2192 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2192 + 1 :=
  ⟨79, 48, 0, by norm_num⟩
private theorem exists_2193 (hnp : ¬ (6 * 2193 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2193 + 1 :=
  absurd (by norm_num : (6 * 2193 + 1).Prime) hnp
private theorem exists_2194 (_ : ¬ (6 * 2194 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2194 + 1 :=
  ⟨106, 25, 1, by norm_num⟩
private theorem exists_2195 (hnp : ¬ (6 * 2195 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2195 + 1 :=
  absurd (by norm_num : (6 * 2195 + 1).Prime) hnp
private theorem exists_2196 (hnp : ¬ (6 * 2196 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2196 + 1 :=
  absurd (by norm_num : (6 * 2196 + 1).Prime) hnp
private theorem exists_2197 (hnp : ¬ (6 * 2197 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2197 + 1 :=
  absurd (by norm_num : (6 * 2197 + 1).Prime) hnp
private theorem exists_2198 (_ : ¬ (6 * 2198 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2198 + 1 :=
  ⟨11, 66, 0, by norm_num⟩
private theorem exists_2199 (_ : ¬ (6 * 2199 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2199 + 1 :=
  ⟨76, 49, 2, by norm_num⟩
private theorem exists_2200 (_ : ¬ (6 * 2200 + 1).Prime) : ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * 2200 + 1 :=
  ⟨113, 12, 0, by norm_num⟩
private theorem exists_block_2001_2020 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 2020) (hnp : ¬ (6 * n + 1).Prime) :
    ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * n + 1 := by
  interval_cases n
  · exact exists_2001 hnp
  · exact exists_2002 hnp
  · exact exists_2003 hnp
  · exact exists_2004 hnp
  · exact exists_2005 hnp
  · exact exists_2006 hnp
  · exact exists_2007 hnp
  · exact exists_2008 hnp
  · exact exists_2009 hnp
  · exact exists_2010 hnp
  · exact exists_2011 hnp
  · exact exists_2012 hnp
  · exact exists_2013 hnp
  · exact exists_2014 hnp
  · exact exists_2015 hnp
  · exact exists_2016 hnp
  · exact exists_2017 hnp
  · exact exists_2018 hnp
  · exact exists_2019 hnp
  · exact exists_2020 hnp
private theorem exists_block_2021_2040 (n : ℕ) (hlo : 2021 ≤ n) (hhi : n ≤ 2040) (hnp : ¬ (6 * n + 1).Prime) :
    ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * n + 1 := by
  interval_cases n
  · exact exists_2021 hnp
  · exact exists_2022 hnp
  · exact exists_2023 hnp
  · exact exists_2024 hnp
  · exact exists_2025 hnp
  · exact exists_2026 hnp
  · exact exists_2027 hnp
  · exact exists_2028 hnp
  · exact exists_2029 hnp
  · exact exists_2030 hnp
  · exact exists_2031 hnp
  · exact exists_2032 hnp
  · exact exists_2033 hnp
  · exact exists_2034 hnp
  · exact exists_2035 hnp
  · exact exists_2036 hnp
  · exact exists_2037 hnp
  · exact exists_2038 hnp
  · exact exists_2039 hnp
  · exact exists_2040 hnp
private theorem exists_block_2041_2060 (n : ℕ) (hlo : 2041 ≤ n) (hhi : n ≤ 2060) (hnp : ¬ (6 * n + 1).Prime) :
    ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * n + 1 := by
  interval_cases n
  · exact exists_2041 hnp
  · exact exists_2042 hnp
  · exact exists_2043 hnp
  · exact exists_2044 hnp
  · exact exists_2045 hnp
  · exact exists_2046 hnp
  · exact exists_2047 hnp
  · exact exists_2048 hnp
  · exact exists_2049 hnp
  · exact exists_2050 hnp
  · exact exists_2051 hnp
  · exact exists_2052 hnp
  · exact exists_2053 hnp
  · exact exists_2054 hnp
  · exact exists_2055 hnp
  · exact exists_2056 hnp
  · exact exists_2057 hnp
  · exact exists_2058 hnp
  · exact exists_2059 hnp
  · exact exists_2060 hnp
private theorem exists_block_2061_2080 (n : ℕ) (hlo : 2061 ≤ n) (hhi : n ≤ 2080) (hnp : ¬ (6 * n + 1).Prime) :
    ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * n + 1 := by
  interval_cases n
  · exact exists_2061 hnp
  · exact exists_2062 hnp
  · exact exists_2063 hnp
  · exact exists_2064 hnp
  · exact exists_2065 hnp
  · exact exists_2066 hnp
  · exact exists_2067 hnp
  · exact exists_2068 hnp
  · exact exists_2069 hnp
  · exact exists_2070 hnp
  · exact exists_2071 hnp
  · exact exists_2072 hnp
  · exact exists_2073 hnp
  · exact exists_2074 hnp
  · exact exists_2075 hnp
  · exact exists_2076 hnp
  · exact exists_2077 hnp
  · exact exists_2078 hnp
  · exact exists_2079 hnp
  · exact exists_2080 hnp
private theorem exists_block_2081_2100 (n : ℕ) (hlo : 2081 ≤ n) (hhi : n ≤ 2100) (hnp : ¬ (6 * n + 1).Prime) :
    ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * n + 1 := by
  interval_cases n
  · exact exists_2081 hnp
  · exact exists_2082 hnp
  · exact exists_2083 hnp
  · exact exists_2084 hnp
  · exact exists_2085 hnp
  · exact exists_2086 hnp
  · exact exists_2087 hnp
  · exact exists_2088 hnp
  · exact exists_2089 hnp
  · exact exists_2090 hnp
  · exact exists_2091 hnp
  · exact exists_2092 hnp
  · exact exists_2093 hnp
  · exact exists_2094 hnp
  · exact exists_2095 hnp
  · exact exists_2096 hnp
  · exact exists_2097 hnp
  · exact exists_2098 hnp
  · exact exists_2099 hnp
  · exact exists_2100 hnp
private theorem exists_block_2101_2120 (n : ℕ) (hlo : 2101 ≤ n) (hhi : n ≤ 2120) (hnp : ¬ (6 * n + 1).Prime) :
    ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * n + 1 := by
  interval_cases n
  · exact exists_2101 hnp
  · exact exists_2102 hnp
  · exact exists_2103 hnp
  · exact exists_2104 hnp
  · exact exists_2105 hnp
  · exact exists_2106 hnp
  · exact exists_2107 hnp
  · exact exists_2108 hnp
  · exact exists_2109 hnp
  · exact exists_2110 hnp
  · exact exists_2111 hnp
  · exact exists_2112 hnp
  · exact exists_2113 hnp
  · exact exists_2114 hnp
  · exact exists_2115 hnp
  · exact exists_2116 hnp
  · exact exists_2117 hnp
  · exact exists_2118 hnp
  · exact exists_2119 hnp
  · exact exists_2120 hnp
private theorem exists_block_2121_2140 (n : ℕ) (hlo : 2121 ≤ n) (hhi : n ≤ 2140) (hnp : ¬ (6 * n + 1).Prime) :
    ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * n + 1 := by
  interval_cases n
  · exact exists_2121 hnp
  · exact exists_2122 hnp
  · exact exists_2123 hnp
  · exact exists_2124 hnp
  · exact exists_2125 hnp
  · exact exists_2126 hnp
  · exact exists_2127 hnp
  · exact exists_2128 hnp
  · exact exists_2129 hnp
  · exact exists_2130 hnp
  · exact exists_2131 hnp
  · exact exists_2132 hnp
  · exact exists_2133 hnp
  · exact exists_2134 hnp
  · exact exists_2135 hnp
  · exact exists_2136 hnp
  · exact exists_2137 hnp
  · exact exists_2138 hnp
  · exact exists_2139 hnp
  · exact exists_2140 hnp
private theorem exists_block_2141_2160 (n : ℕ) (hlo : 2141 ≤ n) (hhi : n ≤ 2160) (hnp : ¬ (6 * n + 1).Prime) :
    ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * n + 1 := by
  interval_cases n
  · exact exists_2141 hnp
  · exact exists_2142 hnp
  · exact exists_2143 hnp
  · exact exists_2144 hnp
  · exact exists_2145 hnp
  · exact exists_2146 hnp
  · exact exists_2147 hnp
  · exact exists_2148 hnp
  · exact exists_2149 hnp
  · exact exists_2150 hnp
  · exact exists_2151 hnp
  · exact exists_2152 hnp
  · exact exists_2153 hnp
  · exact exists_2154 hnp
  · exact exists_2155 hnp
  · exact exists_2156 hnp
  · exact exists_2157 hnp
  · exact exists_2158 hnp
  · exact exists_2159 hnp
  · exact exists_2160 hnp
private theorem exists_block_2161_2180 (n : ℕ) (hlo : 2161 ≤ n) (hhi : n ≤ 2180) (hnp : ¬ (6 * n + 1).Prime) :
    ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * n + 1 := by
  interval_cases n
  · exact exists_2161 hnp
  · exact exists_2162 hnp
  · exact exists_2163 hnp
  · exact exists_2164 hnp
  · exact exists_2165 hnp
  · exact exists_2166 hnp
  · exact exists_2167 hnp
  · exact exists_2168 hnp
  · exact exists_2169 hnp
  · exact exists_2170 hnp
  · exact exists_2171 hnp
  · exact exists_2172 hnp
  · exact exists_2173 hnp
  · exact exists_2174 hnp
  · exact exists_2175 hnp
  · exact exists_2176 hnp
  · exact exists_2177 hnp
  · exact exists_2178 hnp
  · exact exists_2179 hnp
  · exact exists_2180 hnp
private theorem exists_block_2181_2200 (n : ℕ) (hlo : 2181 ≤ n) (hhi : n ≤ 2200) (hnp : ¬ (6 * n + 1).Prime) :
    ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * n + 1 := by
  interval_cases n
  · exact exists_2181 hnp
  · exact exists_2182 hnp
  · exact exists_2183 hnp
  · exact exists_2184 hnp
  · exact exists_2185 hnp
  · exact exists_2186 hnp
  · exact exists_2187 hnp
  · exact exists_2188 hnp
  · exact exists_2189 hnp
  · exact exists_2190 hnp
  · exact exists_2191 hnp
  · exact exists_2192 hnp
  · exact exists_2193 hnp
  · exact exists_2194 hnp
  · exact exists_2195 hnp
  · exact exists_2196 hnp
  · exact exists_2197 hnp
  · exact exists_2198 hnp
  · exact exists_2199 hnp
  · exact exists_2200 hnp

private theorem exists_of_range (n : ℕ) (hn : 2000 < n) (hN : n ≤ 2200) (hnp : ¬ (6 * n + 1).Prime) :
    ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * n + 1 := by
  rcases Nat.lt_or_ge n 2021 with h2021 | h2021
  · exact exists_block_2001_2020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2021) hnp
  rcases Nat.lt_or_ge n 2041 with h2041 | h2041
  · exact exists_block_2021_2040 n h2021 (Nat.lt_succ_iff.mp h2041) hnp
  rcases Nat.lt_or_ge n 2061 with h2061 | h2061
  · exact exists_block_2041_2060 n h2041 (Nat.lt_succ_iff.mp h2061) hnp
  rcases Nat.lt_or_ge n 2081 with h2081 | h2081
  · exact exists_block_2061_2080 n h2061 (Nat.lt_succ_iff.mp h2081) hnp
  rcases Nat.lt_or_ge n 2101 with h2101 | h2101
  · exact exists_block_2081_2100 n h2081 (Nat.lt_succ_iff.mp h2101) hnp
  rcases Nat.lt_or_ge n 2121 with h2121 | h2121
  · exact exists_block_2101_2120 n h2101 (Nat.lt_succ_iff.mp h2121) hnp
  rcases Nat.lt_or_ge n 2141 with h2141 | h2141
  · exact exists_block_2121_2140 n h2121 (Nat.lt_succ_iff.mp h2141) hnp
  rcases Nat.lt_or_ge n 2161 with h2161 | h2161
  · exact exists_block_2141_2160 n h2141 (Nat.lt_succ_iff.mp h2161) hnp
  rcases Nat.lt_or_ge n 2181 with h2181 | h2181
  · exact exists_block_2161_2180 n h2161 (Nat.lt_succ_iff.mp h2181) hnp
  exact exists_block_2181_2200 n h2181 hN hnp

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ (6 * n + 1).Prime → 2000 < n → n ≤ 2200 → ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * n + 1

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ (6 * n + 1).Prime → 2200 < n → ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * n + 1

theorem H1_holds : H1 := by
  intro n _ hnp hn hN
  exact exists_of_range n hn hN hnp

theorem main : H1 → H2 → OMA.R_oeis_a286885_R1_H2_R1.H2 := by
  intro h1 h2 n h0 hnp hn
  rcases Nat.lt_or_ge 2200 n with h | h
  · exact h2 n h0 hnp h
  · exact h1 n h0 hnp hn h

end OMA.R_oeis_a286885_R1_H2_R1_H2_R1
