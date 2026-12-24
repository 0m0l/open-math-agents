import OMAReductions.R_oeis_a352627_R1_H3_R1
import Mathlib

/-
  Every n with 2000 ≤ n ≤ 2149: if n ≡ 3 mod 8, n = a^2 + 2b^2 + c^4 + 4d^4 + c^2d^2.
  The leftover is every n > 2149.
-/

namespace OMA.R_oeis_a352627_R1_H3_R1_H1_R1

private theorem exists_2000 (hm : 2000 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2000 :=
  absurd hm (by decide)
private theorem exists_2001 (hm : 2001 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2001 :=
  absurd hm (by decide)
private theorem exists_2002 (hm : 2002 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2002 :=
  absurd hm (by decide)
private theorem exists_2003 (hm : 2003 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2003 :=
  ⟨9, 31, 0, 0, by norm_num⟩
private theorem exists_2004 (hm : 2004 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2004 :=
  absurd hm (by decide)
private theorem exists_2005 (hm : 2005 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2005 :=
  absurd hm (by decide)
private theorem exists_2006 (hm : 2006 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2006 :=
  absurd hm (by decide)
private theorem exists_2007 (hm : 2007 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2007 :=
  absurd hm (by decide)
private theorem exists_2008 (hm : 2008 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2008 :=
  absurd hm (by decide)
private theorem exists_2009 (hm : 2009 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2009 :=
  absurd hm (by decide)
private theorem exists_2010 (hm : 2010 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2010 :=
  absurd hm (by decide)
private theorem exists_2011 (hm : 2011 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2011 :=
  ⟨43, 9, 0, 0, by norm_num⟩
private theorem exists_2012 (hm : 2012 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2012 :=
  absurd hm (by decide)
private theorem exists_2013 (hm : 2013 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2013 :=
  absurd hm (by decide)
private theorem exists_2014 (hm : 2014 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2014 :=
  absurd hm (by decide)
private theorem exists_2015 (hm : 2015 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2015 :=
  absurd hm (by decide)
private theorem exists_2016 (hm : 2016 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2016 :=
  absurd hm (by decide)
private theorem exists_2017 (hm : 2017 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2017 :=
  absurd hm (by decide)
private theorem exists_2018 (hm : 2018 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2018 :=
  absurd hm (by decide)
private theorem exists_2019 (hm : 2019 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2019 :=
  ⟨41, 13, 0, 0, by norm_num⟩
private theorem exists_2020 (hm : 2020 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2020 :=
  absurd hm (by decide)
private theorem exists_2021 (hm : 2021 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2021 :=
  absurd hm (by decide)
private theorem exists_2022 (hm : 2022 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2022 :=
  absurd hm (by decide)
private theorem exists_2023 (hm : 2023 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2023 :=
  absurd hm (by decide)
private theorem exists_2024 (hm : 2024 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2024 :=
  absurd hm (by decide)
private theorem exists_2025 (hm : 2025 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2025 :=
  absurd hm (by decide)
private theorem exists_2026 (hm : 2026 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2026 :=
  absurd hm (by decide)
private theorem exists_2027 (hm : 2027 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2027 :=
  ⟨45, 1, 0, 0, by norm_num⟩
private theorem exists_2028 (hm : 2028 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2028 :=
  absurd hm (by decide)
private theorem exists_2029 (hm : 2029 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2029 :=
  absurd hm (by decide)
private theorem exists_2030 (hm : 2030 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2030 :=
  absurd hm (by decide)
private theorem exists_2031 (hm : 2031 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2031 :=
  absurd hm (by decide)
private theorem exists_2032 (hm : 2032 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2032 :=
  absurd hm (by decide)
private theorem exists_2033 (hm : 2033 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2033 :=
  absurd hm (by decide)
private theorem exists_2034 (hm : 2034 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2034 :=
  absurd hm (by decide)
private theorem exists_2035 (hm : 2035 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2035 :=
  ⟨39, 15, 0, 2, by norm_num⟩
private theorem exists_2036 (hm : 2036 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2036 :=
  absurd hm (by decide)
private theorem exists_2037 (hm : 2037 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2037 :=
  absurd hm (by decide)
private theorem exists_2038 (hm : 2038 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2038 :=
  absurd hm (by decide)
private theorem exists_2039 (hm : 2039 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2039 :=
  absurd hm (by decide)
private theorem exists_2040 (hm : 2040 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2040 :=
  absurd hm (by decide)
private theorem exists_2041 (hm : 2041 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2041 :=
  absurd hm (by decide)
private theorem exists_2042 (hm : 2042 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2042 :=
  absurd hm (by decide)
private theorem exists_2043 (hm : 2043 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2043 :=
  ⟨45, 3, 0, 0, by norm_num⟩
private theorem exists_2044 (hm : 2044 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2044 :=
  absurd hm (by decide)
private theorem exists_2045 (hm : 2045 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2045 :=
  absurd hm (by decide)
private theorem exists_2046 (hm : 2046 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2046 :=
  absurd hm (by decide)
private theorem exists_2047 (hm : 2047 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2047 :=
  absurd hm (by decide)
private theorem exists_2048 (hm : 2048 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2048 :=
  absurd hm (by decide)
private theorem exists_2049 (hm : 2049 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2049 :=
  absurd hm (by decide)
private theorem exists_2050 (hm : 2050 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2050 :=
  absurd hm (by decide)
private theorem exists_2051 (hm : 2051 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2051 :=
  ⟨23, 27, 0, 2, by norm_num⟩
private theorem exists_2052 (hm : 2052 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2052 :=
  absurd hm (by decide)
private theorem exists_2053 (hm : 2053 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2053 :=
  absurd hm (by decide)
private theorem exists_2054 (hm : 2054 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2054 :=
  absurd hm (by decide)
private theorem exists_2055 (hm : 2055 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2055 :=
  absurd hm (by decide)
private theorem exists_2056 (hm : 2056 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2056 :=
  absurd hm (by decide)
private theorem exists_2057 (hm : 2057 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2057 :=
  absurd hm (by decide)
private theorem exists_2058 (hm : 2058 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2058 :=
  absurd hm (by decide)
private theorem exists_2059 (hm : 2059 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2059 :=
  ⟨45, 3, 2, 0, by norm_num⟩
private theorem exists_2060 (hm : 2060 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2060 :=
  absurd hm (by decide)
private theorem exists_2061 (hm : 2061 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2061 :=
  absurd hm (by decide)
private theorem exists_2062 (hm : 2062 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2062 :=
  absurd hm (by decide)
private theorem exists_2063 (hm : 2063 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2063 :=
  absurd hm (by decide)
private theorem exists_2064 (hm : 2064 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2064 :=
  absurd hm (by decide)
private theorem exists_2065 (hm : 2065 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2065 :=
  absurd hm (by decide)
private theorem exists_2066 (hm : 2066 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2066 :=
  absurd hm (by decide)
private theorem exists_2067 (hm : 2067 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2067 :=
  ⟨9, 31, 0, 2, by norm_num⟩
private theorem exists_2068 (hm : 2068 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2068 :=
  absurd hm (by decide)
private theorem exists_2069 (hm : 2069 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2069 :=
  absurd hm (by decide)
private theorem exists_2070 (hm : 2070 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2070 :=
  absurd hm (by decide)
private theorem exists_2071 (hm : 2071 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2071 :=
  absurd hm (by decide)
private theorem exists_2072 (hm : 2072 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2072 :=
  absurd hm (by decide)
private theorem exists_2073 (hm : 2073 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2073 :=
  absurd hm (by decide)
private theorem exists_2074 (hm : 2074 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2074 :=
  absurd hm (by decide)
private theorem exists_2075 (hm : 2075 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2075 :=
  ⟨45, 5, 0, 0, by norm_num⟩
private theorem exists_2076 (hm : 2076 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2076 :=
  absurd hm (by decide)
private theorem exists_2077 (hm : 2077 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2077 :=
  absurd hm (by decide)
private theorem exists_2078 (hm : 2078 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2078 :=
  absurd hm (by decide)
private theorem exists_2079 (hm : 2079 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2079 :=
  absurd hm (by decide)
private theorem exists_2080 (hm : 2080 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2080 :=
  absurd hm (by decide)
private theorem exists_2081 (hm : 2081 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2081 :=
  absurd hm (by decide)
private theorem exists_2082 (hm : 2082 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2082 :=
  absurd hm (by decide)
private theorem exists_2083 (hm : 2083 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2083 :=
  ⟨25, 27, 0, 0, by norm_num⟩
private theorem exists_2084 (hm : 2084 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2084 :=
  absurd hm (by decide)
private theorem exists_2085 (hm : 2085 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2085 :=
  absurd hm (by decide)
private theorem exists_2086 (hm : 2086 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2086 :=
  absurd hm (by decide)
private theorem exists_2087 (hm : 2087 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2087 :=
  absurd hm (by decide)
private theorem exists_2088 (hm : 2088 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2088 :=
  absurd hm (by decide)
private theorem exists_2089 (hm : 2089 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2089 :=
  absurd hm (by decide)
private theorem exists_2090 (hm : 2090 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2090 :=
  absurd hm (by decide)
private theorem exists_2091 (hm : 2091 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2091 :=
  ⟨43, 11, 0, 0, by norm_num⟩
private theorem exists_2092 (hm : 2092 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2092 :=
  absurd hm (by decide)
private theorem exists_2093 (hm : 2093 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2093 :=
  absurd hm (by decide)
private theorem exists_2094 (hm : 2094 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2094 :=
  absurd hm (by decide)
private theorem exists_2095 (hm : 2095 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2095 :=
  absurd hm (by decide)
private theorem exists_2096 (hm : 2096 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2096 :=
  absurd hm (by decide)
private theorem exists_2097 (hm : 2097 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2097 :=
  absurd hm (by decide)
private theorem exists_2098 (hm : 2098 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2098 :=
  absurd hm (by decide)
private theorem exists_2099 (hm : 2099 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2099 :=
  ⟨39, 17, 0, 0, by norm_num⟩
private theorem exists_2100 (hm : 2100 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2100 :=
  absurd hm (by decide)
private theorem exists_2101 (hm : 2101 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2101 :=
  absurd hm (by decide)
private theorem exists_2102 (hm : 2102 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2102 :=
  absurd hm (by decide)
private theorem exists_2103 (hm : 2103 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2103 :=
  absurd hm (by decide)
private theorem exists_2104 (hm : 2104 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2104 :=
  absurd hm (by decide)
private theorem exists_2105 (hm : 2105 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2105 :=
  absurd hm (by decide)
private theorem exists_2106 (hm : 2106 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2106 :=
  absurd hm (by decide)
private theorem exists_2107 (hm : 2107 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2107 :=
  ⟨35, 21, 0, 0, by norm_num⟩
private theorem exists_2108 (hm : 2108 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2108 :=
  absurd hm (by decide)
private theorem exists_2109 (hm : 2109 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2109 :=
  absurd hm (by decide)
private theorem exists_2110 (hm : 2110 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2110 :=
  absurd hm (by decide)
private theorem exists_2111 (hm : 2111 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2111 :=
  absurd hm (by decide)
private theorem exists_2112 (hm : 2112 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2112 :=
  absurd hm (by decide)
private theorem exists_2113 (hm : 2113 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2113 :=
  absurd hm (by decide)
private theorem exists_2114 (hm : 2114 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2114 :=
  absurd hm (by decide)
private theorem exists_2115 (hm : 2115 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2115 :=
  ⟨33, 1, 0, 4, by norm_num⟩
private theorem exists_2116 (hm : 2116 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2116 :=
  absurd hm (by decide)
private theorem exists_2117 (hm : 2117 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2117 :=
  absurd hm (by decide)
private theorem exists_2118 (hm : 2118 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2118 :=
  absurd hm (by decide)
private theorem exists_2119 (hm : 2119 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2119 :=
  absurd hm (by decide)
private theorem exists_2120 (hm : 2120 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2120 :=
  absurd hm (by decide)
private theorem exists_2121 (hm : 2121 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2121 :=
  absurd hm (by decide)
private theorem exists_2122 (hm : 2122 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2122 :=
  absurd hm (by decide)
private theorem exists_2123 (hm : 2123 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2123 :=
  ⟨45, 7, 0, 0, by norm_num⟩
private theorem exists_2124 (hm : 2124 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2124 :=
  absurd hm (by decide)
private theorem exists_2125 (hm : 2125 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2125 :=
  absurd hm (by decide)
private theorem exists_2126 (hm : 2126 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2126 :=
  absurd hm (by decide)
private theorem exists_2127 (hm : 2127 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2127 :=
  absurd hm (by decide)
private theorem exists_2128 (hm : 2128 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2128 :=
  absurd hm (by decide)
private theorem exists_2129 (hm : 2129 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2129 :=
  absurd hm (by decide)
private theorem exists_2130 (hm : 2130 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2130 :=
  absurd hm (by decide)
private theorem exists_2131 (hm : 2131 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2131 :=
  ⟨41, 15, 0, 0, by norm_num⟩
private theorem exists_2132 (hm : 2132 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2132 :=
  absurd hm (by decide)
private theorem exists_2133 (hm : 2133 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2133 :=
  absurd hm (by decide)
private theorem exists_2134 (hm : 2134 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2134 :=
  absurd hm (by decide)
private theorem exists_2135 (hm : 2135 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2135 :=
  absurd hm (by decide)
private theorem exists_2136 (hm : 2136 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2136 :=
  absurd hm (by decide)
private theorem exists_2137 (hm : 2137 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2137 :=
  absurd hm (by decide)
private theorem exists_2138 (hm : 2138 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2138 :=
  absurd hm (by decide)
private theorem exists_2139 (hm : 2139 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2139 :=
  ⟨45, 5, 0, 2, by norm_num⟩
private theorem exists_2140 (hm : 2140 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2140 :=
  absurd hm (by decide)
private theorem exists_2141 (hm : 2141 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2141 :=
  absurd hm (by decide)
private theorem exists_2142 (hm : 2142 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2142 :=
  absurd hm (by decide)
private theorem exists_2143 (hm : 2143 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2143 :=
  absurd hm (by decide)
private theorem exists_2144 (hm : 2144 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2144 :=
  absurd hm (by decide)
private theorem exists_2145 (hm : 2145 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2145 :=
  absurd hm (by decide)
private theorem exists_2146 (hm : 2146 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2146 :=
  absurd hm (by decide)
private theorem exists_2147 (hm : 2147 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2147 :=
  ⟨33, 23, 0, 0, by norm_num⟩
private theorem exists_2148 (hm : 2148 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2148 :=
  absurd hm (by decide)
private theorem exists_2149 (hm : 2149 % 8 = 3) : ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = 2149 :=
  absurd hm (by decide)
private theorem exists_block_2000_2019 (n : ℕ) (hlo : 2000 ≤ n) (hhi : n ≤ 2019) (hm : n % 8 = 3) :
    ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = n := by
  interval_cases n
  · exact exists_2000 hm
  · exact exists_2001 hm
  · exact exists_2002 hm
  · exact exists_2003 hm
  · exact exists_2004 hm
  · exact exists_2005 hm
  · exact exists_2006 hm
  · exact exists_2007 hm
  · exact exists_2008 hm
  · exact exists_2009 hm
  · exact exists_2010 hm
  · exact exists_2011 hm
  · exact exists_2012 hm
  · exact exists_2013 hm
  · exact exists_2014 hm
  · exact exists_2015 hm
  · exact exists_2016 hm
  · exact exists_2017 hm
  · exact exists_2018 hm
  · exact exists_2019 hm
private theorem exists_block_2020_2039 (n : ℕ) (hlo : 2020 ≤ n) (hhi : n ≤ 2039) (hm : n % 8 = 3) :
    ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = n := by
  interval_cases n
  · exact exists_2020 hm
  · exact exists_2021 hm
  · exact exists_2022 hm
  · exact exists_2023 hm
  · exact exists_2024 hm
  · exact exists_2025 hm
  · exact exists_2026 hm
  · exact exists_2027 hm
  · exact exists_2028 hm
  · exact exists_2029 hm
  · exact exists_2030 hm
  · exact exists_2031 hm
  · exact exists_2032 hm
  · exact exists_2033 hm
  · exact exists_2034 hm
  · exact exists_2035 hm
  · exact exists_2036 hm
  · exact exists_2037 hm
  · exact exists_2038 hm
  · exact exists_2039 hm
private theorem exists_block_2040_2059 (n : ℕ) (hlo : 2040 ≤ n) (hhi : n ≤ 2059) (hm : n % 8 = 3) :
    ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = n := by
  interval_cases n
  · exact exists_2040 hm
  · exact exists_2041 hm
  · exact exists_2042 hm
  · exact exists_2043 hm
  · exact exists_2044 hm
  · exact exists_2045 hm
  · exact exists_2046 hm
  · exact exists_2047 hm
  · exact exists_2048 hm
  · exact exists_2049 hm
  · exact exists_2050 hm
  · exact exists_2051 hm
  · exact exists_2052 hm
  · exact exists_2053 hm
  · exact exists_2054 hm
  · exact exists_2055 hm
  · exact exists_2056 hm
  · exact exists_2057 hm
  · exact exists_2058 hm
  · exact exists_2059 hm
private theorem exists_block_2060_2079 (n : ℕ) (hlo : 2060 ≤ n) (hhi : n ≤ 2079) (hm : n % 8 = 3) :
    ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = n := by
  interval_cases n
  · exact exists_2060 hm
  · exact exists_2061 hm
  · exact exists_2062 hm
  · exact exists_2063 hm
  · exact exists_2064 hm
  · exact exists_2065 hm
  · exact exists_2066 hm
  · exact exists_2067 hm
  · exact exists_2068 hm
  · exact exists_2069 hm
  · exact exists_2070 hm
  · exact exists_2071 hm
  · exact exists_2072 hm
  · exact exists_2073 hm
  · exact exists_2074 hm
  · exact exists_2075 hm
  · exact exists_2076 hm
  · exact exists_2077 hm
  · exact exists_2078 hm
  · exact exists_2079 hm
private theorem exists_block_2080_2099 (n : ℕ) (hlo : 2080 ≤ n) (hhi : n ≤ 2099) (hm : n % 8 = 3) :
    ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = n := by
  interval_cases n
  · exact exists_2080 hm
  · exact exists_2081 hm
  · exact exists_2082 hm
  · exact exists_2083 hm
  · exact exists_2084 hm
  · exact exists_2085 hm
  · exact exists_2086 hm
  · exact exists_2087 hm
  · exact exists_2088 hm
  · exact exists_2089 hm
  · exact exists_2090 hm
  · exact exists_2091 hm
  · exact exists_2092 hm
  · exact exists_2093 hm
  · exact exists_2094 hm
  · exact exists_2095 hm
  · exact exists_2096 hm
  · exact exists_2097 hm
  · exact exists_2098 hm
  · exact exists_2099 hm
private theorem exists_block_2100_2119 (n : ℕ) (hlo : 2100 ≤ n) (hhi : n ≤ 2119) (hm : n % 8 = 3) :
    ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = n := by
  interval_cases n
  · exact exists_2100 hm
  · exact exists_2101 hm
  · exact exists_2102 hm
  · exact exists_2103 hm
  · exact exists_2104 hm
  · exact exists_2105 hm
  · exact exists_2106 hm
  · exact exists_2107 hm
  · exact exists_2108 hm
  · exact exists_2109 hm
  · exact exists_2110 hm
  · exact exists_2111 hm
  · exact exists_2112 hm
  · exact exists_2113 hm
  · exact exists_2114 hm
  · exact exists_2115 hm
  · exact exists_2116 hm
  · exact exists_2117 hm
  · exact exists_2118 hm
  · exact exists_2119 hm
private theorem exists_block_2120_2139 (n : ℕ) (hlo : 2120 ≤ n) (hhi : n ≤ 2139) (hm : n % 8 = 3) :
    ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = n := by
  interval_cases n
  · exact exists_2120 hm
  · exact exists_2121 hm
  · exact exists_2122 hm
  · exact exists_2123 hm
  · exact exists_2124 hm
  · exact exists_2125 hm
  · exact exists_2126 hm
  · exact exists_2127 hm
  · exact exists_2128 hm
  · exact exists_2129 hm
  · exact exists_2130 hm
  · exact exists_2131 hm
  · exact exists_2132 hm
  · exact exists_2133 hm
  · exact exists_2134 hm
  · exact exists_2135 hm
  · exact exists_2136 hm
  · exact exists_2137 hm
  · exact exists_2138 hm
  · exact exists_2139 hm
private theorem exists_block_2140_2149 (n : ℕ) (hlo : 2140 ≤ n) (hhi : n ≤ 2149) (hm : n % 8 = 3) :
    ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = n := by
  interval_cases n
  · exact exists_2140 hm
  · exact exists_2141 hm
  · exact exists_2142 hm
  · exact exists_2143 hm
  · exact exists_2144 hm
  · exact exists_2145 hm
  · exact exists_2146 hm
  · exact exists_2147 hm
  · exact exists_2148 hm
  · exact exists_2149 hm

private theorem exists_of_range (n : ℕ) (hn : 1999 < n) (hN : n ≤ 2149) (hm : n % 8 = 3) :
    ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = n := by
  rcases Nat.lt_or_ge n 2020 with h2020 | h2020
  · exact exists_block_2000_2019 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2020) hm
  rcases Nat.lt_or_ge n 2040 with h2040 | h2040
  · exact exists_block_2020_2039 n h2020 (Nat.lt_succ_iff.mp h2040) hm
  rcases Nat.lt_or_ge n 2060 with h2060 | h2060
  · exact exists_block_2040_2059 n h2040 (Nat.lt_succ_iff.mp h2060) hm
  rcases Nat.lt_or_ge n 2080 with h2080 | h2080
  · exact exists_block_2060_2079 n h2060 (Nat.lt_succ_iff.mp h2080) hm
  rcases Nat.lt_or_ge n 2100 with h2100 | h2100
  · exact exists_block_2080_2099 n h2080 (Nat.lt_succ_iff.mp h2100) hm
  rcases Nat.lt_or_ge n 2120 with h2120 | h2120
  · exact exists_block_2100_2119 n h2100 (Nat.lt_succ_iff.mp h2120) hm
  rcases Nat.lt_or_ge n 2140 with h2140 | h2140
  · exact exists_block_2120_2139 n h2120 (Nat.lt_succ_iff.mp h2140) hm
  exact exists_block_2140_2149 n h2140 hN hm

def H1 : Prop :=
  ∀ n : ℕ, 2000 ≤ n → n ≤ 2149 → n % 8 = 3 → ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = n

def H2 : Prop :=
  ∀ n : ℕ, 2149 < n → n % 8 = 3 → ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = n

theorem H1_holds : H1 := by
  intro n hn hN hm
  exact exists_of_range n hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a352627_R1_H3_R1.H1 := by
  intro h1 h2 n hl hm
  rcases Nat.lt_or_ge 2149 n with h | h
  · exact h2 n h hm
  · exact h1 n hl h hm

end OMA.R_oeis_a352627_R1_H3_R1_H1_R1
