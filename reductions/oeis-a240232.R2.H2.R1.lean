import OMAReductions.R_oeis_a240232_R2
import Mathlib

/-
  Every prime p with 2000 < p ≤ 2150 has a > 0 with p + a and p + a^2 prime.
  The leftover is every prime p > 2150.
-/

namespace OMA.R_oeis_a240232_R2_H2_R1

private theorem exists_2001 (hp : Nat.Prime 2001) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2001 + a) ∧ Nat.Prime (2001 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2002 (hp : Nat.Prime 2002) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2002 + a) ∧ Nat.Prime (2002 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2003 (hp : Nat.Prime 2003) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2003 + a) ∧ Nat.Prime (2003 + a ^ 2) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2004 (hp : Nat.Prime 2004) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2004 + a) ∧ Nat.Prime (2004 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2005 (hp : Nat.Prime 2005) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2005 + a) ∧ Nat.Prime (2005 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2006 (hp : Nat.Prime 2006) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2006 + a) ∧ Nat.Prime (2006 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2007 (hp : Nat.Prime 2007) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2007 + a) ∧ Nat.Prime (2007 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2008 (hp : Nat.Prime 2008) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2008 + a) ∧ Nat.Prime (2008 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2009 (hp : Nat.Prime 2009) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2009 + a) ∧ Nat.Prime (2009 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2010 (hp : Nat.Prime 2010) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2010 + a) ∧ Nat.Prime (2010 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2011 (hp : Nat.Prime 2011) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2011 + a) ∧ Nat.Prime (2011 + a ^ 2) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2012 (hp : Nat.Prime 2012) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2012 + a) ∧ Nat.Prime (2012 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2013 (hp : Nat.Prime 2013) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2013 + a) ∧ Nat.Prime (2013 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2014 (hp : Nat.Prime 2014) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2014 + a) ∧ Nat.Prime (2014 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2015 (hp : Nat.Prime 2015) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2015 + a) ∧ Nat.Prime (2015 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2016 (hp : Nat.Prime 2016) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2016 + a) ∧ Nat.Prime (2016 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2017 (hp : Nat.Prime 2017) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2017 + a) ∧ Nat.Prime (2017 + a ^ 2) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2018 (hp : Nat.Prime 2018) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2018 + a) ∧ Nat.Prime (2018 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2019 (hp : Nat.Prime 2019) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2019 + a) ∧ Nat.Prime (2019 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2020 (hp : Nat.Prime 2020) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2020 + a) ∧ Nat.Prime (2020 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2021 (hp : Nat.Prime 2021) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2021 + a) ∧ Nat.Prime (2021 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2022 (hp : Nat.Prime 2022) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2022 + a) ∧ Nat.Prime (2022 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2023 (hp : Nat.Prime 2023) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2023 + a) ∧ Nat.Prime (2023 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2024 (hp : Nat.Prime 2024) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2024 + a) ∧ Nat.Prime (2024 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2025 (hp : Nat.Prime 2025) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2025 + a) ∧ Nat.Prime (2025 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2026 (hp : Nat.Prime 2026) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2026 + a) ∧ Nat.Prime (2026 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2027 (hp : Nat.Prime 2027) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2027 + a) ∧ Nat.Prime (2027 + a ^ 2) :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2028 (hp : Nat.Prime 2028) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2028 + a) ∧ Nat.Prime (2028 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2029 (hp : Nat.Prime 2029) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2029 + a) ∧ Nat.Prime (2029 + a ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2030 (hp : Nat.Prime 2030) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2030 + a) ∧ Nat.Prime (2030 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2031 (hp : Nat.Prime 2031) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2031 + a) ∧ Nat.Prime (2031 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2032 (hp : Nat.Prime 2032) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2032 + a) ∧ Nat.Prime (2032 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2033 (hp : Nat.Prime 2033) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2033 + a) ∧ Nat.Prime (2033 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2034 (hp : Nat.Prime 2034) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2034 + a) ∧ Nat.Prime (2034 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2035 (hp : Nat.Prime 2035) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2035 + a) ∧ Nat.Prime (2035 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2036 (hp : Nat.Prime 2036) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2036 + a) ∧ Nat.Prime (2036 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2037 (hp : Nat.Prime 2037) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2037 + a) ∧ Nat.Prime (2037 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2038 (hp : Nat.Prime 2038) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2038 + a) ∧ Nat.Prime (2038 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2039 (hp : Nat.Prime 2039) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2039 + a) ∧ Nat.Prime (2039 + a ^ 2) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2040 (hp : Nat.Prime 2040) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2040 + a) ∧ Nat.Prime (2040 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2041 (hp : Nat.Prime 2041) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2041 + a) ∧ Nat.Prime (2041 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2042 (hp : Nat.Prime 2042) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2042 + a) ∧ Nat.Prime (2042 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2043 (hp : Nat.Prime 2043) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2043 + a) ∧ Nat.Prime (2043 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2044 (hp : Nat.Prime 2044) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2044 + a) ∧ Nat.Prime (2044 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2045 (hp : Nat.Prime 2045) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2045 + a) ∧ Nat.Prime (2045 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2046 (hp : Nat.Prime 2046) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2046 + a) ∧ Nat.Prime (2046 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2047 (hp : Nat.Prime 2047) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2047 + a) ∧ Nat.Prime (2047 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2048 (hp : Nat.Prime 2048) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2048 + a) ∧ Nat.Prime (2048 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2049 (hp : Nat.Prime 2049) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2049 + a) ∧ Nat.Prime (2049 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2050 (hp : Nat.Prime 2050) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2050 + a) ∧ Nat.Prime (2050 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2051 (hp : Nat.Prime 2051) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2051 + a) ∧ Nat.Prime (2051 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2052 (hp : Nat.Prime 2052) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2052 + a) ∧ Nat.Prime (2052 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2053 (hp : Nat.Prime 2053) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2053 + a) ∧ Nat.Prime (2053 + a ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2054 (hp : Nat.Prime 2054) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2054 + a) ∧ Nat.Prime (2054 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2055 (hp : Nat.Prime 2055) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2055 + a) ∧ Nat.Prime (2055 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2056 (hp : Nat.Prime 2056) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2056 + a) ∧ Nat.Prime (2056 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2057 (hp : Nat.Prime 2057) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2057 + a) ∧ Nat.Prime (2057 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2058 (hp : Nat.Prime 2058) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2058 + a) ∧ Nat.Prime (2058 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2059 (hp : Nat.Prime 2059) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2059 + a) ∧ Nat.Prime (2059 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2060 (hp : Nat.Prime 2060) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2060 + a) ∧ Nat.Prime (2060 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2061 (hp : Nat.Prime 2061) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2061 + a) ∧ Nat.Prime (2061 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2062 (hp : Nat.Prime 2062) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2062 + a) ∧ Nat.Prime (2062 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2063 (hp : Nat.Prime 2063) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2063 + a) ∧ Nat.Prime (2063 + a ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2064 (hp : Nat.Prime 2064) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2064 + a) ∧ Nat.Prime (2064 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2065 (hp : Nat.Prime 2065) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2065 + a) ∧ Nat.Prime (2065 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2066 (hp : Nat.Prime 2066) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2066 + a) ∧ Nat.Prime (2066 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2067 (hp : Nat.Prime 2067) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2067 + a) ∧ Nat.Prime (2067 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2068 (hp : Nat.Prime 2068) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2068 + a) ∧ Nat.Prime (2068 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2069 (hp : Nat.Prime 2069) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2069 + a) ∧ Nat.Prime (2069 + a ^ 2) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2070 (hp : Nat.Prime 2070) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2070 + a) ∧ Nat.Prime (2070 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2071 (hp : Nat.Prime 2071) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2071 + a) ∧ Nat.Prime (2071 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2072 (hp : Nat.Prime 2072) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2072 + a) ∧ Nat.Prime (2072 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2073 (hp : Nat.Prime 2073) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2073 + a) ∧ Nat.Prime (2073 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2074 (hp : Nat.Prime 2074) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2074 + a) ∧ Nat.Prime (2074 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2075 (hp : Nat.Prime 2075) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2075 + a) ∧ Nat.Prime (2075 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2076 (hp : Nat.Prime 2076) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2076 + a) ∧ Nat.Prime (2076 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2077 (hp : Nat.Prime 2077) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2077 + a) ∧ Nat.Prime (2077 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2078 (hp : Nat.Prime 2078) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2078 + a) ∧ Nat.Prime (2078 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2079 (hp : Nat.Prime 2079) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2079 + a) ∧ Nat.Prime (2079 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2080 (hp : Nat.Prime 2080) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2080 + a) ∧ Nat.Prime (2080 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2081 (hp : Nat.Prime 2081) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2081 + a) ∧ Nat.Prime (2081 + a ^ 2) :=
  ⟨126, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2082 (hp : Nat.Prime 2082) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2082 + a) ∧ Nat.Prime (2082 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2083 (hp : Nat.Prime 2083) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2083 + a) ∧ Nat.Prime (2083 + a ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2084 (hp : Nat.Prime 2084) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2084 + a) ∧ Nat.Prime (2084 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2085 (hp : Nat.Prime 2085) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2085 + a) ∧ Nat.Prime (2085 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2086 (hp : Nat.Prime 2086) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2086 + a) ∧ Nat.Prime (2086 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2087 (hp : Nat.Prime 2087) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2087 + a) ∧ Nat.Prime (2087 + a ^ 2) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2088 (hp : Nat.Prime 2088) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2088 + a) ∧ Nat.Prime (2088 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2089 (hp : Nat.Prime 2089) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2089 + a) ∧ Nat.Prime (2089 + a ^ 2) :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2090 (hp : Nat.Prime 2090) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2090 + a) ∧ Nat.Prime (2090 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2091 (hp : Nat.Prime 2091) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2091 + a) ∧ Nat.Prime (2091 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2092 (hp : Nat.Prime 2092) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2092 + a) ∧ Nat.Prime (2092 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2093 (hp : Nat.Prime 2093) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2093 + a) ∧ Nat.Prime (2093 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2094 (hp : Nat.Prime 2094) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2094 + a) ∧ Nat.Prime (2094 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2095 (hp : Nat.Prime 2095) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2095 + a) ∧ Nat.Prime (2095 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2096 (hp : Nat.Prime 2096) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2096 + a) ∧ Nat.Prime (2096 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2097 (hp : Nat.Prime 2097) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2097 + a) ∧ Nat.Prime (2097 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2098 (hp : Nat.Prime 2098) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2098 + a) ∧ Nat.Prime (2098 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2099 (hp : Nat.Prime 2099) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2099 + a) ∧ Nat.Prime (2099 + a ^ 2) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2100 (hp : Nat.Prime 2100) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2100 + a) ∧ Nat.Prime (2100 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2101 (hp : Nat.Prime 2101) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2101 + a) ∧ Nat.Prime (2101 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2102 (hp : Nat.Prime 2102) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2102 + a) ∧ Nat.Prime (2102 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2103 (hp : Nat.Prime 2103) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2103 + a) ∧ Nat.Prime (2103 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2104 (hp : Nat.Prime 2104) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2104 + a) ∧ Nat.Prime (2104 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2105 (hp : Nat.Prime 2105) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2105 + a) ∧ Nat.Prime (2105 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2106 (hp : Nat.Prime 2106) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2106 + a) ∧ Nat.Prime (2106 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2107 (hp : Nat.Prime 2107) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2107 + a) ∧ Nat.Prime (2107 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2108 (hp : Nat.Prime 2108) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2108 + a) ∧ Nat.Prime (2108 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2109 (hp : Nat.Prime 2109) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2109 + a) ∧ Nat.Prime (2109 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2110 (hp : Nat.Prime 2110) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2110 + a) ∧ Nat.Prime (2110 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2111 (hp : Nat.Prime 2111) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2111 + a) ∧ Nat.Prime (2111 + a ^ 2) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2112 (hp : Nat.Prime 2112) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2112 + a) ∧ Nat.Prime (2112 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2113 (hp : Nat.Prime 2113) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2113 + a) ∧ Nat.Prime (2113 + a ^ 2) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2114 (hp : Nat.Prime 2114) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2114 + a) ∧ Nat.Prime (2114 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2115 (hp : Nat.Prime 2115) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2115 + a) ∧ Nat.Prime (2115 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2116 (hp : Nat.Prime 2116) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2116 + a) ∧ Nat.Prime (2116 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2117 (hp : Nat.Prime 2117) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2117 + a) ∧ Nat.Prime (2117 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2118 (hp : Nat.Prime 2118) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2118 + a) ∧ Nat.Prime (2118 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2119 (hp : Nat.Prime 2119) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2119 + a) ∧ Nat.Prime (2119 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2120 (hp : Nat.Prime 2120) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2120 + a) ∧ Nat.Prime (2120 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2121 (hp : Nat.Prime 2121) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2121 + a) ∧ Nat.Prime (2121 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2122 (hp : Nat.Prime 2122) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2122 + a) ∧ Nat.Prime (2122 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2123 (hp : Nat.Prime 2123) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2123 + a) ∧ Nat.Prime (2123 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2124 (hp : Nat.Prime 2124) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2124 + a) ∧ Nat.Prime (2124 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2125 (hp : Nat.Prime 2125) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2125 + a) ∧ Nat.Prime (2125 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2126 (hp : Nat.Prime 2126) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2126 + a) ∧ Nat.Prime (2126 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2127 (hp : Nat.Prime 2127) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2127 + a) ∧ Nat.Prime (2127 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2128 (hp : Nat.Prime 2128) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2128 + a) ∧ Nat.Prime (2128 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2129 (hp : Nat.Prime 2129) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2129 + a) ∧ Nat.Prime (2129 + a ^ 2) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2130 (hp : Nat.Prime 2130) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2130 + a) ∧ Nat.Prime (2130 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2131 (hp : Nat.Prime 2131) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2131 + a) ∧ Nat.Prime (2131 + a ^ 2) :=
  ⟨76, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2132 (hp : Nat.Prime 2132) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2132 + a) ∧ Nat.Prime (2132 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2133 (hp : Nat.Prime 2133) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2133 + a) ∧ Nat.Prime (2133 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2134 (hp : Nat.Prime 2134) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2134 + a) ∧ Nat.Prime (2134 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2135 (hp : Nat.Prime 2135) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2135 + a) ∧ Nat.Prime (2135 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2136 (hp : Nat.Prime 2136) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2136 + a) ∧ Nat.Prime (2136 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2137 (hp : Nat.Prime 2137) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2137 + a) ∧ Nat.Prime (2137 + a ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2138 (hp : Nat.Prime 2138) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2138 + a) ∧ Nat.Prime (2138 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2139 (hp : Nat.Prime 2139) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2139 + a) ∧ Nat.Prime (2139 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2140 (hp : Nat.Prime 2140) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2140 + a) ∧ Nat.Prime (2140 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2141 (hp : Nat.Prime 2141) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2141 + a) ∧ Nat.Prime (2141 + a ^ 2) :=
  ⟨270, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2142 (hp : Nat.Prime 2142) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2142 + a) ∧ Nat.Prime (2142 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2143 (hp : Nat.Prime 2143) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2143 + a) ∧ Nat.Prime (2143 + a ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2144 (hp : Nat.Prime 2144) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2144 + a) ∧ Nat.Prime (2144 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2145 (hp : Nat.Prime 2145) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2145 + a) ∧ Nat.Prime (2145 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2146 (hp : Nat.Prime 2146) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2146 + a) ∧ Nat.Prime (2146 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2147 (hp : Nat.Prime 2147) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2147 + a) ∧ Nat.Prime (2147 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2148 (hp : Nat.Prime 2148) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2148 + a) ∧ Nat.Prime (2148 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2149 (hp : Nat.Prime 2149) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2149 + a) ∧ Nat.Prime (2149 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2150 (hp : Nat.Prime 2150) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2150 + a) ∧ Nat.Prime (2150 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_block_2001_2020 (p : ℕ) (hlo : 2001 ≤ p) (hhi : p ≤ 2020) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_2001 hp
  · exact exists_2002 hp
  · exact exists_2003 hp
  · exact exists_2004 hp
  · exact exists_2005 hp
  · exact exists_2006 hp
  · exact exists_2007 hp
  · exact exists_2008 hp
  · exact exists_2009 hp
  · exact exists_2010 hp
  · exact exists_2011 hp
  · exact exists_2012 hp
  · exact exists_2013 hp
  · exact exists_2014 hp
  · exact exists_2015 hp
  · exact exists_2016 hp
  · exact exists_2017 hp
  · exact exists_2018 hp
  · exact exists_2019 hp
  · exact exists_2020 hp
private theorem exists_block_2021_2040 (p : ℕ) (hlo : 2021 ≤ p) (hhi : p ≤ 2040) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_2021 hp
  · exact exists_2022 hp
  · exact exists_2023 hp
  · exact exists_2024 hp
  · exact exists_2025 hp
  · exact exists_2026 hp
  · exact exists_2027 hp
  · exact exists_2028 hp
  · exact exists_2029 hp
  · exact exists_2030 hp
  · exact exists_2031 hp
  · exact exists_2032 hp
  · exact exists_2033 hp
  · exact exists_2034 hp
  · exact exists_2035 hp
  · exact exists_2036 hp
  · exact exists_2037 hp
  · exact exists_2038 hp
  · exact exists_2039 hp
  · exact exists_2040 hp
private theorem exists_block_2041_2060 (p : ℕ) (hlo : 2041 ≤ p) (hhi : p ≤ 2060) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_2041 hp
  · exact exists_2042 hp
  · exact exists_2043 hp
  · exact exists_2044 hp
  · exact exists_2045 hp
  · exact exists_2046 hp
  · exact exists_2047 hp
  · exact exists_2048 hp
  · exact exists_2049 hp
  · exact exists_2050 hp
  · exact exists_2051 hp
  · exact exists_2052 hp
  · exact exists_2053 hp
  · exact exists_2054 hp
  · exact exists_2055 hp
  · exact exists_2056 hp
  · exact exists_2057 hp
  · exact exists_2058 hp
  · exact exists_2059 hp
  · exact exists_2060 hp
private theorem exists_block_2061_2080 (p : ℕ) (hlo : 2061 ≤ p) (hhi : p ≤ 2080) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_2061 hp
  · exact exists_2062 hp
  · exact exists_2063 hp
  · exact exists_2064 hp
  · exact exists_2065 hp
  · exact exists_2066 hp
  · exact exists_2067 hp
  · exact exists_2068 hp
  · exact exists_2069 hp
  · exact exists_2070 hp
  · exact exists_2071 hp
  · exact exists_2072 hp
  · exact exists_2073 hp
  · exact exists_2074 hp
  · exact exists_2075 hp
  · exact exists_2076 hp
  · exact exists_2077 hp
  · exact exists_2078 hp
  · exact exists_2079 hp
  · exact exists_2080 hp
private theorem exists_block_2081_2100 (p : ℕ) (hlo : 2081 ≤ p) (hhi : p ≤ 2100) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_2081 hp
  · exact exists_2082 hp
  · exact exists_2083 hp
  · exact exists_2084 hp
  · exact exists_2085 hp
  · exact exists_2086 hp
  · exact exists_2087 hp
  · exact exists_2088 hp
  · exact exists_2089 hp
  · exact exists_2090 hp
  · exact exists_2091 hp
  · exact exists_2092 hp
  · exact exists_2093 hp
  · exact exists_2094 hp
  · exact exists_2095 hp
  · exact exists_2096 hp
  · exact exists_2097 hp
  · exact exists_2098 hp
  · exact exists_2099 hp
  · exact exists_2100 hp
private theorem exists_block_2101_2120 (p : ℕ) (hlo : 2101 ≤ p) (hhi : p ≤ 2120) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_2101 hp
  · exact exists_2102 hp
  · exact exists_2103 hp
  · exact exists_2104 hp
  · exact exists_2105 hp
  · exact exists_2106 hp
  · exact exists_2107 hp
  · exact exists_2108 hp
  · exact exists_2109 hp
  · exact exists_2110 hp
  · exact exists_2111 hp
  · exact exists_2112 hp
  · exact exists_2113 hp
  · exact exists_2114 hp
  · exact exists_2115 hp
  · exact exists_2116 hp
  · exact exists_2117 hp
  · exact exists_2118 hp
  · exact exists_2119 hp
  · exact exists_2120 hp
private theorem exists_block_2121_2140 (p : ℕ) (hlo : 2121 ≤ p) (hhi : p ≤ 2140) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_2121 hp
  · exact exists_2122 hp
  · exact exists_2123 hp
  · exact exists_2124 hp
  · exact exists_2125 hp
  · exact exists_2126 hp
  · exact exists_2127 hp
  · exact exists_2128 hp
  · exact exists_2129 hp
  · exact exists_2130 hp
  · exact exists_2131 hp
  · exact exists_2132 hp
  · exact exists_2133 hp
  · exact exists_2134 hp
  · exact exists_2135 hp
  · exact exists_2136 hp
  · exact exists_2137 hp
  · exact exists_2138 hp
  · exact exists_2139 hp
  · exact exists_2140 hp
private theorem exists_block_2141_2150 (p : ℕ) (hlo : 2141 ≤ p) (hhi : p ≤ 2150) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_2141 hp
  · exact exists_2142 hp
  · exact exists_2143 hp
  · exact exists_2144 hp
  · exact exists_2145 hp
  · exact exists_2146 hp
  · exact exists_2147 hp
  · exact exists_2148 hp
  · exact exists_2149 hp
  · exact exists_2150 hp

private theorem exists_of_range (p : ℕ) (hn : 2000 < p) (hN : p ≤ 2150) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  rcases Nat.lt_or_ge p 2021 with h2021 | h2021
  · exact exists_block_2001_2020 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2021) hp
  rcases Nat.lt_or_ge p 2041 with h2041 | h2041
  · exact exists_block_2021_2040 p h2021 (Nat.lt_succ_iff.mp h2041) hp
  rcases Nat.lt_or_ge p 2061 with h2061 | h2061
  · exact exists_block_2041_2060 p h2041 (Nat.lt_succ_iff.mp h2061) hp
  rcases Nat.lt_or_ge p 2081 with h2081 | h2081
  · exact exists_block_2061_2080 p h2061 (Nat.lt_succ_iff.mp h2081) hp
  rcases Nat.lt_or_ge p 2101 with h2101 | h2101
  · exact exists_block_2081_2100 p h2081 (Nat.lt_succ_iff.mp h2101) hp
  rcases Nat.lt_or_ge p 2121 with h2121 | h2121
  · exact exists_block_2101_2120 p h2101 (Nat.lt_succ_iff.mp h2121) hp
  rcases Nat.lt_or_ge p 2141 with h2141 | h2141
  · exact exists_block_2121_2140 p h2121 (Nat.lt_succ_iff.mp h2141) hp
  exact exists_block_2141_2150 p h2141 hN hp

def H1 : Prop :=
  ∀ p : ℕ, 2000 < p → p ≤ 2150 → Nat.Prime p → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

def H2 : Prop :=
  ∀ p : ℕ, 2150 < p → Nat.Prime p → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

theorem H1_holds : H1 := by
  intro p hn hN hp
  exact exists_of_range p hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a240232_R2.H2 := by
  intro h1 h2 p hl hp
  rcases Nat.lt_or_ge 2150 p with h | h
  · exact h2 p h hp
  · exact h1 p hl h hp

end OMA.R_oeis_a240232_R2_H2_R1
