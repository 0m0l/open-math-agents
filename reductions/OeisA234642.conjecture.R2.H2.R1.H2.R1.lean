import OMAReductions.R_OeisA234642_conjecture_R2_H2_R1
import Mathlib

/-
  Every t with 2001 ≤ t ≤ 2150: if t is prime some prime 5 ≤ p < t has 2t - p prime.
  The leftover is every t > 2150.
-/

namespace OMA.R_OeisA234642_conjecture_R2_H2_R1_H2_R1

private theorem exists_2001 (hp : Nat.Prime 2001) : ∃ p : ℕ, 5 ≤ p ∧ p < 2001 ∧ p.Prime ∧ (2*2001-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2002 (hp : Nat.Prime 2002) : ∃ p : ℕ, 5 ≤ p ∧ p < 2002 ∧ p.Prime ∧ (2*2002-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2003 (hp : Nat.Prime 2003) : ∃ p : ℕ, 5 ≤ p ∧ p < 2003 ∧ p.Prime ∧ (2*2003-p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2004 (hp : Nat.Prime 2004) : ∃ p : ℕ, 5 ≤ p ∧ p < 2004 ∧ p.Prime ∧ (2*2004-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2005 (hp : Nat.Prime 2005) : ∃ p : ℕ, 5 ≤ p ∧ p < 2005 ∧ p.Prime ∧ (2*2005-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2006 (hp : Nat.Prime 2006) : ∃ p : ℕ, 5 ≤ p ∧ p < 2006 ∧ p.Prime ∧ (2*2006-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2007 (hp : Nat.Prime 2007) : ∃ p : ℕ, 5 ≤ p ∧ p < 2007 ∧ p.Prime ∧ (2*2007-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2008 (hp : Nat.Prime 2008) : ∃ p : ℕ, 5 ≤ p ∧ p < 2008 ∧ p.Prime ∧ (2*2008-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2009 (hp : Nat.Prime 2009) : ∃ p : ℕ, 5 ≤ p ∧ p < 2009 ∧ p.Prime ∧ (2*2009-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2010 (hp : Nat.Prime 2010) : ∃ p : ℕ, 5 ≤ p ∧ p < 2010 ∧ p.Prime ∧ (2*2010-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2011 (hp : Nat.Prime 2011) : ∃ p : ℕ, 5 ≤ p ∧ p < 2011 ∧ p.Prime ∧ (2*2011-p).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2012 (hp : Nat.Prime 2012) : ∃ p : ℕ, 5 ≤ p ∧ p < 2012 ∧ p.Prime ∧ (2*2012-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2013 (hp : Nat.Prime 2013) : ∃ p : ℕ, 5 ≤ p ∧ p < 2013 ∧ p.Prime ∧ (2*2013-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2014 (hp : Nat.Prime 2014) : ∃ p : ℕ, 5 ≤ p ∧ p < 2014 ∧ p.Prime ∧ (2*2014-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2015 (hp : Nat.Prime 2015) : ∃ p : ℕ, 5 ≤ p ∧ p < 2015 ∧ p.Prime ∧ (2*2015-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2016 (hp : Nat.Prime 2016) : ∃ p : ℕ, 5 ≤ p ∧ p < 2016 ∧ p.Prime ∧ (2*2016-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2017 (hp : Nat.Prime 2017) : ∃ p : ℕ, 5 ≤ p ∧ p < 2017 ∧ p.Prime ∧ (2*2017-p).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2018 (hp : Nat.Prime 2018) : ∃ p : ℕ, 5 ≤ p ∧ p < 2018 ∧ p.Prime ∧ (2*2018-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2019 (hp : Nat.Prime 2019) : ∃ p : ℕ, 5 ≤ p ∧ p < 2019 ∧ p.Prime ∧ (2*2019-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2020 (hp : Nat.Prime 2020) : ∃ p : ℕ, 5 ≤ p ∧ p < 2020 ∧ p.Prime ∧ (2*2020-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2021 (hp : Nat.Prime 2021) : ∃ p : ℕ, 5 ≤ p ∧ p < 2021 ∧ p.Prime ∧ (2*2021-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2022 (hp : Nat.Prime 2022) : ∃ p : ℕ, 5 ≤ p ∧ p < 2022 ∧ p.Prime ∧ (2*2022-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2023 (hp : Nat.Prime 2023) : ∃ p : ℕ, 5 ≤ p ∧ p < 2023 ∧ p.Prime ∧ (2*2023-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2024 (hp : Nat.Prime 2024) : ∃ p : ℕ, 5 ≤ p ∧ p < 2024 ∧ p.Prime ∧ (2*2024-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2025 (hp : Nat.Prime 2025) : ∃ p : ℕ, 5 ≤ p ∧ p < 2025 ∧ p.Prime ∧ (2*2025-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2026 (hp : Nat.Prime 2026) : ∃ p : ℕ, 5 ≤ p ∧ p < 2026 ∧ p.Prime ∧ (2*2026-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2027 (hp : Nat.Prime 2027) : ∃ p : ℕ, 5 ≤ p ∧ p < 2027 ∧ p.Prime ∧ (2*2027-p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2028 (hp : Nat.Prime 2028) : ∃ p : ℕ, 5 ≤ p ∧ p < 2028 ∧ p.Prime ∧ (2*2028-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2029 (hp : Nat.Prime 2029) : ∃ p : ℕ, 5 ≤ p ∧ p < 2029 ∧ p.Prime ∧ (2*2029-p).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2030 (hp : Nat.Prime 2030) : ∃ p : ℕ, 5 ≤ p ∧ p < 2030 ∧ p.Prime ∧ (2*2030-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2031 (hp : Nat.Prime 2031) : ∃ p : ℕ, 5 ≤ p ∧ p < 2031 ∧ p.Prime ∧ (2*2031-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2032 (hp : Nat.Prime 2032) : ∃ p : ℕ, 5 ≤ p ∧ p < 2032 ∧ p.Prime ∧ (2*2032-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2033 (hp : Nat.Prime 2033) : ∃ p : ℕ, 5 ≤ p ∧ p < 2033 ∧ p.Prime ∧ (2*2033-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2034 (hp : Nat.Prime 2034) : ∃ p : ℕ, 5 ≤ p ∧ p < 2034 ∧ p.Prime ∧ (2*2034-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2035 (hp : Nat.Prime 2035) : ∃ p : ℕ, 5 ≤ p ∧ p < 2035 ∧ p.Prime ∧ (2*2035-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2036 (hp : Nat.Prime 2036) : ∃ p : ℕ, 5 ≤ p ∧ p < 2036 ∧ p.Prime ∧ (2*2036-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2037 (hp : Nat.Prime 2037) : ∃ p : ℕ, 5 ≤ p ∧ p < 2037 ∧ p.Prime ∧ (2*2037-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2038 (hp : Nat.Prime 2038) : ∃ p : ℕ, 5 ≤ p ∧ p < 2038 ∧ p.Prime ∧ (2*2038-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2039 (hp : Nat.Prime 2039) : ∃ p : ℕ, 5 ≤ p ∧ p < 2039 ∧ p.Prime ∧ (2*2039-p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2040 (hp : Nat.Prime 2040) : ∃ p : ℕ, 5 ≤ p ∧ p < 2040 ∧ p.Prime ∧ (2*2040-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2041 (hp : Nat.Prime 2041) : ∃ p : ℕ, 5 ≤ p ∧ p < 2041 ∧ p.Prime ∧ (2*2041-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2042 (hp : Nat.Prime 2042) : ∃ p : ℕ, 5 ≤ p ∧ p < 2042 ∧ p.Prime ∧ (2*2042-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2043 (hp : Nat.Prime 2043) : ∃ p : ℕ, 5 ≤ p ∧ p < 2043 ∧ p.Prime ∧ (2*2043-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2044 (hp : Nat.Prime 2044) : ∃ p : ℕ, 5 ≤ p ∧ p < 2044 ∧ p.Prime ∧ (2*2044-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2045 (hp : Nat.Prime 2045) : ∃ p : ℕ, 5 ≤ p ∧ p < 2045 ∧ p.Prime ∧ (2*2045-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2046 (hp : Nat.Prime 2046) : ∃ p : ℕ, 5 ≤ p ∧ p < 2046 ∧ p.Prime ∧ (2*2046-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2047 (hp : Nat.Prime 2047) : ∃ p : ℕ, 5 ≤ p ∧ p < 2047 ∧ p.Prime ∧ (2*2047-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2048 (hp : Nat.Prime 2048) : ∃ p : ℕ, 5 ≤ p ∧ p < 2048 ∧ p.Prime ∧ (2*2048-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2049 (hp : Nat.Prime 2049) : ∃ p : ℕ, 5 ≤ p ∧ p < 2049 ∧ p.Prime ∧ (2*2049-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2050 (hp : Nat.Prime 2050) : ∃ p : ℕ, 5 ≤ p ∧ p < 2050 ∧ p.Prime ∧ (2*2050-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2051 (hp : Nat.Prime 2051) : ∃ p : ℕ, 5 ≤ p ∧ p < 2051 ∧ p.Prime ∧ (2*2051-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2052 (hp : Nat.Prime 2052) : ∃ p : ℕ, 5 ≤ p ∧ p < 2052 ∧ p.Prime ∧ (2*2052-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2053 (hp : Nat.Prime 2053) : ∃ p : ℕ, 5 ≤ p ∧ p < 2053 ∧ p.Prime ∧ (2*2053-p).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2054 (hp : Nat.Prime 2054) : ∃ p : ℕ, 5 ≤ p ∧ p < 2054 ∧ p.Prime ∧ (2*2054-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2055 (hp : Nat.Prime 2055) : ∃ p : ℕ, 5 ≤ p ∧ p < 2055 ∧ p.Prime ∧ (2*2055-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2056 (hp : Nat.Prime 2056) : ∃ p : ℕ, 5 ≤ p ∧ p < 2056 ∧ p.Prime ∧ (2*2056-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2057 (hp : Nat.Prime 2057) : ∃ p : ℕ, 5 ≤ p ∧ p < 2057 ∧ p.Prime ∧ (2*2057-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2058 (hp : Nat.Prime 2058) : ∃ p : ℕ, 5 ≤ p ∧ p < 2058 ∧ p.Prime ∧ (2*2058-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2059 (hp : Nat.Prime 2059) : ∃ p : ℕ, 5 ≤ p ∧ p < 2059 ∧ p.Prime ∧ (2*2059-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2060 (hp : Nat.Prime 2060) : ∃ p : ℕ, 5 ≤ p ∧ p < 2060 ∧ p.Prime ∧ (2*2060-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2061 (hp : Nat.Prime 2061) : ∃ p : ℕ, 5 ≤ p ∧ p < 2061 ∧ p.Prime ∧ (2*2061-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2062 (hp : Nat.Prime 2062) : ∃ p : ℕ, 5 ≤ p ∧ p < 2062 ∧ p.Prime ∧ (2*2062-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2063 (hp : Nat.Prime 2063) : ∃ p : ℕ, 5 ≤ p ∧ p < 2063 ∧ p.Prime ∧ (2*2063-p).Prime :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2064 (hp : Nat.Prime 2064) : ∃ p : ℕ, 5 ≤ p ∧ p < 2064 ∧ p.Prime ∧ (2*2064-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2065 (hp : Nat.Prime 2065) : ∃ p : ℕ, 5 ≤ p ∧ p < 2065 ∧ p.Prime ∧ (2*2065-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2066 (hp : Nat.Prime 2066) : ∃ p : ℕ, 5 ≤ p ∧ p < 2066 ∧ p.Prime ∧ (2*2066-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2067 (hp : Nat.Prime 2067) : ∃ p : ℕ, 5 ≤ p ∧ p < 2067 ∧ p.Prime ∧ (2*2067-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2068 (hp : Nat.Prime 2068) : ∃ p : ℕ, 5 ≤ p ∧ p < 2068 ∧ p.Prime ∧ (2*2068-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2069 (hp : Nat.Prime 2069) : ∃ p : ℕ, 5 ≤ p ∧ p < 2069 ∧ p.Prime ∧ (2*2069-p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2070 (hp : Nat.Prime 2070) : ∃ p : ℕ, 5 ≤ p ∧ p < 2070 ∧ p.Prime ∧ (2*2070-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2071 (hp : Nat.Prime 2071) : ∃ p : ℕ, 5 ≤ p ∧ p < 2071 ∧ p.Prime ∧ (2*2071-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2072 (hp : Nat.Prime 2072) : ∃ p : ℕ, 5 ≤ p ∧ p < 2072 ∧ p.Prime ∧ (2*2072-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2073 (hp : Nat.Prime 2073) : ∃ p : ℕ, 5 ≤ p ∧ p < 2073 ∧ p.Prime ∧ (2*2073-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2074 (hp : Nat.Prime 2074) : ∃ p : ℕ, 5 ≤ p ∧ p < 2074 ∧ p.Prime ∧ (2*2074-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2075 (hp : Nat.Prime 2075) : ∃ p : ℕ, 5 ≤ p ∧ p < 2075 ∧ p.Prime ∧ (2*2075-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2076 (hp : Nat.Prime 2076) : ∃ p : ℕ, 5 ≤ p ∧ p < 2076 ∧ p.Prime ∧ (2*2076-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2077 (hp : Nat.Prime 2077) : ∃ p : ℕ, 5 ≤ p ∧ p < 2077 ∧ p.Prime ∧ (2*2077-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2078 (hp : Nat.Prime 2078) : ∃ p : ℕ, 5 ≤ p ∧ p < 2078 ∧ p.Prime ∧ (2*2078-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2079 (hp : Nat.Prime 2079) : ∃ p : ℕ, 5 ≤ p ∧ p < 2079 ∧ p.Prime ∧ (2*2079-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2080 (hp : Nat.Prime 2080) : ∃ p : ℕ, 5 ≤ p ∧ p < 2080 ∧ p.Prime ∧ (2*2080-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2081 (hp : Nat.Prime 2081) : ∃ p : ℕ, 5 ≤ p ∧ p < 2081 ∧ p.Prime ∧ (2*2081-p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2082 (hp : Nat.Prime 2082) : ∃ p : ℕ, 5 ≤ p ∧ p < 2082 ∧ p.Prime ∧ (2*2082-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2083 (hp : Nat.Prime 2083) : ∃ p : ℕ, 5 ≤ p ∧ p < 2083 ∧ p.Prime ∧ (2*2083-p).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2084 (hp : Nat.Prime 2084) : ∃ p : ℕ, 5 ≤ p ∧ p < 2084 ∧ p.Prime ∧ (2*2084-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2085 (hp : Nat.Prime 2085) : ∃ p : ℕ, 5 ≤ p ∧ p < 2085 ∧ p.Prime ∧ (2*2085-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2086 (hp : Nat.Prime 2086) : ∃ p : ℕ, 5 ≤ p ∧ p < 2086 ∧ p.Prime ∧ (2*2086-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2087 (hp : Nat.Prime 2087) : ∃ p : ℕ, 5 ≤ p ∧ p < 2087 ∧ p.Prime ∧ (2*2087-p).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2088 (hp : Nat.Prime 2088) : ∃ p : ℕ, 5 ≤ p ∧ p < 2088 ∧ p.Prime ∧ (2*2088-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2089 (hp : Nat.Prime 2089) : ∃ p : ℕ, 5 ≤ p ∧ p < 2089 ∧ p.Prime ∧ (2*2089-p).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2090 (hp : Nat.Prime 2090) : ∃ p : ℕ, 5 ≤ p ∧ p < 2090 ∧ p.Prime ∧ (2*2090-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2091 (hp : Nat.Prime 2091) : ∃ p : ℕ, 5 ≤ p ∧ p < 2091 ∧ p.Prime ∧ (2*2091-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2092 (hp : Nat.Prime 2092) : ∃ p : ℕ, 5 ≤ p ∧ p < 2092 ∧ p.Prime ∧ (2*2092-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2093 (hp : Nat.Prime 2093) : ∃ p : ℕ, 5 ≤ p ∧ p < 2093 ∧ p.Prime ∧ (2*2093-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2094 (hp : Nat.Prime 2094) : ∃ p : ℕ, 5 ≤ p ∧ p < 2094 ∧ p.Prime ∧ (2*2094-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2095 (hp : Nat.Prime 2095) : ∃ p : ℕ, 5 ≤ p ∧ p < 2095 ∧ p.Prime ∧ (2*2095-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2096 (hp : Nat.Prime 2096) : ∃ p : ℕ, 5 ≤ p ∧ p < 2096 ∧ p.Prime ∧ (2*2096-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2097 (hp : Nat.Prime 2097) : ∃ p : ℕ, 5 ≤ p ∧ p < 2097 ∧ p.Prime ∧ (2*2097-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2098 (hp : Nat.Prime 2098) : ∃ p : ℕ, 5 ≤ p ∧ p < 2098 ∧ p.Prime ∧ (2*2098-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2099 (hp : Nat.Prime 2099) : ∃ p : ℕ, 5 ≤ p ∧ p < 2099 ∧ p.Prime ∧ (2*2099-p).Prime :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2100 (hp : Nat.Prime 2100) : ∃ p : ℕ, 5 ≤ p ∧ p < 2100 ∧ p.Prime ∧ (2*2100-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2101 (hp : Nat.Prime 2101) : ∃ p : ℕ, 5 ≤ p ∧ p < 2101 ∧ p.Prime ∧ (2*2101-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2102 (hp : Nat.Prime 2102) : ∃ p : ℕ, 5 ≤ p ∧ p < 2102 ∧ p.Prime ∧ (2*2102-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2103 (hp : Nat.Prime 2103) : ∃ p : ℕ, 5 ≤ p ∧ p < 2103 ∧ p.Prime ∧ (2*2103-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2104 (hp : Nat.Prime 2104) : ∃ p : ℕ, 5 ≤ p ∧ p < 2104 ∧ p.Prime ∧ (2*2104-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2105 (hp : Nat.Prime 2105) : ∃ p : ℕ, 5 ≤ p ∧ p < 2105 ∧ p.Prime ∧ (2*2105-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2106 (hp : Nat.Prime 2106) : ∃ p : ℕ, 5 ≤ p ∧ p < 2106 ∧ p.Prime ∧ (2*2106-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2107 (hp : Nat.Prime 2107) : ∃ p : ℕ, 5 ≤ p ∧ p < 2107 ∧ p.Prime ∧ (2*2107-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2108 (hp : Nat.Prime 2108) : ∃ p : ℕ, 5 ≤ p ∧ p < 2108 ∧ p.Prime ∧ (2*2108-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2109 (hp : Nat.Prime 2109) : ∃ p : ℕ, 5 ≤ p ∧ p < 2109 ∧ p.Prime ∧ (2*2109-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2110 (hp : Nat.Prime 2110) : ∃ p : ℕ, 5 ≤ p ∧ p < 2110 ∧ p.Prime ∧ (2*2110-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2111 (hp : Nat.Prime 2111) : ∃ p : ℕ, 5 ≤ p ∧ p < 2111 ∧ p.Prime ∧ (2*2111-p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2112 (hp : Nat.Prime 2112) : ∃ p : ℕ, 5 ≤ p ∧ p < 2112 ∧ p.Prime ∧ (2*2112-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2113 (hp : Nat.Prime 2113) : ∃ p : ℕ, 5 ≤ p ∧ p < 2113 ∧ p.Prime ∧ (2*2113-p).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2114 (hp : Nat.Prime 2114) : ∃ p : ℕ, 5 ≤ p ∧ p < 2114 ∧ p.Prime ∧ (2*2114-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2115 (hp : Nat.Prime 2115) : ∃ p : ℕ, 5 ≤ p ∧ p < 2115 ∧ p.Prime ∧ (2*2115-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2116 (hp : Nat.Prime 2116) : ∃ p : ℕ, 5 ≤ p ∧ p < 2116 ∧ p.Prime ∧ (2*2116-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2117 (hp : Nat.Prime 2117) : ∃ p : ℕ, 5 ≤ p ∧ p < 2117 ∧ p.Prime ∧ (2*2117-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2118 (hp : Nat.Prime 2118) : ∃ p : ℕ, 5 ≤ p ∧ p < 2118 ∧ p.Prime ∧ (2*2118-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2119 (hp : Nat.Prime 2119) : ∃ p : ℕ, 5 ≤ p ∧ p < 2119 ∧ p.Prime ∧ (2*2119-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2120 (hp : Nat.Prime 2120) : ∃ p : ℕ, 5 ≤ p ∧ p < 2120 ∧ p.Prime ∧ (2*2120-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2121 (hp : Nat.Prime 2121) : ∃ p : ℕ, 5 ≤ p ∧ p < 2121 ∧ p.Prime ∧ (2*2121-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2122 (hp : Nat.Prime 2122) : ∃ p : ℕ, 5 ≤ p ∧ p < 2122 ∧ p.Prime ∧ (2*2122-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2123 (hp : Nat.Prime 2123) : ∃ p : ℕ, 5 ≤ p ∧ p < 2123 ∧ p.Prime ∧ (2*2123-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2124 (hp : Nat.Prime 2124) : ∃ p : ℕ, 5 ≤ p ∧ p < 2124 ∧ p.Prime ∧ (2*2124-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2125 (hp : Nat.Prime 2125) : ∃ p : ℕ, 5 ≤ p ∧ p < 2125 ∧ p.Prime ∧ (2*2125-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2126 (hp : Nat.Prime 2126) : ∃ p : ℕ, 5 ≤ p ∧ p < 2126 ∧ p.Prime ∧ (2*2126-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2127 (hp : Nat.Prime 2127) : ∃ p : ℕ, 5 ≤ p ∧ p < 2127 ∧ p.Prime ∧ (2*2127-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2128 (hp : Nat.Prime 2128) : ∃ p : ℕ, 5 ≤ p ∧ p < 2128 ∧ p.Prime ∧ (2*2128-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2129 (hp : Nat.Prime 2129) : ∃ p : ℕ, 5 ≤ p ∧ p < 2129 ∧ p.Prime ∧ (2*2129-p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2130 (hp : Nat.Prime 2130) : ∃ p : ℕ, 5 ≤ p ∧ p < 2130 ∧ p.Prime ∧ (2*2130-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2131 (hp : Nat.Prime 2131) : ∃ p : ℕ, 5 ≤ p ∧ p < 2131 ∧ p.Prime ∧ (2*2131-p).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2132 (hp : Nat.Prime 2132) : ∃ p : ℕ, 5 ≤ p ∧ p < 2132 ∧ p.Prime ∧ (2*2132-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2133 (hp : Nat.Prime 2133) : ∃ p : ℕ, 5 ≤ p ∧ p < 2133 ∧ p.Prime ∧ (2*2133-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2134 (hp : Nat.Prime 2134) : ∃ p : ℕ, 5 ≤ p ∧ p < 2134 ∧ p.Prime ∧ (2*2134-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2135 (hp : Nat.Prime 2135) : ∃ p : ℕ, 5 ≤ p ∧ p < 2135 ∧ p.Prime ∧ (2*2135-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2136 (hp : Nat.Prime 2136) : ∃ p : ℕ, 5 ≤ p ∧ p < 2136 ∧ p.Prime ∧ (2*2136-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2137 (hp : Nat.Prime 2137) : ∃ p : ℕ, 5 ≤ p ∧ p < 2137 ∧ p.Prime ∧ (2*2137-p).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2138 (hp : Nat.Prime 2138) : ∃ p : ℕ, 5 ≤ p ∧ p < 2138 ∧ p.Prime ∧ (2*2138-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2139 (hp : Nat.Prime 2139) : ∃ p : ℕ, 5 ≤ p ∧ p < 2139 ∧ p.Prime ∧ (2*2139-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2140 (hp : Nat.Prime 2140) : ∃ p : ℕ, 5 ≤ p ∧ p < 2140 ∧ p.Prime ∧ (2*2140-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2141 (hp : Nat.Prime 2141) : ∃ p : ℕ, 5 ≤ p ∧ p < 2141 ∧ p.Prime ∧ (2*2141-p).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2142 (hp : Nat.Prime 2142) : ∃ p : ℕ, 5 ≤ p ∧ p < 2142 ∧ p.Prime ∧ (2*2142-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2143 (hp : Nat.Prime 2143) : ∃ p : ℕ, 5 ≤ p ∧ p < 2143 ∧ p.Prime ∧ (2*2143-p).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2144 (hp : Nat.Prime 2144) : ∃ p : ℕ, 5 ≤ p ∧ p < 2144 ∧ p.Prime ∧ (2*2144-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2145 (hp : Nat.Prime 2145) : ∃ p : ℕ, 5 ≤ p ∧ p < 2145 ∧ p.Prime ∧ (2*2145-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2146 (hp : Nat.Prime 2146) : ∃ p : ℕ, 5 ≤ p ∧ p < 2146 ∧ p.Prime ∧ (2*2146-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2147 (hp : Nat.Prime 2147) : ∃ p : ℕ, 5 ≤ p ∧ p < 2147 ∧ p.Prime ∧ (2*2147-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2148 (hp : Nat.Prime 2148) : ∃ p : ℕ, 5 ≤ p ∧ p < 2148 ∧ p.Prime ∧ (2*2148-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2149 (hp : Nat.Prime 2149) : ∃ p : ℕ, 5 ≤ p ∧ p < 2149 ∧ p.Prime ∧ (2*2149-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_2150 (hp : Nat.Prime 2150) : ∃ p : ℕ, 5 ≤ p ∧ p < 2150 ∧ p.Prime ∧ (2*2150-p).Prime :=
  absurd hp (by norm_num)
private theorem exists_block_2001_2020 (t : ℕ) (hlo : 2001 ≤ t) (hhi : t ≤ 2020) (hp : t.Prime) :
    ∃ p : ℕ, 5 ≤ p ∧ p < t ∧ p.Prime ∧ (2*t-p).Prime := by
  interval_cases t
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
private theorem exists_block_2021_2040 (t : ℕ) (hlo : 2021 ≤ t) (hhi : t ≤ 2040) (hp : t.Prime) :
    ∃ p : ℕ, 5 ≤ p ∧ p < t ∧ p.Prime ∧ (2*t-p).Prime := by
  interval_cases t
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
private theorem exists_block_2041_2060 (t : ℕ) (hlo : 2041 ≤ t) (hhi : t ≤ 2060) (hp : t.Prime) :
    ∃ p : ℕ, 5 ≤ p ∧ p < t ∧ p.Prime ∧ (2*t-p).Prime := by
  interval_cases t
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
private theorem exists_block_2061_2080 (t : ℕ) (hlo : 2061 ≤ t) (hhi : t ≤ 2080) (hp : t.Prime) :
    ∃ p : ℕ, 5 ≤ p ∧ p < t ∧ p.Prime ∧ (2*t-p).Prime := by
  interval_cases t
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
private theorem exists_block_2081_2100 (t : ℕ) (hlo : 2081 ≤ t) (hhi : t ≤ 2100) (hp : t.Prime) :
    ∃ p : ℕ, 5 ≤ p ∧ p < t ∧ p.Prime ∧ (2*t-p).Prime := by
  interval_cases t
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
private theorem exists_block_2101_2120 (t : ℕ) (hlo : 2101 ≤ t) (hhi : t ≤ 2120) (hp : t.Prime) :
    ∃ p : ℕ, 5 ≤ p ∧ p < t ∧ p.Prime ∧ (2*t-p).Prime := by
  interval_cases t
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
private theorem exists_block_2121_2140 (t : ℕ) (hlo : 2121 ≤ t) (hhi : t ≤ 2140) (hp : t.Prime) :
    ∃ p : ℕ, 5 ≤ p ∧ p < t ∧ p.Prime ∧ (2*t-p).Prime := by
  interval_cases t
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
private theorem exists_block_2141_2150 (t : ℕ) (hlo : 2141 ≤ t) (hhi : t ≤ 2150) (hp : t.Prime) :
    ∃ p : ℕ, 5 ≤ p ∧ p < t ∧ p.Prime ∧ (2*t-p).Prime := by
  interval_cases t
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

private theorem exists_of_range (t : ℕ) (hn : 2000 < t) (hN : t ≤ 2150) (hp : t.Prime) :
    ∃ p : ℕ, 5 ≤ p ∧ p < t ∧ p.Prime ∧ (2*t-p).Prime := by
  rcases Nat.lt_or_ge t 2021 with h2021 | h2021
  · exact exists_block_2001_2020 t (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2021) hp
  rcases Nat.lt_or_ge t 2041 with h2041 | h2041
  · exact exists_block_2021_2040 t h2021 (Nat.lt_succ_iff.mp h2041) hp
  rcases Nat.lt_or_ge t 2061 with h2061 | h2061
  · exact exists_block_2041_2060 t h2041 (Nat.lt_succ_iff.mp h2061) hp
  rcases Nat.lt_or_ge t 2081 with h2081 | h2081
  · exact exists_block_2061_2080 t h2061 (Nat.lt_succ_iff.mp h2081) hp
  rcases Nat.lt_or_ge t 2101 with h2101 | h2101
  · exact exists_block_2081_2100 t h2081 (Nat.lt_succ_iff.mp h2101) hp
  rcases Nat.lt_or_ge t 2121 with h2121 | h2121
  · exact exists_block_2101_2120 t h2101 (Nat.lt_succ_iff.mp h2121) hp
  rcases Nat.lt_or_ge t 2141 with h2141 | h2141
  · exact exists_block_2121_2140 t h2121 (Nat.lt_succ_iff.mp h2141) hp
  exact exists_block_2141_2150 t h2141 hN hp

def H1 : Prop :=
  ∀ t : ℕ, 2000 < t → t ≤ 2150 → t.Prime → ∃ p : ℕ, 5 ≤ p ∧ p < t ∧ p.Prime ∧ (2*t-p).Prime

def H2 : Prop :=
  ∀ t : ℕ, 2150 < t → 11 ≤ t → t.Prime → ∃ p : ℕ, 5 ≤ p ∧ p < t ∧ p.Prime ∧ (2*t-p).Prime

theorem H1_holds : H1 := by
  intro t hn hN hp
  exact exists_of_range t hn hN hp

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 t h11 hp hl
  rcases Nat.lt_or_ge 2150 t with h | h
  · exact h2 t h h11 hp
  · exact h1 t hl h hp

end OMA.R_OeisA234642_conjecture_R2_H2_R1_H2_R1
