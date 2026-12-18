import OMAReductions.R_oeis_a069360_R1
import Mathlib

/-
  Every odd n with 2000 < n ≤ 2150 has a prime pair p ≤ q with p + q = 4n, so a n > 0.
  The leftover is every odd n > 2150.
-/

namespace OMA.R_oeis_a069360_R1_H2_R1

private theorem exists_2001 (ho : 2001 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2001 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 11) (q := 7993) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2002 (ho : 2002 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2002 :=
  absurd ho (by norm_num)
private theorem exists_2003 (ho : 2003 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2003 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 3) (q := 8009) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2004 (ho : 2004 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2004 :=
  absurd ho (by norm_num)
private theorem exists_2005 (ho : 2005 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2005 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 3) (q := 8017) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2006 (ho : 2006 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2006 :=
  absurd ho (by norm_num)
private theorem exists_2007 (ho : 2007 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2007 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 11) (q := 8017) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2008 (ho : 2008 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2008 :=
  absurd ho (by norm_num)
private theorem exists_2009 (ho : 2009 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2009 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 19) (q := 8017) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2010 (ho : 2010 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2010 :=
  absurd ho (by norm_num)
private theorem exists_2011 (ho : 2011 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2011 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 5) (q := 8039) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2012 (ho : 2012 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2012 :=
  absurd ho (by norm_num)
private theorem exists_2013 (ho : 2013 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2013 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 13) (q := 8039) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2014 (ho : 2014 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2014 :=
  absurd ho (by norm_num)
private theorem exists_2015 (ho : 2015 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2015 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 7) (q := 8053) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2016 (ho : 2016 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2016 :=
  absurd ho (by norm_num)
private theorem exists_2017 (ho : 2017 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2017 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 29) (q := 8039) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2018 (ho : 2018 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2018 :=
  absurd ho (by norm_num)
private theorem exists_2019 (ho : 2019 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2019 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 7) (q := 8069) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2020 (ho : 2020 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2020 :=
  absurd ho (by norm_num)
private theorem exists_2021 (ho : 2021 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2021 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 3) (q := 8081) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2022 (ho : 2022 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2022 :=
  absurd ho (by norm_num)
private theorem exists_2023 (ho : 2023 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2023 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 3) (q := 8089) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2024 (ho : 2024 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2024 :=
  absurd ho (by norm_num)
private theorem exists_2025 (ho : 2025 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2025 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 7) (q := 8093) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2026 (ho : 2026 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2026 :=
  absurd ho (by norm_num)
private theorem exists_2027 (ho : 2027 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2027 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 7) (q := 8101) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2028 (ho : 2028 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2028 :=
  absurd ho (by norm_num)
private theorem exists_2029 (ho : 2029 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2029 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 5) (q := 8111) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2030 (ho : 2030 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2030 :=
  absurd ho (by norm_num)
private theorem exists_2031 (ho : 2031 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2031 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 7) (q := 8117) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2032 (ho : 2032 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2032 :=
  absurd ho (by norm_num)
private theorem exists_2033 (ho : 2033 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2033 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 31) (q := 8101) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2034 (ho : 2034 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2034 :=
  absurd ho (by norm_num)
private theorem exists_2035 (ho : 2035 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2035 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 17) (q := 8123) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2036 (ho : 2036 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2036 :=
  absurd ho (by norm_num)
private theorem exists_2037 (ho : 2037 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2037 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 31) (q := 8117) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2038 (ho : 2038 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2038 :=
  absurd ho (by norm_num)
private theorem exists_2039 (ho : 2039 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2039 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 67) (q := 8089) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2040 (ho : 2040 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2040 :=
  absurd ho (by norm_num)
private theorem exists_2041 (ho : 2041 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2041 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 3) (q := 8161) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2042 (ho : 2042 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2042 :=
  absurd ho (by norm_num)
private theorem exists_2043 (ho : 2043 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2043 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 5) (q := 8167) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2044 (ho : 2044 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2044 :=
  absurd ho (by norm_num)
private theorem exists_2045 (ho : 2045 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2045 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 13) (q := 8167) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2046 (ho : 2046 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2046 :=
  absurd ho (by norm_num)
private theorem exists_2047 (ho : 2047 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2047 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 17) (q := 8171) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2048 (ho : 2048 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2048 :=
  absurd ho (by norm_num)
private theorem exists_2049 (ho : 2049 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2049 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 5) (q := 8191) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2050 (ho : 2050 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2050 :=
  absurd ho (by norm_num)
private theorem exists_2051 (ho : 2051 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2051 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 13) (q := 8191) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2052 (ho : 2052 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2052 :=
  absurd ho (by norm_num)
private theorem exists_2053 (ho : 2053 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2053 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 3) (q := 8209) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2054 (ho : 2054 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2054 :=
  absurd ho (by norm_num)
private theorem exists_2055 (ho : 2055 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2055 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 11) (q := 8209) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2056 (ho : 2056 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2056 :=
  absurd ho (by norm_num)
private theorem exists_2057 (ho : 2057 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2057 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 7) (q := 8221) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2058 (ho : 2058 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2058 :=
  absurd ho (by norm_num)
private theorem exists_2059 (ho : 2059 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2059 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 3) (q := 8233) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2060 (ho : 2060 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2060 :=
  absurd ho (by norm_num)
private theorem exists_2061 (ho : 2061 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2061 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 7) (q := 8237) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2062 (ho : 2062 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2062 :=
  absurd ho (by norm_num)
private theorem exists_2063 (ho : 2063 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2063 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 19) (q := 8233) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2064 (ho : 2064 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2064 :=
  absurd ho (by norm_num)
private theorem exists_2065 (ho : 2065 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2065 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 17) (q := 8243) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2066 (ho : 2066 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2066 :=
  absurd ho (by norm_num)
private theorem exists_2067 (ho : 2067 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2067 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 5) (q := 8263) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2068 (ho : 2068 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2068 :=
  absurd ho (by norm_num)
private theorem exists_2069 (ho : 2069 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2069 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 3) (q := 8273) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2070 (ho : 2070 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2070 :=
  absurd ho (by norm_num)
private theorem exists_2071 (ho : 2071 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2071 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 11) (q := 8273) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2072 (ho : 2072 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2072 :=
  absurd ho (by norm_num)
private theorem exists_2073 (ho : 2073 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2073 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 5) (q := 8287) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2074 (ho : 2074 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2074 :=
  absurd ho (by norm_num)
private theorem exists_2075 (ho : 2075 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2075 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 3) (q := 8297) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2076 (ho : 2076 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2076 :=
  absurd ho (by norm_num)
private theorem exists_2077 (ho : 2077 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2077 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 11) (q := 8297) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2078 (ho : 2078 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2078 :=
  absurd ho (by norm_num)
private theorem exists_2079 (ho : 2079 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2079 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 5) (q := 8311) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2080 (ho : 2080 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2080 :=
  absurd ho (by norm_num)
private theorem exists_2081 (ho : 2081 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2081 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 7) (q := 8317) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2082 (ho : 2082 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2082 :=
  absurd ho (by norm_num)
private theorem exists_2083 (ho : 2083 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2083 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 3) (q := 8329) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2084 (ho : 2084 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2084 :=
  absurd ho (by norm_num)
private theorem exists_2085 (ho : 2085 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2085 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 11) (q := 8329) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2086 (ho : 2086 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2086 :=
  absurd ho (by norm_num)
private theorem exists_2087 (ho : 2087 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2087 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 19) (q := 8329) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2088 (ho : 2088 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2088 :=
  absurd ho (by norm_num)
private theorem exists_2089 (ho : 2089 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2089 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 3) (q := 8353) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2090 (ho : 2090 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2090 :=
  absurd ho (by norm_num)
private theorem exists_2091 (ho : 2091 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2091 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 11) (q := 8353) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2092 (ho : 2092 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2092 :=
  absurd ho (by norm_num)
private theorem exists_2093 (ho : 2093 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2093 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 3) (q := 8369) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2094 (ho : 2094 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2094 :=
  absurd ho (by norm_num)
private theorem exists_2095 (ho : 2095 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2095 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 3) (q := 8377) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2096 (ho : 2096 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2096 :=
  absurd ho (by norm_num)
private theorem exists_2097 (ho : 2097 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2097 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 11) (q := 8377) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2098 (ho : 2098 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2098 :=
  absurd ho (by norm_num)
private theorem exists_2099 (ho : 2099 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2099 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 7) (q := 8389) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2100 (ho : 2100 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2100 :=
  absurd ho (by norm_num)
private theorem exists_2101 (ho : 2101 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2101 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 17) (q := 8387) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2102 (ho : 2102 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2102 :=
  absurd ho (by norm_num)
private theorem exists_2103 (ho : 2103 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2103 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 23) (q := 8389) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2104 (ho : 2104 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2104 :=
  absurd ho (by norm_num)
private theorem exists_2105 (ho : 2105 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2105 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 31) (q := 8389) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2106 (ho : 2106 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2106 :=
  absurd ho (by norm_num)
private theorem exists_2107 (ho : 2107 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2107 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 5) (q := 8423) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2108 (ho : 2108 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2108 :=
  absurd ho (by norm_num)
private theorem exists_2109 (ho : 2109 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2109 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 5) (q := 8431) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2110 (ho : 2110 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2110 :=
  absurd ho (by norm_num)
private theorem exists_2111 (ho : 2111 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2111 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 13) (q := 8431) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2112 (ho : 2112 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2112 :=
  absurd ho (by norm_num)
private theorem exists_2113 (ho : 2113 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2113 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 5) (q := 8447) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2114 (ho : 2114 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2114 :=
  absurd ho (by norm_num)
private theorem exists_2115 (ho : 2115 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2115 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 13) (q := 8447) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2116 (ho : 2116 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2116 :=
  absurd ho (by norm_num)
private theorem exists_2117 (ho : 2117 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2117 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 7) (q := 8461) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2118 (ho : 2118 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2118 :=
  absurd ho (by norm_num)
private theorem exists_2119 (ho : 2119 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2119 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 29) (q := 8447) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2120 (ho : 2120 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2120 :=
  absurd ho (by norm_num)
private theorem exists_2121 (ho : 2121 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2121 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 17) (q := 8467) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2122 (ho : 2122 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2122 :=
  absurd ho (by norm_num)
private theorem exists_2123 (ho : 2123 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2123 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 31) (q := 8461) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2124 (ho : 2124 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2124 :=
  absurd ho (by norm_num)
private theorem exists_2125 (ho : 2125 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2125 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 53) (q := 8447) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2126 (ho : 2126 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2126 :=
  absurd ho (by norm_num)
private theorem exists_2127 (ho : 2127 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2127 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 7) (q := 8501) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2128 (ho : 2128 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2128 :=
  absurd ho (by norm_num)
private theorem exists_2129 (ho : 2129 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2129 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 3) (q := 8513) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2130 (ho : 2130 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2130 :=
  absurd ho (by norm_num)
private theorem exists_2131 (ho : 2131 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2131 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 3) (q := 8521) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2132 (ho : 2132 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2132 :=
  absurd ho (by norm_num)
private theorem exists_2133 (ho : 2133 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2133 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 5) (q := 8527) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2134 (ho : 2134 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2134 :=
  absurd ho (by norm_num)
private theorem exists_2135 (ho : 2135 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2135 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 3) (q := 8537) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2136 (ho : 2136 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2136 :=
  absurd ho (by norm_num)
private theorem exists_2137 (ho : 2137 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2137 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 5) (q := 8543) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2138 (ho : 2138 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2138 :=
  absurd ho (by norm_num)
private theorem exists_2139 (ho : 2139 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2139 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 13) (q := 8543) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2140 (ho : 2140 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2140 :=
  absurd ho (by norm_num)
private theorem exists_2141 (ho : 2141 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2141 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 37) (q := 8527) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2142 (ho : 2142 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2142 :=
  absurd ho (by norm_num)
private theorem exists_2143 (ho : 2143 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2143 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 29) (q := 8543) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2144 (ho : 2144 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2144 :=
  absurd ho (by norm_num)
private theorem exists_2145 (ho : 2145 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2145 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 7) (q := 8573) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2146 (ho : 2146 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2146 :=
  absurd ho (by norm_num)
private theorem exists_2147 (ho : 2147 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2147 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 7) (q := 8581) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2148 (ho : 2148 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2148 :=
  absurd ho (by norm_num)
private theorem exists_2149 (ho : 2149 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2149 :=
  OMA.R_oeis_a069360_R1.a_pos_of (p := 23) (q := 8573) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_2150 (ho : 2150 % 2 = 1) : 0 < OMA.S_oeis_a069360.a 2150 :=
  absurd ho (by norm_num)
private theorem exists_block_2001_2020 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 2020) (ho : n % 2 = 1) :
    0 < OMA.S_oeis_a069360.a n := by
  interval_cases n
  · exact exists_2001 ho
  · exact exists_2002 ho
  · exact exists_2003 ho
  · exact exists_2004 ho
  · exact exists_2005 ho
  · exact exists_2006 ho
  · exact exists_2007 ho
  · exact exists_2008 ho
  · exact exists_2009 ho
  · exact exists_2010 ho
  · exact exists_2011 ho
  · exact exists_2012 ho
  · exact exists_2013 ho
  · exact exists_2014 ho
  · exact exists_2015 ho
  · exact exists_2016 ho
  · exact exists_2017 ho
  · exact exists_2018 ho
  · exact exists_2019 ho
  · exact exists_2020 ho
private theorem exists_block_2021_2040 (n : ℕ) (hlo : 2021 ≤ n) (hhi : n ≤ 2040) (ho : n % 2 = 1) :
    0 < OMA.S_oeis_a069360.a n := by
  interval_cases n
  · exact exists_2021 ho
  · exact exists_2022 ho
  · exact exists_2023 ho
  · exact exists_2024 ho
  · exact exists_2025 ho
  · exact exists_2026 ho
  · exact exists_2027 ho
  · exact exists_2028 ho
  · exact exists_2029 ho
  · exact exists_2030 ho
  · exact exists_2031 ho
  · exact exists_2032 ho
  · exact exists_2033 ho
  · exact exists_2034 ho
  · exact exists_2035 ho
  · exact exists_2036 ho
  · exact exists_2037 ho
  · exact exists_2038 ho
  · exact exists_2039 ho
  · exact exists_2040 ho
private theorem exists_block_2041_2060 (n : ℕ) (hlo : 2041 ≤ n) (hhi : n ≤ 2060) (ho : n % 2 = 1) :
    0 < OMA.S_oeis_a069360.a n := by
  interval_cases n
  · exact exists_2041 ho
  · exact exists_2042 ho
  · exact exists_2043 ho
  · exact exists_2044 ho
  · exact exists_2045 ho
  · exact exists_2046 ho
  · exact exists_2047 ho
  · exact exists_2048 ho
  · exact exists_2049 ho
  · exact exists_2050 ho
  · exact exists_2051 ho
  · exact exists_2052 ho
  · exact exists_2053 ho
  · exact exists_2054 ho
  · exact exists_2055 ho
  · exact exists_2056 ho
  · exact exists_2057 ho
  · exact exists_2058 ho
  · exact exists_2059 ho
  · exact exists_2060 ho
private theorem exists_block_2061_2080 (n : ℕ) (hlo : 2061 ≤ n) (hhi : n ≤ 2080) (ho : n % 2 = 1) :
    0 < OMA.S_oeis_a069360.a n := by
  interval_cases n
  · exact exists_2061 ho
  · exact exists_2062 ho
  · exact exists_2063 ho
  · exact exists_2064 ho
  · exact exists_2065 ho
  · exact exists_2066 ho
  · exact exists_2067 ho
  · exact exists_2068 ho
  · exact exists_2069 ho
  · exact exists_2070 ho
  · exact exists_2071 ho
  · exact exists_2072 ho
  · exact exists_2073 ho
  · exact exists_2074 ho
  · exact exists_2075 ho
  · exact exists_2076 ho
  · exact exists_2077 ho
  · exact exists_2078 ho
  · exact exists_2079 ho
  · exact exists_2080 ho
private theorem exists_block_2081_2100 (n : ℕ) (hlo : 2081 ≤ n) (hhi : n ≤ 2100) (ho : n % 2 = 1) :
    0 < OMA.S_oeis_a069360.a n := by
  interval_cases n
  · exact exists_2081 ho
  · exact exists_2082 ho
  · exact exists_2083 ho
  · exact exists_2084 ho
  · exact exists_2085 ho
  · exact exists_2086 ho
  · exact exists_2087 ho
  · exact exists_2088 ho
  · exact exists_2089 ho
  · exact exists_2090 ho
  · exact exists_2091 ho
  · exact exists_2092 ho
  · exact exists_2093 ho
  · exact exists_2094 ho
  · exact exists_2095 ho
  · exact exists_2096 ho
  · exact exists_2097 ho
  · exact exists_2098 ho
  · exact exists_2099 ho
  · exact exists_2100 ho
private theorem exists_block_2101_2120 (n : ℕ) (hlo : 2101 ≤ n) (hhi : n ≤ 2120) (ho : n % 2 = 1) :
    0 < OMA.S_oeis_a069360.a n := by
  interval_cases n
  · exact exists_2101 ho
  · exact exists_2102 ho
  · exact exists_2103 ho
  · exact exists_2104 ho
  · exact exists_2105 ho
  · exact exists_2106 ho
  · exact exists_2107 ho
  · exact exists_2108 ho
  · exact exists_2109 ho
  · exact exists_2110 ho
  · exact exists_2111 ho
  · exact exists_2112 ho
  · exact exists_2113 ho
  · exact exists_2114 ho
  · exact exists_2115 ho
  · exact exists_2116 ho
  · exact exists_2117 ho
  · exact exists_2118 ho
  · exact exists_2119 ho
  · exact exists_2120 ho
private theorem exists_block_2121_2140 (n : ℕ) (hlo : 2121 ≤ n) (hhi : n ≤ 2140) (ho : n % 2 = 1) :
    0 < OMA.S_oeis_a069360.a n := by
  interval_cases n
  · exact exists_2121 ho
  · exact exists_2122 ho
  · exact exists_2123 ho
  · exact exists_2124 ho
  · exact exists_2125 ho
  · exact exists_2126 ho
  · exact exists_2127 ho
  · exact exists_2128 ho
  · exact exists_2129 ho
  · exact exists_2130 ho
  · exact exists_2131 ho
  · exact exists_2132 ho
  · exact exists_2133 ho
  · exact exists_2134 ho
  · exact exists_2135 ho
  · exact exists_2136 ho
  · exact exists_2137 ho
  · exact exists_2138 ho
  · exact exists_2139 ho
  · exact exists_2140 ho
private theorem exists_block_2141_2150 (n : ℕ) (hlo : 2141 ≤ n) (hhi : n ≤ 2150) (ho : n % 2 = 1) :
    0 < OMA.S_oeis_a069360.a n := by
  interval_cases n
  · exact exists_2141 ho
  · exact exists_2142 ho
  · exact exists_2143 ho
  · exact exists_2144 ho
  · exact exists_2145 ho
  · exact exists_2146 ho
  · exact exists_2147 ho
  · exact exists_2148 ho
  · exact exists_2149 ho
  · exact exists_2150 ho

private theorem exists_of_range (n : ℕ) (hn : 2000 < n) (hN : n ≤ 2150) (ho : n % 2 = 1) :
    0 < OMA.S_oeis_a069360.a n := by
  rcases Nat.lt_or_ge n 2021 with h2021 | h2021
  · exact exists_block_2001_2020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2021) ho
  rcases Nat.lt_or_ge n 2041 with h2041 | h2041
  · exact exists_block_2021_2040 n h2021 (Nat.lt_succ_iff.mp h2041) ho
  rcases Nat.lt_or_ge n 2061 with h2061 | h2061
  · exact exists_block_2041_2060 n h2041 (Nat.lt_succ_iff.mp h2061) ho
  rcases Nat.lt_or_ge n 2081 with h2081 | h2081
  · exact exists_block_2061_2080 n h2061 (Nat.lt_succ_iff.mp h2081) ho
  rcases Nat.lt_or_ge n 2101 with h2101 | h2101
  · exact exists_block_2081_2100 n h2081 (Nat.lt_succ_iff.mp h2101) ho
  rcases Nat.lt_or_ge n 2121 with h2121 | h2121
  · exact exists_block_2101_2120 n h2101 (Nat.lt_succ_iff.mp h2121) ho
  rcases Nat.lt_or_ge n 2141 with h2141 | h2141
  · exact exists_block_2121_2140 n h2121 (Nat.lt_succ_iff.mp h2141) ho
  exact exists_block_2141_2150 n h2141 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 2150 → n % 2 = 1 → 0 < OMA.S_oeis_a069360.a n

def H2 : Prop :=
  ∀ n : ℕ, 2150 < n → n % 2 = 1 → 0 < OMA.S_oeis_a069360.a n

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a069360_R1.H2 := by
  intro h1 h2 n hn ho
  rcases Nat.lt_or_ge 2150 n with h | h
  · exact h2 n h ho
  · exact h1 n hn h ho

end OMA.R_oeis_a069360_R1_H2_R1
