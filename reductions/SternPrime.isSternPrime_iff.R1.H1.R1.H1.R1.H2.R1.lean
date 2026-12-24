import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R1_H1_R1
import Mathlib

/-
  Every prime q ≡ 2 (mod 3) with 2048 ≤ q ≤ 2647 satisfies SternPrime.H2.
  The leftover is every prime q ≥ 2648.
-/

namespace OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H1_R1_H2_R1

private theorem exists_2048 (hp : Nat.Prime 2048) (_ : 2048 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2048 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2049 (_ : Nat.Prime 2049) (h3 : 2049 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2049 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2050 (_ : Nat.Prime 2050) (h3 : 2050 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2050 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2051 (hp : Nat.Prime 2051) (_ : 2051 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2051 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2052 (_ : Nat.Prime 2052) (h3 : 2052 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2052 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2053 (_ : Nat.Prime 2053) (h3 : 2053 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2053 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2054 (hp : Nat.Prime 2054) (_ : 2054 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2054 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2055 (_ : Nat.Prime 2055) (h3 : 2055 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2055 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2056 (_ : Nat.Prime 2056) (h3 : 2056 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2056 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2057 (hp : Nat.Prime 2057) (_ : 2057 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2057 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2058 (_ : Nat.Prime 2058) (h3 : 2058 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2058 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2059 (_ : Nat.Prime 2059) (h3 : 2059 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2059 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2060 (hp : Nat.Prime 2060) (_ : 2060 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2060 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2061 (_ : Nat.Prime 2061) (h3 : 2061 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2061 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2062 (_ : Nat.Prime 2062) (h3 : 2062 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2062 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2063 (_ : Nat.Prime 2063) (_ : 2063 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2063 = p + 18 * b ^ 2 :=
  ⟨1901, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2064 (_ : Nat.Prime 2064) (h3 : 2064 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2064 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2065 (_ : Nat.Prime 2065) (h3 : 2065 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2065 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2066 (hp : Nat.Prime 2066) (_ : 2066 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2066 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2067 (_ : Nat.Prime 2067) (h3 : 2067 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2067 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2068 (_ : Nat.Prime 2068) (h3 : 2068 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2068 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2069 (_ : Nat.Prime 2069) (_ : 2069 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2069 = p + 18 * b ^ 2 :=
  ⟨1997, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2070 (_ : Nat.Prime 2070) (h3 : 2070 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2070 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2071 (_ : Nat.Prime 2071) (h3 : 2071 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2071 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2072 (hp : Nat.Prime 2072) (_ : 2072 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2072 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2073 (_ : Nat.Prime 2073) (h3 : 2073 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2073 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2074 (_ : Nat.Prime 2074) (h3 : 2074 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2074 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2075 (hp : Nat.Prime 2075) (_ : 2075 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2075 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2076 (_ : Nat.Prime 2076) (h3 : 2076 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2076 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2077 (_ : Nat.Prime 2077) (h3 : 2077 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2077 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2078 (hp : Nat.Prime 2078) (_ : 2078 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2078 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2079 (_ : Nat.Prime 2079) (h3 : 2079 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2079 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2080 (_ : Nat.Prime 2080) (h3 : 2080 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2080 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2081 (_ : Nat.Prime 2081) (_ : 2081 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2081 = p + 18 * b ^ 2 :=
  ⟨2063, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2082 (_ : Nat.Prime 2082) (h3 : 2082 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2082 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2083 (_ : Nat.Prime 2083) (h3 : 2083 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2083 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2084 (hp : Nat.Prime 2084) (_ : 2084 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2084 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2085 (_ : Nat.Prime 2085) (h3 : 2085 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2085 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2086 (_ : Nat.Prime 2086) (h3 : 2086 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2086 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2087 (_ : Nat.Prime 2087) (_ : 2087 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2087 = p + 18 * b ^ 2 :=
  ⟨2069, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2088 (_ : Nat.Prime 2088) (h3 : 2088 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2088 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2089 (_ : Nat.Prime 2089) (h3 : 2089 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2089 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2090 (hp : Nat.Prime 2090) (_ : 2090 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2090 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2091 (_ : Nat.Prime 2091) (h3 : 2091 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2091 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2092 (_ : Nat.Prime 2092) (h3 : 2092 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2092 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2093 (hp : Nat.Prime 2093) (_ : 2093 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2093 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2094 (_ : Nat.Prime 2094) (h3 : 2094 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2094 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2095 (_ : Nat.Prime 2095) (h3 : 2095 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2095 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2096 (hp : Nat.Prime 2096) (_ : 2096 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2096 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2097 (_ : Nat.Prime 2097) (h3 : 2097 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2097 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2098 (_ : Nat.Prime 2098) (h3 : 2098 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2098 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2099 (_ : Nat.Prime 2099) (_ : 2099 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2099 = p + 18 * b ^ 2 :=
  ⟨2081, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2100 (_ : Nat.Prime 2100) (h3 : 2100 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2100 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2101 (_ : Nat.Prime 2101) (h3 : 2101 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2101 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2102 (hp : Nat.Prime 2102) (_ : 2102 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2102 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2103 (_ : Nat.Prime 2103) (h3 : 2103 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2103 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2104 (_ : Nat.Prime 2104) (h3 : 2104 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2104 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2105 (hp : Nat.Prime 2105) (_ : 2105 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2105 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2106 (_ : Nat.Prime 2106) (h3 : 2106 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2106 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2107 (_ : Nat.Prime 2107) (h3 : 2107 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2107 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2108 (hp : Nat.Prime 2108) (_ : 2108 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2108 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2109 (_ : Nat.Prime 2109) (h3 : 2109 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2109 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2110 (_ : Nat.Prime 2110) (h3 : 2110 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2110 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2111 (_ : Nat.Prime 2111) (_ : 2111 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2111 = p + 18 * b ^ 2 :=
  ⟨2039, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2112 (_ : Nat.Prime 2112) (h3 : 2112 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2112 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2113 (_ : Nat.Prime 2113) (h3 : 2113 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2113 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2114 (hp : Nat.Prime 2114) (_ : 2114 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2114 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2115 (_ : Nat.Prime 2115) (h3 : 2115 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2115 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2116 (_ : Nat.Prime 2116) (h3 : 2116 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2116 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2117 (hp : Nat.Prime 2117) (_ : 2117 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2117 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2118 (_ : Nat.Prime 2118) (h3 : 2118 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2118 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2119 (_ : Nat.Prime 2119) (h3 : 2119 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2119 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2120 (hp : Nat.Prime 2120) (_ : 2120 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2120 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2121 (_ : Nat.Prime 2121) (h3 : 2121 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2121 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2122 (_ : Nat.Prime 2122) (h3 : 2122 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2122 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2123 (hp : Nat.Prime 2123) (_ : 2123 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2123 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2124 (_ : Nat.Prime 2124) (h3 : 2124 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2124 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2125 (_ : Nat.Prime 2125) (h3 : 2125 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2125 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2126 (hp : Nat.Prime 2126) (_ : 2126 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2126 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2127 (_ : Nat.Prime 2127) (h3 : 2127 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2127 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2128 (_ : Nat.Prime 2128) (h3 : 2128 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2128 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2129 (_ : Nat.Prime 2129) (_ : 2129 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2129 = p + 18 * b ^ 2 :=
  ⟨2111, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2130 (_ : Nat.Prime 2130) (h3 : 2130 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2130 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2131 (_ : Nat.Prime 2131) (h3 : 2131 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2131 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2132 (hp : Nat.Prime 2132) (_ : 2132 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2132 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2133 (_ : Nat.Prime 2133) (h3 : 2133 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2133 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2134 (_ : Nat.Prime 2134) (h3 : 2134 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2134 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2135 (hp : Nat.Prime 2135) (_ : 2135 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2135 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2136 (_ : Nat.Prime 2136) (h3 : 2136 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2136 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2137 (_ : Nat.Prime 2137) (h3 : 2137 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2137 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2138 (hp : Nat.Prime 2138) (_ : 2138 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2138 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2139 (_ : Nat.Prime 2139) (h3 : 2139 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2139 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2140 (_ : Nat.Prime 2140) (h3 : 2140 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2140 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2141 (_ : Nat.Prime 2141) (_ : 2141 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2141 = p + 18 * b ^ 2 :=
  ⟨2069, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2142 (_ : Nat.Prime 2142) (h3 : 2142 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2142 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2143 (_ : Nat.Prime 2143) (h3 : 2143 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2143 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2144 (hp : Nat.Prime 2144) (_ : 2144 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2144 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2145 (_ : Nat.Prime 2145) (h3 : 2145 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2145 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2146 (_ : Nat.Prime 2146) (h3 : 2146 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2146 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2147 (hp : Nat.Prime 2147) (_ : 2147 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2147 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2148 (_ : Nat.Prime 2148) (h3 : 2148 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2148 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2149 (_ : Nat.Prime 2149) (h3 : 2149 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2149 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2150 (hp : Nat.Prime 2150) (_ : 2150 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2150 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2151 (_ : Nat.Prime 2151) (h3 : 2151 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2151 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2152 (_ : Nat.Prime 2152) (h3 : 2152 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2152 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2153 (_ : Nat.Prime 2153) (_ : 2153 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2153 = p + 18 * b ^ 2 :=
  ⟨2081, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2154 (_ : Nat.Prime 2154) (h3 : 2154 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2154 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2155 (_ : Nat.Prime 2155) (h3 : 2155 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2155 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2156 (hp : Nat.Prime 2156) (_ : 2156 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2156 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2157 (_ : Nat.Prime 2157) (h3 : 2157 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2157 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2158 (_ : Nat.Prime 2158) (h3 : 2158 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2158 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2159 (hp : Nat.Prime 2159) (_ : 2159 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2159 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2160 (_ : Nat.Prime 2160) (h3 : 2160 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2160 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2161 (_ : Nat.Prime 2161) (h3 : 2161 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2161 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2162 (hp : Nat.Prime 2162) (_ : 2162 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2162 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2163 (_ : Nat.Prime 2163) (h3 : 2163 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2163 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2164 (_ : Nat.Prime 2164) (h3 : 2164 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2164 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2165 (hp : Nat.Prime 2165) (_ : 2165 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2165 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2166 (_ : Nat.Prime 2166) (h3 : 2166 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2166 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2167 (_ : Nat.Prime 2167) (h3 : 2167 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2167 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2168 (hp : Nat.Prime 2168) (_ : 2168 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2168 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2169 (_ : Nat.Prime 2169) (h3 : 2169 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2169 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2170 (_ : Nat.Prime 2170) (h3 : 2170 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2170 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2171 (hp : Nat.Prime 2171) (_ : 2171 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2171 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2172 (_ : Nat.Prime 2172) (h3 : 2172 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2172 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2173 (_ : Nat.Prime 2173) (h3 : 2173 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2173 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2174 (hp : Nat.Prime 2174) (_ : 2174 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2174 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2175 (_ : Nat.Prime 2175) (h3 : 2175 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2175 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2176 (_ : Nat.Prime 2176) (h3 : 2176 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2176 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2177 (hp : Nat.Prime 2177) (_ : 2177 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2177 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2178 (_ : Nat.Prime 2178) (h3 : 2178 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2178 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2179 (_ : Nat.Prime 2179) (h3 : 2179 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2179 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2180 (hp : Nat.Prime 2180) (_ : 2180 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2180 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2181 (_ : Nat.Prime 2181) (h3 : 2181 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2181 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2182 (_ : Nat.Prime 2182) (h3 : 2182 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2182 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2183 (hp : Nat.Prime 2183) (_ : 2183 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2183 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2184 (_ : Nat.Prime 2184) (h3 : 2184 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2184 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2185 (_ : Nat.Prime 2185) (h3 : 2185 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2185 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2186 (hp : Nat.Prime 2186) (_ : 2186 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2186 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2187 (_ : Nat.Prime 2187) (h3 : 2187 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2187 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2188 (_ : Nat.Prime 2188) (h3 : 2188 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2188 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2189 (hp : Nat.Prime 2189) (_ : 2189 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2189 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2190 (_ : Nat.Prime 2190) (h3 : 2190 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2190 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2191 (_ : Nat.Prime 2191) (h3 : 2191 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2191 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2192 (hp : Nat.Prime 2192) (_ : 2192 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2192 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2193 (_ : Nat.Prime 2193) (h3 : 2193 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2193 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2194 (_ : Nat.Prime 2194) (h3 : 2194 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2194 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2195 (hp : Nat.Prime 2195) (_ : 2195 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2195 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2196 (_ : Nat.Prime 2196) (h3 : 2196 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2196 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2197 (_ : Nat.Prime 2197) (h3 : 2197 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2197 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2198 (hp : Nat.Prime 2198) (_ : 2198 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2198 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2199 (_ : Nat.Prime 2199) (h3 : 2199 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2199 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2200 (_ : Nat.Prime 2200) (h3 : 2200 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2200 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2201 (hp : Nat.Prime 2201) (_ : 2201 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2201 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2202 (_ : Nat.Prime 2202) (h3 : 2202 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2202 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2203 (_ : Nat.Prime 2203) (h3 : 2203 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2203 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2204 (hp : Nat.Prime 2204) (_ : 2204 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2204 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2205 (_ : Nat.Prime 2205) (h3 : 2205 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2205 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2206 (_ : Nat.Prime 2206) (h3 : 2206 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2206 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2207 (_ : Nat.Prime 2207) (_ : 2207 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2207 = p + 18 * b ^ 2 :=
  ⟨1559, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2208 (_ : Nat.Prime 2208) (h3 : 2208 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2208 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2209 (_ : Nat.Prime 2209) (h3 : 2209 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2209 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2210 (hp : Nat.Prime 2210) (_ : 2210 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2210 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2211 (_ : Nat.Prime 2211) (h3 : 2211 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2211 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2212 (_ : Nat.Prime 2212) (h3 : 2212 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2212 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2213 (_ : Nat.Prime 2213) (_ : 2213 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2213 = p + 18 * b ^ 2 :=
  ⟨2141, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2214 (_ : Nat.Prime 2214) (h3 : 2214 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2214 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2215 (_ : Nat.Prime 2215) (h3 : 2215 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2215 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2216 (hp : Nat.Prime 2216) (_ : 2216 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2216 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2217 (_ : Nat.Prime 2217) (h3 : 2217 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2217 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2218 (_ : Nat.Prime 2218) (h3 : 2218 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2218 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2219 (hp : Nat.Prime 2219) (_ : 2219 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2219 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2220 (_ : Nat.Prime 2220) (h3 : 2220 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2220 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2221 (_ : Nat.Prime 2221) (h3 : 2221 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2221 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2222 (hp : Nat.Prime 2222) (_ : 2222 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2222 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2223 (_ : Nat.Prime 2223) (h3 : 2223 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2223 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2224 (_ : Nat.Prime 2224) (h3 : 2224 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2224 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2225 (hp : Nat.Prime 2225) (_ : 2225 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2225 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2226 (_ : Nat.Prime 2226) (h3 : 2226 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2226 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2227 (_ : Nat.Prime 2227) (h3 : 2227 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2227 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2228 (hp : Nat.Prime 2228) (_ : 2228 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2228 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2229 (_ : Nat.Prime 2229) (h3 : 2229 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2229 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2230 (_ : Nat.Prime 2230) (h3 : 2230 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2230 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2231 (hp : Nat.Prime 2231) (_ : 2231 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2231 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2232 (_ : Nat.Prime 2232) (h3 : 2232 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2232 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2233 (_ : Nat.Prime 2233) (h3 : 2233 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2233 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2234 (hp : Nat.Prime 2234) (_ : 2234 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2234 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2235 (_ : Nat.Prime 2235) (h3 : 2235 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2235 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2236 (_ : Nat.Prime 2236) (h3 : 2236 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2236 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2237 (_ : Nat.Prime 2237) (_ : 2237 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2237 = p + 18 * b ^ 2 :=
  ⟨1949, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2238 (_ : Nat.Prime 2238) (h3 : 2238 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2238 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2239 (_ : Nat.Prime 2239) (h3 : 2239 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2239 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2240 (hp : Nat.Prime 2240) (_ : 2240 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2240 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2241 (_ : Nat.Prime 2241) (h3 : 2241 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2241 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2242 (_ : Nat.Prime 2242) (h3 : 2242 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2242 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2243 (_ : Nat.Prime 2243) (_ : 2243 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2243 = p + 18 * b ^ 2 :=
  ⟨2081, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2244 (_ : Nat.Prime 2244) (h3 : 2244 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2244 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2245 (_ : Nat.Prime 2245) (h3 : 2245 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2245 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2246 (hp : Nat.Prime 2246) (_ : 2246 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2246 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2247 (_ : Nat.Prime 2247) (h3 : 2247 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2247 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2248 (_ : Nat.Prime 2248) (h3 : 2248 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2248 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2249 (hp : Nat.Prime 2249) (_ : 2249 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2249 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2250 (_ : Nat.Prime 2250) (h3 : 2250 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2250 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2251 (_ : Nat.Prime 2251) (h3 : 2251 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2251 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2252 (hp : Nat.Prime 2252) (_ : 2252 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2252 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2253 (_ : Nat.Prime 2253) (h3 : 2253 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2253 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2254 (_ : Nat.Prime 2254) (h3 : 2254 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2254 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2255 (hp : Nat.Prime 2255) (_ : 2255 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2255 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2256 (_ : Nat.Prime 2256) (h3 : 2256 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2256 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2257 (_ : Nat.Prime 2257) (h3 : 2257 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2257 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2258 (hp : Nat.Prime 2258) (_ : 2258 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2258 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2259 (_ : Nat.Prime 2259) (h3 : 2259 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2259 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2260 (_ : Nat.Prime 2260) (h3 : 2260 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2260 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2261 (hp : Nat.Prime 2261) (_ : 2261 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2261 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2262 (_ : Nat.Prime 2262) (h3 : 2262 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2262 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2263 (_ : Nat.Prime 2263) (h3 : 2263 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2263 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2264 (hp : Nat.Prime 2264) (_ : 2264 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2264 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2265 (_ : Nat.Prime 2265) (h3 : 2265 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2265 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2266 (_ : Nat.Prime 2266) (h3 : 2266 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2266 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2267 (_ : Nat.Prime 2267) (_ : 2267 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2267 = p + 18 * b ^ 2 :=
  ⟨1979, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2268 (_ : Nat.Prime 2268) (h3 : 2268 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2268 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2269 (_ : Nat.Prime 2269) (h3 : 2269 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2269 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2270 (hp : Nat.Prime 2270) (_ : 2270 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2270 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2271 (_ : Nat.Prime 2271) (h3 : 2271 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2271 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2272 (_ : Nat.Prime 2272) (h3 : 2272 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2272 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2273 (_ : Nat.Prime 2273) (_ : 2273 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2273 = p + 18 * b ^ 2 :=
  ⟨2111, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2274 (_ : Nat.Prime 2274) (h3 : 2274 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2274 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2275 (_ : Nat.Prime 2275) (h3 : 2275 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2275 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2276 (hp : Nat.Prime 2276) (_ : 2276 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2276 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2277 (_ : Nat.Prime 2277) (h3 : 2277 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2277 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2278 (_ : Nat.Prime 2278) (h3 : 2278 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2278 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2279 (hp : Nat.Prime 2279) (_ : 2279 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2279 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2280 (_ : Nat.Prime 2280) (h3 : 2280 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2280 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2281 (_ : Nat.Prime 2281) (h3 : 2281 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2281 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2282 (hp : Nat.Prime 2282) (_ : 2282 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2282 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2283 (_ : Nat.Prime 2283) (h3 : 2283 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2283 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2284 (_ : Nat.Prime 2284) (h3 : 2284 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2284 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2285 (hp : Nat.Prime 2285) (_ : 2285 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2285 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2286 (_ : Nat.Prime 2286) (h3 : 2286 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2286 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2287 (_ : Nat.Prime 2287) (h3 : 2287 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2287 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2288 (hp : Nat.Prime 2288) (_ : 2288 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2288 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2289 (_ : Nat.Prime 2289) (h3 : 2289 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2289 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2290 (_ : Nat.Prime 2290) (h3 : 2290 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2290 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2291 (hp : Nat.Prime 2291) (_ : 2291 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2291 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2292 (_ : Nat.Prime 2292) (h3 : 2292 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2292 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2293 (_ : Nat.Prime 2293) (h3 : 2293 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2293 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2294 (hp : Nat.Prime 2294) (_ : 2294 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2294 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2295 (_ : Nat.Prime 2295) (h3 : 2295 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2295 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2296 (_ : Nat.Prime 2296) (h3 : 2296 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2296 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2297 (_ : Nat.Prime 2297) (_ : 2297 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2297 = p + 18 * b ^ 2 :=
  ⟨1847, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2298 (_ : Nat.Prime 2298) (h3 : 2298 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2298 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2299 (_ : Nat.Prime 2299) (h3 : 2299 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2299 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2300 (hp : Nat.Prime 2300) (_ : 2300 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2300 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2301 (_ : Nat.Prime 2301) (h3 : 2301 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2301 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2302 (_ : Nat.Prime 2302) (h3 : 2302 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2302 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2303 (hp : Nat.Prime 2303) (_ : 2303 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2303 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2304 (_ : Nat.Prime 2304) (h3 : 2304 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2304 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2305 (_ : Nat.Prime 2305) (h3 : 2305 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2305 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2306 (hp : Nat.Prime 2306) (_ : 2306 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2306 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2307 (_ : Nat.Prime 2307) (h3 : 2307 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2307 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2308 (_ : Nat.Prime 2308) (h3 : 2308 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2308 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2309 (_ : Nat.Prime 2309) (_ : 2309 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2309 = p + 18 * b ^ 2 :=
  ⟨2237, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2310 (_ : Nat.Prime 2310) (h3 : 2310 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2310 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2311 (_ : Nat.Prime 2311) (h3 : 2311 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2311 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2312 (hp : Nat.Prime 2312) (_ : 2312 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2312 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2313 (_ : Nat.Prime 2313) (h3 : 2313 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2313 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2314 (_ : Nat.Prime 2314) (h3 : 2314 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2314 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2315 (hp : Nat.Prime 2315) (_ : 2315 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2315 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2316 (_ : Nat.Prime 2316) (h3 : 2316 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2316 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2317 (_ : Nat.Prime 2317) (h3 : 2317 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2317 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2318 (hp : Nat.Prime 2318) (_ : 2318 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2318 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2319 (_ : Nat.Prime 2319) (h3 : 2319 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2319 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2320 (_ : Nat.Prime 2320) (h3 : 2320 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2320 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2321 (hp : Nat.Prime 2321) (_ : 2321 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2321 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2322 (_ : Nat.Prime 2322) (h3 : 2322 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2322 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2323 (_ : Nat.Prime 2323) (h3 : 2323 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2323 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2324 (hp : Nat.Prime 2324) (_ : 2324 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2324 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2325 (_ : Nat.Prime 2325) (h3 : 2325 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2325 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2326 (_ : Nat.Prime 2326) (h3 : 2326 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2326 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2327 (hp : Nat.Prime 2327) (_ : 2327 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2327 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2328 (_ : Nat.Prime 2328) (h3 : 2328 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2328 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2329 (_ : Nat.Prime 2329) (h3 : 2329 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2329 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2330 (hp : Nat.Prime 2330) (_ : 2330 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2330 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2331 (_ : Nat.Prime 2331) (h3 : 2331 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2331 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2332 (_ : Nat.Prime 2332) (h3 : 2332 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2332 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2333 (_ : Nat.Prime 2333) (_ : 2333 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2333 = p + 18 * b ^ 2 :=
  ⟨1451, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2334 (_ : Nat.Prime 2334) (h3 : 2334 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2334 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2335 (_ : Nat.Prime 2335) (h3 : 2335 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2335 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2336 (hp : Nat.Prime 2336) (_ : 2336 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2336 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2337 (_ : Nat.Prime 2337) (h3 : 2337 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2337 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2338 (_ : Nat.Prime 2338) (h3 : 2338 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2338 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2339 (_ : Nat.Prime 2339) (_ : 2339 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2339 = p + 18 * b ^ 2 :=
  ⟨2267, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2340 (_ : Nat.Prime 2340) (h3 : 2340 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2340 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2341 (_ : Nat.Prime 2341) (h3 : 2341 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2341 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2342 (hp : Nat.Prime 2342) (_ : 2342 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2342 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2343 (_ : Nat.Prime 2343) (h3 : 2343 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2343 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2344 (_ : Nat.Prime 2344) (h3 : 2344 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2344 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2345 (hp : Nat.Prime 2345) (_ : 2345 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2345 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2346 (_ : Nat.Prime 2346) (h3 : 2346 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2346 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2347 (_ : Nat.Prime 2347) (h3 : 2347 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2347 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2348 (hp : Nat.Prime 2348) (_ : 2348 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2348 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2349 (_ : Nat.Prime 2349) (h3 : 2349 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2349 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2350 (_ : Nat.Prime 2350) (h3 : 2350 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2350 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2351 (_ : Nat.Prime 2351) (_ : 2351 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2351 = p + 18 * b ^ 2 :=
  ⟨2333, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2352 (_ : Nat.Prime 2352) (h3 : 2352 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2352 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2353 (_ : Nat.Prime 2353) (h3 : 2353 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2353 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2354 (hp : Nat.Prime 2354) (_ : 2354 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2354 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2355 (_ : Nat.Prime 2355) (h3 : 2355 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2355 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2356 (_ : Nat.Prime 2356) (h3 : 2356 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2356 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2357 (_ : Nat.Prime 2357) (_ : 2357 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2357 = p + 18 * b ^ 2 :=
  ⟨2339, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2358 (_ : Nat.Prime 2358) (h3 : 2358 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2358 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2359 (_ : Nat.Prime 2359) (h3 : 2359 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2359 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2360 (hp : Nat.Prime 2360) (_ : 2360 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2360 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2361 (_ : Nat.Prime 2361) (h3 : 2361 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2361 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2362 (_ : Nat.Prime 2362) (h3 : 2362 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2362 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2363 (hp : Nat.Prime 2363) (_ : 2363 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2363 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2364 (_ : Nat.Prime 2364) (h3 : 2364 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2364 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2365 (_ : Nat.Prime 2365) (h3 : 2365 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2365 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2366 (hp : Nat.Prime 2366) (_ : 2366 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2366 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2367 (_ : Nat.Prime 2367) (h3 : 2367 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2367 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2368 (_ : Nat.Prime 2368) (h3 : 2368 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2368 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2369 (hp : Nat.Prime 2369) (_ : 2369 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2369 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2370 (_ : Nat.Prime 2370) (h3 : 2370 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2370 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2371 (_ : Nat.Prime 2371) (h3 : 2371 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2371 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2372 (hp : Nat.Prime 2372) (_ : 2372 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2372 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2373 (_ : Nat.Prime 2373) (h3 : 2373 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2373 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2374 (_ : Nat.Prime 2374) (h3 : 2374 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2374 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2375 (hp : Nat.Prime 2375) (_ : 2375 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2375 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2376 (_ : Nat.Prime 2376) (h3 : 2376 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2376 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2377 (_ : Nat.Prime 2377) (h3 : 2377 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2377 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2378 (hp : Nat.Prime 2378) (_ : 2378 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2378 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2379 (_ : Nat.Prime 2379) (h3 : 2379 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2379 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2380 (_ : Nat.Prime 2380) (h3 : 2380 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2380 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2381 (_ : Nat.Prime 2381) (_ : 2381 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2381 = p + 18 * b ^ 2 :=
  ⟨2309, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2382 (_ : Nat.Prime 2382) (h3 : 2382 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2382 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2383 (_ : Nat.Prime 2383) (h3 : 2383 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2383 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2384 (hp : Nat.Prime 2384) (_ : 2384 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2384 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2385 (_ : Nat.Prime 2385) (h3 : 2385 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2385 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2386 (_ : Nat.Prime 2386) (h3 : 2386 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2386 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2387 (hp : Nat.Prime 2387) (_ : 2387 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2387 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2388 (_ : Nat.Prime 2388) (h3 : 2388 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2388 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2389 (_ : Nat.Prime 2389) (h3 : 2389 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2389 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2390 (hp : Nat.Prime 2390) (_ : 2390 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2390 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2391 (_ : Nat.Prime 2391) (h3 : 2391 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2391 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2392 (_ : Nat.Prime 2392) (h3 : 2392 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2392 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2393 (_ : Nat.Prime 2393) (_ : 2393 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2393 = p + 18 * b ^ 2 :=
  ⟨1511, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2394 (_ : Nat.Prime 2394) (h3 : 2394 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2394 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2395 (_ : Nat.Prime 2395) (h3 : 2395 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2395 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2396 (hp : Nat.Prime 2396) (_ : 2396 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2396 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2397 (_ : Nat.Prime 2397) (h3 : 2397 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2397 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2398 (_ : Nat.Prime 2398) (h3 : 2398 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2398 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2399 (_ : Nat.Prime 2399) (_ : 2399 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2399 = p + 18 * b ^ 2 :=
  ⟨2381, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2400 (_ : Nat.Prime 2400) (h3 : 2400 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2400 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2401 (_ : Nat.Prime 2401) (h3 : 2401 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2401 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2402 (hp : Nat.Prime 2402) (_ : 2402 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2402 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2403 (_ : Nat.Prime 2403) (h3 : 2403 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2403 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2404 (_ : Nat.Prime 2404) (h3 : 2404 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2404 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2405 (hp : Nat.Prime 2405) (_ : 2405 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2405 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2406 (_ : Nat.Prime 2406) (h3 : 2406 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2406 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2407 (_ : Nat.Prime 2407) (h3 : 2407 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2407 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2408 (hp : Nat.Prime 2408) (_ : 2408 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2408 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2409 (_ : Nat.Prime 2409) (h3 : 2409 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2409 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2410 (_ : Nat.Prime 2410) (h3 : 2410 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2410 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2411 (_ : Nat.Prime 2411) (_ : 2411 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2411 = p + 18 * b ^ 2 :=
  ⟨2393, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2412 (_ : Nat.Prime 2412) (h3 : 2412 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2412 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2413 (_ : Nat.Prime 2413) (h3 : 2413 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2413 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2414 (hp : Nat.Prime 2414) (_ : 2414 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2414 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2415 (_ : Nat.Prime 2415) (h3 : 2415 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2415 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2416 (_ : Nat.Prime 2416) (h3 : 2416 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2416 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2417 (_ : Nat.Prime 2417) (_ : 2417 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2417 = p + 18 * b ^ 2 :=
  ⟨2399, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2418 (_ : Nat.Prime 2418) (h3 : 2418 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2418 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2419 (_ : Nat.Prime 2419) (h3 : 2419 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2419 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2420 (hp : Nat.Prime 2420) (_ : 2420 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2420 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2421 (_ : Nat.Prime 2421) (h3 : 2421 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2421 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2422 (_ : Nat.Prime 2422) (h3 : 2422 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2422 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2423 (_ : Nat.Prime 2423) (_ : 2423 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2423 = p + 18 * b ^ 2 :=
  ⟨2351, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2424 (_ : Nat.Prime 2424) (h3 : 2424 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2424 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2425 (_ : Nat.Prime 2425) (h3 : 2425 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2425 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2426 (hp : Nat.Prime 2426) (_ : 2426 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2426 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2427 (_ : Nat.Prime 2427) (h3 : 2427 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2427 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2428 (_ : Nat.Prime 2428) (h3 : 2428 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2428 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2429 (hp : Nat.Prime 2429) (_ : 2429 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2429 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2430 (_ : Nat.Prime 2430) (h3 : 2430 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2430 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2431 (_ : Nat.Prime 2431) (h3 : 2431 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2431 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2432 (hp : Nat.Prime 2432) (_ : 2432 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2432 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2433 (_ : Nat.Prime 2433) (h3 : 2433 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2433 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2434 (_ : Nat.Prime 2434) (h3 : 2434 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2434 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2435 (hp : Nat.Prime 2435) (_ : 2435 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2435 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2436 (_ : Nat.Prime 2436) (h3 : 2436 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2436 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2437 (_ : Nat.Prime 2437) (h3 : 2437 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2437 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2438 (hp : Nat.Prime 2438) (_ : 2438 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2438 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2439 (_ : Nat.Prime 2439) (h3 : 2439 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2439 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2440 (_ : Nat.Prime 2440) (h3 : 2440 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2440 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2441 (_ : Nat.Prime 2441) (_ : 2441 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2441 = p + 18 * b ^ 2 :=
  ⟨2423, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2442 (_ : Nat.Prime 2442) (h3 : 2442 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2442 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2443 (_ : Nat.Prime 2443) (h3 : 2443 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2443 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2444 (hp : Nat.Prime 2444) (_ : 2444 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2444 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2445 (_ : Nat.Prime 2445) (h3 : 2445 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2445 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2446 (_ : Nat.Prime 2446) (h3 : 2446 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2446 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2447 (_ : Nat.Prime 2447) (_ : 2447 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2447 = p + 18 * b ^ 2 :=
  ⟨1997, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2448 (_ : Nat.Prime 2448) (h3 : 2448 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2448 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2449 (_ : Nat.Prime 2449) (h3 : 2449 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2449 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2450 (hp : Nat.Prime 2450) (_ : 2450 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2450 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2451 (_ : Nat.Prime 2451) (h3 : 2451 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2451 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2452 (_ : Nat.Prime 2452) (h3 : 2452 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2452 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2453 (hp : Nat.Prime 2453) (_ : 2453 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2453 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2454 (_ : Nat.Prime 2454) (h3 : 2454 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2454 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2455 (_ : Nat.Prime 2455) (h3 : 2455 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2455 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2456 (hp : Nat.Prime 2456) (_ : 2456 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2456 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2457 (_ : Nat.Prime 2457) (h3 : 2457 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2457 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2458 (_ : Nat.Prime 2458) (h3 : 2458 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2458 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2459 (_ : Nat.Prime 2459) (_ : 2459 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2459 = p + 18 * b ^ 2 :=
  ⟨2441, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2460 (_ : Nat.Prime 2460) (h3 : 2460 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2460 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2461 (_ : Nat.Prime 2461) (h3 : 2461 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2461 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2462 (hp : Nat.Prime 2462) (_ : 2462 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2462 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2463 (_ : Nat.Prime 2463) (h3 : 2463 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2463 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2464 (_ : Nat.Prime 2464) (h3 : 2464 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2464 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2465 (hp : Nat.Prime 2465) (_ : 2465 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2465 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2466 (_ : Nat.Prime 2466) (h3 : 2466 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2466 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2467 (_ : Nat.Prime 2467) (h3 : 2467 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2467 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2468 (hp : Nat.Prime 2468) (_ : 2468 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2468 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2469 (_ : Nat.Prime 2469) (h3 : 2469 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2469 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2470 (_ : Nat.Prime 2470) (h3 : 2470 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2470 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2471 (hp : Nat.Prime 2471) (_ : 2471 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2471 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2472 (_ : Nat.Prime 2472) (h3 : 2472 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2472 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2473 (_ : Nat.Prime 2473) (h3 : 2473 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2473 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2474 (hp : Nat.Prime 2474) (_ : 2474 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2474 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2475 (_ : Nat.Prime 2475) (h3 : 2475 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2475 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2476 (_ : Nat.Prime 2476) (h3 : 2476 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2476 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2477 (_ : Nat.Prime 2477) (_ : 2477 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2477 = p + 18 * b ^ 2 :=
  ⟨2459, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2478 (_ : Nat.Prime 2478) (h3 : 2478 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2478 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2479 (_ : Nat.Prime 2479) (h3 : 2479 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2479 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2480 (hp : Nat.Prime 2480) (_ : 2480 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2480 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2481 (_ : Nat.Prime 2481) (h3 : 2481 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2481 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2482 (_ : Nat.Prime 2482) (h3 : 2482 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2482 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2483 (hp : Nat.Prime 2483) (_ : 2483 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2483 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2484 (_ : Nat.Prime 2484) (h3 : 2484 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2484 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2485 (_ : Nat.Prime 2485) (h3 : 2485 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2485 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2486 (hp : Nat.Prime 2486) (_ : 2486 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2486 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2487 (_ : Nat.Prime 2487) (h3 : 2487 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2487 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2488 (_ : Nat.Prime 2488) (h3 : 2488 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2488 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2489 (hp : Nat.Prime 2489) (_ : 2489 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2489 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2490 (_ : Nat.Prime 2490) (h3 : 2490 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2490 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2491 (_ : Nat.Prime 2491) (h3 : 2491 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2491 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2492 (hp : Nat.Prime 2492) (_ : 2492 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2492 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2493 (_ : Nat.Prime 2493) (h3 : 2493 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2493 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2494 (_ : Nat.Prime 2494) (h3 : 2494 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2494 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2495 (hp : Nat.Prime 2495) (_ : 2495 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2495 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2496 (_ : Nat.Prime 2496) (h3 : 2496 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2496 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2497 (_ : Nat.Prime 2497) (h3 : 2497 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2497 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2498 (hp : Nat.Prime 2498) (_ : 2498 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2498 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2499 (_ : Nat.Prime 2499) (h3 : 2499 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2499 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2500 (_ : Nat.Prime 2500) (h3 : 2500 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2500 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2501 (hp : Nat.Prime 2501) (_ : 2501 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2501 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2502 (_ : Nat.Prime 2502) (h3 : 2502 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2502 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2503 (_ : Nat.Prime 2503) (h3 : 2503 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2503 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2504 (hp : Nat.Prime 2504) (_ : 2504 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2504 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2505 (_ : Nat.Prime 2505) (h3 : 2505 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2505 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2506 (_ : Nat.Prime 2506) (h3 : 2506 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2506 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2507 (hp : Nat.Prime 2507) (_ : 2507 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2507 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2508 (_ : Nat.Prime 2508) (h3 : 2508 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2508 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2509 (_ : Nat.Prime 2509) (h3 : 2509 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2509 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2510 (hp : Nat.Prime 2510) (_ : 2510 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2510 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2511 (_ : Nat.Prime 2511) (h3 : 2511 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2511 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2512 (_ : Nat.Prime 2512) (h3 : 2512 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2512 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2513 (hp : Nat.Prime 2513) (_ : 2513 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2513 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2514 (_ : Nat.Prime 2514) (h3 : 2514 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2514 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2515 (_ : Nat.Prime 2515) (h3 : 2515 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2515 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2516 (hp : Nat.Prime 2516) (_ : 2516 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2516 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2517 (_ : Nat.Prime 2517) (h3 : 2517 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2517 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2518 (_ : Nat.Prime 2518) (h3 : 2518 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2518 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2519 (hp : Nat.Prime 2519) (_ : 2519 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2519 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2520 (_ : Nat.Prime 2520) (h3 : 2520 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2520 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2521 (_ : Nat.Prime 2521) (h3 : 2521 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2521 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2522 (hp : Nat.Prime 2522) (_ : 2522 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2522 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2523 (_ : Nat.Prime 2523) (h3 : 2523 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2523 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2524 (_ : Nat.Prime 2524) (h3 : 2524 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2524 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2525 (hp : Nat.Prime 2525) (_ : 2525 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2525 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2526 (_ : Nat.Prime 2526) (h3 : 2526 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2526 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2527 (_ : Nat.Prime 2527) (h3 : 2527 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2527 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2528 (hp : Nat.Prime 2528) (_ : 2528 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2528 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2529 (_ : Nat.Prime 2529) (h3 : 2529 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2529 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2530 (_ : Nat.Prime 2530) (h3 : 2530 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2530 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2531 (_ : Nat.Prime 2531) (_ : 2531 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2531 = p + 18 * b ^ 2 :=
  ⟨2459, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2532 (_ : Nat.Prime 2532) (h3 : 2532 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2532 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2533 (_ : Nat.Prime 2533) (h3 : 2533 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2533 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2534 (hp : Nat.Prime 2534) (_ : 2534 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2534 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2535 (_ : Nat.Prime 2535) (h3 : 2535 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2535 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2536 (_ : Nat.Prime 2536) (h3 : 2536 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2536 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2537 (hp : Nat.Prime 2537) (_ : 2537 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2537 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2538 (_ : Nat.Prime 2538) (h3 : 2538 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2538 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2539 (_ : Nat.Prime 2539) (h3 : 2539 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2539 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2540 (hp : Nat.Prime 2540) (_ : 2540 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2540 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2541 (_ : Nat.Prime 2541) (h3 : 2541 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2541 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2542 (_ : Nat.Prime 2542) (h3 : 2542 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2542 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2543 (_ : Nat.Prime 2543) (_ : 2543 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2543 = p + 18 * b ^ 2 :=
  ⟨2381, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2544 (_ : Nat.Prime 2544) (h3 : 2544 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2544 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2545 (_ : Nat.Prime 2545) (h3 : 2545 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2545 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2546 (hp : Nat.Prime 2546) (_ : 2546 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2546 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2547 (_ : Nat.Prime 2547) (h3 : 2547 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2547 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2548 (_ : Nat.Prime 2548) (h3 : 2548 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2548 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2549 (_ : Nat.Prime 2549) (_ : 2549 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2549 = p + 18 * b ^ 2 :=
  ⟨2531, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2550 (_ : Nat.Prime 2550) (h3 : 2550 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2550 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2551 (_ : Nat.Prime 2551) (h3 : 2551 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2551 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2552 (hp : Nat.Prime 2552) (_ : 2552 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2552 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2553 (_ : Nat.Prime 2553) (h3 : 2553 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2553 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2554 (_ : Nat.Prime 2554) (h3 : 2554 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2554 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2555 (hp : Nat.Prime 2555) (_ : 2555 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2555 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2556 (_ : Nat.Prime 2556) (h3 : 2556 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2556 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2557 (_ : Nat.Prime 2557) (h3 : 2557 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2557 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2558 (hp : Nat.Prime 2558) (_ : 2558 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2558 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2559 (_ : Nat.Prime 2559) (h3 : 2559 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2559 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2560 (_ : Nat.Prime 2560) (h3 : 2560 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2560 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2561 (hp : Nat.Prime 2561) (_ : 2561 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2561 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2562 (_ : Nat.Prime 2562) (h3 : 2562 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2562 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2563 (_ : Nat.Prime 2563) (h3 : 2563 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2563 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2564 (hp : Nat.Prime 2564) (_ : 2564 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2564 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2565 (_ : Nat.Prime 2565) (h3 : 2565 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2565 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2566 (_ : Nat.Prime 2566) (h3 : 2566 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2566 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2567 (hp : Nat.Prime 2567) (_ : 2567 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2567 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2568 (_ : Nat.Prime 2568) (h3 : 2568 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2568 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2569 (_ : Nat.Prime 2569) (h3 : 2569 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2569 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2570 (hp : Nat.Prime 2570) (_ : 2570 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2570 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2571 (_ : Nat.Prime 2571) (h3 : 2571 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2571 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2572 (_ : Nat.Prime 2572) (h3 : 2572 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2572 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2573 (hp : Nat.Prime 2573) (_ : 2573 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2573 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2574 (_ : Nat.Prime 2574) (h3 : 2574 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2574 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2575 (_ : Nat.Prime 2575) (h3 : 2575 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2575 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2576 (hp : Nat.Prime 2576) (_ : 2576 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2576 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2577 (_ : Nat.Prime 2577) (h3 : 2577 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2577 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2578 (_ : Nat.Prime 2578) (h3 : 2578 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2578 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2579 (_ : Nat.Prime 2579) (_ : 2579 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2579 = p + 18 * b ^ 2 :=
  ⟨2417, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2580 (_ : Nat.Prime 2580) (h3 : 2580 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2580 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2581 (_ : Nat.Prime 2581) (h3 : 2581 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2581 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2582 (hp : Nat.Prime 2582) (_ : 2582 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2582 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2583 (_ : Nat.Prime 2583) (h3 : 2583 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2583 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2584 (_ : Nat.Prime 2584) (h3 : 2584 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2584 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2585 (hp : Nat.Prime 2585) (_ : 2585 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2585 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2586 (_ : Nat.Prime 2586) (h3 : 2586 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2586 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2587 (_ : Nat.Prime 2587) (h3 : 2587 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2587 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2588 (hp : Nat.Prime 2588) (_ : 2588 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2588 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2589 (_ : Nat.Prime 2589) (h3 : 2589 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2589 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2590 (_ : Nat.Prime 2590) (h3 : 2590 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2590 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2591 (_ : Nat.Prime 2591) (_ : 2591 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2591 = p + 18 * b ^ 2 :=
  ⟨2141, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2592 (_ : Nat.Prime 2592) (h3 : 2592 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2592 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2593 (_ : Nat.Prime 2593) (h3 : 2593 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2593 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2594 (hp : Nat.Prime 2594) (_ : 2594 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2594 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2595 (_ : Nat.Prime 2595) (h3 : 2595 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2595 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2596 (_ : Nat.Prime 2596) (h3 : 2596 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2596 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2597 (hp : Nat.Prime 2597) (_ : 2597 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2597 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2598 (_ : Nat.Prime 2598) (h3 : 2598 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2598 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2599 (_ : Nat.Prime 2599) (h3 : 2599 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2599 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2600 (hp : Nat.Prime 2600) (_ : 2600 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2600 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2601 (_ : Nat.Prime 2601) (h3 : 2601 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2601 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2602 (_ : Nat.Prime 2602) (h3 : 2602 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2602 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2603 (hp : Nat.Prime 2603) (_ : 2603 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2603 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2604 (_ : Nat.Prime 2604) (h3 : 2604 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2604 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2605 (_ : Nat.Prime 2605) (h3 : 2605 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2605 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2606 (hp : Nat.Prime 2606) (_ : 2606 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2606 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2607 (_ : Nat.Prime 2607) (h3 : 2607 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2607 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2608 (_ : Nat.Prime 2608) (h3 : 2608 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2608 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2609 (_ : Nat.Prime 2609) (_ : 2609 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2609 = p + 18 * b ^ 2 :=
  ⟨2591, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2610 (_ : Nat.Prime 2610) (h3 : 2610 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2610 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2611 (_ : Nat.Prime 2611) (h3 : 2611 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2611 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2612 (hp : Nat.Prime 2612) (_ : 2612 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2612 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2613 (_ : Nat.Prime 2613) (h3 : 2613 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2613 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2614 (_ : Nat.Prime 2614) (h3 : 2614 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2614 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2615 (hp : Nat.Prime 2615) (_ : 2615 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2615 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2616 (_ : Nat.Prime 2616) (h3 : 2616 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2616 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2617 (_ : Nat.Prime 2617) (h3 : 2617 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2617 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2618 (hp : Nat.Prime 2618) (_ : 2618 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2618 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2619 (_ : Nat.Prime 2619) (h3 : 2619 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2619 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2620 (_ : Nat.Prime 2620) (h3 : 2620 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2620 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2621 (_ : Nat.Prime 2621) (_ : 2621 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2621 = p + 18 * b ^ 2 :=
  ⟨2549, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2622 (_ : Nat.Prime 2622) (h3 : 2622 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2622 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2623 (_ : Nat.Prime 2623) (h3 : 2623 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2623 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2624 (hp : Nat.Prime 2624) (_ : 2624 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2624 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2625 (_ : Nat.Prime 2625) (h3 : 2625 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2625 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2626 (_ : Nat.Prime 2626) (h3 : 2626 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2626 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2627 (hp : Nat.Prime 2627) (_ : 2627 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2627 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2628 (_ : Nat.Prime 2628) (h3 : 2628 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2628 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2629 (_ : Nat.Prime 2629) (h3 : 2629 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2629 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2630 (hp : Nat.Prime 2630) (_ : 2630 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2630 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2631 (_ : Nat.Prime 2631) (h3 : 2631 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2631 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2632 (_ : Nat.Prime 2632) (h3 : 2632 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2632 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2633 (_ : Nat.Prime 2633) (_ : 2633 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2633 = p + 18 * b ^ 2 :=
  ⟨1481, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2634 (_ : Nat.Prime 2634) (h3 : 2634 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2634 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2635 (_ : Nat.Prime 2635) (h3 : 2635 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2635 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2636 (hp : Nat.Prime 2636) (_ : 2636 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2636 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2637 (_ : Nat.Prime 2637) (h3 : 2637 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2637 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2638 (_ : Nat.Prime 2638) (h3 : 2638 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2638 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2639 (hp : Nat.Prime 2639) (_ : 2639 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2639 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2640 (_ : Nat.Prime 2640) (h3 : 2640 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2640 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2641 (_ : Nat.Prime 2641) (h3 : 2641 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2641 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2642 (hp : Nat.Prime 2642) (_ : 2642 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2642 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2643 (_ : Nat.Prime 2643) (h3 : 2643 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2643 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2644 (_ : Nat.Prime 2644) (h3 : 2644 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2644 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2645 (hp : Nat.Prime 2645) (_ : 2645 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2645 = p + 18 * b ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_2646 (_ : Nat.Prime 2646) (h3 : 2646 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2646 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_2647 (_ : Nat.Prime 2647) (h3 : 2647 % 3 = 2) : ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ 2647 = p + 18 * b ^ 2 :=
  absurd h3 (by decide)
private theorem exists_block_2048_2067 (q : ℕ) (hlo : 2048 ≤ q) (hhi : q ≤ 2067) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2048 hp h3
  · exact exists_2049 hp h3
  · exact exists_2050 hp h3
  · exact exists_2051 hp h3
  · exact exists_2052 hp h3
  · exact exists_2053 hp h3
  · exact exists_2054 hp h3
  · exact exists_2055 hp h3
  · exact exists_2056 hp h3
  · exact exists_2057 hp h3
  · exact exists_2058 hp h3
  · exact exists_2059 hp h3
  · exact exists_2060 hp h3
  · exact exists_2061 hp h3
  · exact exists_2062 hp h3
  · exact exists_2063 hp h3
  · exact exists_2064 hp h3
  · exact exists_2065 hp h3
  · exact exists_2066 hp h3
  · exact exists_2067 hp h3
private theorem exists_block_2068_2087 (q : ℕ) (hlo : 2068 ≤ q) (hhi : q ≤ 2087) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2068 hp h3
  · exact exists_2069 hp h3
  · exact exists_2070 hp h3
  · exact exists_2071 hp h3
  · exact exists_2072 hp h3
  · exact exists_2073 hp h3
  · exact exists_2074 hp h3
  · exact exists_2075 hp h3
  · exact exists_2076 hp h3
  · exact exists_2077 hp h3
  · exact exists_2078 hp h3
  · exact exists_2079 hp h3
  · exact exists_2080 hp h3
  · exact exists_2081 hp h3
  · exact exists_2082 hp h3
  · exact exists_2083 hp h3
  · exact exists_2084 hp h3
  · exact exists_2085 hp h3
  · exact exists_2086 hp h3
  · exact exists_2087 hp h3
private theorem exists_block_2088_2107 (q : ℕ) (hlo : 2088 ≤ q) (hhi : q ≤ 2107) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2088 hp h3
  · exact exists_2089 hp h3
  · exact exists_2090 hp h3
  · exact exists_2091 hp h3
  · exact exists_2092 hp h3
  · exact exists_2093 hp h3
  · exact exists_2094 hp h3
  · exact exists_2095 hp h3
  · exact exists_2096 hp h3
  · exact exists_2097 hp h3
  · exact exists_2098 hp h3
  · exact exists_2099 hp h3
  · exact exists_2100 hp h3
  · exact exists_2101 hp h3
  · exact exists_2102 hp h3
  · exact exists_2103 hp h3
  · exact exists_2104 hp h3
  · exact exists_2105 hp h3
  · exact exists_2106 hp h3
  · exact exists_2107 hp h3
private theorem exists_block_2108_2127 (q : ℕ) (hlo : 2108 ≤ q) (hhi : q ≤ 2127) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2108 hp h3
  · exact exists_2109 hp h3
  · exact exists_2110 hp h3
  · exact exists_2111 hp h3
  · exact exists_2112 hp h3
  · exact exists_2113 hp h3
  · exact exists_2114 hp h3
  · exact exists_2115 hp h3
  · exact exists_2116 hp h3
  · exact exists_2117 hp h3
  · exact exists_2118 hp h3
  · exact exists_2119 hp h3
  · exact exists_2120 hp h3
  · exact exists_2121 hp h3
  · exact exists_2122 hp h3
  · exact exists_2123 hp h3
  · exact exists_2124 hp h3
  · exact exists_2125 hp h3
  · exact exists_2126 hp h3
  · exact exists_2127 hp h3
private theorem exists_block_2128_2147 (q : ℕ) (hlo : 2128 ≤ q) (hhi : q ≤ 2147) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2128 hp h3
  · exact exists_2129 hp h3
  · exact exists_2130 hp h3
  · exact exists_2131 hp h3
  · exact exists_2132 hp h3
  · exact exists_2133 hp h3
  · exact exists_2134 hp h3
  · exact exists_2135 hp h3
  · exact exists_2136 hp h3
  · exact exists_2137 hp h3
  · exact exists_2138 hp h3
  · exact exists_2139 hp h3
  · exact exists_2140 hp h3
  · exact exists_2141 hp h3
  · exact exists_2142 hp h3
  · exact exists_2143 hp h3
  · exact exists_2144 hp h3
  · exact exists_2145 hp h3
  · exact exists_2146 hp h3
  · exact exists_2147 hp h3
private theorem exists_block_2148_2167 (q : ℕ) (hlo : 2148 ≤ q) (hhi : q ≤ 2167) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2148 hp h3
  · exact exists_2149 hp h3
  · exact exists_2150 hp h3
  · exact exists_2151 hp h3
  · exact exists_2152 hp h3
  · exact exists_2153 hp h3
  · exact exists_2154 hp h3
  · exact exists_2155 hp h3
  · exact exists_2156 hp h3
  · exact exists_2157 hp h3
  · exact exists_2158 hp h3
  · exact exists_2159 hp h3
  · exact exists_2160 hp h3
  · exact exists_2161 hp h3
  · exact exists_2162 hp h3
  · exact exists_2163 hp h3
  · exact exists_2164 hp h3
  · exact exists_2165 hp h3
  · exact exists_2166 hp h3
  · exact exists_2167 hp h3
private theorem exists_block_2168_2187 (q : ℕ) (hlo : 2168 ≤ q) (hhi : q ≤ 2187) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2168 hp h3
  · exact exists_2169 hp h3
  · exact exists_2170 hp h3
  · exact exists_2171 hp h3
  · exact exists_2172 hp h3
  · exact exists_2173 hp h3
  · exact exists_2174 hp h3
  · exact exists_2175 hp h3
  · exact exists_2176 hp h3
  · exact exists_2177 hp h3
  · exact exists_2178 hp h3
  · exact exists_2179 hp h3
  · exact exists_2180 hp h3
  · exact exists_2181 hp h3
  · exact exists_2182 hp h3
  · exact exists_2183 hp h3
  · exact exists_2184 hp h3
  · exact exists_2185 hp h3
  · exact exists_2186 hp h3
  · exact exists_2187 hp h3
private theorem exists_block_2188_2207 (q : ℕ) (hlo : 2188 ≤ q) (hhi : q ≤ 2207) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2188 hp h3
  · exact exists_2189 hp h3
  · exact exists_2190 hp h3
  · exact exists_2191 hp h3
  · exact exists_2192 hp h3
  · exact exists_2193 hp h3
  · exact exists_2194 hp h3
  · exact exists_2195 hp h3
  · exact exists_2196 hp h3
  · exact exists_2197 hp h3
  · exact exists_2198 hp h3
  · exact exists_2199 hp h3
  · exact exists_2200 hp h3
  · exact exists_2201 hp h3
  · exact exists_2202 hp h3
  · exact exists_2203 hp h3
  · exact exists_2204 hp h3
  · exact exists_2205 hp h3
  · exact exists_2206 hp h3
  · exact exists_2207 hp h3
private theorem exists_block_2208_2227 (q : ℕ) (hlo : 2208 ≤ q) (hhi : q ≤ 2227) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2208 hp h3
  · exact exists_2209 hp h3
  · exact exists_2210 hp h3
  · exact exists_2211 hp h3
  · exact exists_2212 hp h3
  · exact exists_2213 hp h3
  · exact exists_2214 hp h3
  · exact exists_2215 hp h3
  · exact exists_2216 hp h3
  · exact exists_2217 hp h3
  · exact exists_2218 hp h3
  · exact exists_2219 hp h3
  · exact exists_2220 hp h3
  · exact exists_2221 hp h3
  · exact exists_2222 hp h3
  · exact exists_2223 hp h3
  · exact exists_2224 hp h3
  · exact exists_2225 hp h3
  · exact exists_2226 hp h3
  · exact exists_2227 hp h3
private theorem exists_block_2228_2247 (q : ℕ) (hlo : 2228 ≤ q) (hhi : q ≤ 2247) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2228 hp h3
  · exact exists_2229 hp h3
  · exact exists_2230 hp h3
  · exact exists_2231 hp h3
  · exact exists_2232 hp h3
  · exact exists_2233 hp h3
  · exact exists_2234 hp h3
  · exact exists_2235 hp h3
  · exact exists_2236 hp h3
  · exact exists_2237 hp h3
  · exact exists_2238 hp h3
  · exact exists_2239 hp h3
  · exact exists_2240 hp h3
  · exact exists_2241 hp h3
  · exact exists_2242 hp h3
  · exact exists_2243 hp h3
  · exact exists_2244 hp h3
  · exact exists_2245 hp h3
  · exact exists_2246 hp h3
  · exact exists_2247 hp h3
private theorem exists_block_2248_2267 (q : ℕ) (hlo : 2248 ≤ q) (hhi : q ≤ 2267) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2248 hp h3
  · exact exists_2249 hp h3
  · exact exists_2250 hp h3
  · exact exists_2251 hp h3
  · exact exists_2252 hp h3
  · exact exists_2253 hp h3
  · exact exists_2254 hp h3
  · exact exists_2255 hp h3
  · exact exists_2256 hp h3
  · exact exists_2257 hp h3
  · exact exists_2258 hp h3
  · exact exists_2259 hp h3
  · exact exists_2260 hp h3
  · exact exists_2261 hp h3
  · exact exists_2262 hp h3
  · exact exists_2263 hp h3
  · exact exists_2264 hp h3
  · exact exists_2265 hp h3
  · exact exists_2266 hp h3
  · exact exists_2267 hp h3
private theorem exists_block_2268_2287 (q : ℕ) (hlo : 2268 ≤ q) (hhi : q ≤ 2287) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2268 hp h3
  · exact exists_2269 hp h3
  · exact exists_2270 hp h3
  · exact exists_2271 hp h3
  · exact exists_2272 hp h3
  · exact exists_2273 hp h3
  · exact exists_2274 hp h3
  · exact exists_2275 hp h3
  · exact exists_2276 hp h3
  · exact exists_2277 hp h3
  · exact exists_2278 hp h3
  · exact exists_2279 hp h3
  · exact exists_2280 hp h3
  · exact exists_2281 hp h3
  · exact exists_2282 hp h3
  · exact exists_2283 hp h3
  · exact exists_2284 hp h3
  · exact exists_2285 hp h3
  · exact exists_2286 hp h3
  · exact exists_2287 hp h3
private theorem exists_block_2288_2307 (q : ℕ) (hlo : 2288 ≤ q) (hhi : q ≤ 2307) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2288 hp h3
  · exact exists_2289 hp h3
  · exact exists_2290 hp h3
  · exact exists_2291 hp h3
  · exact exists_2292 hp h3
  · exact exists_2293 hp h3
  · exact exists_2294 hp h3
  · exact exists_2295 hp h3
  · exact exists_2296 hp h3
  · exact exists_2297 hp h3
  · exact exists_2298 hp h3
  · exact exists_2299 hp h3
  · exact exists_2300 hp h3
  · exact exists_2301 hp h3
  · exact exists_2302 hp h3
  · exact exists_2303 hp h3
  · exact exists_2304 hp h3
  · exact exists_2305 hp h3
  · exact exists_2306 hp h3
  · exact exists_2307 hp h3
private theorem exists_block_2308_2327 (q : ℕ) (hlo : 2308 ≤ q) (hhi : q ≤ 2327) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2308 hp h3
  · exact exists_2309 hp h3
  · exact exists_2310 hp h3
  · exact exists_2311 hp h3
  · exact exists_2312 hp h3
  · exact exists_2313 hp h3
  · exact exists_2314 hp h3
  · exact exists_2315 hp h3
  · exact exists_2316 hp h3
  · exact exists_2317 hp h3
  · exact exists_2318 hp h3
  · exact exists_2319 hp h3
  · exact exists_2320 hp h3
  · exact exists_2321 hp h3
  · exact exists_2322 hp h3
  · exact exists_2323 hp h3
  · exact exists_2324 hp h3
  · exact exists_2325 hp h3
  · exact exists_2326 hp h3
  · exact exists_2327 hp h3
private theorem exists_block_2328_2347 (q : ℕ) (hlo : 2328 ≤ q) (hhi : q ≤ 2347) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2328 hp h3
  · exact exists_2329 hp h3
  · exact exists_2330 hp h3
  · exact exists_2331 hp h3
  · exact exists_2332 hp h3
  · exact exists_2333 hp h3
  · exact exists_2334 hp h3
  · exact exists_2335 hp h3
  · exact exists_2336 hp h3
  · exact exists_2337 hp h3
  · exact exists_2338 hp h3
  · exact exists_2339 hp h3
  · exact exists_2340 hp h3
  · exact exists_2341 hp h3
  · exact exists_2342 hp h3
  · exact exists_2343 hp h3
  · exact exists_2344 hp h3
  · exact exists_2345 hp h3
  · exact exists_2346 hp h3
  · exact exists_2347 hp h3
private theorem exists_block_2348_2367 (q : ℕ) (hlo : 2348 ≤ q) (hhi : q ≤ 2367) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2348 hp h3
  · exact exists_2349 hp h3
  · exact exists_2350 hp h3
  · exact exists_2351 hp h3
  · exact exists_2352 hp h3
  · exact exists_2353 hp h3
  · exact exists_2354 hp h3
  · exact exists_2355 hp h3
  · exact exists_2356 hp h3
  · exact exists_2357 hp h3
  · exact exists_2358 hp h3
  · exact exists_2359 hp h3
  · exact exists_2360 hp h3
  · exact exists_2361 hp h3
  · exact exists_2362 hp h3
  · exact exists_2363 hp h3
  · exact exists_2364 hp h3
  · exact exists_2365 hp h3
  · exact exists_2366 hp h3
  · exact exists_2367 hp h3
private theorem exists_block_2368_2387 (q : ℕ) (hlo : 2368 ≤ q) (hhi : q ≤ 2387) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2368 hp h3
  · exact exists_2369 hp h3
  · exact exists_2370 hp h3
  · exact exists_2371 hp h3
  · exact exists_2372 hp h3
  · exact exists_2373 hp h3
  · exact exists_2374 hp h3
  · exact exists_2375 hp h3
  · exact exists_2376 hp h3
  · exact exists_2377 hp h3
  · exact exists_2378 hp h3
  · exact exists_2379 hp h3
  · exact exists_2380 hp h3
  · exact exists_2381 hp h3
  · exact exists_2382 hp h3
  · exact exists_2383 hp h3
  · exact exists_2384 hp h3
  · exact exists_2385 hp h3
  · exact exists_2386 hp h3
  · exact exists_2387 hp h3
private theorem exists_block_2388_2407 (q : ℕ) (hlo : 2388 ≤ q) (hhi : q ≤ 2407) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2388 hp h3
  · exact exists_2389 hp h3
  · exact exists_2390 hp h3
  · exact exists_2391 hp h3
  · exact exists_2392 hp h3
  · exact exists_2393 hp h3
  · exact exists_2394 hp h3
  · exact exists_2395 hp h3
  · exact exists_2396 hp h3
  · exact exists_2397 hp h3
  · exact exists_2398 hp h3
  · exact exists_2399 hp h3
  · exact exists_2400 hp h3
  · exact exists_2401 hp h3
  · exact exists_2402 hp h3
  · exact exists_2403 hp h3
  · exact exists_2404 hp h3
  · exact exists_2405 hp h3
  · exact exists_2406 hp h3
  · exact exists_2407 hp h3
private theorem exists_block_2408_2427 (q : ℕ) (hlo : 2408 ≤ q) (hhi : q ≤ 2427) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2408 hp h3
  · exact exists_2409 hp h3
  · exact exists_2410 hp h3
  · exact exists_2411 hp h3
  · exact exists_2412 hp h3
  · exact exists_2413 hp h3
  · exact exists_2414 hp h3
  · exact exists_2415 hp h3
  · exact exists_2416 hp h3
  · exact exists_2417 hp h3
  · exact exists_2418 hp h3
  · exact exists_2419 hp h3
  · exact exists_2420 hp h3
  · exact exists_2421 hp h3
  · exact exists_2422 hp h3
  · exact exists_2423 hp h3
  · exact exists_2424 hp h3
  · exact exists_2425 hp h3
  · exact exists_2426 hp h3
  · exact exists_2427 hp h3
private theorem exists_block_2428_2447 (q : ℕ) (hlo : 2428 ≤ q) (hhi : q ≤ 2447) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2428 hp h3
  · exact exists_2429 hp h3
  · exact exists_2430 hp h3
  · exact exists_2431 hp h3
  · exact exists_2432 hp h3
  · exact exists_2433 hp h3
  · exact exists_2434 hp h3
  · exact exists_2435 hp h3
  · exact exists_2436 hp h3
  · exact exists_2437 hp h3
  · exact exists_2438 hp h3
  · exact exists_2439 hp h3
  · exact exists_2440 hp h3
  · exact exists_2441 hp h3
  · exact exists_2442 hp h3
  · exact exists_2443 hp h3
  · exact exists_2444 hp h3
  · exact exists_2445 hp h3
  · exact exists_2446 hp h3
  · exact exists_2447 hp h3
private theorem exists_block_2448_2467 (q : ℕ) (hlo : 2448 ≤ q) (hhi : q ≤ 2467) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2448 hp h3
  · exact exists_2449 hp h3
  · exact exists_2450 hp h3
  · exact exists_2451 hp h3
  · exact exists_2452 hp h3
  · exact exists_2453 hp h3
  · exact exists_2454 hp h3
  · exact exists_2455 hp h3
  · exact exists_2456 hp h3
  · exact exists_2457 hp h3
  · exact exists_2458 hp h3
  · exact exists_2459 hp h3
  · exact exists_2460 hp h3
  · exact exists_2461 hp h3
  · exact exists_2462 hp h3
  · exact exists_2463 hp h3
  · exact exists_2464 hp h3
  · exact exists_2465 hp h3
  · exact exists_2466 hp h3
  · exact exists_2467 hp h3
private theorem exists_block_2468_2487 (q : ℕ) (hlo : 2468 ≤ q) (hhi : q ≤ 2487) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2468 hp h3
  · exact exists_2469 hp h3
  · exact exists_2470 hp h3
  · exact exists_2471 hp h3
  · exact exists_2472 hp h3
  · exact exists_2473 hp h3
  · exact exists_2474 hp h3
  · exact exists_2475 hp h3
  · exact exists_2476 hp h3
  · exact exists_2477 hp h3
  · exact exists_2478 hp h3
  · exact exists_2479 hp h3
  · exact exists_2480 hp h3
  · exact exists_2481 hp h3
  · exact exists_2482 hp h3
  · exact exists_2483 hp h3
  · exact exists_2484 hp h3
  · exact exists_2485 hp h3
  · exact exists_2486 hp h3
  · exact exists_2487 hp h3
private theorem exists_block_2488_2507 (q : ℕ) (hlo : 2488 ≤ q) (hhi : q ≤ 2507) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2488 hp h3
  · exact exists_2489 hp h3
  · exact exists_2490 hp h3
  · exact exists_2491 hp h3
  · exact exists_2492 hp h3
  · exact exists_2493 hp h3
  · exact exists_2494 hp h3
  · exact exists_2495 hp h3
  · exact exists_2496 hp h3
  · exact exists_2497 hp h3
  · exact exists_2498 hp h3
  · exact exists_2499 hp h3
  · exact exists_2500 hp h3
  · exact exists_2501 hp h3
  · exact exists_2502 hp h3
  · exact exists_2503 hp h3
  · exact exists_2504 hp h3
  · exact exists_2505 hp h3
  · exact exists_2506 hp h3
  · exact exists_2507 hp h3
private theorem exists_block_2508_2527 (q : ℕ) (hlo : 2508 ≤ q) (hhi : q ≤ 2527) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2508 hp h3
  · exact exists_2509 hp h3
  · exact exists_2510 hp h3
  · exact exists_2511 hp h3
  · exact exists_2512 hp h3
  · exact exists_2513 hp h3
  · exact exists_2514 hp h3
  · exact exists_2515 hp h3
  · exact exists_2516 hp h3
  · exact exists_2517 hp h3
  · exact exists_2518 hp h3
  · exact exists_2519 hp h3
  · exact exists_2520 hp h3
  · exact exists_2521 hp h3
  · exact exists_2522 hp h3
  · exact exists_2523 hp h3
  · exact exists_2524 hp h3
  · exact exists_2525 hp h3
  · exact exists_2526 hp h3
  · exact exists_2527 hp h3
private theorem exists_block_2528_2547 (q : ℕ) (hlo : 2528 ≤ q) (hhi : q ≤ 2547) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2528 hp h3
  · exact exists_2529 hp h3
  · exact exists_2530 hp h3
  · exact exists_2531 hp h3
  · exact exists_2532 hp h3
  · exact exists_2533 hp h3
  · exact exists_2534 hp h3
  · exact exists_2535 hp h3
  · exact exists_2536 hp h3
  · exact exists_2537 hp h3
  · exact exists_2538 hp h3
  · exact exists_2539 hp h3
  · exact exists_2540 hp h3
  · exact exists_2541 hp h3
  · exact exists_2542 hp h3
  · exact exists_2543 hp h3
  · exact exists_2544 hp h3
  · exact exists_2545 hp h3
  · exact exists_2546 hp h3
  · exact exists_2547 hp h3
private theorem exists_block_2548_2567 (q : ℕ) (hlo : 2548 ≤ q) (hhi : q ≤ 2567) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2548 hp h3
  · exact exists_2549 hp h3
  · exact exists_2550 hp h3
  · exact exists_2551 hp h3
  · exact exists_2552 hp h3
  · exact exists_2553 hp h3
  · exact exists_2554 hp h3
  · exact exists_2555 hp h3
  · exact exists_2556 hp h3
  · exact exists_2557 hp h3
  · exact exists_2558 hp h3
  · exact exists_2559 hp h3
  · exact exists_2560 hp h3
  · exact exists_2561 hp h3
  · exact exists_2562 hp h3
  · exact exists_2563 hp h3
  · exact exists_2564 hp h3
  · exact exists_2565 hp h3
  · exact exists_2566 hp h3
  · exact exists_2567 hp h3
private theorem exists_block_2568_2587 (q : ℕ) (hlo : 2568 ≤ q) (hhi : q ≤ 2587) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2568 hp h3
  · exact exists_2569 hp h3
  · exact exists_2570 hp h3
  · exact exists_2571 hp h3
  · exact exists_2572 hp h3
  · exact exists_2573 hp h3
  · exact exists_2574 hp h3
  · exact exists_2575 hp h3
  · exact exists_2576 hp h3
  · exact exists_2577 hp h3
  · exact exists_2578 hp h3
  · exact exists_2579 hp h3
  · exact exists_2580 hp h3
  · exact exists_2581 hp h3
  · exact exists_2582 hp h3
  · exact exists_2583 hp h3
  · exact exists_2584 hp h3
  · exact exists_2585 hp h3
  · exact exists_2586 hp h3
  · exact exists_2587 hp h3
private theorem exists_block_2588_2607 (q : ℕ) (hlo : 2588 ≤ q) (hhi : q ≤ 2607) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2588 hp h3
  · exact exists_2589 hp h3
  · exact exists_2590 hp h3
  · exact exists_2591 hp h3
  · exact exists_2592 hp h3
  · exact exists_2593 hp h3
  · exact exists_2594 hp h3
  · exact exists_2595 hp h3
  · exact exists_2596 hp h3
  · exact exists_2597 hp h3
  · exact exists_2598 hp h3
  · exact exists_2599 hp h3
  · exact exists_2600 hp h3
  · exact exists_2601 hp h3
  · exact exists_2602 hp h3
  · exact exists_2603 hp h3
  · exact exists_2604 hp h3
  · exact exists_2605 hp h3
  · exact exists_2606 hp h3
  · exact exists_2607 hp h3
private theorem exists_block_2608_2627 (q : ℕ) (hlo : 2608 ≤ q) (hhi : q ≤ 2627) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2608 hp h3
  · exact exists_2609 hp h3
  · exact exists_2610 hp h3
  · exact exists_2611 hp h3
  · exact exists_2612 hp h3
  · exact exists_2613 hp h3
  · exact exists_2614 hp h3
  · exact exists_2615 hp h3
  · exact exists_2616 hp h3
  · exact exists_2617 hp h3
  · exact exists_2618 hp h3
  · exact exists_2619 hp h3
  · exact exists_2620 hp h3
  · exact exists_2621 hp h3
  · exact exists_2622 hp h3
  · exact exists_2623 hp h3
  · exact exists_2624 hp h3
  · exact exists_2625 hp h3
  · exact exists_2626 hp h3
  · exact exists_2627 hp h3
private theorem exists_block_2628_2647 (q : ℕ) (hlo : 2628 ≤ q) (hhi : q ≤ 2647) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  interval_cases q
  · exact exists_2628 hp h3
  · exact exists_2629 hp h3
  · exact exists_2630 hp h3
  · exact exists_2631 hp h3
  · exact exists_2632 hp h3
  · exact exists_2633 hp h3
  · exact exists_2634 hp h3
  · exact exists_2635 hp h3
  · exact exists_2636 hp h3
  · exact exists_2637 hp h3
  · exact exists_2638 hp h3
  · exact exists_2639 hp h3
  · exact exists_2640 hp h3
  · exact exists_2641 hp h3
  · exact exists_2642 hp h3
  · exact exists_2643 hp h3
  · exact exists_2644 hp h3
  · exact exists_2645 hp h3
  · exact exists_2646 hp h3
  · exact exists_2647 hp h3

private theorem exists_of_range (q : ℕ) (hn : 2047 < q) (hN : q ≤ 2647) (hp : q.Prime) (h3 : q % 3 = 2) :
    ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2 := by
  rcases Nat.lt_or_ge q 2068 with h2068 | h2068
  · exact exists_block_2048_2067 q (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2068) hp h3
  rcases Nat.lt_or_ge q 2088 with h2088 | h2088
  · exact exists_block_2068_2087 q h2068 (Nat.lt_succ_iff.mp h2088) hp h3
  rcases Nat.lt_or_ge q 2108 with h2108 | h2108
  · exact exists_block_2088_2107 q h2088 (Nat.lt_succ_iff.mp h2108) hp h3
  rcases Nat.lt_or_ge q 2128 with h2128 | h2128
  · exact exists_block_2108_2127 q h2108 (Nat.lt_succ_iff.mp h2128) hp h3
  rcases Nat.lt_or_ge q 2148 with h2148 | h2148
  · exact exists_block_2128_2147 q h2128 (Nat.lt_succ_iff.mp h2148) hp h3
  rcases Nat.lt_or_ge q 2168 with h2168 | h2168
  · exact exists_block_2148_2167 q h2148 (Nat.lt_succ_iff.mp h2168) hp h3
  rcases Nat.lt_or_ge q 2188 with h2188 | h2188
  · exact exists_block_2168_2187 q h2168 (Nat.lt_succ_iff.mp h2188) hp h3
  rcases Nat.lt_or_ge q 2208 with h2208 | h2208
  · exact exists_block_2188_2207 q h2188 (Nat.lt_succ_iff.mp h2208) hp h3
  rcases Nat.lt_or_ge q 2228 with h2228 | h2228
  · exact exists_block_2208_2227 q h2208 (Nat.lt_succ_iff.mp h2228) hp h3
  rcases Nat.lt_or_ge q 2248 with h2248 | h2248
  · exact exists_block_2228_2247 q h2228 (Nat.lt_succ_iff.mp h2248) hp h3
  rcases Nat.lt_or_ge q 2268 with h2268 | h2268
  · exact exists_block_2248_2267 q h2248 (Nat.lt_succ_iff.mp h2268) hp h3
  rcases Nat.lt_or_ge q 2288 with h2288 | h2288
  · exact exists_block_2268_2287 q h2268 (Nat.lt_succ_iff.mp h2288) hp h3
  rcases Nat.lt_or_ge q 2308 with h2308 | h2308
  · exact exists_block_2288_2307 q h2288 (Nat.lt_succ_iff.mp h2308) hp h3
  rcases Nat.lt_or_ge q 2328 with h2328 | h2328
  · exact exists_block_2308_2327 q h2308 (Nat.lt_succ_iff.mp h2328) hp h3
  rcases Nat.lt_or_ge q 2348 with h2348 | h2348
  · exact exists_block_2328_2347 q h2328 (Nat.lt_succ_iff.mp h2348) hp h3
  rcases Nat.lt_or_ge q 2368 with h2368 | h2368
  · exact exists_block_2348_2367 q h2348 (Nat.lt_succ_iff.mp h2368) hp h3
  rcases Nat.lt_or_ge q 2388 with h2388 | h2388
  · exact exists_block_2368_2387 q h2368 (Nat.lt_succ_iff.mp h2388) hp h3
  rcases Nat.lt_or_ge q 2408 with h2408 | h2408
  · exact exists_block_2388_2407 q h2388 (Nat.lt_succ_iff.mp h2408) hp h3
  rcases Nat.lt_or_ge q 2428 with h2428 | h2428
  · exact exists_block_2408_2427 q h2408 (Nat.lt_succ_iff.mp h2428) hp h3
  rcases Nat.lt_or_ge q 2448 with h2448 | h2448
  · exact exists_block_2428_2447 q h2428 (Nat.lt_succ_iff.mp h2448) hp h3
  rcases Nat.lt_or_ge q 2468 with h2468 | h2468
  · exact exists_block_2448_2467 q h2448 (Nat.lt_succ_iff.mp h2468) hp h3
  rcases Nat.lt_or_ge q 2488 with h2488 | h2488
  · exact exists_block_2468_2487 q h2468 (Nat.lt_succ_iff.mp h2488) hp h3
  rcases Nat.lt_or_ge q 2508 with h2508 | h2508
  · exact exists_block_2488_2507 q h2488 (Nat.lt_succ_iff.mp h2508) hp h3
  rcases Nat.lt_or_ge q 2528 with h2528 | h2528
  · exact exists_block_2508_2527 q h2508 (Nat.lt_succ_iff.mp h2528) hp h3
  rcases Nat.lt_or_ge q 2548 with h2548 | h2548
  · exact exists_block_2528_2547 q h2528 (Nat.lt_succ_iff.mp h2548) hp h3
  rcases Nat.lt_or_ge q 2568 with h2568 | h2568
  · exact exists_block_2548_2567 q h2548 (Nat.lt_succ_iff.mp h2568) hp h3
  rcases Nat.lt_or_ge q 2588 with h2588 | h2588
  · exact exists_block_2568_2587 q h2568 (Nat.lt_succ_iff.mp h2588) hp h3
  rcases Nat.lt_or_ge q 2608 with h2608 | h2608
  · exact exists_block_2588_2607 q h2588 (Nat.lt_succ_iff.mp h2608) hp h3
  rcases Nat.lt_or_ge q 2628 with h2628 | h2628
  · exact exists_block_2608_2627 q h2608 (Nat.lt_succ_iff.mp h2628) hp h3
  exact exists_block_2628_2647 q h2628 hN hp h3

def H1 : Prop :=
  ∀ q : ℕ, 2047 < q → q ≤ 2647 → q.Prime → q % 3 = 2 → ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2

def H2 : Prop :=
  ∀ q : ℕ, 2648 ≤ q → q < 20000000000000 → q.Prime → q % 3 = 2 → (∀ b : ℕ, 1 ≤ b → q ≠ 3 + 2 * b ^ 2) → ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2

theorem H1_holds : H1 := by
  intro q hq hQ hp h3
  exact exists_of_range q hq hQ hp h3

theorem main : H1 → H2 → OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 q hq hlt hp h3 hne
  rcases Nat.lt_or_ge 2647 q with h | h
  · exact h2 q (Nat.succ_le_of_lt h) hlt hp h3 hne
  · exact h1 q (Nat.lt_of_succ_le hq) h hp h3

end OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H1_R1_H2_R1
