import OMAReductions.R_oeis_a242444_R1
import Mathlib

/-
  Every n with 2100 < n ≤ 2250 has k^2 < n and prime p < n with k^2 * p ≡ 1 [MOD n], by explicit witnesses.
  The leftover is every n > 2250.
-/

namespace OMA.R_oeis_a242444_R1_H2_R1

private theorem exists_2101 : ∃ k p : ℕ, k ^ 2 < 2101 ∧ p.Prime ∧ p < 2101 ∧ k ^ 2 * p ≡ 1 [MOD 2101] :=
  by exact ⟨3, 467, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2102 : ∃ k p : ℕ, k ^ 2 < 2102 ∧ p.Prime ∧ p < 2102 ∧ k ^ 2 * p ≡ 1 [MOD 2102] :=
  by exact ⟨5, 1009, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2103 : ∃ k p : ℕ, k ^ 2 < 2103 ∧ p.Prime ∧ p < 2103 ∧ k ^ 2 * p ≡ 1 [MOD 2103] :=
  by exact ⟨5, 673, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2104 : ∃ k p : ℕ, k ^ 2 < 2104 ∧ p.Prime ∧ p < 2104 ∧ k ^ 2 * p ≡ 1 [MOD 2104] :=
  by exact ⟨11, 313, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2105 : ∃ k p : ℕ, k ^ 2 < 2105 ∧ p.Prime ∧ p < 2105 ∧ k ^ 2 * p ≡ 1 [MOD 2105] :=
  by exact ⟨2, 1579, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2106 : ∃ k p : ℕ, k ^ 2 < 2106 ∧ p.Prime ∧ p < 2106 ∧ k ^ 2 * p ≡ 1 [MOD 2106] :=
  by exact ⟨5, 337, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2107 : ∃ k p : ℕ, k ^ 2 < 2107 ∧ p.Prime ∧ p < 2107 ∧ k ^ 2 * p ≡ 1 [MOD 2107] :=
  by exact ⟨3, 1873, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2108 : ∃ k p : ℕ, k ^ 2 < 2108 ∧ p.Prime ∧ p < 2108 ∧ k ^ 2 * p ≡ 1 [MOD 2108] :=
  by exact ⟨3, 937, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2109 : ∃ k p : ℕ, k ^ 2 < 2109 ∧ p.Prime ∧ p < 2109 ∧ k ^ 2 * p ≡ 1 [MOD 2109] :=
  by exact ⟨7, 1033, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2110 : ∃ k p : ℕ, k ^ 2 < 2110 ∧ p.Prime ∧ p < 2110 ∧ k ^ 2 * p ≡ 1 [MOD 2110] :=
  by exact ⟨9, 521, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2111 : ∃ k p : ℕ, k ^ 2 < 2111 ∧ p.Prime ∧ p < 2111 ∧ k ^ 2 * p ≡ 1 [MOD 2111] :=
  by exact ⟨11, 977, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2112 : ∃ k p : ℕ, k ^ 2 < 2112 ∧ p.Prime ∧ p < 2112 ∧ k ^ 2 * p ≡ 1 [MOD 2112] :=
  by exact ⟨17, 2017, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2113 : ∃ k p : ℕ, k ^ 2 < 2113 ∧ p.Prime ∧ p < 2113 ∧ k ^ 2 * p ≡ 1 [MOD 2113] :=
  by exact ⟨21, 1447, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2114 : ∃ k p : ℕ, k ^ 2 < 2114 ∧ p.Prime ∧ p < 2114 ∧ k ^ 2 * p ≡ 1 [MOD 2114] :=
  by exact ⟨19, 1423, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2115 : ∃ k p : ℕ, k ^ 2 < 2115 ∧ p.Prime ∧ p < 2115 ∧ k ^ 2 * p ≡ 1 [MOD 2115] :=
  by exact ⟨4, 661, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2116 : ∃ k p : ℕ, k ^ 2 < 2116 ∧ p.Prime ∧ p < 2116 ∧ k ^ 2 * p ≡ 1 [MOD 2116] :=
  by exact ⟨13, 601, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2117 : ∃ k p : ℕ, k ^ 2 < 2117 ∧ p.Prime ∧ p < 2117 ∧ k ^ 2 * p ≡ 1 [MOD 2117] :=
  by exact ⟨3, 941, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2118 : ∃ k p : ℕ, k ^ 2 < 2118 ∧ p.Prime ∧ p < 2118 ∧ k ^ 2 * p ≡ 1 [MOD 2118] :=
  by exact ⟨11, 2083, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2119 : ∃ k p : ℕ, k ^ 2 < 2119 ∧ p.Prime ∧ p < 2119 ∧ k ^ 2 * p ≡ 1 [MOD 2119] :=
  by exact ⟨7, 173, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2120 : ∃ k p : ℕ, k ^ 2 < 2120 ∧ p.Prime ∧ p < 2120 ∧ k ^ 2 * p ≡ 1 [MOD 2120] :=
  by exact ⟨9, 1361, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2121 : ∃ k p : ℕ, k ^ 2 < 2121 ∧ p.Prime ∧ p < 2121 ∧ k ^ 2 * p ≡ 1 [MOD 2121] :=
  by exact ⟨20, 631, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2122 : ∃ k p : ℕ, k ^ 2 < 2122 ∧ p.Prime ∧ p < 2122 ∧ k ^ 2 * p ≡ 1 [MOD 2122] :=
  by exact ⟨7, 563, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2123 : ∃ k p : ℕ, k ^ 2 < 2123 ∧ p.Prime ∧ p < 2123 ∧ k ^ 2 * p ≡ 1 [MOD 2123] :=
  by exact ⟨6, 59, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2124 : ∃ k p : ℕ, k ^ 2 < 2124 ∧ p.Prime ∧ p < 2124 ∧ k ^ 2 * p ≡ 1 [MOD 2124] :=
  by exact ⟨7, 997, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2125 : ∃ k p : ℕ, k ^ 2 < 2125 ∧ p.Prime ∧ p < 2125 ∧ k ^ 2 * p ≡ 1 [MOD 2125] :=
  by exact ⟨3, 1889, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2126 : ∃ k p : ℕ, k ^ 2 < 2126 ∧ p.Prime ∧ p < 2126 ∧ k ^ 2 * p ≡ 1 [MOD 2126] :=
  by exact ⟨15, 463, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2127 : ∃ k p : ℕ, k ^ 2 < 2127 ∧ p.Prime ∧ p < 2127 ∧ k ^ 2 * p ≡ 1 [MOD 2127] :=
  by exact ⟨5, 1021, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2128 : ∃ k p : ℕ, k ^ 2 < 2128 ∧ p.Prime ∧ p < 2128 ∧ k ^ 2 * p ≡ 1 [MOD 2128] :=
  by exact ⟨11, 809, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2129 : ∃ k p : ℕ, k ^ 2 < 2129 ∧ p.Prime ∧ p < 2129 ∧ k ^ 2 * p ≡ 1 [MOD 2129] :=
  by exact ⟨2, 1597, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2130 : ∃ k p : ℕ, k ^ 2 < 2130 ∧ p.Prime ∧ p < 2130 ∧ k ^ 2 * p ≡ 1 [MOD 2130] :=
  by exact ⟨7, 739, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2131 : ∃ k p : ℕ, k ^ 2 < 2131 ∧ p.Prime ∧ p < 2131 ∧ k ^ 2 * p ≡ 1 [MOD 2131] :=
  by exact ⟨9, 1789, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2132 : ∃ k p : ℕ, k ^ 2 < 2132 ∧ p.Prime ∧ p < 2132 ∧ k ^ 2 * p ≡ 1 [MOD 2132] :=
  by exact ⟨11, 881, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2133 : ∃ k p : ℕ, k ^ 2 < 2133 ∧ p.Prime ∧ p < 2133 ∧ k ^ 2 * p ≡ 1 [MOD 2133] :=
  by exact ⟨22, 877, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2134 : ∃ k p : ℕ, k ^ 2 < 2134 ∧ p.Prime ∧ p < 2134 ∧ k ^ 2 * p ≡ 1 [MOD 2134] :=
  by exact ⟨19, 467, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2135 : ∃ k p : ℕ, k ^ 2 < 2135 ∧ p.Prime ∧ p < 2135 ∧ k ^ 2 * p ≡ 1 [MOD 2135] :=
  by exact ⟨4, 1201, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2136 : ∃ k p : ℕ, k ^ 2 < 2136 ∧ p.Prime ∧ p < 2136 ∧ k ^ 2 * p ≡ 1 [MOD 2136] :=
  by exact ⟨5, 769, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2137 : ∃ k p : ℕ, k ^ 2 < 2137 ∧ p.Prime ∧ p < 2137 ∧ k ^ 2 * p ≡ 1 [MOD 2137] :=
  by exact ⟨6, 653, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2138 : ∃ k p : ℕ, k ^ 2 < 2138 ∧ p.Prime ∧ p < 2138 ∧ k ^ 2 * p ≡ 1 [MOD 2138] :=
  by exact ⟨3, 1663, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2139 : ∃ k p : ℕ, k ^ 2 < 2139 ∧ p.Prime ∧ p < 2139 ∧ k ^ 2 * p ≡ 1 [MOD 2139] :=
  by exact ⟨10, 877, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2140 : ∃ k p : ℕ, k ^ 2 < 2140 ∧ p.Prime ∧ p < 2140 ∧ k ^ 2 * p ≡ 1 [MOD 2140] :=
  by exact ⟨9, 1321, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2141 : ∃ k p : ℕ, k ^ 2 < 2141 ∧ p.Prime ∧ p < 2141 ∧ k ^ 2 * p ≡ 1 [MOD 2141] :=
  by exact ⟨14, 1999, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2142 : ∃ k p : ℕ, k ^ 2 < 2142 ∧ p.Prime ∧ p < 2142 ∧ k ^ 2 * p ≡ 1 [MOD 2142] :=
  by exact ⟨13, 1597, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2143 : ∃ k p : ℕ, k ^ 2 < 2143 ∧ p.Prime ∧ p < 2143 ∧ k ^ 2 * p ≡ 1 [MOD 2143] :=
  by exact ⟨5, 1543, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2144 : ∃ k p : ℕ, k ^ 2 < 2144 ∧ p.Prime ∧ p < 2144 ∧ k ^ 2 * p ≡ 1 [MOD 2144] :=
  by exact ⟨3, 953, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2145 : ∃ k p : ℕ, k ^ 2 < 2145 ∧ p.Prime ∧ p < 2145 ∧ k ^ 2 * p ≡ 1 [MOD 2145] :=
  by exact ⟨2, 1609, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2146 : ∃ k p : ℕ, k ^ 2 < 2146 ∧ p.Prime ∧ p < 2146 ∧ k ^ 2 * p ≡ 1 [MOD 2146] :=
  by exact ⟨9, 53, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2147 : ∃ k p : ℕ, k ^ 2 < 2147 ∧ p.Prime ∧ p < 2147 ∧ k ^ 2 * p ≡ 1 [MOD 2147] :=
  by exact ⟨18, 1597, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2148 : ∃ k p : ℕ, k ^ 2 < 2148 ∧ p.Prime ∧ p < 2148 ∧ k ^ 2 * p ≡ 1 [MOD 2148] :=
  by exact ⟨5, 1117, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2149 : ∃ k p : ℕ, k ^ 2 < 2149 ∧ p.Prime ∧ p < 2149 ∧ k ^ 2 * p ≡ 1 [MOD 2149] :=
  by exact ⟨6, 1373, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2150 : ∃ k p : ℕ, k ^ 2 < 2150 ∧ p.Prime ∧ p < 2150 ∧ k ^ 2 * p ≡ 1 [MOD 2150] :=
  by exact ⟨3, 239, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2151 : ∃ k p : ℕ, k ^ 2 < 2151 ∧ p.Prime ∧ p < 2151 ∧ k ^ 2 * p ≡ 1 [MOD 2151] :=
  by exact ⟨7, 439, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2152 : ∃ k p : ℕ, k ^ 2 < 2152 ∧ p.Prime ∧ p < 2152 ∧ k ^ 2 * p ≡ 1 [MOD 2152] :=
  by exact ⟨3, 1913, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2153 : ∃ k p : ℕ, k ^ 2 < 2153 ∧ p.Prime ∧ p < 2153 ∧ k ^ 2 * p ≡ 1 [MOD 2153] :=
  by exact ⟨10, 1787, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2154 : ∃ k p : ℕ, k ^ 2 < 2154 ∧ p.Prime ∧ p < 2154 ∧ k ^ 2 * p ≡ 1 [MOD 2154] :=
  by exact ⟨13, 1453, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2155 : ∃ k p : ℕ, k ^ 2 < 2155 ∧ p.Prime ∧ p < 2155 ∧ k ^ 2 * p ≡ 1 [MOD 2155] :=
  by exact ⟨3, 479, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2156 : ∃ k p : ℕ, k ^ 2 < 2156 ∧ p.Prime ∧ p < 2156 ∧ k ^ 2 * p ≡ 1 [MOD 2156] :=
  by exact ⟨13, 421, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2157 : ∃ k p : ℕ, k ^ 2 < 2157 ∧ p.Prime ∧ p < 2157 ∧ k ^ 2 * p ≡ 1 [MOD 2157] :=
  by exact ⟨4, 1483, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2158 : ∃ k p : ℕ, k ^ 2 < 2158 ∧ p.Prime ∧ p < 2158 ∧ k ^ 2 * p ≡ 1 [MOD 2158] :=
  by exact ⟨9, 373, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2159 : ∃ k p : ℕ, k ^ 2 < 2159 ∧ p.Prime ∧ p < 2159 ∧ k ^ 2 * p ≡ 1 [MOD 2159] :=
  by exact ⟨16, 953, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2160 : ∃ k p : ℕ, k ^ 2 < 2160 ∧ p.Prime ∧ p < 2160 ∧ k ^ 2 * p ≡ 1 [MOD 2160] :=
  by exact ⟨11, 1321, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2161 : ∃ k p : ℕ, k ^ 2 < 2161 ∧ p.Prime ∧ p < 2161 ∧ k ^ 2 * p ≡ 1 [MOD 2161] :=
  by exact ⟨2, 1621, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2162 : ∃ k p : ℕ, k ^ 2 < 2162 ∧ p.Prime ∧ p < 2162 ∧ k ^ 2 * p ≡ 1 [MOD 2162] :=
  by exact ⟨5, 173, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2163 : ∃ k p : ℕ, k ^ 2 < 2163 ∧ p.Prime ∧ p < 2163 ∧ k ^ 2 * p ≡ 1 [MOD 2163] :=
  by exact ⟨2, 541, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2164 : ∃ k p : ℕ, k ^ 2 < 2164 ∧ p.Prime ∧ p < 2164 ∧ k ^ 2 * p ≡ 1 [MOD 2164] :=
  by exact ⟨27, 941, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2165 : ∃ k p : ℕ, k ^ 2 < 2165 ∧ p.Prime ∧ p < 2165 ∧ k ^ 2 * p ≡ 1 [MOD 2165] :=
  by exact ⟨6, 421, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2166 : ∃ k p : ℕ, k ^ 2 < 2166 ∧ p.Prime ∧ p < 2166 ∧ k ^ 2 * p ≡ 1 [MOD 2166] :=
  by exact ⟨5, 1213, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2167 : ∃ k p : ℕ, k ^ 2 < 2167 ∧ p.Prime ∧ p < 2167 ∧ k ^ 2 * p ≡ 1 [MOD 2167] :=
  by exact ⟨5, 1907, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2168 : ∃ k p : ℕ, k ^ 2 < 2168 ∧ p.Prime ∧ p < 2168 ∧ k ^ 2 * p ≡ 1 [MOD 2168] :=
  by exact ⟨3, 241, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2169 : ∃ k p : ℕ, k ^ 2 < 2169 ∧ p.Prime ∧ p < 2169 ∧ k ^ 2 * p ≡ 1 [MOD 2169] :=
  by exact ⟨2, 1627, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2170 : ∃ k p : ℕ, k ^ 2 < 2170 ∧ p.Prime ∧ p < 2170 ∧ k ^ 2 * p ≡ 1 [MOD 2170] :=
  by exact ⟨11, 1901, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2171 : ∃ k p : ℕ, k ^ 2 < 2171 ∧ p.Prime ∧ p < 2171 ∧ k ^ 2 * p ≡ 1 [MOD 2171] :=
  by exact ⟨15, 907, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2172 : ∃ k p : ℕ, k ^ 2 < 2172 ∧ p.Prime ∧ p < 2172 ∧ k ^ 2 * p ≡ 1 [MOD 2172] :=
  by exact ⟨23, 349, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2173 : ∃ k p : ℕ, k ^ 2 < 2173 ∧ p.Prime ∧ p < 2173 ∧ k ^ 2 * p ≡ 1 [MOD 2173] :=
  by exact ⟨13, 2083, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2174 : ∃ k p : ℕ, k ^ 2 < 2174 ∧ p.Prime ∧ p < 2174 ∧ k ^ 2 * p ≡ 1 [MOD 2174] :=
  by exact ⟨15, 1459, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2175 : ∃ k p : ℕ, k ^ 2 < 2175 ∧ p.Prime ∧ p < 2175 ∧ k ^ 2 * p ≡ 1 [MOD 2175] :=
  by exact ⟨13, 1879, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2176 : ∃ k p : ℕ, k ^ 2 < 2176 ∧ p.Prime ∧ p < 2176 ∧ k ^ 2 * p ≡ 1 [MOD 2176] :=
  by exact ⟨5, 2089, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2177 : ∃ k p : ℕ, k ^ 2 < 2177 ∧ p.Prime ∧ p < 2177 ∧ k ^ 2 * p ≡ 1 [MOD 2177] :=
  by exact ⟨8, 2143, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2178 : ∃ k p : ℕ, k ^ 2 < 2178 ∧ p.Prime ∧ p < 2178 ∧ k ^ 2 * p ≡ 1 [MOD 2178] :=
  by exact ⟨17, 829, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2179 : ∃ k p : ℕ, k ^ 2 < 2179 ∧ p.Prime ∧ p < 2179 ∧ k ^ 2 * p ≡ 1 [MOD 2179] :=
  by exact ⟨5, 523, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2180 : ∃ k p : ℕ, k ^ 2 < 2180 ∧ p.Prime ∧ p < 2180 ∧ k ^ 2 * p ≡ 1 [MOD 2180] :=
  by exact ⟨7, 89, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2181 : ∃ k p : ℕ, k ^ 2 < 2181 ∧ p.Prime ∧ p < 2181 ∧ k ^ 2 * p ≡ 1 [MOD 2181] :=
  by exact ⟨4, 409, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2182 : ∃ k p : ℕ, k ^ 2 < 2182 ∧ p.Prime ∧ p < 2182 ∧ k ^ 2 * p ≡ 1 [MOD 2182] :=
  by exact ⟨11, 541, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2183 : ∃ k p : ℕ, k ^ 2 < 2183 ∧ p.Prime ∧ p < 2183 ∧ k ^ 2 * p ≡ 1 [MOD 2183] :=
  by exact ⟨8, 307, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2184 : ∃ k p : ℕ, k ^ 2 < 2184 ∧ p.Prime ∧ p < 2184 ∧ k ^ 2 * p ≡ 1 [MOD 2184] :=
  by exact ⟨25, 1873, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2185 : ∃ k p : ℕ, k ^ 2 < 2185 ∧ p.Prime ∧ p < 2185 ∧ k ^ 2 * p ≡ 1 [MOD 2185] :=
  by exact ⟨8, 239, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2186 : ∃ k p : ℕ, k ^ 2 < 2186 ∧ p.Prime ∧ p < 2186 ∧ k ^ 2 * p ≡ 1 [MOD 2186] :=
  by exact ⟨5, 787, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2187 : ∃ k p : ℕ, k ^ 2 < 2187 ∧ p.Prime ∧ p < 2187 ∧ k ^ 2 * p ≡ 1 [MOD 2187] :=
  by exact ⟨2, 547, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2188 : ∃ k p : ℕ, k ^ 2 < 2188 ∧ p.Prime ∧ p < 2188 ∧ k ^ 2 * p ≡ 1 [MOD 2188] :=
  by exact ⟨9, 2161, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2189 : ∃ k p : ℕ, k ^ 2 < 2189 ∧ p.Prime ∧ p < 2189 ∧ k ^ 2 * p ≡ 1 [MOD 2189] :=
  by exact ⟨12, 2113, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2190 : ∃ k p : ℕ, k ^ 2 < 2190 ∧ p.Prime ∧ p < 2190 ∧ k ^ 2 * p ≡ 1 [MOD 2190] :=
  by exact ⟨7, 1609, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2191 : ∃ k p : ℕ, k ^ 2 < 2191 ∧ p.Prime ∧ p < 2191 ∧ k ^ 2 * p ≡ 1 [MOD 2191] :=
  by exact ⟨3, 487, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2192 : ∃ k p : ℕ, k ^ 2 < 2192 ∧ p.Prime ∧ p < 2192 ∧ k ^ 2 * p ≡ 1 [MOD 2192] :=
  by exact ⟨9, 433, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2193 : ∃ k p : ℕ, k ^ 2 < 2193 ∧ p.Prime ∧ p < 2193 ∧ k ^ 2 * p ≡ 1 [MOD 2193] :=
  by exact ⟨5, 1579, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2194 : ∃ k p : ℕ, k ^ 2 < 2194 ∧ p.Prime ∧ p < 2194 ∧ k ^ 2 * p ≡ 1 [MOD 2194] :=
  by exact ⟨17, 1283, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2195 : ∃ k p : ℕ, k ^ 2 < 2195 ∧ p.Prime ∧ p < 2195 ∧ k ^ 2 * p ≡ 1 [MOD 2195] :=
  by exact ⟨6, 61, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2196 : ∃ k p : ℕ, k ^ 2 < 2196 ∧ p.Prime ∧ p < 2196 ∧ k ^ 2 * p ≡ 1 [MOD 2196] :=
  by exact ⟨5, 1669, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2197 : ∃ k p : ℕ, k ^ 2 < 2197 ∧ p.Prime ∧ p < 2197 ∧ k ^ 2 * p ≡ 1 [MOD 2197] :=
  by exact ⟨8, 103, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2198 : ∃ k p : ℕ, k ^ 2 < 2198 ∧ p.Prime ∧ p < 2198 ∧ k ^ 2 * p ≡ 1 [MOD 2198] :=
  by exact ⟨3, 977, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2199 : ∃ k p : ℕ, k ^ 2 < 2199 ∧ p.Prime ∧ p < 2199 ∧ k ^ 2 * p ≡ 1 [MOD 2199] :=
  by exact ⟨4, 1237, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2200 : ∃ k p : ℕ, k ^ 2 < 2200 ∧ p.Prime ∧ p < 2200 ∧ k ^ 2 * p ≡ 1 [MOD 2200] :=
  by exact ⟨7, 449, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2201 : ∃ k p : ℕ, k ^ 2 < 2201 ∧ p.Prime ∧ p < 2201 ∧ k ^ 2 * p ≡ 1 [MOD 2201] :=
  by exact ⟨5, 2113, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2202 : ∃ k p : ℕ, k ^ 2 < 2202 ∧ p.Prime ∧ p < 2202 ∧ k ^ 2 * p ≡ 1 [MOD 2202] :=
  by exact ⟨7, 1483, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2203 : ∃ k p : ℕ, k ^ 2 < 2203 ∧ p.Prime ∧ p < 2203 ∧ k ^ 2 * p ≡ 1 [MOD 2203] :=
  by exact ⟨8, 1549, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2204 : ∃ k p : ℕ, k ^ 2 < 2204 ∧ p.Prime ∧ p < 2204 ∧ k ^ 2 * p ≡ 1 [MOD 2204] :=
  by exact ⟨11, 1949, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2205 : ∃ k p : ℕ, k ^ 2 < 2205 ∧ p.Prime ∧ p < 2205 ∧ k ^ 2 * p ≡ 1 [MOD 2205] :=
  by exact ⟨8, 379, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2206 : ∃ k p : ℕ, k ^ 2 < 2206 ∧ p.Prime ∧ p < 2206 ∧ k ^ 2 * p ≡ 1 [MOD 2206] :=
  by exact ⟨5, 353, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2207 : ∃ k p : ℕ, k ^ 2 < 2207 ∧ p.Prime ∧ p < 2207 ∧ k ^ 2 * p ≡ 1 [MOD 2207] :=
  by exact ⟨6, 797, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2208 : ∃ k p : ℕ, k ^ 2 < 2208 ∧ p.Prime ∧ p < 2208 ∧ k ^ 2 * p ≡ 1 [MOD 2208] :=
  by exact ⟨11, 73, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2209 : ∃ k p : ℕ, k ^ 2 < 2209 ∧ p.Prime ∧ p < 2209 ∧ k ^ 2 * p ≡ 1 [MOD 2209] :=
  by exact ⟨2, 1657, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2210 : ∃ k p : ℕ, k ^ 2 < 2210 ∧ p.Prime ∧ p < 2210 ∧ k ^ 2 * p ≡ 1 [MOD 2210] :=
  by exact ⟨7, 1759, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2211 : ∃ k p : ℕ, k ^ 2 < 2211 ∧ p.Prime ∧ p < 2211 ∧ k ^ 2 * p ≡ 1 [MOD 2211] :=
  by exact ⟨4, 691, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2212 : ∃ k p : ℕ, k ^ 2 < 2212 ∧ p.Prime ∧ p < 2212 ∧ k ^ 2 * p ≡ 1 [MOD 2212] :=
  by exact ⟨3, 1229, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2213 : ∃ k p : ℕ, k ^ 2 < 2213 ∧ p.Prime ∧ p < 2213 ∧ k ^ 2 * p ≡ 1 [MOD 2213] :=
  by exact ⟨7, 271, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2214 : ∃ k p : ℕ, k ^ 2 < 2214 ∧ p.Prime ∧ p < 2214 ∧ k ^ 2 * p ≡ 1 [MOD 2214] :=
  by exact ⟨13, 2083, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2215 : ∃ k p : ℕ, k ^ 2 < 2215 ∧ p.Prime ∧ p < 2215 ∧ k ^ 2 * p ≡ 1 [MOD 2215] :=
  by exact ⟨14, 1051, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2216 : ∃ k p : ℕ, k ^ 2 < 2216 ∧ p.Prime ∧ p < 2216 ∧ k ^ 2 * p ≡ 1 [MOD 2216] :=
  by exact ⟨11, 641, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2217 : ∃ k p : ℕ, k ^ 2 < 2217 ∧ p.Prime ∧ p < 2217 ∧ k ^ 2 * p ≡ 1 [MOD 2217] :=
  by exact ⟨2, 1663, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2218 : ∃ k p : ℕ, k ^ 2 < 2218 ∧ p.Prime ∧ p < 2218 ∧ k ^ 2 * p ≡ 1 [MOD 2218] :=
  by exact ⟨5, 1597, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2219 : ∃ k p : ℕ, k ^ 2 < 2219 ∧ p.Prime ∧ p < 2219 ∧ k ^ 2 * p ≡ 1 [MOD 2219] :=
  by exact ⟨15, 1933, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2220 : ∃ k p : ℕ, k ^ 2 < 2220 ∧ p.Prime ∧ p < 2220 ∧ k ^ 2 * p ≡ 1 [MOD 2220] :=
  by exact ⟨11, 1321, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2221 : ∃ k p : ℕ, k ^ 2 < 2221 ∧ p.Prime ∧ p < 2221 ∧ k ^ 2 * p ≡ 1 [MOD 2221] :=
  by exact ⟨8, 937, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2222 : ∃ k p : ℕ, k ^ 2 < 2222 ∧ p.Prime ∧ p < 2222 ∧ k ^ 2 * p ≡ 1 [MOD 2222] :=
  by exact ⟨5, 1511, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2223 : ∃ k p : ℕ, k ^ 2 < 2223 ∧ p.Prime ∧ p < 2223 ∧ k ^ 2 * p ≡ 1 [MOD 2223] :=
  by exact ⟨4, 139, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2224 : ∃ k p : ℕ, k ^ 2 < 2224 ∧ p.Prime ∧ p < 2224 ∧ k ^ 2 * p ≡ 1 [MOD 2224] :=
  by exact ⟨5, 89, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2225 : ∃ k p : ℕ, k ^ 2 < 2225 ∧ p.Prime ∧ p < 2225 ∧ k ^ 2 * p ≡ 1 [MOD 2225] :=
  by exact ⟨2, 1669, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2226 : ∃ k p : ℕ, k ^ 2 < 2226 ∧ p.Prime ∧ p < 2226 ∧ k ^ 2 * p ≡ 1 [MOD 2226] :=
  by exact ⟨5, 2137, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2227 : ∃ k p : ℕ, k ^ 2 < 2227 ∧ p.Prime ∧ p < 2227 ∧ k ^ 2 * p ≡ 1 [MOD 2227] :=
  by exact ⟨2, 557, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2228 : ∃ k p : ℕ, k ^ 2 < 2228 ∧ p.Prime ∧ p < 2228 ∧ k ^ 2 * p ≡ 1 [MOD 2228] :=
  by exact ⟨3, 1733, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2229 : ∃ k p : ℕ, k ^ 2 < 2229 ∧ p.Prime ∧ p < 2229 ∧ k ^ 2 * p ≡ 1 [MOD 2229] :=
  by exact ⟨10, 691, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2230 : ∃ k p : ℕ, k ^ 2 < 2230 ∧ p.Prime ∧ p < 2230 ∧ k ^ 2 * p ≡ 1 [MOD 2230] :=
  by exact ⟨9, 881, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2231 : ∃ k p : ℕ, k ^ 2 < 2231 ∧ p.Prime ∧ p < 2231 ∧ k ^ 2 * p ≡ 1 [MOD 2231] :=
  by exact ⟨8, 1987, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2232 : ∃ k p : ℕ, k ^ 2 < 2232 ∧ p.Prime ∧ p < 2232 ∧ k ^ 2 * p ≡ 1 [MOD 2232] :=
  by exact ⟨7, 1321, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2233 : ∃ k p : ℕ, k ^ 2 < 2233 ∧ p.Prime ∧ p < 2233 ∧ k ^ 2 * p ≡ 1 [MOD 2233] :=
  by exact ⟨4, 977, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2234 : ∃ k p : ℕ, k ^ 2 < 2234 ∧ p.Prime ∧ p < 2234 ∧ k ^ 2 * p ≡ 1 [MOD 2234] :=
  by exact ⟨5, 983, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2235 : ∃ k p : ℕ, k ^ 2 < 2235 ∧ p.Prime ∧ p < 2235 ∧ k ^ 2 * p ≡ 1 [MOD 2235] :=
  by exact ⟨14, 1471, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2236 : ∃ k p : ℕ, k ^ 2 < 2236 ∧ p.Prime ∧ p < 2236 ∧ k ^ 2 * p ≡ 1 [MOD 2236] :=
  by exact ⟨9, 1049, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2237 : ∃ k p : ℕ, k ^ 2 < 2237 ∧ p.Prime ∧ p < 2237 ∧ k ^ 2 * p ≡ 1 [MOD 2237] :=
  by exact ⟨5, 179, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2238 : ∃ k p : ℕ, k ^ 2 < 2238 ∧ p.Prime ∧ p < 2238 ∧ k ^ 2 * p ≡ 1 [MOD 2238] :=
  by exact ⟨11, 37, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2239 : ∃ k p : ℕ, k ^ 2 < 2239 ∧ p.Prime ∧ p < 2239 ∧ k ^ 2 * p ≡ 1 [MOD 2239] :=
  by exact ⟨5, 1433, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2240 : ∃ k p : ℕ, k ^ 2 < 2240 ∧ p.Prime ∧ p < 2240 ∧ k ^ 2 * p ≡ 1 [MOD 2240] :=
  by exact ⟨11, 1481, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2241 : ∃ k p : ℕ, k ^ 2 < 2241 ∧ p.Prime ∧ p < 2241 ∧ k ^ 2 * p ≡ 1 [MOD 2241] :=
  by exact ⟨23, 1237, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2242 : ∃ k p : ℕ, k ^ 2 < 2242 ∧ p.Prime ∧ p < 2242 ∧ k ^ 2 * p ≡ 1 [MOD 2242] :=
  by exact ⟨3, 1993, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2243 : ∃ k p : ℕ, k ^ 2 < 2243 ∧ p.Prime ∧ p < 2243 ∧ k ^ 2 * p ≡ 1 [MOD 2243] :=
  by exact ⟨3, 997, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2244 : ∃ k p : ℕ, k ^ 2 < 2244 ∧ p.Prime ∧ p < 2244 ∧ k ^ 2 * p ≡ 1 [MOD 2244] :=
  by exact ⟨7, 229, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2245 : ∃ k p : ℕ, k ^ 2 < 2245 ∧ p.Prime ∧ p < 2245 ∧ k ^ 2 * p ≡ 1 [MOD 2245] :=
  by exact ⟨3, 499, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2246 : ∃ k p : ℕ, k ^ 2 < 2246 ∧ p.Prime ∧ p < 2246 ∧ k ^ 2 * p ≡ 1 [MOD 2246] :=
  by exact ⟨3, 1747, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2247 : ∃ k p : ℕ, k ^ 2 < 2247 ∧ p.Prime ∧ p < 2247 ∧ k ^ 2 * p ≡ 1 [MOD 2247] :=
  by exact ⟨13, 1303, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2248 : ∃ k p : ℕ, k ^ 2 < 2248 ∧ p.Prime ∧ p < 2248 ∧ k ^ 2 * p ≡ 1 [MOD 2248] :=
  by exact ⟨3, 1249, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2249 : ∃ k p : ℕ, k ^ 2 < 2249 ∧ p.Prime ∧ p < 2249 ∧ k ^ 2 * p ≡ 1 [MOD 2249] :=
  by exact ⟨6, 1187, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_2250 : ∃ k p : ℕ, k ^ 2 < 2250 ∧ p.Prime ∧ p < 2250 ∧ k ^ 2 * p ≡ 1 [MOD 2250] :=
  by exact ⟨7, 1699, by norm_num, by norm_num, by norm_num, by show _ % _ = _ % _; norm_num⟩
private theorem exists_block_2101_2120 (n : ℕ) (hlo : 2101 ≤ n) (hhi : n ≤ 2120) :
    ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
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
    ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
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
private theorem exists_block_2141_2160 (n : ℕ) (hlo : 2141 ≤ n) (hhi : n ≤ 2160) :
    ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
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
  · exact exists_2151
  · exact exists_2152
  · exact exists_2153
  · exact exists_2154
  · exact exists_2155
  · exact exists_2156
  · exact exists_2157
  · exact exists_2158
  · exact exists_2159
  · exact exists_2160
private theorem exists_block_2161_2180 (n : ℕ) (hlo : 2161 ≤ n) (hhi : n ≤ 2180) :
    ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2161
  · exact exists_2162
  · exact exists_2163
  · exact exists_2164
  · exact exists_2165
  · exact exists_2166
  · exact exists_2167
  · exact exists_2168
  · exact exists_2169
  · exact exists_2170
  · exact exists_2171
  · exact exists_2172
  · exact exists_2173
  · exact exists_2174
  · exact exists_2175
  · exact exists_2176
  · exact exists_2177
  · exact exists_2178
  · exact exists_2179
  · exact exists_2180
private theorem exists_block_2181_2200 (n : ℕ) (hlo : 2181 ≤ n) (hhi : n ≤ 2200) :
    ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2181
  · exact exists_2182
  · exact exists_2183
  · exact exists_2184
  · exact exists_2185
  · exact exists_2186
  · exact exists_2187
  · exact exists_2188
  · exact exists_2189
  · exact exists_2190
  · exact exists_2191
  · exact exists_2192
  · exact exists_2193
  · exact exists_2194
  · exact exists_2195
  · exact exists_2196
  · exact exists_2197
  · exact exists_2198
  · exact exists_2199
  · exact exists_2200
private theorem exists_block_2201_2220 (n : ℕ) (hlo : 2201 ≤ n) (hhi : n ≤ 2220) :
    ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2201
  · exact exists_2202
  · exact exists_2203
  · exact exists_2204
  · exact exists_2205
  · exact exists_2206
  · exact exists_2207
  · exact exists_2208
  · exact exists_2209
  · exact exists_2210
  · exact exists_2211
  · exact exists_2212
  · exact exists_2213
  · exact exists_2214
  · exact exists_2215
  · exact exists_2216
  · exact exists_2217
  · exact exists_2218
  · exact exists_2219
  · exact exists_2220
private theorem exists_block_2221_2240 (n : ℕ) (hlo : 2221 ≤ n) (hhi : n ≤ 2240) :
    ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2221
  · exact exists_2222
  · exact exists_2223
  · exact exists_2224
  · exact exists_2225
  · exact exists_2226
  · exact exists_2227
  · exact exists_2228
  · exact exists_2229
  · exact exists_2230
  · exact exists_2231
  · exact exists_2232
  · exact exists_2233
  · exact exists_2234
  · exact exists_2235
  · exact exists_2236
  · exact exists_2237
  · exact exists_2238
  · exact exists_2239
  · exact exists_2240
private theorem exists_block_2241_2250 (n : ℕ) (hlo : 2241 ≤ n) (hhi : n ≤ 2250) :
    ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2241
  · exact exists_2242
  · exact exists_2243
  · exact exists_2244
  · exact exists_2245
  · exact exists_2246
  · exact exists_2247
  · exact exists_2248
  · exact exists_2249
  · exact exists_2250

private theorem exists_of_range (n : ℕ) (hn : 2100 < n) (hN : n ≤ 2250) :
    ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  rcases Nat.lt_or_ge n 2121 with h2121 | h2121
  · exact exists_block_2101_2120 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2121)
  rcases Nat.lt_or_ge n 2141 with h2141 | h2141
  · exact exists_block_2121_2140 n h2121 (Nat.lt_succ_iff.mp h2141)
  rcases Nat.lt_or_ge n 2161 with h2161 | h2161
  · exact exists_block_2141_2160 n h2141 (Nat.lt_succ_iff.mp h2161)
  rcases Nat.lt_or_ge n 2181 with h2181 | h2181
  · exact exists_block_2161_2180 n h2161 (Nat.lt_succ_iff.mp h2181)
  rcases Nat.lt_or_ge n 2201 with h2201 | h2201
  · exact exists_block_2181_2200 n h2181 (Nat.lt_succ_iff.mp h2201)
  rcases Nat.lt_or_ge n 2221 with h2221 | h2221
  · exact exists_block_2201_2220 n h2201 (Nat.lt_succ_iff.mp h2221)
  rcases Nat.lt_or_ge n 2241 with h2241 | h2241
  · exact exists_block_2221_2240 n h2221 (Nat.lt_succ_iff.mp h2241)
  exact exists_block_2241_2250 n h2241 hN

def H1 : Prop :=
  ∀ n : ℕ, 2100 < n → n ≤ 2250 → ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

def H2 : Prop :=
  ∀ n : ℕ, 2250 < n → 1848 < n → ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a242444_R1.H2 := by
  intro h1 h2 n hn h1848
  rcases Nat.lt_or_ge 2250 n with h | h
  · exact h2 n h h1848
  · exact h1 n hn h

end OMA.R_oeis_a242444_R1_H2_R1
